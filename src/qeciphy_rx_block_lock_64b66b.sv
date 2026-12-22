// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

//------------------------------------------------------------------------------
// RX 64B/66B Block Lock
//------------------------------------------------------------------------------
// This module finds the 66-bit block boundaries in the received data by checking
// the sync headers from the GT RX synchronous gearbox and slipping the gearbox
// (RXGEARBOXSLIP) until SH_CNT_MAX (64) valid headers are received. This is a modified
// version of the synchronisation state machine of IEEE 802.3 Clause 49 described in UG576/
// UG578 (RX Gearbox Block Synchronization) and UG476 (RX Gearbox).
//
// State Machine: TEST_SH -> SLIP -> SLIP_WAIT -> TEST_SH ... (or RESET)
//------------------------------------------------------------------------------

`include "qeciphy_rx_block_lock_64b66b_pkg.sv"

module qeciphy_rx_block_lock_64b66b #(
    parameter int SH_CNT_MAX         = 64,   // Headers per test window
    parameter int SH_INVALID_CNT_MAX = 16,   // Invalid headers per window to lose lock
    parameter int SLIP_WAIT_CYCLES   = 32,   // Cycles to wait after a slip (UG576)
    parameter int MAX_SLIPS          = 132,  // Slips without lock before an RX datapath reset (2 x 66 positions)
    parameter int RESET_HOLD_CYCLES  = 256   // Length of the RX datapath reset request
) (
    input  logic       clk_i,                // RX clock (RXUSRCLK2)
    input  logic       rst_n_i,              // Active-low reset (GT RX reset done)
    input  logic [1:0] header_i,             // RXHEADER[1:0]
    input  logic       headervalid_i,        // RXHEADERVALID[0]
    output logic       gearboxslip_o,        // RXGEARBOXSLIP
    output logic       block_lock_o,         // Block lock achieved
    output logic       rx_datapath_resetn_o  // Active-low GT RX datapath reset request
);

   import qeciphy_rx_block_lock_64b66b_pkg::*;

   localparam int SH_CNT_WIDTH = $clog2(SH_CNT_MAX);
   localparam int SH_INVALID_CNT_WIDTH = $clog2(SH_INVALID_CNT_MAX);
   localparam int WAIT_CNT_WIDTH = $clog2((RESET_HOLD_CYCLES > SLIP_WAIT_CYCLES) ? RESET_HOLD_CYCLES : SLIP_WAIT_CYCLES);
   localparam int SLIP_CNT_WIDTH = $clog2(MAX_SLIPS);

   fsm_t                            fsm_q;  // Current state
   fsm_t                            fsm_d;  // Next state

   logic                            sh_valid;  // Current header is valid (2'b01 or 2'b10)
   logic                            sh_test;  // Header to be tested this cycle
   logic [        SH_CNT_WIDTH-1:0] sh_cnt_q;  // Headers tested in the current window
   logic [        SH_CNT_WIDTH-1:0] sh_cnt_d;
   logic [SH_INVALID_CNT_WIDTH-1:0] sh_invalid_cnt_q;  // Invalid headers in the current window
   logic [SH_INVALID_CNT_WIDTH-1:0] sh_invalid_cnt_d;
   logic                            sh_window_end;  // Last header of the current window
   logic                            block_lock_d;
   logic                            lock_lost;  // Too many invalid headers while locked
   logic [      WAIT_CNT_WIDTH-1:0] wait_cnt_q;  // Cycle counter for SLIP_WAIT and RESET
   logic [      WAIT_CNT_WIDTH-1:0] wait_cnt_d;
   logic [      SLIP_CNT_WIDTH-1:0] slip_cnt_q;  // Slips since the last lock or reset
   logic [      SLIP_CNT_WIDTH-1:0] slip_cnt_d;
   logic                            block_lock_q;

   // =========================================================================
   // Sync Header Test
   // =========================================================================

   assign sh_valid = header_i[0] ^ header_i[1];  // Xoring the two header bits to check if the header is valid. Valid headers are 01 and 10.
   assign sh_test = (fsm_q == TEST_SH) && headervalid_i;  // Enable for TEST_SH state! Triggers when a new header is received.
   assign sh_window_end = (sh_cnt_q == SH_CNT_WIDTH'(SH_CNT_MAX - 1));  // Checks if the total header count has reached the max window count
   assign lock_lost = block_lock_q && !sh_valid && (sh_invalid_cnt_q == SH_INVALID_CNT_WIDTH'(SH_INVALID_CNT_MAX - 1));

   // =========================================================================
   // State Machine
   // =========================================================================

   always_comb begin
      fsm_d            = fsm_q;
      sh_cnt_d         = sh_cnt_q;
      sh_invalid_cnt_d = sh_invalid_cnt_q;
      block_lock_d     = block_lock_q;
      wait_cnt_d       = '0;
      slip_cnt_d       = slip_cnt_q;

      case (fsm_q)
         TEST_SH: begin
            if (sh_test) begin
               if (!block_lock_q) begin  // Rx block not locked yet: every header within a window of SH_CNT_MAX (64) must be valid
                  if (!sh_valid) begin  //If the header is invalid!
                     fsm_d = (slip_cnt_q == SLIP_CNT_WIDTH'(MAX_SLIPS - 1)) ? RESET : SLIP;  // Checks if the valid header search iterated twice the bitwidth.
                     sh_cnt_d = '0;  // Set the valid header count to 0
                  end else if (sh_window_end) begin  //If the header is valid and have iterated through SH_CNT_MAX (64) headers with no error-> block lock
                     block_lock_d = 1'b1;  // Set block lock to 1
                     sh_cnt_d     = '0;  // Resetting the header count. Once locked this counter is still used to look for invalid headers.
                     slip_cnt_d   = '0;  // Resetting the slip count.
                  end else begin  // If the header is valid but not yet received SH_CNT_MAX (64) valid headers in a row
                     sh_cnt_d = sh_cnt_q + 1'b1;  // Increase the count of received valid headers
                  end
               end else begin  //Once block lock is achieved, the logic still looks for invalid headers. If SH_INVALID_CNT_MAX (16) are found in a window of SH_CNT_MAX (64), the lock is lost!
                  // Locked: count invalid headers within the window
                  if (lock_lost) begin  // If SH_INVALID_CNT_MAX (16) are found in a window of SH_CNT_MAX (64)
                     block_lock_d     = 1'b0;  // Set the block_lock signal to 0
                     fsm_d            = SLIP;  // Slip the receiver's buffer
                     sh_cnt_d         = '0;  // Total header count set to 0
                     sh_invalid_cnt_d = '0;  // Invalid header count set to 0
                  end else if (sh_window_end) begin  // If the header count has reached the SH_CNT_MAX (64) and less than SH_INVALID_CNT_MAX (16) were found
                     sh_cnt_d         = '0;  // Total header count set to 0
                     sh_invalid_cnt_d = '0;  // Invalid header count set to 0
                  end else begin  // If not reached the total of SH_CNT_MAX (64)
                     sh_cnt_d         = sh_cnt_q + 1'b1;  // Increment the total header count
                     sh_invalid_cnt_d = sh_valid ? sh_invalid_cnt_q : sh_invalid_cnt_q + 1'b1;  // Increment if an invalid header has been detected
                  end
               end
            end
         end

         SLIP: begin  // One clock cycle state for the RXGEARBOXSLIP operation
            slip_cnt_d = slip_cnt_q + 1'b1;  // Increment the number of slips. This counter is used to check whether the two iterations of the bitwidth have passed.
            fsm_d      = SLIP_WAIT;  // Next state is SLIP_WAIT
         end

         SLIP_WAIT: begin  // State that waits SLIP_WAIT_CYCLES (32), after a SLIP pulse has been issued (UG576, AMD RX Gearbox synchronisation)
            wait_cnt_d = wait_cnt_q + 1'b1;  // Counts the clock cycles
            if (wait_cnt_q == WAIT_CNT_WIDTH'(SLIP_WAIT_CYCLES - 1)) begin  //Once SLIP_WAIT_CYCLES (32) have passed, the state machine goes to the TEST_SH state
               fsm_d = TEST_SH;
            end
         end

         RESET: begin  //RX datapath reset: used after iterating two times the input bitwidth without locking.
            wait_cnt_d = wait_cnt_q + 1'b1;  // Incrementing wait_cnt_d. Sharing one counter with SLIP_WAIT to save resources.
            slip_cnt_d = '0;  //Slip count is set to 0s
            if (wait_cnt_q == WAIT_CNT_WIDTH'(RESET_HOLD_CYCLES - 1)) begin  //Wait for RESET_HOLD_CYCLES (256) clock cycles
               fsm_d = TEST_SH;  // Next state is TEST_SH
            end
         end

         default: fsm_d = TEST_SH;  // Defaults to TEST_SH
      endcase
   end

   // =========================================================================
   // Registers
   // =========================================================================

   //Assign state machine's logic to registers, where needed!
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) begin
         fsm_q            <= TEST_SH;
         sh_cnt_q         <= '0;
         sh_invalid_cnt_q <= '0;
         block_lock_q     <= 1'b0;
         wait_cnt_q       <= '0;
         slip_cnt_q       <= '0;
      end else begin
         fsm_q            <= fsm_d;
         sh_cnt_q         <= sh_cnt_d;
         sh_invalid_cnt_q <= sh_invalid_cnt_d;
         block_lock_q     <= block_lock_d;
         wait_cnt_q       <= wait_cnt_d;
         slip_cnt_q       <= slip_cnt_d;
      end
   end

   // =========================================================================
   // Output Assignments
   // =========================================================================

   assign gearboxslip_o = (fsm_q == SLIP);  //RXGEARBOXSLIP is High for a single cycle, when the state machine is in the SLIP state.
   assign block_lock_o = block_lock_q;  //Assign the register to the output

   // Generating the (active low) datapath reset pulse.
   // rx_datapath_resetn_o is registered as it will be interfaced with the transceiver interface, which is in different clock domain. 
   always @ (posedge clk_i) begin
      if (!rst_n_i)
         rx_datapath_resetn_o <='1;
      else
         rx_datapath_resetn_o <= (fsm_d != RESET);
   end

endmodule  // qeciphy_rx_block_lock_64b66b
