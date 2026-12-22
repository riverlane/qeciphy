// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_block_lock_64b66b_checker
   import qeciphy_rx_block_lock_64b66b_pkg::*;
#(
    parameter int SH_CNT_MAX         = 64,   // Headers per test window
    parameter int SH_INVALID_CNT_MAX = 16,   // Invalid headers per window to lose lock
    parameter int SLIP_WAIT_CYCLES   = 32,   // Cycles to wait after a slip (UG576)
    parameter int MAX_SLIPS          = 132,  // Slips without lock before an RX datapath reset (2 x 66 positions)
    parameter int RESET_HOLD_CYCLES  = 256   // Length of the RX datapath reset request
) (
    input fsm_t       state,                // Internal FSM state, not an actual port in the design
    input logic       clk_i,                // RX clock (RXUSRCLK2)
    input logic       rst_n_i,              // Active-low reset (GT RX reset done)
    input logic [1:0] header_i,             // RXHEADER[1:0]
    input logic       headervalid_i,        // RXHEADERVALID[0]
    input logic       gearboxslip_o,        // RXGEARBOXSLIP
    input logic       block_lock_o,         // Block lock achieved
    input logic       rx_datapath_resetn_o  // Active-low GT RX datapath reset request
);


   localparam int SH_CNT_WIDTH = $clog2(SH_CNT_MAX + 1);
   localparam int SH_INVALID_CNT_WIDTH = $clog2(SH_INVALID_CNT_MAX + 1);
   localparam int WAIT_CNT_WIDTH = $clog2((RESET_HOLD_CYCLES > SLIP_WAIT_CYCLES) ? RESET_HOLD_CYCLES : SLIP_WAIT_CYCLES);
   localparam int SLIP_CNT_WIDTH = $clog2(MAX_SLIPS + 1);

   //Property to verify the initial state and outputs after reset
   property p_state_after_rst;
      @(posedge clk_i) $rose(
          rst_n_i
      ) |-> (state == TEST_SH) && (gearboxslip_o == '0) && (block_lock_o == '0) && (rx_datapath_resetn_o == '1);
   endproperty

   p_state_after_rst_A :
   assert property (p_state_after_rst)
   else $fatal(1, "Reset behaviour error at %m.");

   //Property to verify legal transitions to TEST_SH state
   property p_test_sh_state;
      @(posedge clk_i) disable iff (!rst_n_i) state == TEST_SH |-> ($past(
          state
      ) == TEST_SH || $past(
          state
      ) == SLIP_WAIT || $past(
          state
      ) == RESET);
   endproperty

   p_test_sh_state_A :
   assert property (p_test_sh_state)
   else $fatal(1, "TEST_SH state transition error at %m.");

   //Property to verify that gearbox slip can only take
   //place when the block has not locked
   property p_slip_block_lock;
      @(posedge clk_i) disable iff (!rst_n_i) gearboxslip_o |-> (block_lock_o == '0);
   endproperty

   p_slip_block_lock_A :
   assert property (p_slip_block_lock)
   else $fatal(1, "RX Slip behaviour error (block lock) at %m.");

   //Logic that counts SH_CNT_MAX (64) consecutive headers to confirm when the block lock is assigned
   logic [SH_CNT_WIDTH-1:0] sh_valid_count;
   logic sh_valid;
   assign sh_valid = header_i[0] ^ header_i[1];
   always @(posedge clk_i) begin
      if (!rst_n_i || (!sh_valid && headervalid_i)) sh_valid_count <= '0;
      else if (state == TEST_SH && sh_valid && headervalid_i) sh_valid_count <= sh_valid_count + 1'b1;
   end

   //Property to verify that block_lock_o is assigned after SH_CNT_MAX (64) headers have been received
   property p_block_lock_o;
      @(posedge clk_i) disable iff (!rst_n_i) $rose(
          block_lock_o
      ) |-> sh_valid_count == (SH_CNT_MAX);
   endproperty

   p_block_lock_o_A :
   assert property (p_block_lock_o)
   else $fatal(1, "Block lock assignment error at %m.");

   //Property to check that SH_CNT_MAX (64) valid headers will trigger the block_lock
   property p_block_lock_o_rev;
      @(posedge clk_i) disable iff (!rst_n_i) 
         sh_valid_count == (SH_CNT_MAX) |-> (block_lock_o=='1);
   endproperty

   p_block_lock_o_rev_A :
   assert property (p_block_lock_o_rev)
   else $fatal(1, "Block lock assignment-reverse check error at %m.");   

   // Logic that counts SH_INVALID_CNT_MAX (16) invalid headers, once block lock is assigned
   // Used to check when the lock is lost
   logic [SH_INVALID_CNT_WIDTH-1:0] sh_invalid_count;
   logic [SH_CNT_WIDTH-1:0] sh_invalid_window;
   always @(posedge clk_i) begin
      if (!rst_n_i || (sh_invalid_window == SH_CNT_MAX - 1 && headervalid_i) || !block_lock_o) begin
         sh_invalid_window <= '0;
         sh_invalid_count  <= '0;
      end else if (state == TEST_SH && block_lock_o && headervalid_i) begin
         sh_invalid_window <= sh_invalid_window + 1'b1;
         if (!sh_valid) begin
            sh_invalid_count <= sh_invalid_count + 1'b1;
         end
      end
   end

   //Property to verify that block_lock_o is deasserted after SH_INVALID_CNT_MAX (16) invalid headers
   //in an SH_CNT_MAX (64) window
   property p_lock_lost;
      @(posedge clk_i) disable iff (!rst_n_i) $fell(
          block_lock_o
      ) |-> $past(
          sh_invalid_count
      ) == (SH_INVALID_CNT_MAX - 1);
   endproperty

   p_lock_lost_A :
   assert property (p_lock_lost)
   else $fatal(1, "Lock lost assignment error at %m.");

   //Property to verify that after SH_INVALID_CNT_MAX (16) invalid headers in an SH_CNT_MAX (64) window, 
   //block_lock_o is deasserted 
   property p_lock_lost_rev;
      @(posedge clk_i) disable iff (!rst_n_i) 
         sh_invalid_count == (SH_INVALID_CNT_MAX) |-> (block_lock_o=='0);
   endproperty

   p_lock_lost_rev_A :
   assert property (p_lock_lost_rev)
   else $fatal(1, "Lock lost assignment-reverse check error at %m.");

   //Logic to count the number of slips
   logic [SLIP_CNT_WIDTH-1:0] slip_count;
   always @(posedge clk_i) begin
      if (!rst_n_i || block_lock_o || state == RESET) begin
         slip_count <= '0;
      end else if (gearboxslip_o) begin
         slip_count <= slip_count + 1'b1;
      end
   end

   //Property to verify that the transition to RESET state happens on MAX_SLIPS (132) without lock
   property p_reset_state_transition;
      @(posedge clk_i) disable iff (!rst_n_i) (state == TEST_SH && headervalid_i && !sh_valid && !block_lock_o && slip_count == MAX_SLIPS - 1) |=> (state == RESET);
   endproperty

   p_reset_state_transition_A :
   assert property (p_reset_state_transition)
   else $fatal(1, "RESET state entry error at %m.");

   //Property to verify the transition from TEST_SH to SLIP
   property p_slip_state;
      @(posedge clk_i) disable iff (!rst_n_i) (state == TEST_SH && !sh_valid && headervalid_i && !block_lock_o && slip_count != MAX_SLIPS - 1) |=> state == SLIP && gearboxslip_o;
   endproperty

   p_slip_state_A :
   assert property (p_slip_state)
   else $fatal(1, "SLIP state transition error at %m.");

   //Property to check that gearboxslip_o is a once clock cycle pulse
   property p_gearboxslip_o_pulse;
      @(posedge clk_i) disable iff (!rst_n_i) 
         (gearboxslip_o=='1) |=> (gearboxslip_o=='0) && ($past(gearboxslip_o,2)=='0);
   endproperty

   p_gearboxslip_o_pulse_A :
   assert property (p_gearboxslip_o_pulse)
   else $fatal(1, "gearboxslip_o pulse error at %m.");

   //Property to verify the transition from SLIP to SLIP_WAIT
   property p_slip_wait_state;
      @(posedge clk_i) disable iff (!rst_n_i) state == SLIP_WAIT |-> ($past(
          state
      ) == SLIP || $past(
          state
      ) == SLIP_WAIT);
   endproperty

   p_slip_wait_state_A :
   assert property (p_slip_wait_state)
   else $fatal(1, "SLIP_WAIT state transition error at %m.");

   // Verify that SLIP_WAIT state transitions to TEST_SH state no earlier than SLIP_WAIT_CYCLES (32) clock cycles
   property p_slip_wait_delay;
      @(posedge clk_i) disable iff (!rst_n_i) 
      gearboxslip_o |=> (state == SLIP_WAIT)[*SLIP_WAIT_CYCLES] ##1 state == TEST_SH;
   endproperty

   p_slip_wait_delay_A :
   assert property (p_slip_wait_delay)
   else $fatal(1, "SLIP_WAIT state transition error at %m.");

   //Property to verify the transition to RESET
   property p_reset_state;
      @(posedge clk_i) disable iff (!rst_n_i) state == RESET |-> ($past(
          state
      ) == TEST_SH || $past(
          state
      ) == RESET);
   endproperty

   p_reset_state_A :
   assert property (p_reset_state)
   else $fatal(1, "RESET state transition error at %m.");

   //Verify that RESET state waits for RESET_HOLD_CYCLES (256) before going back to TEST_SH
   property p_reset_delay;
      @(posedge clk_i) disable iff (!rst_n_i) 
         $fell(rx_datapath_resetn_o) |-> (state == RESET)[*RESET_HOLD_CYCLES] ##1 state == TEST_SH;
   endproperty

   p_reset_delay_A :
   assert property (p_reset_delay)
   else $fatal(1, "RESET state-delay error at %m.");

   //Verify that RESET state asserts rx_datapath_resetn_o
   property p_datapath_reset;
      @(posedge clk_i) disable iff (!rst_n_i) (state == RESET) |-> !rx_datapath_resetn_o;
   endproperty

   p_datapath_reset_A :
   assert property (p_datapath_reset)
   else $fatal(1, "Datapath reset assertion error at %m.");


   // Verify that rx_datapath_resetn_o is not asserted by any other state but RESET
   property p_datapath_reset_rev;
      @(posedge clk_i) disable iff (!rst_n_i) 
         (state != RESET) |-> rx_datapath_resetn_o;
   endproperty

   p_datapath_reset_rev_A :
   assert property (p_datapath_reset_rev)
   else $fatal(1, "Datapath reset reverse assertion error at %m.");

endmodule  //qeciphy_rx_block_lock_64b66b_checker
