// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

//------------------------------------------------------------------------------
// RX 64B/66B Block Control
//------------------------------------------------------------------------------
// This module turns the output of the 64B/66B RX gearbox into a valid-qualified
// stream of 64-bit blocks.
//
// Operation:
// - One 64-bit block payload is received from the gearbox per cycle, with
//   RXDATAVALID High
// - The RX gearbox pauses one cycle in every 33, with RXDATAVALID Low; no block is output for that cycle
// - The module is held in reset until block lock (qeciphy_rx_block_lock_64b66b) is asserted,
//   so no blocks are output from an unaligned gearbox
// - aligned_o is asserted once the first block has been received after reset
//
// - Latency: 1 clock cycle
//------------------------------------------------------------------------------

module qeciphy_rx_block_ctrl_64b66b (
    input  logic        clk_i,          // RX clock
    input  logic        rst_n_i,        // Active-low reset (block lock)
    input  logic [63:0] tdata_i,        // RXDATA[63:0]
    input  logic        datavalid_i,    // RXDATAVALID[0]
    output logic [63:0] tdata_o,        // 64-bit block payload (scrambled)
    output logic        tvalid_o,       // Block valid
    output logic        aligned_o       // First block received
);
   // =========================================================================
   // Block Register
   // =========================================================================
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) begin
         tdata_o  <= '0;
         tvalid_o <= 1'b0;
      end else begin
         tdata_o  <= tdata_i;
         tvalid_o <= datavalid_i;
      end
   end
   // ========================================================================= 
   // Alignment Status
   // =========================================================================
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) begin
         aligned_o <= 1'b0;
      end else if (datavalid_i) begin
         aligned_o <= 1'b1;
      end
   end

endmodule  // qeciphy_rx_block_ctrl_64b66b
