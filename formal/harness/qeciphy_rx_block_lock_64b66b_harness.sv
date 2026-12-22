// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_block_lock_64b66b_harness;

   logic clk_i, rst_n_i, headervalid_i, gearboxslip_o, block_lock_o, rx_datapath_resetn_o;
   logic [1:0] header_i;

   // Formal-only: shrink block-lock timing parameters to keep proofs shallow.
   // Spec values (64/16/32/132/256) are used for the actual implementation.
   qeciphy_rx_block_lock_64b66b #(
       .SH_CNT_MAX        (16),   // Headers per test window (64)
       .SH_INVALID_CNT_MAX(4),   // Invalid headers per window to lose lock (16)
       .SLIP_WAIT_CYCLES  (8),   // Cycles to wait after a slip (UG576) (32)
       .MAX_SLIPS         (33),  // Slips without lock before an RX datapath reset (2 x 66 positions) (132)
       .RESET_HOLD_CYCLES (64)   // Length of the RX datapath reset request (256)
   ) dut (
       .clk_i               (clk_i),                // RX clock (RXUSRCLK2)
       .rst_n_i             (rst_n_i),              // Active-low reset (GT RX reset done)
       .header_i            (header_i),             // RXHEADER[1:0]
       .headervalid_i       (headervalid_i),        // RXHEADERVALID[0]
       .gearboxslip_o       (gearboxslip_o),        // RXGEARBOXSLIP
       .block_lock_o        (block_lock_o),         // Block lock achieved
       .rx_datapath_resetn_o(rx_datapath_resetn_o)  // Active-low GT RX datapath reset request
   );

endmodule
