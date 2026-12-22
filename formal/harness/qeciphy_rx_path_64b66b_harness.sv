// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_path_64b66b_harness;

   logic clk_i, rst_n_i, datavalid_i, headervalid_i, gearboxslip_o, rx_datapath_resetn_o, tvalid_o, aligned_o;
   logic [1:0] header_i;
   logic [63:0] tdata_i, tdata_o;

    // Formal-only: shrink block-lock timing parameters to keep proofs shallow.
    // Spec values (64/16/32/132/256) are used for the actual implementation.
    defparam dut.i_qeciphy_rx_block_lock_64b66b.SH_CNT_MAX         = 16;
    defparam dut.i_qeciphy_rx_block_lock_64b66b.SH_INVALID_CNT_MAX = 2;
    defparam dut.i_qeciphy_rx_block_lock_64b66b.SLIP_WAIT_CYCLES   = 4;
    defparam dut.i_qeciphy_rx_block_lock_64b66b.MAX_SLIPS          = 33;
    defparam dut.i_qeciphy_rx_block_lock_64b66b.RESET_HOLD_CYCLES  = 64;

   qeciphy_rx_path_64b66b dut (
       .clk_i               (clk_i),                 // RX clock
       .rst_n_i             (rst_n_i),               // Active-low reset (block lock)
       .tdata_i             (tdata_i),               // Scrambled data in
       .datavalid_i         (datavalid_i),           // Scrambled data valid
       .headervalid_i       (headervalid_i),         // Header tvalid
       .header_i            (header_i),              // Header in
       .gearboxslip_o       (gearboxslip_o),         // Gearbox slip pulse
       .rx_datapath_resetn_o(rx_datapath_resetn_o),  // Transceiver IP reset
       .tdata_o             (tdata_o),               // Plaintext data out
       .tvalid_o            (tvalid_o),              // Plaintext data tvalid out
       .aligned_o           (aligned_o)              // Aligned out
   );

endmodule
