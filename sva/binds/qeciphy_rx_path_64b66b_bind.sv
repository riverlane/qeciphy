// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

bind qeciphy_rx_path_64b66b qeciphy_rx_path_64b66b_checker i_qeciphy_rx_block_lock_64b66b_bind (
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
