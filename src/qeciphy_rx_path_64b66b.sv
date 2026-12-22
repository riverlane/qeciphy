// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

//------------------------------------------------------------------------------
// RX path 64B/66B
//------------------------------------------------------------------------------
// This module integrates all the modules required for the RX path
// of the 64b66b encoding.
//
// Modules used:
//  -qeciphy_rx_descrambler_64b66b.sv
//  -qeciphy_rx_block_lock_64b66b.sv
//  -qeciphy_rx_block_ctrl_64b66b.sv
//
//------------------------------------------------------------------------------

module qeciphy_rx_path_64b66b (
    input  logic        clk_i,                 // RX clock
    input  logic        rst_n_i,               // Active-low reset (block lock)
    input  logic [63:0] tdata_i,               // Scrambled data in
    input  logic        datavalid_i,           // Scrambled data valid
    input  logic        headervalid_i,         // Header tvalid
    input  logic [ 1:0] header_i,              // Header in
    output logic        gearboxslip_o,         // Gearbox slip pulse
    output logic        rx_datapath_resetn_o,  // Transceiver IP reset
    output logic [63:0] tdata_o,               // Plaintext data out
    output logic        tvalid_o,              // Plaintext data tvalid out
    output logic        aligned_o              // Aligned out
);

   // ----------------------------------------------------------------
   // Signal declarations
   // ----------------------------------------------------------------
   
   logic block_lock;
   logic [63:0] scrambled_data;
   logic scrambled_data_tvalid;

   // ----------------------------------------------------------------
   // RX block lock instantiation
   // ----------------------------------------------------------------

   qeciphy_rx_block_lock_64b66b #(
       .SH_CNT_MAX        (64),   // Headers per test window
       .SH_INVALID_CNT_MAX(16),   // Invalid headers per window to lose lock
       .SLIP_WAIT_CYCLES  (32),   // Cycles to wait after a slip (UG576)
       .MAX_SLIPS         (132),  // Slips without lock before an RX datapath reset (2 x 66 positions)
       .RESET_HOLD_CYCLES (256)   // Length of the RX datapath reset request
   ) i_qeciphy_rx_block_lock_64b66b (
       .clk_i               (clk_i),                // RX clock (RXUSRCLK2)
       .rst_n_i             (rst_n_i),              // Active-low reset (GT RX reset done)
       .header_i            (header_i),             // RXHEADER[1:0]
       .headervalid_i       (headervalid_i),        // RXHEADERVALID[0]
       .gearboxslip_o       (gearboxslip_o),        // RXGEARBOXSLIP
       .block_lock_o        (block_lock),           // Block lock achieved
       .rx_datapath_resetn_o(rx_datapath_resetn_o)  // Active-low GT RX datapath reset request
   );

   // ----------------------------------------------------------------
   // RX block control instantiation
   // ----------------------------------------------------------------

   qeciphy_rx_block_ctrl_64b66b i_qeciphy_rx_block_ctrl_64b66b (
       .clk_i      (clk_i),                  // RX clock
       .rst_n_i    (block_lock),             // Active-low reset (block lock)
       .tdata_i    (tdata_i),                // RXDATA[63:0]
       .datavalid_i(datavalid_i),            // RXDATAVALID[0]
       .tdata_o    (scrambled_data),         // 64-bit block payload (scrambled)
       .tvalid_o   (scrambled_data_tvalid),  // Block valid
       .aligned_o  (aligned_o)               // First block received
   );

   // ----------------------------------------------------------------
   // RX descrambler instantiation
   // ----------------------------------------------------------------

   qeciphy_rx_descrambler_64b66b i_qeciphy_rx_descrambler_64b66b (
       .clk_i   (clk_i),                  // RX clock
       .rst_n_i (rst_n_i),                // Active-low reset
       .tdata_i (scrambled_data),         // Scrambled 64-bit block payload
       .tvalid_i(scrambled_data_tvalid),  // Input block valid
       .tdata_o (tdata_o),                // Descrambled 64-bit block payload
       .tvalid_o(tvalid_o)                // Output block valid
   );

endmodule  // qeciphy_rx_path_64b66b
