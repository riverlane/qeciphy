// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_descrambler_64b66b_harness;

logic clk_i,rst_n_i,tvalid_i,tvalid_o;
logic [63:0] tdata_i,tdata_o;

qeciphy_rx_descrambler_64b66b dut (
    .clk_i(clk_i),     // RX clock
    .rst_n_i(rst_n_i),   // Active-low reset
    .tdata_i(tdata_i),   // Scrambled 64-bit block payload
    .tvalid_i(tvalid_i),  // Input block valid
    .tdata_o(tdata_o),   // Descrambled 64-bit block payload
    .tvalid_o(tvalid_o)   // Output block valid
);

endmodule