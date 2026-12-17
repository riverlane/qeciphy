// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_block_ctrl_64b66b_harness;

logic clk_i,rst_n_i,datavalid_i,tvalid_o,aligned_o;
logic [63:0] tdata_i,tdata_o;

qeciphy_rx_block_ctrl_64b66b dut (
    .clk_i(clk_i),            // RX clock
    .rst_n_i(rst_n_i),        // Active-low reset (block lock)
    .tdata_i(tdata_i),        // RXDATA[63:0]
    .datavalid_i(datavalid_i),// RXDATAVALID[0]
    .tdata_o(tdata_o),        // 64-bit block payload (scrambled)
    .tvalid_o(tvalid_o),      // Block valid
    .aligned_o(aligned_o)     // First block received
);

endmodule