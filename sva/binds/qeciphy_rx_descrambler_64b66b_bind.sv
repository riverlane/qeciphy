// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

bind qeciphy_rx_descrambler_64b66b qeciphy_rx_descrambler_64b66b_checker i_qeciphy_rx_descrambler_64b66b_bind (
    .clk_i(clk_i),
    .rst_n_i(rst_n_i),
    .tdata_i(tdata_i),
    .tvalid_i(tvalid_i),
    .tdata_o(tdata_o),
    .tvalid_o(tvalid_o)
);