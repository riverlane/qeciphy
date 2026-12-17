// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

bind qeciphy_rx_block_lock_64b66b qeciphy_rx_block_lock_64b66b_checker #(
    .SH_CNT_MAX(SH_CNT_MAX),
    .SH_INVALID_CNT_MAX(SH_INVALID_CNT_MAX),
    .SLIP_WAIT_CYCLES(SLIP_WAIT_CYCLES),
    .MAX_SLIPS(MAX_SLIPS),
    .RESET_HOLD_CYCLES(RESET_HOLD_CYCLES)
) i_qeciphy_rx_block_lock_64b66b_bind (
    .state               (fsm_q),                // Internal FSM state, not an actual port in the design
    .clk_i               (clk_i),                // RX clock (RXUSRCLK2)
    .rst_n_i             (rst_n_i),              // Active-low reset (GT RX reset done)
    .header_i            (header_i),             // RXHEADER[1:0]
    .headervalid_i       (headervalid_i),        // RXHEADERVALID[0]
    .gearboxslip_o       (gearboxslip_o),        // RXGEARBOXSLIP
    .block_lock_o        (block_lock_o),         // Block lock achieved
    .rx_datapath_resetn_o(rx_datapath_resetn_o)  // Active-low GT RX datapath reset request
);
