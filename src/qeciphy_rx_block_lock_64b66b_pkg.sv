// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

// This file defines the qeciphy_rx_block_lock_64b66b module's FSM states

`ifndef QECIPHY_RX_BLOCK_LOCK_64B66B_PKG
`define QECIPHY_RX_BLOCK_LOCK_64B66B_PKG

package qeciphy_rx_block_lock_64b66b_pkg;

   typedef enum logic [3:0] {
      TEST_SH   = 4'b0001,  // Test sync headers
      SLIP      = 4'b0010,  // Generate RXGEARBOXSLIP pulse
      SLIP_WAIT = 4'b0100,  // Wait for the gearbox to realign
      RESET     = 4'b1000   // Request an RX datapath reset
   } fsm_t;
endpackage

`endif
