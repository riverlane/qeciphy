// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2024-2025 Riverlane Ltd.
// Original authors: Lenos Ioannou

`ifndef QECIPHY_RXDESCRAMBLER_64B66B_PKG
`define QECIPHY_RXDESCRAMBLER_64B66B_PKG

package qeciphy_rxdescrambler_64b66b_pkg;

   //Function to compute the expected descrambled data
   function automatic [63:0] rx_descrambler_64b66b_sw(input [63:0] data_in, input [0:57] func_state);
      logic [0:57] state;
      int i;
      logic [63:0] descrambled_data;
      state = func_state;
      for (i = 0; i < 64; i++) begin
         descrambled_data[i] = data_in[i] ^ state[38] ^ state[57];
         state = {data_in[i], state[0:56]};
      end
      rx_descrambler_64b66b_sw = descrambled_data;
   endfunction

endpackage : qeciphy_rxdescrambler_64b66b_pkg
`endif