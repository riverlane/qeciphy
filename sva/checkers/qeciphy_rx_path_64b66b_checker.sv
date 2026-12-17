// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_path_64b66b_checker (
    input logic        clk_i,                 // RX clock
    input logic        rst_n_i,               // Active-low reset (block lock)
    input logic [63:0] tdata_i,               // Scrambled data in
    input logic        datavalid_i,           // Scrambled data valid
    input logic        headervalid_i,         // Header tvalid
    input logic [ 1:0] header_i,              // Header in
    input logic        gearboxslip_o,         // Gearbox slip pulse
    input logic        rx_datapath_resetn_o,  // Transceiver IP reset
    input logic [63:0] tdata_o,               // Plaintext data out
    input logic        tvalid_o,              // Plaintext data tvalid out
    input logic        aligned_o              // Aligned out
);

   logic [0:57] func_state_int;  // To store the descrambler's state in between function runs.

   // Function to compute the expected descrambled data, this is the same function as in the qeciphy_rx_descrambler_64b66b.sv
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

   // Keeping the state of the descrambler's function in a register.
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) func_state_int <= '1;
      else if (tvalid_o) func_state_int <= $past(tdata_i[63-:58], 2);
   end

   // Property to check the descrambler outputs against the expected ones 
   // Once aligned and start receiving valid data (i.e. data_valid_in=1), new data should
   // arriving at the descrambler after 1 clock cycle.
   property p_descrambler_func;
      @(posedge clk_i) disable iff (!rst_n_i) tvalid_o |-> (tdata_o == rx_descrambler_64b66b_sw(
          $past(tdata_i, 2), func_state_int
      ));
   endproperty

   p_descrambler_func_A :
   assert property (p_descrambler_func)
   else $fatal(1, "Test vector error @%m tdata_o=%x function result=%x", tdata_o, rx_descrambler_64b66b_sw($past(tdata_i, 2), func_state_int));

   // Property to check that tvalid_o is assigned once alignment has been achieved and
   // when valid input data had been received (tvalid has two clock cycles latency to tvalid_o)
   property p_tvalid_o;
      @(posedge clk_i) disable iff (!rst_n_i) tvalid_o |-> ($past(
          aligned_o == 1
      ) && $past(
          datavalid_i, 2
      ));
   endproperty

   p_tvalid_o_A :
   assert property (p_tvalid_o)
   else $fatal(1, "Tvalid_o assignment error @%m");

   // aligned_o must not be assigned at the same time as gearboxslip_o or rx_datapath_resetn_o.
   // Using $past in the property as both, gearboxslip_o and rx_datapath_resetn_o, are generated 
   // from rx_block_lock_64b66b and aligned_o is generated from rx_block_ctrl_64b66b. 
   // There's 1 clock cycle latency from the time gearboxslip_o and rx_datapath_resetn_o are generated until aligned_o is generated.
   property p_aligned_o;
      @(posedge clk_i) disable iff (!rst_n_i) aligned_o |-> (($past(
          gearboxslip_o
      ) == 1'b0) && ($past(
          rx_datapath_resetn_o
      ) == 1'b1));
   endproperty

   p_aligned_o_A :
   assert property (p_aligned_o)
   else $fatal(1, "aligned_o assignment error @%m");

   // rx_datapath_resetn_o must not be assigned when gearboxslip_o is assigned.
   property p_gearboxslip_o;
      @(posedge clk_i) disable iff (!rst_n_i) gearboxslip_o |-> rx_datapath_resetn_o == 1'b1;
   endproperty

   p_gearbox_o_A :
   assert property (p_gearboxslip_o)
   else $fatal(1, "gearboxslip_o assignment error @%m");

   // gearboxslip_o must not be assigned at the same time with rx_datapath_resetn_o.
   property p_rx_datapath_resetn_o;
      @(posedge clk_i) disable iff (!rst_n_i) !rx_datapath_resetn_o |-> gearboxslip_o == 1'b0;
   endproperty

   p_rx_datapath_resetn_o_A :
   assert property (p_rx_datapath_resetn_o)
   else $fatal(1, "rx_datapath_resetn_o assignment error @%m");

endmodule  //qeciphy_rx_path_64b66b_checker
