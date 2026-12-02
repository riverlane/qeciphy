// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_descrambler_64b66b_checker (
    input  logic        clk_i,     // RX clock
    input  logic        rst_n_i,   // Active-low reset
    input  logic [63:0] tdata_i,   // Scrambled 64-bit block payload
    input  logic        tvalid_i,  // Input block valid
    input  logic [63:0] tdata_o,   // Descrambled 64-bit block payload
    input  logic        tvalid_o   // Output block valid
); 

    logic [0:57] func_state_int; // To store the descrambler's state in between function runs.

    //Function to compute the expected descrambled data
    function automatic [63:0] rx_descrambler_64b66b_sw(input [63:0] data_in, input [0:57] func_state);
        logic [0:57] state;
        int i;
        logic [63:0] descrambled_data;
        state=func_state;
        for (i=0;i<64;i++) begin
            descrambled_data[i]=data_in[i] ^ state[38] ^ state[57]; 
            state={data_in[i], state[0:56]};
        end
            rx_descrambler_64b66b_sw=descrambled_data;
    endfunction

    //Keeping the state of the function in a register.
    always_ff @ (posedge clk_i)
        begin
        if (!rst_n_i) 
            func_state_int<='1;
        else if (tvalid_i)
            func_state_int<=tdata_i[63-:58];
    end

    // Porperty to check that tvalid_o should be assigned one clock cycle after tvalid_i
    property tvalid_prop;
        @(posedge clk_i) disable iff (!rst_n_i)
        tvalid_i |=> tvalid_o;
    endproperty

    tvalid_prop_check: assert property (tvalid_prop)
    else $fatal(1, "Tvalid_o assertion error at %m.");

    //Property to check that just right after reset, Tdata Out and Tvalid out should be 0.
    property rst_prop;
        @(posedge clk_i) $rose(rst_n_i) 
        |-> !tvalid_o && (tdata_o == '0);
    endproperty
    
    rst_prop_check: assert property (rst_prop)
    else $fatal(1, "Reset behaviour fatal error at %m.");

    //Property to check the descrambler outputs against the expected ones 
    property descrambler_func_prop;
        @(posedge clk_i) disable iff (!rst_n_i)
        tvalid_o |-> (tdata_o == rx_descrambler_64b66b_sw($past(tdata_i),$past(func_state_int)));
    endproperty

    descrambler_func_prop_check: assert property (descrambler_func_prop)
    else $fatal(1, "Test vector error @%m tdata_o=%x function result=%x",tdata_o, rx_descrambler_64b66b_sw($past(tdata_i),$past(func_state_int)));

endmodule //qeciphy_rx_descrambler_64b66b_checker