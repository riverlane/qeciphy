// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

module qeciphy_rx_block_ctrl_64b66b_checker (
    input  logic        clk_i,          // RX clock
    input  logic        rst_n_i,        // Active-low reset (block lock)
    input  logic [63:0] tdata_i,        // RXDATA[63:0]
    input  logic        datavalid_i,    // RXDATAVALID[0]
    input  logic [63:0] tdata_o,        // 64-bit block payload (scrambled)
    input  logic        tvalid_o,       // Block valid
    input  logic        aligned_o       // First block received
);

    // Porperty to check that tvalid_o should be assigned one clock cycle after tvalid_i
    property tvalid_prop;
        @(posedge clk_i) disable iff (!rst_n_i)
        datavalid_i |=> tvalid_o;
    endproperty

    tvalid_prop_check: assert property (tvalid_prop)
    else $fatal(1, "Tvalid_o assertion error at %m.");

    //Property to check that data_i is passed to data_o
    property tdata_prop;
        @(posedge clk_i) disable iff (!rst_n_i)
         $past(rst_n_i) |-> tdata_o == $past(tdata_i);
    endproperty

    tdata_prop_check: assert property (tdata_prop)
    else $fatal(1, "Tdata assertion error at %m.");

    //Property to check that just right after reset, Tdata Out and Tvalid out should be 0.
    property rst_prop;
        @(posedge clk_i) $rose(rst_n_i) 
        |-> !tvalid_o && (tdata_o == '0);
    endproperty
    
    rst_prop_check: assert property (rst_prop)
    else $fatal(1, "Reset behaviour error at %m.");

    //Property to check that aligned_o is 0 right after reset is de-asserted
    property aligned_o_rst_prop;
        @(posedge clk_i) $rose(rst_n_i) 
        |-> aligned_o == '0;
    endproperty

    aligned_o_rst_prop_check: assert property (aligned_o_rst_prop)
    else $fatal(1, "aligned_o error after reset de-assertion @%m");

    //Property to check that aligned_o is 1 when datavalid_i is asserted.
    property aligned_o_prop;
        @(posedge clk_i) disable iff (!rst_n_i)
        datavalid_i |=> (aligned_o=='1);
    endproperty

    aligned_o_prop_check: assert property (aligned_o_prop)
    else $fatal(1, "datavalid_i assertion error at %m.");

endmodule //qeciphy_rx_block_ctrl_64b66b_checker