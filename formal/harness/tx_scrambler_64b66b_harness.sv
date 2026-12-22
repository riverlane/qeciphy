// vim: set ts=2 sw=2 et :

module tx_scrambler_64b66b_harness;

  localparam DAT_W = 64;

  logic clk_i;
  logic rst_n_i;
  // t/f Upstream (TX Channel Encoder)
  logic [DAT_W-1:0] tx_tdata_i;
  logic tx_isfaw_i;
  logic tx_tready_o; // backpressure to Encoder
  // t/f Downstream (TX Block Control 64b66b)
  logic [DAT_W-1:0] tx_tdata_scb_o;
  logic tx_isfaw_o;
  logic tx_scb_active_o;
  logic tx_tready_i; // backpressure from Block Control

  tx_scrambler_64b66b #(
    .DAT_W ( DAT_W )
  ) i_dut (
    .*
  );

  // ------------ ASSUMES ------------ //
  property p_tx_tdata_i_sticky;
     @(posedge clk_i) disable iff (!rst_n_i)
        !tx_tready_o |=> $stable(tx_tdata_i);
  endproperty
  asm_p_tx_tdata_i_sticky: assume property (p_tx_tdata_i_sticky);

endmodule //tx_scrambler_64b66b_harness
