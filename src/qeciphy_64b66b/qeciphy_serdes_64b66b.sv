// vim: set ts=2 sw=2 et :

//TODO: no support for Altera

module qeciphy_serdes_64b66b #(
  parameter string GT_TYPE = "GTY", // GT primitive type: "GTX", "GTY", "GTH"
  parameter        DAT_W   = 64
) (
  // ----------- GT Reference and Control ----------- //
  input  logic gt_ref_clk_i,    // GT reference clock input
  input  logic f_clk_i,         // Free-running fabric clock
  input  logic gt_rst_n_i,      // GT reset (active-low)
  output logic gt_power_good_o, // GT power good status
  // ----------- TX Interface ----------- //
  output logic             tx_clk_o,             // TX clock output (GT generated)
  output logic             gt_tx_rst_done_o      // GT TX reset completion status
  input  logic             tx_datapath_rst_n_i,  // TX datapath reset (f/ upstream Reset Controller)
  input  logic [DAT_W-1:0] tx_tdata_i,           // TX data (f/ upstream TX Channel Encoder)
  input  logic             tx_tdata_isfaw_i,     // TX isfaw (f/ upstream TX Channel Encoder)
  output logic             tx_tready_o           // TX bkpres (t/ upstream TX Channel Encoder)
  // ----------- RX Interface ----------- //
  //TODO: need to update for 64b66b RX. This is placeholder just to ensure connectivity
  output logic             rx_clk_o,              // RX clock output (GT generated)
  input  logic             rx_datapath_rst_n_i,   // RX datapath reset (active-low)
  output logic [DAT_W-1:0] rx_tdata_o,            // 64-bit RX data
  output logic             gt_rx_rst_done_o,      // GT RX reset completion status
  output logic             rx_datapath_aligned_o, // RX datapath alignment completion
  // ----------- GT Differential Signals ----------- //
  input  logic gt_rx_p_i,  // GT RX differential positive
  input  logic gt_rx_n_i,  // GT RX differential negative
  output logic gt_tx_p_o,  // GT TX differential positive
  output logic gt_tx_n_o   // GT TX differential negative
);

  // =========================================================================
  // TX Data Path
  // =========================================================================
  logic tx_clk; //FIXME: should come from GT Wrapper

  //FIXME: tie-low for now. should come from GT Wrapper
  assign tx_clk_o = 1'b0;
  assign gt_tx_rst_done_o = 1'b0;

  qeciphy_64b66b_tx #(
    .DAT_W ( DAT_W )
  ) i_qeciphy_64b66b_tx (
    // Clocks and Resets
    .tx_clk_i   ( tx_clk              ),
    .tx_rst_n_i ( tx_datapath_rst_n_i ),
    // t/f Upstream (TX Channel Encoder)
    .tx_tdata_i ( tx_tdata_i       ),
    .tx_isfaw_i ( tx_tdata_isfaw_i ),
    .tx_tready_o,
    // t/f Downstream (GT Wrapper)
    .tx_seq_o (),
    .tx_hdr_o (),
    .tx_dat_o (),
  );

  // =========================================================================
  // RX Data Path
  // =========================================================================
  //FIXME: update with 64b66b RX
  assign rx_clk_o = 1'b0;
  assign rx_tdata_o = '0;
  assign gt_rx_rst_done_o = 1'b0;
  assign rx_datapath_aligned_o = 1'b0;

  // =========================================================================
  // GT Primitive Wrapper: Physical Layer Interface
  // =========================================================================
  //FIXME: tie-low for now. should come from GT Wrapper
  assign gt_rx_p_o = 1'b0;
  assign gt_tx_n_o = 1'b0;

  //TODO: GT Wrapper needs it's own 64b66b flavor

endmodule //qeciphy_serdes_64b66b
