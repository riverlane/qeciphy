// vim: set ts=3 sw=3 et :

module qeciphy_64b66b_tx #(
   parameter  DAT_W   = 64,
   parameter  TXSEQ_W = 6,
   parameter  TXHDR_W = 2
) (
   // Clocks and Resets
   input logic tx_clk_i, // freq = R/64 at 64b66b encoding (utilising sync TX Gearbox). Also TXUSRCLK2 to transceiver TX intf
   input logic tx_rst_n_i,
   // t/f Upstream (TX Channel Encoder)
   input logic [DAT_W-1:0] tx_tdata_i, // TX Data f/ upstream
   input logic tx_isfaw_i,             // TX FAW indicator f/ upstream
   output logic tx_tready_o,           // bkpres t/ upstream
   // t/f Downstream (GT Wrapper)
   output logic [TXSEQ_W-1:0] tx_seq_o,  // Sync-Gearbox control  (frame counter)
   output logic [TXHDR_W-1:0] tx_hdr_o,  // Sync-Gearbox control  (frame header)
   output logic [DAT_W-1:0]   tx_dat_o   // Sync-Gearbox datapath (frame payload)
  );

  // Scrambler to Block Control
  logic [DAT_W-1:0] tx_tdata_s2c;
  logic tx_isfaw_s2c;
  logic tx_scb_active_s2c;
  // Block Control to Scrambler
  logic tx_tready_c2s;

  tx_scrambler_64b66b #(
   .DAT_W ( DAT_W )
  ) i_tx_scrambler_64b66b (
   .clk_i   ( tx_clk_i   ),
   .rst_n_i ( tx_rst_n_i ),
   // t/f Upstream (TX Channel Encoder)
   .tx_tdata_i  ( tx_tdata_i  ),
   .tx_isfaw_i  ( tx_isfaw_i  ),
   .tx_tready_o ( tx_tready_o ),
   // t/f Downstream (TX Block Control 64b66b)
   .tx_tdata_scb_o  ( tx_tdata_s2c      ),
   .tx_isfaw_o      ( tx_isfaw_s2c      ),
   .tx_scb_active_o ( tx_scb_active_s2c ),
   .tx_tready_i     ( tx_tready_c2s     )
  );

  tx_block_ctrl_64b66b #(
   .DAT_W   ( DAT_W   ),
   .TXSEQ_W ( TXSEQ_W ),
   .TXHDR_W ( TXHDR_W )
  ) i_tx_block_ctrl_64b66b (
   .clk_i   ( tx_clk_i   ),
   .rst_n_i ( tx_rst_n_i ),
   // t/f Upstream (TX Scrambler)
   .tx_tdata_scb_i  ( tx_tdata_s2c      ),
   .tx_scb_active_i ( tx_scb_active_s2c ),
   .tx_isfaw_i      ( tx_isfaw_s2c      ),
   .tx_tready_o     ( tx_tready_c2s     ),
   // t/f Downstream (GT Wrapper)
   .tx_bseq_o ( tx_seq_o ),
   .tx_bhdr_o ( tx_hdr_o ),
   .tx_bdat_o ( tx_dat_o )
  );

endmodule //qeciphy_64b66b_tx
