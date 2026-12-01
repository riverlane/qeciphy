// vim: set ts=3 sw=3 et :
// -------------------------------------------------------------
// This file contains proprietary and confidential information.
//
//           (c) Copyright Riverlane Limited 2026
//               All rights reserved.
//
// Release information: Internal-development
//
// -------------------------------------------------------------

//TODO: wrap this under qeciphy_serdes
module qeciphy_64b66b_tx #(
   localparam DAT_W   = 64,
   localparam TXSEQ_W = 7,
   localparam TXHDR_W = 3
) (
   // Clocks and Resets
   input logic tx_clk_i, // freq = R/64 at 64b66b encoding (utilising sync TX Gearbox). Also TXUSRCLK2 to transceiver TX intf
   input logic tx_rst_n_i,
   // t/f Upstream (TX Channel Encoder)
   input logic [DAT_W-1:0] tx_tdata_i,
   input logic tx_isfaw_i, //TODO: TX Channel Encoder doesn't output this
   output logic tx_tready_o,
   // t/f Downstream (GT Wrapper)
   output logic [TXSEQ_W-1:0] tx_seq_o,
   output logic [TXHDR_W-1:0] tx_hdr_o,
   output logic [DAT_W-1:0]   tx_dat_o
  );

  logic [ (TXSEQ_W-1)-1 : 0 ] tx_bseq_o;
  logic [ (TXHDR_W-1)-1 : 0 ] tx_bhdr_o;
  logic [   DAT_W-1     : 0 ] tx_bdat_o;
  // Per Xilinx GT* Transceiver specification, when utilising
  // 64b66b encoding with sync gearbox, TXSEQUENCE/TXHEADER msb's must be tied to zero
  always_comb begin
   tx_seq_o = {1'b0, tx_bseq_o};
   tx_hdr_o = {1'b0, tx_bhdr_o};
   tx_dat_o = tx_bdat_o;
  end

  logic [DAT_W-1:0] tx_tdata_s2c;
  logic tx_isfaw_s2c;
  logic tx_tready_c2s;

  tx_scrambler_64b66b #(
   .DAT_W ( DAT_W )
  ) i_tx_scrambler_64b66b (
   .clk_i   ( tx_clk_i   ),
   .rst_n_i ( tx_rst_n_i ),
   // t/f Upstream (TX Channel Encoder)
   .tx_tdata_i,
   .tx_isfaw_i,
   .tx_tready_o,
   // t/f Downstream (TX Block Control 64b66b)
   .tx_tdata_scb_o ( tx_tdata_s2c  ),
   .tx_isfaw_o     ( tx_isfaw_s2c  ),
   .tx_tready_i    ( tx_tready_c2s )
  );

  tx_block_ctrl_64b66b #(
   .DAT_W   ( DAT_W   ),
   .TXSEQ_W ( TXSEQ_W ),
   .TXHDR_W ( TXHDR_W )
  ) i_tx_block_ctrl_64b66b (
   .clk_i   ( tx_clk_i   ),
   .rst_n_i ( tx_rst_n_i ),
   // t/f Upstream (TX Scrambler)
   .tx_tdata_scb_i ( tx_tdata_s2c  ),
   .tx_isfaw_i     ( tx_isfaw_s2c  ),
   .tx_tready_o    ( tx_tready_c2s ),
   // t/f Downstream (GT Wrapper)
   .tx_bseq_o,
   .tx_bhdr_o,
   .tx_bdat_o
  );

endmodule //qeciphy_64b66b_tx
