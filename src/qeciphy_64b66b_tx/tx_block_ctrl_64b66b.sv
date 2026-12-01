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

// Translation layer btwn upstream's {64b data, FAW boolean indicators}, and downstream's GT* TX Transceiver API
//   Assumptions: GT* TX Interface configured with TX_DATA_WIDTH = 64, TX_INT_DATAWIDTH = 1.
//                Must be utilising sync gearbox with 64b66b encoding.
//     This ensures that...
//       - TXSEQUENCE increments on every TXUSRCLK2 (ie. clk_i) cycle
//       - TXSEQUENCE pauses on cycle 32

module tx_block_ctrl_64b66b
#(
   parameter DAT_W   = 64,
   parameter TXSEQ_W = 7,
   parameter TXHDR_W = 3
) (
   // Clock and Resets
   input logic clk_i,
   input logic rst_n_i,
   // t/f Upstream (TX Scrambler)
   input logic [DAT_W-1:0] tx_tdata_scb_i,
   input logic tx_isfaw_i,
   output logic tx_tready_o,
   // t/f Downstream (GT Wrapper)
   output logic [ (TXSEQ_W-1)-1 : 0] tx_bseq_o,
   output logic [ (TXHDR_W-1)-1 : 0] tx_bhdr_o,
   output logic [    DAT_W-1    : 0] tx_bdat_o
);

   // generate stall which propagates upstream (ultimately reaching TX ASYNC FIFO, preventing pop)
   assign tx_tready_o = tx_bseq_o[$left(tx_bseq_o)];

   // sequence counter
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) tx_bseq_o <= '0;
      else          tx_bseq_o <= tx_tready_o ? '0 : (tx_bseq_o + 1'b1);
   end

   // stalling TXDATA on pause cycle is unnecessary, since GT* will ignore it anyway
   always_ff @(posedge clk_i) begin
      tx_bdat_o <= tx_tdata_scb_i;
   end

   // generate header
   always_ff @(posedge clk_i) begin
      tx_bhdr_o <= tx_isfaw_i ? 2'b10 : 2'b01;
   end

endmodule //tx_block_ctrl_64b66b
