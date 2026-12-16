// vim: set ts=3 sw=3 et :

// Translation layer btwn upstream's {64b data, FAW boolean indicators}, and downstream's GT* TX Transceiver API
//   Assumptions: GT* TX Interface configured with TX_DATA_WIDTH = 64, TX_INT_DATAWIDTH = 1.
//                Must be utilising sync gearbox with 64b66b encoding.
//     This ensures that...
//       - TXSEQUENCE increments on every TXUSRCLK2 (ie. clk_i) cycle
//       - TXSEQUENCE pauses on cycle 32

module tx_block_ctrl_64b66b
#(
   parameter DAT_W   = 64,
   parameter TXSEQ_W = 6,
   parameter TXHDR_W = 2
) (
   // Clock and Resets
   input logic clk_i,
   input logic rst_n_i,
   // t/f Upstream (TX Scrambler)
   input logic [DAT_W-1:0] tx_tdata_scb_i,
   input logic             tx_scb_active_i,
   input logic             tx_isfaw_i,
   output logic            tx_tready_o,
   // t/f Downstream (GT Wrapper)
   output logic [TXSEQ_W-1 : 0] tx_bseq_o,
   output logic [TXHDR_W-1 : 0] tx_bhdr_o,
   output logic [DAT_W-1 : 0]   tx_bdat_o
);

   // generate stall which propagates upstream
   assign tx_tready_o = tx_bseq_o[TXSEQ_W-1];

   // sequence counter
   // - sticky when downstream TX Scrambler is non-active
   // - incrmnts circularly when downstream TX Scrambler is active
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) tx_bseq_o <= '0;
      else begin:nrst
         if (tx_scb_active_i)
            tx_bseq_o <= tx_tready_o ? '0 : (tx_bseq_o + 1'b1);
      end:nrst
   end

   // NB: stalling egress TXDATA on pause cycle is unnecessary, since GT* will ignore it anyway
   always_ff @(posedge clk_i) begin
      tx_bdat_o <= tx_tdata_scb_i;
   end

   // generate header
   localparam DAT_HDR = (TXHDR_W)'('b01);
   localparam FAW_HDR = (TXHDR_W)'('b10);
   always_ff @(posedge clk_i) begin
      tx_bhdr_o <= tx_isfaw_i ? FAW_HDR : DAT_HDR;
   end

endmodule //tx_block_ctrl_64b66b
