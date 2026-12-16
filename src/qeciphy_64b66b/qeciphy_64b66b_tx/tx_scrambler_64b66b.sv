// vim: set ts=3 sw=3 et :

// Implements a parallelised scrambler polynomial as specified in IEEE802.3 10GBASE-R.
// 1. Has a fixed relationship between shift registers, st. only DAT_W >= POL_W is supported
// 2. Simply passthru-forwards downstream backpressure signals. See below for concerns
// 3. Scrambler function is always running, there is no way to stop or stall it. See below for justification

module tx_scrambler_64b66b
#(
   parameter DAT_W = 64
) (
   // Clock and Resets
   input logic clk_i,
   input logic rst_n_i,
   // t/f Upstream (TX Channel Encoder)
   input logic [DAT_W-1:0] tx_tdata_i,
   input logic tx_isfaw_i,
   output logic tx_tready_o, // bkpres t/ TX Channel Encoder
   // t/f Downstream (TX Block Control 64b66b)
   output logic [DAT_W-1:0] tx_tdata_scb_o, // scrambled data t/ TX Block Control
   output logic tx_isfaw_o,                 // faw indicator t/ Tx Block Control. NB: not scrambled
   output logic tx_scb_active_o,            // signal t/ TX Block Control that TX Scrambler is active
   input logic  tx_tready_i                 // bkpres f/ TX Block Control
);

   // bkpres critical path: TX Block Control -> TX Scrambler -> TX Channel Encoder (TX Packet Gen) -> TX Async FIFO
   // bp is combinational passthru for now. If insufficient slack on this path, use skid buffer to break timing
   assign tx_tready_o = tx_tready_i;

   // signal to TX Block Control to begin it's TXSEQ count. TX Block Control can only
   // drive it's TXSEQ cntrs when it receives a valid packet from TX Scrambler.
   // NB: this implmn (TX Scrambler always active after reset) only makes sense
   //     because upstream TX Channel Encoder is guaranteed to provide valid words every
   //     cycle. "valid" meaning IDLE/FAW/CRC/DATA
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) tx_scb_active_o <= 1'b0;
      else          tx_scb_active_o <= 1'b1;
   end

   // FAW indicator, registered to be in-sync with egress (registered) scrambled data
   // NB: no need to reset, isfaw_o is considered datapath logic
   always_ff @(posedge clk_i) begin
      tx_isfaw_o <= tx_isfaw_i;
   end

   // Scrambled-data
   //TODO: we should have sufficient slack to not require registering
   //      removing this output register also negates the need for tx_scb_active_o, and registering tx_isfaw_i
   logic [DAT_W-1:0] sdata;
   always_ff @(posedge clk_i) begin
      tx_tdata_scb_o <= sdata;
   end


   // (1 + x^39 + x^58) scrambler polynomial
   localparam POL_W = 58; // polynomial width
   localparam TAP_POINT_1 = 38;
   localparam TAP_POINT_2 = 57;

   // NB: this wiring only works for DAT_W >= POL_W
   logic [POL_W-1:0] state;
   for (genvar i=0; i<POL_W; i++) begin:g_s
      always_ff @(posedge clk_i) begin
         if (!rst_n_i) state[i] <= '1;
         else begin:nrst
            // suppose given ingress data-stream d1,d2,d2,d3; where
            // downstream stall occurs on 2nd occurrence of d2. Although
            // downstream will ignore the scrambled output during the 2nd occurrence of d2,
            // we must also make sure that the internal state of the self-synchronising scrambler
            // is not corrupted. Else, .scrambled(d3) will not be correct
            state[i] <= tx_tready_i ? sdata[ (DAT_W - POL_W) + i ] : state[i];
         end:nrst
      end
   end:g_s

   // - no vld-rdy handshake, assume upstream always provides valid data on every clk-edge
   // - a stall on cycle t results in $stable(tx_tdata_i) on next cycle (t+1)
   // - The question now: What should sdata be on cycle (t+1)?
   //      - Should it be $past(sdata)? That requires a mux and FFs to implement, as
   //        on cycle (t+1) the state has changed. $stable(tx_tdata_i) does not guarantee
   //        $sampled(sdata) == $past(sdata)
   // Since we're guaranteed that downstream GT* transceiver is going to ignore any data on stall cycle, there's
   // no need to have sdata be sticky on a stall cycle. This helps saves on levels of logic
   logic [(POL_W+DAT_W)-1:0] wdw;
   always_comb begin
      wdw[0 +: POL_W] = state;
      for (int i=0; i<DAT_W; i++) begin:f_w
         wdw[POL_W + i] = tx_tdata_i[i] ^ wdw[(POL_W-1) - TAP_POINT_1 + i] ^ wdw[i];
      end:f_w
   end
   assign sdata = wdw[POL_W +: DAT_W];

endmodule //tx_scrambler_64b66b
