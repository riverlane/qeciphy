// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Lenos Ioannou

//------------------------------------------------------------------------------
// RX 64B/66B Descrambler
//------------------------------------------------------------------------------
// This module descrambles the 64-bit payload of each received 64B/66B block,
// reversing qeciphy_tx_scrambler_64b66b (G(x) = 1 + x^39 + x^58, IEEE 802.3 Clause 49).
//
// Latency: 1 clock cycle
//------------------------------------------------------------------------------

module qeciphy_rx_descrambler_64b66b (
    input  logic        clk_i,     // RX clock
    input  logic        rst_n_i,   // Active-low reset
    input  logic [63:0] tdata_i,   // Scrambled 64-bit block payload
    input  logic        tvalid_i,  // Input block valid
    output logic [63:0] tdata_o,   // Descrambled 64-bit block payload
    output logic        tvalid_o   // Output block valid
);

   localparam int STATE_WIDTH = 58;  // Descrambler state length
   localparam int PAYLOAD_WIDTH= 64; // Received payload width 

   logic [STATE_WIDTH-1:0] state_q;  // Last 58 received bits (58 most recent)
   logic [PAYLOAD_WIDTH-1:0] tdata_descrambled;  // Descrambled payload
   logic [STATE_WIDTH+PAYLOAD_WIDTH-1:0] stream;  // Received bit stream {tdata_i, state_q}

   genvar i;

   // =========================================================================
   // Descrambler Logic
   // =========================================================================
   // Positions [STATE_WIDTH-1:0] of the stream hold the previous received bits
   // and position STATE_WIDTH+i holds the newly received bit i. Bit n-39 is at index i+19
   // and bit n-58 is at index i.

   assign stream = {tdata_i, state_q}; // Concatenate the newly received data and the previous state

   generate // Descrambler logic, fully unrolled.
      for (i=0;i<64;i++) begin : descrambler_unroll_loop
         assign tdata_descrambled[i] = stream[STATE_WIDTH+i] ^ stream[i+19] ^ stream[i];
      end
   endgenerate

   // =========================================================================
   // Output and State Registers
   // =========================================================================
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) begin
         state_q <= '1;
         tdata_o <= '0;
      end else if (tvalid_i) begin
         state_q <= tdata_i[63-:STATE_WIDTH];  // Most recent 58 received bits
         tdata_o <= tdata_descrambled; //Descrambled 64 bits
      end
   end

   always_ff @(posedge clk_i) begin
      if (!rst_n_i) begin
         tvalid_o <= 1'b0;
      end else begin
         tvalid_o <= tvalid_i; // Passing the tvalid_i to tvalid_o register
      end
   end

endmodule  // qeciphy_rx_descrambler_64b66b
