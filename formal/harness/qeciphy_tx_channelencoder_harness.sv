// vim: set ts=3 sw=3 et :

// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Aniket Datta

module qeciphy_tx_channelencoder_harness;

   logic clk_i;
   logic rst_n_i;
   logic [63:0] s_axis_tdata_i;
   logic s_axis_tvalid_i;
   logic s_axis_tready_o;
   logic m_axis_tready_i;
   logic [63:0] m_axis_tdata_o;
   logic m_axis_tdata_isfaw_o;
   logic link_enable_i;
   logic data_enable_i;
   logic rx_rdy_i;
   logic tx_active_o;

   qeciphy_tx_channelencoder dut (.*);

   // -------------------------- ASSUMPTIONS -------------------------- //
   // NB: Assumptions for TX Channel Encoder are very similar to TX Boundary Gen

   // TX Channel Encoder needs to support two mutually exclusive modes
   //   - 8b10b: 64 tx_clk cycle frame structure. Downstream serdes is not expected to stall
   localparam FRAME_T_8B_10B  = 64;
   //   - 64b66b: 66 tx_clk cycle frame structure. Downstream serdes which utilises sync gearbox will
   //             stall exactly twice; once at cycle 32, another at cycle 65. Note that cycle cntr is zero-indexed
   localparam FRAME_T_64B_66B = 66;
   localparam GEARBOX_PAUSE_1 = 32;
   localparam GEARBOX_PAUSE_2 = 65;

   logic [$clog2(FRAME_T_64B_66B)-1:0] fcnt, fec; // frame-counter, frame-end-count
   logic is_frame66;
   logic frame_start;

   // - FV is used to emulate the downstream SERDES behaviour, which is utilising either 8b10b or 64b66b encoding.
   // - Engine is free to pick either an 8b10b frame (64 cycle period) or 64b66b frame (66 cycle period). The
   //   chosen frame must be accepted (by downstream) in it's entirety before the next frame can be simulated.
   assign frame_start = (fcnt == '0);
   property p_stable_frame;
      @(posedge clk_i) disable iff (!rst_n_i)
         !frame_start |-> $stable(is_frame66);
   endproperty;
   asm_p_stable_frame: assume property (p_stable_frame);

   // For a 64b66b frame (66-cycle period), downstream must stall
   // at precisely the two cycles specified below. For a 8b10b frame (64-cycle period),
   // stalls must not occur throughout the transmission period.
   // NB: this also constrains stall to be a single-cycle pulse
   property p_stall_control;
      @(posedge clk_i) disable iff (!rst_n_i)
         m_axis_tready_i == !( is_frame66 && (fcnt==GEARBOX_PAUSE_1 || (fcnt==GEARBOX_PAUSE_2)) );
   endproperty;
   asm_p_stall_control: assume property (p_stall_control);

   // determine frame end count, which resets frame cntr appropriately
   assign fec = is_frame66 ? (FRAME_T_64B_66B-1) : (FRAME_T_8B_10B-1);
   always_ff @(posedge clk_i) begin:ff_fcnt
      if (!rst_n_i) fcnt <= '0;
      else begin:nrst
         if (fcnt == fec) fcnt <= '0;
         else             fcnt <= fcnt + 'd1;
      end:nrst
   end:ff_fcnt

   // -------------------------- COVER/WITNESS -------------------------- //
   // Cover the input assumptions, to ensure we didn't overconstrain

   // Ensures 8b10b frame has period of exactly 64 clock cycles
   property p_8b10b_frame_integrity;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( (fcnt == (FRAME_T_8B_10B-1)) && !is_frame66 ) ##1
            (fnct == '0);
   endproperty;
   cov_p_8b10b_frame_integrity: cover property (p_8b10b_frame_integrity);

   // Ensures 64b66b has period of exactly 66 clock cycles
   property p_64b66b_frame_integrity;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( (fcnt == (FRAME_T_64B_66B-1)) && !m_axis_tready_i ) ##1
            ( (fnct == '0) && $past(is_frame66) );
   endproperty;
   cov_p_64b66b_frame_integrity: cover property (p_64b66b_frame_integrity);

   // Ensures we can switch from 8b10b -> 64b66b frame structure
   property p_8b10b_to_64b66b_switch;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( (fcnt == (GEARBOX_PAUSE_1)) && m_axis_tready_i ) ##(FRAME_T_8B_10B)
            ( (fcnt == (GEARBOX_PAUSE_1)) && !m_axis_tready_i );
   endproperty;
   cov_p_8b10b_to_64b66b_switch: cover property (p_8b10b_to_64b66b_switch);

   // Ensures we can switch from 64b66b -> 8b10b frame structure
   property p_64b66b_to_8b10b_switch;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( (fcnt == (GEARBOX_PAUSE_1)) && !m_axis_tready_i ) ##(FRAME_T_64B_66B)
            ( (fcnt == (GEARBOX_PAUSE_1)) && m_axis_tready_i );
   endproperty;
   cov_p_64b66b_to_8b10b_switch: cover property (p_64b66b_to_8b10b_switch);

endmodule

