// vim: set ts=3 sw=3 et :

// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Aniket Datta

module qeciphy_tx_packet_gen_harness;

   logic        clk_i;
   logic        rst_n_i;
   logic        faw_boundary_i;
   logic        crc_boundary_i;
   logic        stall_i;
   logic [63:0] s_axis_tdata_i;
   logic        s_axis_tvalid_i;
   logic        s_axis_tready_o;
   logic [63:0] m_axis_tdata_o;
   logic        m_axis_tdata_isfaw_o;
   logic        tx_off_i;
   logic        tx_idle_i;
   logic        tx_active_i;
   logic        rx_rdy_i;

   qeciphy_tx_packet_gen dut (.*);

   // -------------------------- HELPERS -------------------------- //
   logic faw_boundary_seen_t;
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) faw_boundary_seen_t <= 1'b0;
      else if (faw_boundary_i) faw_boundary_seen_t <= 1'b1;
   end

   // this sequence describes a sub-frame of [6 DATA-words + 1 CRC-word], with
   // no stalls occuring throughout the sub-frame
   sequence s_data_crc_subframe_nostall;
      (!stall_i && !faw_boundary_i && !crc_boundary_i) [*6] ##1
      (!stall_i && !faw_boundary_i &&  crc_boundary_i);
   endsequence;

   // this sequence describes a sub-frame of [DW0, DW1, DW2, STALL, DW3, DW4, DW5, CRC]
   // NB: this is the s_data_crc_subframe_nostall sequence previously defined, but with a single
   // stall occuring after DW2.
   sequence s_data_crc_subframe_stall;
      ( !stall_i && !faw_boundary_i && !crc_boundary_i) [*3] ##1
      (  stall_i && !faw_boundary_i && !crc_boundary_i)      ##1
      ( !stall_i && !faw_boundary_i && !crc_boundary_i) [*3] ##1
      ( !stall_i && !faw_boundary_i &&  crc_boundary_i);
   endsequence;

   // -------------------------- ASSUMPTIONS -------------------------- //

   // tx_off_i, tx_idle_i, tx_active_i are one-hot
   property p_off_idle_active_onehot;
      @(posedge clk_i) disable iff (!rst_n_i)
         $onehot({tx_off_i, tx_idle_i, tx_active_i});
   endproperty
   p_off_idle_active_onehot_A :
   assume property (p_off_idle_active_onehot);

   // tx_off_i, tx_idle_i, tx_active_i remain stable between faw boundaries
   property p_off_idle_active_stable_between_faw_boundaries;
      @(posedge clk_i) disable iff (!rst_n_i)
         !faw_boundary_i |-> $stable({tx_off_i, tx_idle_i, tx_active_i});
   endproperty
   p_off_idle_active_stable_between_faw_boundaries_A :
   assume property (p_off_idle_active_stable_between_faw_boundaries);

   // s_axis_tvalid_i remains asserted until s_axis_tready_o is high
   property p_tvalid_asserted_until_ready;
      @(posedge clk_i) disable iff (!rst_n_i) s_axis_tvalid_i |-> s_axis_tvalid_i until s_axis_tready_o;
   endproperty
   p_tvalid_asserted_until_ready_A :
   assume property (p_tvalid_asserted_until_ready);

   // Given that TX Boundary Gen feeds frames to TX Packet Gen, the asserts
   // for TX Boundary Gen that guarantee frame integrity are exactly
   // the assumes for TX Packet Gen.
   // TODO: TX Boundary Gen asserts are simply copied over (and swapped to assumes, with
   //       I/O polarity changed. Should come up with a better way of doing this

   // this sequence describes an 8b10b frame, which has a period of 64 clock cycles
   sequence s_8b10b_frame;
      !stall_i && (faw_boundary_i && !crc_boundary_i)[*1] ##1
      s_data_crc_subframe_nostall[*9]                     ##1
      !stall_i && (faw_boundary_i && !crc_boundary_i)[*1];
   endsequence;

   // this sequence describes a 64b66b frame, which has a period of 66 clock cycles
   sequence s_64b66b_frame;
      !stall_i && (faw_boundary_i && !crc_boundary_i)[*1] ##1
      s_data_crc_subframe_nostall[*4]                     ##1
      s_data_crc_subframe_stall[*1]                       ##1
      s_data_crc_subframe_nostall[*4]                     ##1
      (stall_i && !faw_boundary_i && !crc_boundary_i)     ##1
      (!stall_i && faw_boundary_i && !crc_boundary_i);
   endsequence;

   // TX Boundary Gen must either output a frame compliant to 8b10b encoding, or
   // 64b66b encoding.
   property p_frame_integrity;
      @(posedge clk_i) disable iff (!rst_n_i)
         faw_boundary_i |-> (s_8b10b_frame or s_64b66b_frame);
   endproperty;
   asm_p_frame_integrity: assume property (p_frame_integrity);

   // No CRC boundary should occur before the first FAW boundary
   property p_no_crc_boundary_until_first_faw_boundary;
      @(posedge clk_i) disable iff (!rst_n_i) !faw_boundary_seen_t |-> !crc_boundary_i;
   endproperty
   p_no_crc_boundary_until_first_faw_boundary_A :
   assume property (p_no_crc_boundary_until_first_faw_boundary);

endmodule
