// vim: set ts=3 sw=3 et :

// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Aniket Datta

module qeciphy_tx_boundary_gen_checker (
    input logic clk_i,
    input logic rst_n_i,
    input logic stall_i,
    input logic faw_boundary_o,
    input logic almost_faw_boundary_o,
    input logic crc_boundary_o
);

   // ----------------------- HELPERS ----------------------- //

   // Track if first FAW boundary has been seen
   logic faw_boundary_seen_t;
   always_ff @(posedge clk_i) begin
      if (!rst_n_i) faw_boundary_seen_t <= 1'b0;
      else if (faw_boundary_o) faw_boundary_seen_t <= 1'b1;
   end

   // this sequence describes a sub-frame of [6 DATA-words + 1 CRC-word], with
   // no stalls occuring throughout the sub-frame
   sequence s_data_crc_subframe_nostall;
      (!stall_i && !faw_boundary_o && !crc_boundary_o) [*6] ##1
      (!stall_i && !faw_boundary_o &&  crc_boundary_o);
   endsequence;

   // this sequence describes a sub-frame of [DW0, DW1, DW2, STALL, DW3, DW4, DW5, CRC]
   // NB: this is the s_data_crc_subframe_nostall sequence previously defined, but with a single
   // stall occuring after DW2.
   sequence s_data_crc_subframe_stall;
      ( !stall_i && !faw_boundary_o && !crc_boundary_o) [*3] ##1
      (  stall_i && !faw_boundary_o && !crc_boundary_o)      ##1
      ( !stall_i && !faw_boundary_o && !crc_boundary_o) [*3] ##1
      ( !stall_i && !faw_boundary_o &&  crc_boundary_o);
   endsequence;

   // ----------------------- ASSERTIONS ----------------------- //

   // CRC boundary and FAW boundary must not coincide
   property p_crc_faw_mex;
      @(posedge clk_i) disable iff (!rst_n_i)
         !(faw_boundary_o && crc_boundary_o);
   endproperty;
   ast_p_crc_faw_mex: assert property (p_crc_faw_mex);

   // - Given stall on arbitrary cycle t, no FAW/CRC boundaries can be issued on this cycle.
   // - This is worthwhile to be checked, as downstream units do not have buffers to hold
   //   an issued FAW/CRC whilst the downstream-endpoint GT* TX Transceiver is stalled
   property p_crcfaw_stall_mex;
      @(posedge clk_i) disable iff (!rst_n_i)
         stall_i |-> !(faw_boundary_o || crc_boundary_o);
   endproperty;
   ast_p_crcfaw_stall_mex: assert property (p_crcfaw_stall_mex);

   // ------------------ CRC Boundary ------------------ //

   // After a FAW boundary, a CRC boundary must be guaranteed after
   // 6 data packets. This implicitly means downstream SERDES must not
   // stall during this period. Note that this is property is true for both 8b10b and 64b66b
   property p_crc_boundary_after_faw_boundary;
      @(posedge clk_i) disable iff (!rst_n_i)
         (faw_boundary_o) |=> s_data_crc_subframe_nostall;
   endproperty;
   ast_p_crc_boundary_after_faw_boundary: assert property (p_crc_boundary_after_faw_boundary);

   // ------------------ FAW Boundary ------------------ //

   // - FAW boundary must have a 64 (8b10b) or 66 (64b66b) cycle periodicity
   // - TX Boundary Gen must be able to (implicitly) differentiate between the two modes
   //   via the downstream stall signal, and concurrently support both
   localparam FRAME_T_8B_10B = 64;
   localparam FRAME_T_64B_66B = 66;

   property p_faw_boundary_period;
      @(posedge clk_i) disable iff (!rst_n_i)
         $rose(faw_boundary_o) |=> // begin counting from any arbitrary FAW
            (!$rose(faw_boundary_o)[*(FRAME_T_8B_10B - 1)]) ##1 // FAW must not be issued in this period
               ( $rose(faw_boundary_o) or // for 8b10b, FAW must be issued exactly on this edge. if not...
                  ( !$rose(faw_boundary_o)[*(FRAME_T_64B_66B - FRAME_T_8B_10B)] ##1 $rose(faw_boundary_o) ) // must be 64b66b, and issued on this edge
               );
   endproperty;
   ast_p_faw_boundary_period: assert property (p_faw_boundary_period);

   // almost_faw_boundary_o should precede faw_boundary_o by one cycle
   property almost_faw_boundary_timing;
      @(posedge clk_i) disable iff (!rst_n_i) faw_boundary_o |-> $past(
          almost_faw_boundary_o, 1
      );
   endproperty
   almost_faw_boundary_timing_A :
   assert property (almost_faw_boundary_timing)
   else $fatal(1, "almost_faw_boundary_o timing violation at %m");

   // ------------------ Frame Integrity (FAW + CRC) ------------------ //

   // this sequence describes an 8b10b frame, which has a period of 64 clock cycles
   sequence s_8b10b_frame;
      !stall_i && (faw_boundary_o && !crc_boundary_o)[*1] ##1
      s_data_crc_subframe_nostall[*9]                     ##1
      !stall_i && (faw_boundary_o && !crc_boundary_o)[*1];
   endsequence;

   // this sequence describes a 64b66b frame, which has a period of 66 clock cycles
   sequence s_64b66b_frame;
      !stall_i && (faw_boundary_o && !crc_boundary_o)[*1] ##1
      s_data_crc_subframe_nostall[*4]                     ##1
      s_data_crc_subframe_stall[*1]                       ##1
      s_data_crc_subframe_nostall[*4]                     ##1
      (stall_i && !faw_boundary_o && !crc_boundary_o)     ##1
      (!stall_i && faw_boundary_o && !crc_boundary_o);
   endsequence;

   // TX Boundary Gen must either output a frame compliant to 8b10b encoding, or
   // 64b66b encoding. Frame compliance is checked against FAW/CRC boundaries, as well as
   // presence of stall cycles (only for 64b66b)
   property p_frame_integrity;
      @(posedge clk_i) disable iff (!rst_n_i)
         faw_boundary_o |-> (s_8b10b_frame or s_64b66b_frame);
   endproperty;
   ast_p_frame_integrity: assert property (p_frame_integrity);

   // No CRC boundary should occur before the first FAW boundary
   property p_no_crc_boundary_until_first_faw_boundary;
      @(posedge clk_i) disable iff (!rst_n_i) !faw_boundary_seen_t |-> !crc_boundary_o;
   endproperty
   p_no_crc_boundary_until_first_faw_boundary_A :
   assert property (p_no_crc_boundary_until_first_faw_boundary)
   else $fatal(1, "CRC boundary occurred before first FAW boundary at %m");

endmodule
