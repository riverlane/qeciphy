// vim: set ts=3 sw=3 et :

// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Aniket Datta

module qeciphy_tx_packet_gen_checker (
    input logic        clk_i,
    input logic        rst_n_i,
    input logic        faw_boundary_i,
    input logic        crc_boundary_i,
    input logic        stall_i,
    input logic [63:0] s_axis_tdata_i,
    input logic        s_axis_tvalid_i,
    input logic        s_axis_tready_o,
    input logic [63:0] m_axis_tdata_o,
    input logic        m_axis_tdata_isfaw_o,
    input logic        tx_off_i,
    input logic        tx_idle_i,
    input logic        tx_active_i,
    input logic        rx_rdy_i,
    input logic [15:0] crc01_calc,
    input logic [15:0] crc23_calc,
    input logic [15:0] crc45_calc,
    input logic [ 7:0] crcvw_calc,
    input logic        crc_valid
);

   import qeciphy_pkg::*;
   localparam PIPELINE_DEPTH = 3;

   // for an arbitrary ingress-pkt through the data-pipeline, we track if stall_i is ever asserted throughout
   // the pipeline's latency
   let did_pipeline_stall = $rose(stall_i) || $past($rose(stall_i), PIPELINE_DEPTH-2) || $past($rose(stall_i), PIPELINE_DEPTH-1);

   qeciphy_vd_pkt_t vd_pkt;
   assign vd_pkt = qeciphy_vd_pkt_t'(m_axis_tdata_o); // valid ( PIPELINE_DEPTH + 1(did_pipeline_stall) ) cycles after crc_boundary_i (1 is indicator func)


   // ----------------- ASSERTIONS ----------------- //

   // when downstream stall signal is asserted, egress data on AXI-M must be stable
   property p_m_axis_tdata_o_stable;
      @(posedge clk_i) disable iff (!rst_n_i)
         stall_i |=> $stable(m_axis_tdata_o);
   endproperty
   ast_p_m_axis_tdata_o_stable: assert property (p_m_axis_tdata_o_stable);

   // boundary detection and stall must be mutually exclusive
   property p_boundary_detected_stall_i_mex;
      @(posedge clk_i) disable iff (!rst_n_i)
         !( (faw_boundary_i || crc_boundary_i)  && stall_i );
   endproperty
   ast_p_boundary_detected_stall_i_mex: assert property (p_boundary_detected_stall_i_mex);

   // When tx_off_i is asserted, no data should be transmitted after PIPELINE_DEPTH cycles
   // NB: this is agnostic to presence of stall in the pipeline, since ingress packets will be sticky to IDLE
   property p_tx_off_implies_no_data;
      @(posedge clk_i) disable iff (!rst_n_i) tx_off_i |-> ##PIPELINE_DEPTH(m_axis_tdata_o == IDLE_WORD);
   endproperty
   p_tx_off_implies_no_data_A :
   assert property (p_tx_off_implies_no_data)
   else $error("Data transmitted while transmitter is off");

   // when tx_idle_i is asserted, a non-idle egress-pkt must originate from the correct
   // corresponding ingress-pkt.
   property p_tx_idle_boundary_chars_integrity;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( m_axis_tdata_o != IDLE_WORD && $past(tx_idle_i, PIPELINE_DEPTH) ) |->
            ( $past(faw_boundary_i || crc_boundary_i, PIPELINE_DEPTH) ) or // no bubbles in data-pipeline; ingress-pkt smoothly flows out
            ( $past(stall_i, PIPELINE_DEPTH) && $past(crc_boundary_i, PIPELINE_DEPTH + 1) ); // single bubble in data-pipeline; ingress-pkt stalled for single cycle within data-pipeline
   endproperty
   ast_p_tx_idle_boundary_chars_integrity :
   assert property (p_tx_idle_boundary_chars_integrity)
   else $error("While transmitter is idle, non-idle egress-pkts are not correctly associated with ingress-pkts");

   // Correct valid bits should be transmitted on CRC boundary
   logic [5:0] dvm_wdat_vec; // history-vector of dvm_wdat
   logic       dvm_wdat;     // write-data into data_valid_mask

   assign dvm_wdat = s_axis_tvalid_i && s_axis_tready_o;
   // - build a history of writes into data_valid_buffer. Importantly, note the gating condition of !stall_i
   //   when the gating condition is not met, this implicitly skips over a cycle. Consider for 64b66b encoding...
   //    i=1, !stall_i; dvm_wdat_vec[5] = $past(dvm_wdat, 1); wdat into data_valid_mask[5]
   //    i=2, !stall_i; dvm_wdat_vec[4] = $past(dvm_wdat, 2); wdat into data_valid_mask[4]
   //    i=3, !stall_i; dvm_wdat_vec[3] = $past(dvm_wdat, 3); wdat into data_valid_mask[3]
   //    i=4,  stall_i; dvm_wdat_vec[2] = $past(dvm_wdat, 5); wdat into data_valid_mask[2]. note the skip!
   //    i=5, !stall_i; dvm_wdat_vec[1] = $past(dvm_wdat, 6); wdat into data_valid_mask[1]. note the skip!
   //    i=6, !stall_i; dvm_wdat_vec[0] = $past(dvm_wdat, 7); wdat into data_valid_mask[0]. note the skip!
   // - assign sigA = $past(sigB, ...)
   //    NB: this is guaranteed race-free. LRM guarantees when assign is used in property, it will be prepone-region
   for (genvar i=1; i<$bits(dvm_wdat_vec)+1; i++) begin: g_dvm_wdat_vec
      assign dvm_wdat_vec[$bits(dvm_wdat_vec)-i] = $past(dvm_wdat, i, !stall_i, @(posedge clk_i));
   end:g_dvm_wdat_vec

   property p_correct_valid_bits_on_crc_boundary;
      bit off_idle;
      logic [$left(dvm_wdat_vec):0] dvm_wdat_vec_s;
      @(posedge clk_i) disable iff (!rst_n_i)
         (crc_boundary_i,
          off_idle = (tx_off_i || tx_idle_i),
          dvm_wdat_vec_s = dvm_wdat_vec     )  ##(PIPELINE_DEPTH)
            ( (did_pipeline_stall ##1 1'b1) or !did_pipeline_stall ) |->
              ( off_idle ? vd_pkt.valids == '0
                         : vd_pkt.valids == dvm_wdat_vec_s );
   endproperty
   p_correct_valid_bits_on_crc_boundary_A :
   assert property (p_correct_valid_bits_on_crc_boundary)
   else $error("Incorrect valid bits transmitted on CRC boundary");

   // FAW pattern should be inserted on FAW boundary
   property p_faw_boundary_inserts_faw_pattern;
      @(posedge clk_i) disable iff (!rst_n_i) faw_boundary_i && !tx_off_i |-> ##PIPELINE_DEPTH(is_faw(
          m_axis_tdata_o
      ));
   endproperty

   p_faw_boundary_inserts_faw_pattern_A :
   assert property (p_faw_boundary_inserts_faw_pattern)
   else $error("FAW boundary did not insert correct FAW pattern");

   // when slv-interface handshakes, slv-data must be accepted
   // on mst-interface after PIPELINE_DEPTH or (PIPELINE_DEPTH+1) cycles, dependent
   // on whether mst-interface stalls
   property p_tdata_latency;
      logic [63:0] expected_data;
      @(posedge clk_i) disable iff (!rst_n_i)
         (s_axis_tready_o && s_axis_tvalid_i,
          expected_data = s_axis_tdata_i    ) ##PIPELINE_DEPTH
            ( (did_pipeline_stall ##1 1'b1) or !did_pipeline_stall ) |-> (m_axis_tdata_o == expected_data);
   endproperty
   ast_p_tdata_latency: assert property (p_tdata_latency);

   // - stall affects data-pipeline latency. Therefore a CRC boundary which enters
   //   the data-pipeline must exit the correct number of cycles later. CRC values
   //   which are already in-flight must also be correctly aligned to the exiting CRC boundary.
   // - crc_valid, crc01_calc, crc23_calc, crc45_calc, crcvw_calc are all from qeciphy_crc_compute module
   let crc_ok(n) = $past(crc_valid, n) &&
                   ( {vd_pkt.crc45, vd_pkt.crc23, vd_pkt.crc01, vd_pkt.crcvw} ==
                     $past({crc45_calc, crc23_calc, crc01_calc, crcvw_calc}, n) );

   property p_correct_crc_packet;
      @(posedge clk_i) disable iff (!rst_n_i)
         (crc_boundary_i && !tx_off_i) |-> ##(PIPELINE_DEPTH) 1'b1 |->
            if (!did_pipeline_stall)     crc_ok(1)  // m_axis holds vd_pkt on curr cycle
            else                     ##1 crc_ok(2); // due to single-cycle stall, m_axis holds vd_pkt on next cycle
   endproperty
   p_correct_crc_packet_A :
   assert property (p_correct_crc_packet)
   else $error("Incorrect CRC values transmitted on CRC boundary");

   // s_axis_tready_o asserted iff...
   // - tx_active_i is high and not on boundaries
   // - downstream stall is not asserted
   // by proving both fwd and bwd directions, we prove P/Q necessary and sufficient (iff)

   // prove fwd direction (P -> Q; ie. P sufficient for Q)
   property p_tready_suff_for_active_no_boundaries_no_stall;
      @(posedge clk_i) disable iff (!rst_n_i)
         s_axis_tready_o |-> (tx_active_i && !faw_boundary_i && !crc_boundary_i) && (!stall_i);
   endproperty
   ast_p_tready_suff_for_active_no_boundaries_no_stall :
   assert property (p_tready_suff_for_active_no_boundaries_no_stall)
   else $error("s_axis_tready_o asserted when transmitter is not active or on boundaries or during stall");

   // prove bwd direction (Q -> P; ie. Q is necessary for P)
   property p_active_no_boundaries_no_stall_necc_for_p_tready;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( (tx_active_i && !faw_boundary_i && !crc_boundary_i) && (!stall_i) ) |-> s_axis_tready_o;
   endproperty
   ast_p_active_no_boundaries_no_stall_necc_for_p_tready :
   assert property (p_active_no_boundaries_no_stall_necc_for_p_tready)
   else $error("s_axis_tready_o not asserted when transmitter is active and not on boundaries and no stall");

   // ----------------- COVER/WITNESS ----------------- //

   // Ensure that s_axis_tready_o is reachable
   cover_s_axis_tready_o_C :
   cover property (@(posedge clk_i) s_axis_tready_o);

   // Ensure that non-zero data is transmitted at some point
   cover_non_zero_data_C :
   cover property (@(posedge clk_i) m_axis_tdata_o != 64'd0);

endmodule
