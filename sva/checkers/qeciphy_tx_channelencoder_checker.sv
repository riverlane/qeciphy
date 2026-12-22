// vim: set ts=3 sw=3 et :

// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2026 Riverlane Ltd.
// Original authors: Aniket Datta

module qeciphy_tx_channelencoder_checker (
    input logic        clk_i,
    input logic        rst_n_i,
    input logic [63:0] s_axis_tdata_i,
    input logic        s_axis_tvalid_i,
    input logic        s_axis_tready_o,
    input logic        m_axis_tready_i,
    input logic [63:0] m_axis_tdata_o,
    input logic        m_axis_tdata_isfaw_o,
    input logic        link_enable_i,
    input logic        data_enable_i,
    input logic        rx_rdy_i
);

   localparam int TDATA_LATENCY = 3;

   // for an arbitrary ingress-pkt accepted at slv-intf which enters the 3-stage data-pipeline, we track
   // downstream stall (on mst-intf) is ever asserted as the pkt traverse the pipeline. Note that this
   // sequence is meant to be used as (trigger) ##(TDATA_LATENCY) |-> (did_pipeline_stall).
   let did_pipeline_stall = $rose(m_axis_tready_i) ||
                            $past($rose(m_axis_tready_i), TDATA_LATENCY-2) ||
                            $past($rose(m_axis_tready_i), TDATA_LATENCY-1);

   // an accepted pkt on slv-intf must be reflected on mst-intf with a latency of
   // ( TDATA_LATENCY + 1(did_pipeline_stall) ) cycles, assuming link has been established.
   // NB: 1 is indicator func
   property p_m_axis_tdata_o_from_s_axis_tdata_i;
      logic [63:0] expected_data;
      @(posedge clk_i) disable iff (!rst_n_i)
         ( (link_enable_i && data_enable_i) && (s_axis_tvalid_i && s_axis_tready_o),
            expected_data = s_axis_tdata_i                                        ) ##(TDATA_LATENCY)
               ( (did_pipeline_stall ##1 1'b1) or !did_pipeline_stall ) |->
                  (m_axis_tdata_o == expected_data);
   endproperty

   m_axis_tdata_o_from_s_axis_tdata_i_A :
   assert property (p_m_axis_tdata_o_from_s_axis_tdata_i)
   else $fatal(1, "m_axis_tdata_o does not match s_axis_tdata_i with expected latency when link and data are enabled.");

   // Ensure that s_axis_tready_o is reachable
   cover_s_axis_tready_o_C :
   cover property (@(posedge clk_i) s_axis_tready_o);

endmodule
