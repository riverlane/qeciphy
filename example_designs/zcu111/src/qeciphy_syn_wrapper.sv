// SPDX-License-Identifier: BSD-2-Clause
// Copyright (c) 2025 Riverlane Ltd.
// Original authors: Aniket Datta, Gargi Sunil

module qeciphy_syn_wrapper (
    // Refclk shared by both GTY0/GTY1
    input  logic       gt_refclk_in_p,
    input  logic       gt_refclk_in_n,
    // CH 0
    input  logic       gt_rx_p,
    input  logic       gt_rx_n,
    output logic       gt_tx_p,
    output logic       gt_tx_n,
    // CH 1
    input  logic       gt_ch1_rx_p,
    input  logic       gt_ch1_rx_n,
    output logic       gt_ch1_tx_p,
    output logic       gt_ch1_tx_n,

    output logic [3:0] SFP_tx_disable, // Set high to enable (THERE IS A MISTAKE IN THE DOCS)
    output logic [2:0] led
);

   // Signal declarations
   logic        RCLK;
   logic        FCLK;
   logic        ACLK;
   logic        ARSTn;
   logic [63:0] TX_TDATA;
   logic [63:0] TX_TDATA_nxt;
   logic        TX_TVALID;
   logic        TX_TREADY;
   logic [63:0] RX_TDATA;
   logic        RX_TVALID;
   logic        RX_TREADY;
   logic [ 3:0] STATUS;
   (* mark_debug = "true" *)
   logic [13:0] FSM_STATUS;
   logic [ 7:0] RESET_STATUS;
   logic [ 3:0] ECODE;

   logic [63:0] TX_CH1_TDATA;
   logic        TX_CH1_TVALID;
   logic        TX_CH1_TREADY;
   logic [63:0] RX_CH1_TDATA;
   logic        RX_CH1_TVALID;
   logic        RX_CH1_TREADY;

   logic [ 3:0] STATUS_CH1;
   (* mark_debug = "true" *)
   logic [13:0] FSM_STATUS_CH1;
   logic [ 7:0] RESET_STATUS_CH1;
   logic [ 3:0] ECODE_CH1;

   logic [ 4:0] rst_counter;
   logic [ 4:0] rst_counter_nxt;
   logic        rst_n_async;
   logic [ 1:0] rst_n_sf;
   logic        rst_n;
   logic        clk_freerun;
   logic [63:0] RX_TDATA_ref;
   logic [63:0] RX_TDATA_ref_nxt;
   logic        RXDATA_error;
   logic        RXDATA_error_nxt;


   // Refer: https://docs.amd.com/r/en-US/ug974-vivado-ultrascale-libraries/IBUFDS_GTE4
   IBUFDS_GTE4 #(
       .REFCLK_EN_TX_PATH(1'b0),
       .REFCLK_HROW_CK_SEL(2'b00),
       .REFCLK_ICNTL_RX(2'b00)
   ) i_buff_gtrefclk (
       .O    (RCLK),
       .ODIV2(clk_freerun),
       .CEB  (1'b0),
       .I    (gt_refclk_in_p),
       .IB   (gt_refclk_in_n)
   );

   BUFG_GT i_buff_fclk (
       .O      (FCLK),
       .CE     (1'b1),
       .CEMASK (1'b1),
       .CLR    (1'b0),
       .CLRMASK(1'b1),
       .DIV    (3'b000),
       .I      (clk_freerun)
   );

   qeciphy_rx_ila i_rx_ch0_ila (
       .clk   (ACLK),
       .probe0(RX_TDATA),
       .probe1(RX_TVALID),
       .probe2(STATUS),
       .probe3(ECODE),
       .probe4(SFP_tx_disable),
       .probe5(RXDATA_error),
       .probe6(FSM_STATUS),
       .probe7(qpll0lock),
       .probe8(gt_power_good_aclk[0]),
       .probe9(gt_tx_rst_done_aclk[0]),
       .probe10(gt_rx_rst_done_aclk[0]),
       .probe11(cdr_stable_aclk[0]),
       .probe12(rxbyteisaligned_aclk[0]),
       .probe13(rxcommadet_aclk[0]),
       .probe14(RESET_STATUS)
   );

   qeciphy_rx_ila i_rx_ch1_ila (
       .clk   (ACLK),
       .probe0(RX_CH1_TDATA),
       .probe1(RX_CH1_TVALID),
       .probe2(STATUS_CH1),
       .probe3(ECODE_CH1),
       .probe4(SFP_tx_disable),
       .probe5(RXDATA_error),
       .probe6(FSM_STATUS_CH1),
       .probe7(qpll0lock),
       .probe8(gt_power_good_aclk[1]),
       .probe9(gt_tx_rst_done_aclk[1]),
       .probe10(gt_rx_rst_done_aclk[1]),
       .probe11(cdr_stable_aclk[1]),
       .probe12(rxbyteisaligned_aclk[1]),
       .probe13(rxcommadet_aclk[1]),
       .probe14(RESET_STATUS_CH1)
   );

   qeciphy_vio i_vio (
       .clk       (ACLK),
       .probe_out0(rst_n_async),
       .probe_out1(SFP_tx_disable)
   );

   // Generate 16 cycle reset that de-asserts synchronously
   assign ARSTn = rst_counter[4];
   assign rst_counter_nxt = ARSTn ? rst_counter : rst_counter + 5'h1;
   assign rst_n = rst_n_sf[1];

   always_ff @(posedge ACLK or negedge rst_n) begin
      if (!rst_n) rst_counter <= 5'h0;
      else rst_counter <= rst_counter_nxt;
   end

   always_ff @(posedge ACLK) begin
      if (!rst_n_async) rst_n_sf <= 2'h0;
      else rst_n_sf <= {rst_n_sf[0], 1'b1};
   end

   // Connect free-running clock to AXI clock for simplicity
   assign ACLK = FCLK;

   // By the spec
   assign RX_TREADY = 1'b1;
   assign RX_CH1_TREADY = 1'b1;

   // For debugging
   assign led[0] = (STATUS == 4'b0100) ? 1'b1 : 1'b0;
   assign led[1] = (ECODE == 4'b0000) ? 1'b1 : 1'b0;
   assign led[2] = ~RXDATA_error;

   // Drive the transmitter QECI-PHY TX data pins
   always_ff @(posedge FCLK or negedge ARSTn) begin
      if (!ARSTn) TX_TVALID <= 1'b0;
      else TX_TVALID <= 1'b1;
   end

   assign TX_TDATA_nxt = TX_TREADY ? TX_TDATA + 64'h1 : TX_TDATA;

   always_ff @(posedge FCLK or negedge ARSTn) begin
      if (!ARSTn) TX_TDATA <= 'h0;
      else TX_TDATA <= TX_TDATA_nxt;
   end

   // Verify receiver data  
   assign RX_TDATA_ref_nxt = RX_TVALID ? RX_TDATA_ref + 64'h1 : RX_TDATA_ref;

   always_ff @(posedge FCLK or negedge ARSTn) begin
      if (!ARSTn) RX_TDATA_ref <= 'h0;
      else RX_TDATA_ref <= RX_TDATA_ref_nxt;
   end

   assign RXDATA_error_nxt = RX_TVALID ? (RX_TDATA_ref != RX_TDATA) : RXDATA_error;

   always_ff @(posedge FCLK or negedge ARSTn) begin
      if (!ARSTn) RXDATA_error <= 'h0;
      else RXDATA_error <= RXDATA_error_nxt;
   end

   wire qpll0clk;
   wire qpll0refclk;
   wire qpll0lock;
   wire qpll0reset_ch0;
   wire qpll0reset_ch1;

   logic [1:0] gt_power_good_aclk;
   logic [1:0] gt_tx_rst_done_aclk;
   logic [1:0] gt_rx_rst_done_aclk;
   logic [1:0] cdr_stable_aclk;
   logic [1:0] rxbyteisaligned_aclk;
   logic [1:0] rxcommadet_aclk;

   qeciphy_gty_transceiver_gtye4_common_wrapper i_gtye4_common_wrapper (
   .GTYE4_COMMON_BGBYPASSB         (1'b1),
   .GTYE4_COMMON_BGMONITORENB      (1'b1),
   .GTYE4_COMMON_BGPDB             (1'b1),
   .GTYE4_COMMON_BGRCALOVRD        (5'b10000),
   .GTYE4_COMMON_BGRCALOVRDENB     (1'b1),
   .GTYE4_COMMON_DRPADDR           (16'd0),
   .GTYE4_COMMON_DRPCLK            (1'b0),
   .GTYE4_COMMON_DRPDI             (16'd0),
   .GTYE4_COMMON_DRPEN             (1'b0),
   .GTYE4_COMMON_DRPWE             (1'b0),
   .GTYE4_COMMON_GTGREFCLK0        (1'b0),
   .GTYE4_COMMON_GTGREFCLK1        (1'b0),
   .GTYE4_COMMON_GTNORTHREFCLK00   (1'b0),
   .GTYE4_COMMON_GTNORTHREFCLK01   (1'b0),
   .GTYE4_COMMON_GTNORTHREFCLK10   (RCLK),   // Pin V31 ("X0Y4 clk1+1" -> GTNORTHREFCLK10)
   .GTYE4_COMMON_GTNORTHREFCLK11   (1'b0),
   .GTYE4_COMMON_GTREFCLK00        (1'b0),
   .GTYE4_COMMON_GTREFCLK01        (1'b0),
   .GTYE4_COMMON_GTREFCLK10        (1'b0),
   .GTYE4_COMMON_GTREFCLK11        (1'b0),
   .GTYE4_COMMON_GTSOUTHREFCLK00   (1'b0),
   .GTYE4_COMMON_GTSOUTHREFCLK01   (1'b0),
   .GTYE4_COMMON_GTSOUTHREFCLK10   (1'b0),
   .GTYE4_COMMON_GTSOUTHREFCLK11   (1'b0),
   .GTYE4_COMMON_PCIERATEQPLL0     (3'b000),
   .GTYE4_COMMON_PCIERATEQPLL1     (3'b000),
   .GTYE4_COMMON_PMARSVD0          (8'd0),
   .GTYE4_COMMON_PMARSVD1          (8'd0),
   .GTYE4_COMMON_QPLL0CLKRSVD0     (1'b0),
   .GTYE4_COMMON_QPLL0CLKRSVD1     (1'b0),
   .GTYE4_COMMON_QPLL0FBDIV        (8'd0),
   .GTYE4_COMMON_QPLL0LOCKDETCLK   (1'b0),
   .GTYE4_COMMON_QPLL0LOCKEN       (1'b1),
   .GTYE4_COMMON_QPLL0PD           (1'b0),
   .GTYE4_COMMON_QPLL0REFCLKSEL    (3'b100),      // 3'b100 selects GTNORTHREFCLK10 (matches V31 / clk1+1)
   .GTYE4_COMMON_QPLL0RESET        (qpll0reset_ch0 | qpll0reset_ch1),
   .GTYE4_COMMON_QPLL1CLKRSVD0     (1'b0),
   .GTYE4_COMMON_QPLL1CLKRSVD1     (1'b0),
   .GTYE4_COMMON_QPLL1FBDIV        (8'd0),
   .GTYE4_COMMON_QPLL1LOCKDETCLK   (1'b0),
   .GTYE4_COMMON_QPLL1LOCKEN       (1'b0),
   .GTYE4_COMMON_QPLL1PD           (1'b1),
   .GTYE4_COMMON_QPLL1REFCLKSEL    (3'b001),
   .GTYE4_COMMON_QPLL1RESET        (1'b1),
   .GTYE4_COMMON_QPLLRSVD1         (8'd0),
   .GTYE4_COMMON_QPLLRSVD2         (5'd0),
   .GTYE4_COMMON_QPLLRSVD3         (5'd0),
   .GTYE4_COMMON_QPLLRSVD4         (8'd0),
   .GTYE4_COMMON_RCALENB           (1'b1),
   .GTYE4_COMMON_SDM0DATA          (25'd0),
   .GTYE4_COMMON_SDM0RESET         (1'b0),
   .GTYE4_COMMON_SDM0TOGGLE        (1'b0),
   .GTYE4_COMMON_SDM0WIDTH         (2'b00),
   .GTYE4_COMMON_SDM1DATA          (25'd0),
   .GTYE4_COMMON_SDM1RESET         (1'b0),
   .GTYE4_COMMON_SDM1TOGGLE        (1'b0),
   .GTYE4_COMMON_SDM1WIDTH         (2'b00),
   .GTYE4_COMMON_UBCFGSTREAMEN     (1'b0),
   .GTYE4_COMMON_UBDO              (16'd0),
   .GTYE4_COMMON_UBDRDY            (1'b0),
   .GTYE4_COMMON_UBENABLE          (1'b0),
   .GTYE4_COMMON_UBGPI             (2'b00),
   .GTYE4_COMMON_UBINTR            (2'b00),
   .GTYE4_COMMON_UBIOLMBRST        (1'b0),
   .GTYE4_COMMON_UBMBRST           (1'b0),
   .GTYE4_COMMON_UBMDMCAPTURE      (1'b0),
   .GTYE4_COMMON_UBMDMDBGRST       (1'b0),
   .GTYE4_COMMON_UBMDMDBGUPDATE    (1'b0),
   .GTYE4_COMMON_UBMDMREGEN        (4'd0),
   .GTYE4_COMMON_UBMDMSHIFT        (1'b0),
   .GTYE4_COMMON_UBMDMSYSRST       (1'b0),
   .GTYE4_COMMON_UBMDMTCK          (1'b0),
   .GTYE4_COMMON_UBMDMTDI          (1'b0),
   .GTYE4_COMMON_DRPDO             (),
   .GTYE4_COMMON_DRPRDY            (),
   .GTYE4_COMMON_PMARSVDOUT0       (),
   .GTYE4_COMMON_PMARSVDOUT1       (),
   .GTYE4_COMMON_QPLL0FBCLKLOST    (),
   .GTYE4_COMMON_QPLL0LOCK         (qpll0lock),
   .GTYE4_COMMON_QPLL0OUTCLK       (qpll0clk),
   .GTYE4_COMMON_QPLL0OUTREFCLK    (qpll0refclk),
   .GTYE4_COMMON_QPLL0REFCLKLOST   (),
   .GTYE4_COMMON_QPLL1FBCLKLOST    (),
   .GTYE4_COMMON_QPLL1LOCK         (),
   .GTYE4_COMMON_QPLL1OUTCLK       (),
   .GTYE4_COMMON_QPLL1OUTREFCLK    (),
   .GTYE4_COMMON_QPLL1REFCLKLOST   (),
   .GTYE4_COMMON_QPLLDMONITOR0     (),
   .GTYE4_COMMON_QPLLDMONITOR1     (),
   .GTYE4_COMMON_REFCLKOUTMONITOR0 (),
   .GTYE4_COMMON_REFCLKOUTMONITOR1 (),
   .GTYE4_COMMON_RXRECCLK0SEL      (),
   .GTYE4_COMMON_RXRECCLK1SEL      (),
   .GTYE4_COMMON_SDM0FINALOUT      (),
   .GTYE4_COMMON_SDM0TESTDATA      (),
   .GTYE4_COMMON_SDM1FINALOUT      (),
   .GTYE4_COMMON_SDM1TESTDATA      (),
   .GTYE4_COMMON_UBDADDR           (),
   .GTYE4_COMMON_UBDEN             (),
   .GTYE4_COMMON_UBDI              (),
   .GTYE4_COMMON_UBDWE             (),
   .GTYE4_COMMON_UBMDMTDO          (),
   .GTYE4_COMMON_UBRSVDOUT         (),
   .GTYE4_COMMON_UBTXUART          ()
   );

   QECIPHY i_QECIPHY (
       .RCLK      (RCLK),
       .FCLK      (FCLK),
       .ACLK      (ACLK),
       .ARSTn     (ARSTn),
       .TX_TDATA  (TX_TDATA),
       .TX_TVALID (TX_TVALID),
       .TX_TREADY (TX_TREADY),
       .RX_TDATA  (RX_TDATA),
       .RX_TVALID (RX_TVALID),
       .RX_TREADY (RX_TREADY),
       .STATUS    (STATUS),
       .FSM_STATUS(FSM_STATUS),
       .ECODE     (ECODE),
       .GT_RX_P   (gt_rx_p),
       .GT_RX_N   (gt_rx_n),
       .GT_TX_P   (gt_tx_p),
       .GT_TX_N   (gt_tx_n),
        // GYTE4 Common Input
       .qpll0lock_i       (qpll0lock),
       .qpll0reset_o      (qpll0reset_ch0),
       .qpll0clk_i        (qpll0clk),
       .qpll0refclk_i     (qpll0refclk),
       .gt_power_good_aclk_o(gt_power_good_aclk[0]), // GT power good status
       .gt_tx_rst_done_aclk_o(gt_tx_rst_done_aclk[0]),
       .gt_rx_rst_done_aclk_o(gt_rx_rst_done_aclk[0]),
       .cdr_stable_aclk_o(cdr_stable_aclk[0]),
       .rxbyteisaligned_aclk_o(rxbyteisaligned_aclk[0]),
       .rxcommadet_aclk_o(rxcommadet_aclk[0]),
       .reset_state_fsm_o(RESET_STATUS)
   );

      QECIPHY i_CH1_QECIPHY (
       .RCLK      (RCLK),
       .FCLK      (FCLK),
       .ACLK      (ACLK),
       .ARSTn     (ARSTn),
       .TX_TDATA  (TX_CH1_TDATA),
       .TX_TVALID (TX_CH1_TVALID),
       .TX_TREADY (TX_CH1_TREADY),
       .RX_TDATA  (RX_CH1_TDATA),
       .RX_TVALID (RX_CH1_TVALID),
       .RX_TREADY (RX_CH1_TREADY),
       .STATUS    (STATUS_CH1),
       .FSM_STATUS(FSM_STATUS_CH1),
       .ECODE     (ECODE_CH1),
       .GT_RX_P   (gt_ch1_rx_p),
       .GT_RX_N   (gt_ch1_rx_n),
       .GT_TX_P   (gt_ch1_tx_p),
       .GT_TX_N   (gt_ch1_tx_n),
        // GYTE4 Common Input
       .qpll0lock_i       (qpll0lock),
       .qpll0reset_o      (qpll0reset_ch1),
       .qpll0clk_i        (qpll0clk),
       .qpll0refclk_i     (qpll0refclk),
       .gt_power_good_aclk_o(gt_power_good_aclk[1]), // GT power good status
       .gt_tx_rst_done_aclk_o(gt_tx_rst_done_aclk[1]),
       .gt_rx_rst_done_aclk_o(gt_rx_rst_done_aclk[1]),
       .cdr_stable_aclk_o(cdr_stable_aclk[1]),
       .rxbyteisaligned_aclk_o(rxbyteisaligned_aclk[1]),
       .rxcommadet_aclk_o(rxcommadet_aclk[1]),
       .reset_state_fsm_o(RESET_STATUS_CH1)
   );

    // Debug Bridge to allow XVC from ZYNQ PS into PL for ILA/VIO
    // Use scripts/deploy_zcu111.sh to push and connect via Hardware Manager/XVC
    zcu111_debug_bridge zcu111_debug_bridge_i ();

endmodule
