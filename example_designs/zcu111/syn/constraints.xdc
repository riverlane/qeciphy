# SPDX-License-Identifier: BSD-2-Clause
# Copyright (c) 2025 Riverlane Ltd.
# Original authors: Dogancan Davutoglu, Aniket Datta, Gargi Sunil

create_clock -period 6.400 -name gt_refclk [get_ports gt_refclk_in_p]
set_property PACKAGE_PIN V31 [get_ports gt_refclk_in_p]

# -------------------------------------------------------------------------
# QECIPHY instance 0 clocks
# -------------------------------------------------------------------------
create_generated_clock -name rx_clk_ch0 [get_pins -hierarchical -filter {NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/*/gen_GTY_transceiver.i_BUFG_rx_clk/O}]
create_generated_clock -name gt_rx_clk_ch0 [get_pins -hierarchical -filter {NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper*GTYE4_CHANNEL_PRIM_INST/RXOUTCLK}]
create_generated_clock -name tx_clk_ch0 [get_pins -hierarchical -filter {NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/*/gen_GTY_transceiver.i_BUFG_tx_clk/O}]
create_generated_clock -name gt_tx_clk_ch0 [get_pins -hierarchical -filter {NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper*GTYE4_CHANNEL_PRIM_INST/TXOUTCLK}]


#Define multicycle path between sync clocks
set_multicycle_path -setup -end -from [get_clocks rx_clk_ch0] -to [get_clocks gt_rx_clk_ch0] 2
set_multicycle_path -hold -end -from [get_clocks rx_clk_ch0] -to [get_clocks gt_rx_clk_ch0] 1
set_multicycle_path -setup -start -from [get_clocks gt_rx_clk_ch0] -to [get_clocks rx_clk_ch0] 2
set_multicycle_path -hold -start -from [get_clocks gt_rx_clk_ch0] -to [get_clocks rx_clk_ch0] 1
set_multicycle_path -setup -end -from [get_clocks tx_clk_ch0] -to [get_clocks gt_tx_clk_ch0] 2
set_multicycle_path -hold -end -from [get_clocks tx_clk_ch0] -to [get_clocks gt_tx_clk_ch0] 1
set_multicycle_path -setup -start -from [get_clocks gt_tx_clk_ch0] -to [get_clocks tx_clk_ch0] 2
set_multicycle_path -hold -start -from [get_clocks gt_tx_clk_ch0] -to [get_clocks tx_clk_ch0] 1

# -------------------------------------------------------------------------
# QECIPHY instance 1 clocks
# -------------------------------------------------------------------------
create_generated_clock -name rx_clk_ch1 [get_pins -hierarchical -filter {NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/*/gen_GTY_transceiver.i_BUFG_rx_clk/O}]
create_generated_clock -name gt_rx_clk_ch1 [get_pins -hierarchical -filter {NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper*GTYE4_CHANNEL_PRIM_INST/RXOUTCLK}]
create_generated_clock -name tx_clk_ch1 [get_pins -hierarchical -filter {NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/*/gen_GTY_transceiver.i_BUFG_tx_clk/O}]
create_generated_clock -name gt_tx_clk_ch1 [get_pins -hierarchical -filter {NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper*GTYE4_CHANNEL_PRIM_INST/TXOUTCLK}]

set_clock_groups -asynchronous \
    -group [get_clocks gt_refclk] \
    -group [get_clocks {rx_clk_ch0 gt_rx_clk_ch0}] \
    -group [get_clocks {tx_clk_ch0 gt_tx_clk_ch0}] \
    -group [get_clocks {rx_clk_ch1 gt_rx_clk_ch1}] \
    -group [get_clocks {tx_clk_ch1 gt_tx_clk_ch1}]  

set_property CLOCK_DELAY_GROUP rx_clk_dly_grp [get_nets -hierarchical -filter {NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/rx_clk_o || NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/rx_clk_2x_o}]
set_property CLOCK_DELAY_GROUP tx_clk_dly_grp [get_nets -hierarchical -filter {NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/tx_clk_o || NAME =~ i_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/tx_clk_2x_o}]

set_property CLOCK_DELAY_GROUP rx_ch1_clk_dly_grp [get_nets -hierarchical -filter {NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/rx_clk_o || NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/rx_clk_2x_o}]
set_property CLOCK_DELAY_GROUP tx_ch1_clk_dly_grp [get_nets -hierarchical -filter {NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/tx_clk_o || NAME =~ i_CH1_QECIPHY/i_qeciphy_serdes/i_qeciphy_gt_wrapper/tx_clk_2x_o}]

#Define multicycle path between sync clocks
set_multicycle_path -setup -end -from [get_clocks rx_clk_ch1] -to [get_clocks gt_rx_clk_ch1] 2
set_multicycle_path -hold -end -from [get_clocks rx_clk_ch1] -to [get_clocks gt_rx_clk_ch1] 1
set_multicycle_path -setup -start -from [get_clocks gt_rx_clk_ch1] -to [get_clocks rx_clk_ch1] 2
set_multicycle_path -hold -start -from [get_clocks gt_rx_clk_ch1] -to [get_clocks rx_clk_ch1] 1
set_multicycle_path -setup -end -from [get_clocks tx_clk_ch1] -to [get_clocks gt_tx_clk_ch1] 2
set_multicycle_path -hold -end -from [get_clocks tx_clk_ch1] -to [get_clocks gt_tx_clk_ch1] 1
set_multicycle_path -setup -start -from [get_clocks gt_tx_clk_ch1] -to [get_clocks tx_clk_ch1] 2
set_multicycle_path -hold -start -from [get_clocks gt_tx_clk_ch1] -to [get_clocks tx_clk_ch1] 1

# GTY Channel LOC constraints
set_property LOC {} [get_cells -hierarchical -filter {NAME =~ *GTYE4_CHANNEL_PRIM_INST}]
set_property LOC GTYE4_CHANNEL_X0Y4 [get_cells -hierarchical -filter {NAME =~ i_QECIPHY/*GTYE4_CHANNEL_PRIM_INST}]
set_property LOC GTYE4_CHANNEL_X0Y5 [get_cells -hierarchical -filter {NAME =~ i_CH1_QECIPHY/*GTYE4_CHANNEL_PRIM_INST}]
# -------------------------------------------------------------------------
# GTY Channel & Common LOC constraints (Bank 128: SFP0 = X0Y4, SFP1 = X0Y5)
# -------------------------------------------------------------------------
set_property LOC {} [get_cells -hierarchical -filter {NAME =~ *GTYE4_CHANNEL_PRIM_INST}]
set_property LOC GTYE4_CHANNEL_X0Y4 [get_cells -hierarchical -filter {NAME =~ i_QECIPHY/*gen_channel_container*GTYE4_CHANNEL_PRIM_INST}]
set_property LOC GTYE4_CHANNEL_X0Y5 [get_cells -hierarchical -filter {NAME =~ i_CH1_QECIPHY/*gen_channel_container*GTYE4_CHANNEL_PRIM_INST}]
set_property LOC GTYE4_COMMON_X0Y1  [get_cells -hierarchical -filter {NAME =~ *i_gtye4_common_wrapper*GTYE4_COMMON_PRIM_INST}]


# LED configuration
set_property IOSTANDARD LVCMOS18 [get_ports {led[0]}]
set_property IOSTANDARD LVCMOS18 [get_ports {led[1]}]
set_property IOSTANDARD LVCMOS18 [get_ports {led[2]}]

set_property PACKAGE_PIN AR13 [get_ports {led[0]}]
set_property PACKAGE_PIN AP13 [get_ports {led[1]}]
set_property PACKAGE_PIN AR16 [get_ports {led[2]}]

# SFP TX disable pins configuration
set_property IOSTANDARD LVCMOS12 [get_ports {SFP_tx_disable[0]}]
set_property IOSTANDARD LVCMOS12 [get_ports {SFP_tx_disable[1]}]
set_property IOSTANDARD LVCMOS12 [get_ports {SFP_tx_disable[2]}]
set_property IOSTANDARD LVCMOS12 [get_ports {SFP_tx_disable[3]}]

set_property PACKAGE_PIN G12 [get_ports {SFP_tx_disable[0]}]
set_property PACKAGE_PIN G10 [get_ports {SFP_tx_disable[1]}]
set_property PACKAGE_PIN K12 [get_ports {SFP_tx_disable[2]}]
set_property PACKAGE_PIN J7  [get_ports {SFP_tx_disable[3]}]
