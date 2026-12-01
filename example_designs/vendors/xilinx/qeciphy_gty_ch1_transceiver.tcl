# Save original environment/Tcl variables from the primary transceiver
set orig_gt_loc      [expr {[info exists ::env(GT_LOC)]      ? $::env(GT_LOC)      : ""}]
set orig_rx_rclk_src [expr {[info exists ::env(RX_RCLK_SRC)] ? $::env(RX_RCLK_SRC) : ""}]
set orig_tx_rclk_src [expr {[info exists ::env(TX_RCLK_SRC)] ? $::env(TX_RCLK_SRC) : ""}]

# -------------------------------------------------------------------------
# Configure parameters for the SECOND GTY transceiver (edit for your board)
# Example below is for ZCU111 adjacent channel X0Y5 sharing clk1+1 (CLK from the next 129 bank)
# -------------------------------------------------------------------------
set second_ip_name   "qeciphy_gty_transceiver_ch1"
set second_gt_loc    "X0Y5"
set second_rx_rclk   "X0Y5 clk1+1"
set second_tx_rclk   "X0Y5 clk1+1"

# Update environment variables in case qeciphy_gty_transceiver.tcl reads ::env
set ::env(GT_LOC)      $second_gt_loc
set ::env(RX_RCLK_SRC) $second_rx_rclk
set ::env(TX_RCLK_SRC) $second_tx_rclk

# Also set plain Tcl variables in case the script uses local globals instead of ::env
set GT_LOC      $second_gt_loc
set RX_RCLK_SRC $second_rx_rclk
set TX_RCLK_SRC $second_tx_rclk

# If the primary IP already exists in the project, copy it to a new IP name
# and apply the new GT location and reference clock properties:
if {[llength [get_ips -quiet qeciphy_gty_transceiver]] > 0} {
    copy_ip -name $second_ip_name [get_ips qeciphy_gty_transceiver]
    set_property -dict [list \
        CONFIG.CHANNEL_ENABLE $second_gt_loc \
        CONFIG.TX_MASTER_CHANNEL $second_gt_loc \
        CONFIG.RX_MASTER_CHANNEL $second_gt_loc \
        CONFIG.TX_REFCLK_SOURCE $second_tx_rclk \
        CONFIG.RX_REFCLK_SOURCE $second_rx_rclk \
    ] [get_ips $second_ip_name]
    generate_target all [get_ips $second_ip_name]
} else {
    # Fallback: source the vendor script directly if primary IP wasn't created yet
    set script_dir [file dirname [info script]]
    source [file normalize "$script_dir/../../../vendors/xilinx/qeciphy_gty_transceiver.tcl"]
}

# Restore original environment variables so subsequent hooks aren't affected
set ::env(GT_LOC)      $orig_gt_loc
set ::env(RX_RCLK_SRC) $orig_rx_rclk_src
set ::env(TX_RCLK_SRC) $orig_tx_rclk_src
