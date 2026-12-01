# Vivado version check
set scripts_vivado_version 2024.1
set current_vivado_version [version -short]
if { [string first $scripts_vivado_version $current_vivado_version] == -1 } {
  puts "WARNING: Script was generated in Vivado $scripts_vivado_version, running in $current_vivado_version."
  puts "If you encounter issues, open the IP in Vivado and upgrade it if needed."
}

# Parse arguments
if { !([info exists ::argv] && [llength $::argv] >= 1) } {
  puts "ERROR: Usage: vivado -mode batch -source qeciphy_rx_ila.tcl -tclargs <part_number>"
  return 1
}
set part_number [lindex $::argv 0]
puts "INFO: Using part number: $part_number"

# Check required IPs
set required_ips { xilinx.com:ip:ila:6.2 }
foreach ip_vlnv $required_ips {
  set ip_obj [get_ipdefs -all $ip_vlnv]
  if { $ip_obj eq "" } {
    puts "ERROR: Missing IP $ip_vlnv in catalog. Add repository or install missing IP."
    return 1
  }
}

# Create IP qeciphy_rx_ila in current project
set ip_name qeciphy_rx_ila
puts "INFO: Creating IP core '$ip_name' in current project"

set ip_obj [create_ip -name ila -vendor xilinx.com -library ip -version 6.2 -module_name $ip_name]

# Set IP parameters (customize as needed)
set_property -dict [list \
  CONFIG.C_ADV_TRIGGER {1} \
  CONFIG.C_DATA_DEPTH {2048} \
  CONFIG.C_EN_STRG_QUAL {1} \
  CONFIG.C_NUM_OF_PROBES {15} \
  CONFIG.C_PROBE0_WIDTH {64} \
  CONFIG.C_PROBE1_WIDTH {1} \
  CONFIG.C_PROBE2_WIDTH {4} \
  CONFIG.C_PROBE3_WIDTH {4} \
  CONFIG.C_PROBE4_WIDTH {4} \
  CONFIG.C_PROBE5_WIDTH {1} \
  CONFIG.C_PROBE6_WIDTH {14} \
  CONFIG.C_PROBE7_WIDTH {1} \
  CONFIG.C_PROBE8_WIDTH {1} \
  CONFIG.C_PROBE9_WIDTH {1} \
  CONFIG.C_PROBE10_WIDTH {1} \
  CONFIG.C_PROBE11_WIDTH {1} \
  CONFIG.C_PROBE12_WIDTH {1} \
  CONFIG.C_PROBE13_WIDTH {1} \
  CONFIG.C_PROBE14_WIDTH {8} \

] [get_ips $ip_name]

puts "INFO: IP core '$ip_name' created successfully"