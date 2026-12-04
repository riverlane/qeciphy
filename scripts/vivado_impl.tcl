# SPDX-License-Identifier: BSD-2-Clause
# Copyright (c) 2025 Riverlane Ltd.

# Vivado implementation script
# Usage: vivado -mode batch -source scripts/vivado_impl.tcl -tclargs [XDC_OVERRIDE]

set project_xpr "./run/synth_qeciphy/synth_qeciphy.xpr"
set report_dir  "./run/synth_qeciphy/reports"

if { ![file exists $project_xpr] } {
    puts "ERROR: Project file not found at $project_xpr. Run 'make synth OPT_PROFILE=<profile>' first."
    exit 1
}

puts "INFO: Opening Vivado project: $project_xpr"
open_project $project_xpr

# Verify synthesis has completed
if { [get_property PROGRESS [get_runs synth_1]] ne "100%" } {
    puts "ERROR: Synthesis run 'synth_1' is not complete (Progress: [get_property PROGRESS [get_runs synth_1]]). Run 'make synth' first."
    close_project
    exit 1
}

# Optional: Add/override constraints if passed via command line
if { [info exists ::argv] && [llength $::argv] >= 1 } {
    set extra_xdc [lindex $::argv 0]
    if { $extra_xdc ne "" && [file exists $extra_xdc] } {
        puts "INFO: Adding implementation constraints file: $extra_xdc"
        add_files -fileset constrs_1 -norecurse $extra_xdc
    }
}

# Reset impl_1 if it was previously run so it runs cleanly
if { [get_property PROGRESS [get_runs impl_1]] ne "0%" } {
    puts "INFO: Resetting previous impl_1 run..."
    reset_run impl_1
}

# Run implementation and generate bitstream
puts "INFO: Launching implementation (impl_1) and bitstream generation..."
launch_runs impl_1 -to_step write_bitstream -jobs 4
wait_on_run impl_1



# Check implementation status
set impl_status [get_property STATUS [get_runs impl_1]]
puts "INFO: Implementation status: $impl_status"
if { [string match "*ERROR*" $impl_status] } {
    puts "ERROR: Implementation failed with status: $impl_status"
    close_project
    exit 1
}

# Open implemented design to extract reports and check timing
open_run impl_1
file mkdir $report_dir


puts "INFO: Writing post-implementation reports to $report_dir..."
report_timing_summary -delay_type min_max -report_unconstrained -check_timing_verbose -max_paths 10 -file "${report_dir}/post_route_timing.rpt"
report_utilization -hierarchical -file "${report_dir}/post_route_utilization.rpt"
report_drc -file "${report_dir}/post_route_drc.rpt"

set wns [get_property SLACK [get_timing_paths -max_paths 1 -nworst 1 -setup]]
puts "INFO: Worst Negative Slack (WNS): ${wns} ns"
if { $wns < 0 } {
    puts "WARNING: Design failed to meet setup timing (WNS = ${wns} ns)."
}

close_project
puts "INFO: Vivado implementation complete."
