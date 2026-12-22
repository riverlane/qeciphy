// vim: set ts=2 sw=2 et :

module tx_scrambler_64b66b_checker 
#(
  parameter DAT_W = 64,
  parameter TAP_POINT_1 = 38,
  parameter TAP_POINT_2 = 57
) (
  // Clock and Resets
  input logic clk_i,
  input logic rst_n_i,
  // t/f Upstream (TX Channel Encoder)
  input logic [DAT_W-1:0] tx_tdata_i,
  input logic tx_tready_i,
  // internal scrambled data
  input logic [DAT_W-1:0] sdata
);

  // 1. From the scrambler polynomial in serial-form, observe that we need to keep a history
  //    of two words to compute what the current scrambled output should be - one is
  //    (parts of) the current scrambled output, the other is $prev(scrambled output). For simplicity
  //    we will oversize the buffer to be a double-word.
  //
  // 2. For some index (i) of the current scrambled output, we utilise the serial form of the scrambler
  //    polynomial as our golden reference for how it should be computed (it's a function of the double-word
  //    buffer and index (i) of the current unscrambled input).
  //
  // 3. The assertion exercises the golden reference for all valid i indices (0 <= i <= 63).
  //    FV engine is provided with a free variable (ptr) that is constrained to this valid range.
  //    Successful inductive proof (bounded + k-induction) is sufficient to prove scrambler's correctness.
  int unsigned ptr;
  function automatic logic fn_scramble_golden;
    input logic [DAT_W-1:0] swc; // scrambled word, current
    input logic [DAT_W-1:0] swp; // scrambled word, previous (1 clock cycle ago)
    input logic [DAT_W-1:0] rwc; // raw word, current
    input int unsigned ptr;

    logic [(DAT_W * 2)-1:0] dwrd; // double-word
    dwrd = {swc, swp};

    //dwrd[64+idx] = rwc[idx] ^ dwrd[(64+idx)-39] ^ dwrd[(64+idx)-58];
    return (swc[ptr] === ( rwc[ptr] ^ dwrd[ (DAT_W + ptr) - (TAP_POINT_1 + 1) ]
                                    ^ dwrd[ (DAT_W + ptr) - (TAP_POINT_2 + 1) ] )
           );
  endfunction

  // ------------ ASSUMES ------------ //
  property p_ptr_in_range;
    @(posedge clk_i) ptr <= (DAT_W-1);
  endproperty
  asm_p_ptr_in_range: assume property (p_ptr_in_range);

  // ------------ ASSERTS ------------ //

  // Given arbitrary ingress data, check that scrambled output data matches 10GBASE-R golden model
  property p_scramble_golden;
    @(posedge clk_i) disable iff (!rst_n_i)
       tx_tready_i |=> fn_scramble_golden( .swc(sdata), .swp($past(sdata)),
                                           .rwc(tx_tdata_i), .ptr(ptr) );
  endproperty
  ast_p_scramble_golden: assert property (p_scramble_golden);

  property p_scramble_stall;
    @(posedge clk_i) disable iff (!rst_n_i)
      !tx_tready_i |=> $stable(sdata);
  endproperty
  ast_p_scramble_stall: assert property (p_scramble_stall);

endmodule //tx_scrambler_64b66b_checker
