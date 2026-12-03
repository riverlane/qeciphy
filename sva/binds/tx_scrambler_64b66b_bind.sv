// vim: set ts=2 sw=2 et :

bind tx_scrambler_64b66b tx_scrambler_64b66b_checker
  #(.DAT_W       (    DAT_W    ),
    .TAP_POINT_1 ( TAP_POINT_1 ),
    .TAP_POINT_2 ( TAP_POINT_2 ))
  i_tx_scrambler_64b66b_bind (
    .*
  );
