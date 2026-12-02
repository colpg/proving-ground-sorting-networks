import Sorting.NineTraceRanges

theorem Sorting.low9_trace_exists_by_ranges
    (h0 : Sorting.low9_range_0.Statement)
    (h1 : Sorting.low9_range_1.Statement)
    (h2 : Sorting.low9_range_2.Statement)
    (h3 : Sorting.low9_range_3.Statement)
    (h4 : Sorting.low9_range_4.Statement)
    (h5 : Sorting.low9_range_5.Statement)
    (h6 : Sorting.low9_range_6.Statement)
    (h7 : Sorting.low9_range_7.Statement)
    (h8 : Sorting.low9_range_8.Statement)
    : Sorting.low9_trace_exists.Statement :=
  ⟨NineCert.tab, (S11K.RangeOK.append (S11K.RangeOK.append (S11K.RangeOK.append h0 h1) (S11K.RangeOK.append h2 h3)) (S11K.RangeOK.append (S11K.RangeOK.append h4 h5) (S11K.RangeOK.append h6 (S11K.RangeOK.append h7 h8)))), by decide +kernel, by decide +kernel⟩
