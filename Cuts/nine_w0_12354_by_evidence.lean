import Sorting.Statements

theorem Sorting.nine_w0_12354_by_evidence (h1 : Sorting.nine_w0_2950.Statement) (h2 : Sorting.nine_w2950_5240.Statement) (h3 : Sorting.nine_w5240_7528.Statement) (h4 : Sorting.nine_w7528_8803.Statement) (h5 : Sorting.nine_w8803_10000.Statement) (h6 : Sorting.nine_w10000_11026.Statement) (h7 : Sorting.nine_w11026_11747.Statement) (h8 : Sorting.nine_w11747_12354.Statement) : Sorting.nine_w0_12354.Statement := by
  intro i lo hi
  by_cases t1 : i < 2950
  · exact h1 i (by omega) t1
  by_cases t2 : i < 5240
  · exact h2 i (by omega) t2
  by_cases t3 : i < 7528
  · exact h3 i (by omega) t3
  by_cases t4 : i < 8803
  · exact h4 i (by omega) t4
  by_cases t5 : i < 10000
  · exact h5 i (by omega) t5
  by_cases t6 : i < 11026
  · exact h6 i (by omega) t6
  by_cases t7 : i < 11747
  · exact h7 i (by omega) t7
  exact h8 i (by omega) hi
