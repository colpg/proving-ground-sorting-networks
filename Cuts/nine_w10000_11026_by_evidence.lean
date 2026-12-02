import Sorting.Statements

theorem Sorting.nine_w10000_11026_by_evidence (h1 : Sorting.nine_w10000_10267.Statement) (h2 : Sorting.nine_w10267_10533.Statement) (h3 : Sorting.nine_w10533_10790.Statement) (h4 : Sorting.nine_w10790_11026.Statement) : Sorting.nine_w10000_11026.Statement := by
  intro i lo hi
  by_cases t1 : i < 10267
  · exact h1 i (by omega) t1
  by_cases t2 : i < 10533
  · exact h2 i (by omega) t2
  by_cases t3 : i < 10790
  · exact h3 i (by omega) t3
  exact h4 i (by omega) hi
