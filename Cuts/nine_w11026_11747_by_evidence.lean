import Sorting.Statements

theorem Sorting.nine_w11026_11747_by_evidence (h1 : Sorting.nine_w11026_11264.Statement) (h2 : Sorting.nine_w11264_11499.Statement) (h3 : Sorting.nine_w11499_11747.Statement) : Sorting.nine_w11026_11747.Statement := by
  intro i lo hi
  by_cases t1 : i < 11264
  · exact h1 i (by omega) t1
  by_cases t2 : i < 11499
  · exact h2 i (by omega) t2
  exact h3 i (by omega) hi
