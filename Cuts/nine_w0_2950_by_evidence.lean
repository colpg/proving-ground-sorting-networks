import Sorting.Statements

theorem Sorting.nine_w0_2950_by_evidence (h1 : Sorting.nine_w0_1166.Statement) (h2 : Sorting.nine_w1166_2081.Statement) (h3 : Sorting.nine_w2081_2950.Statement) : Sorting.nine_w0_2950.Statement := by
  intro i lo hi
  by_cases t1 : i < 1166
  · exact h1 i (by omega) t1
  by_cases t2 : i < 2081
  · exact h2 i (by omega) t2
  exact h3 i (by omega) hi
