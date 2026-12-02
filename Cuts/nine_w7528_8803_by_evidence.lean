import Sorting.Statements

theorem Sorting.nine_w7528_8803_by_evidence (h1 : Sorting.nine_w7528_7911.Statement) (h2 : Sorting.nine_w7911_8334.Statement) (h3 : Sorting.nine_w8334_8803.Statement) : Sorting.nine_w7528_8803.Statement := by
  intro i lo hi
  by_cases t1 : i < 7911
  · exact h1 i (by omega) t1
  by_cases t2 : i < 8334
  · exact h2 i (by omega) t2
  exact h3 i (by omega) hi
