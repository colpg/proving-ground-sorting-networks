import Sorting.Statements

theorem Sorting.nine_w8803_10000_by_evidence (h1 : Sorting.nine_w8803_9215.Statement) (h2 : Sorting.nine_w9215_9627.Statement) (h3 : Sorting.nine_w9627_10000.Statement) : Sorting.nine_w8803_10000.Statement := by
  intro i lo hi
  by_cases t1 : i < 9215
  · exact h1 i (by omega) t1
  by_cases t2 : i < 9627
  · exact h2 i (by omega) t2
  exact h3 i (by omega) hi
