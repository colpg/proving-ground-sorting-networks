import Sorting.Statements

theorem Sorting.nine_w11747_12354_by_evidence (h1 : Sorting.nine_w11747_12000.Statement) (h2 : Sorting.nine_w12000_12174.Statement) (h3 : Sorting.nine_w12174_12287.Statement) (h4 : Sorting.nine_w12287_12354.Statement) : Sorting.nine_w11747_12354.Statement := by
  intro i lo hi
  by_cases t1 : i < 12000
  · exact h1 i (by omega) t1
  by_cases t2 : i < 12174
  · exact h2 i (by omega) t2
  by_cases t3 : i < 12287
  · exact h3 i (by omega) t3
  exact h4 i (by omega) hi
