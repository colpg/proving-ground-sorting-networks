import Sorting.Statements

theorem Sorting.nine_w5240_7528_by_evidence (h1 : Sorting.nine_w5240_6000.Statement) (h2 : Sorting.nine_w6000_6564.Statement) (h3 : Sorting.nine_w6564_7057.Statement) (h4 : Sorting.nine_w7057_7528.Statement) : Sorting.nine_w5240_7528.Statement := by
  intro i lo hi
  by_cases t1 : i < 6000
  · exact h1 i (by omega) t1
  by_cases t2 : i < 6564
  · exact h2 i (by omega) t2
  by_cases t3 : i < 7057
  · exact h3 i (by omega) t3
  exact h4 i (by omega) hi
