import Sorting.Statements

theorem Sorting.nine_w2950_5240_by_evidence (h1 : Sorting.nine_w2950_3771.Statement) (h2 : Sorting.nine_w3771_4495.Statement) (h3 : Sorting.nine_w4495_5240.Statement) : Sorting.nine_w2950_5240.Statement := by
  intro i lo hi
  by_cases t1 : i < 3771
  · exact h1 i (by omega) t1
  by_cases t2 : i < 4495
  · exact h2 i (by omega) t2
  exact h3 i (by omega) hi
