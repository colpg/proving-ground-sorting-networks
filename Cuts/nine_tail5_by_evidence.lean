import Sorting.Statements

theorem Sorting.nine_tail5_by_evidence (h1 : Sorting.nine_witness_sound.Statement) (h2 : Sorting.nine_w12354_12359.Statement) (h3 : Sorting.nine_root_bridge.Statement) : Sorting.nine_tail5.Statement := by
  intro prior
  have all (i : Nat) (hi : i<12359) : Sorting.Nine.rowClaim (Sorting.Nine.table i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i<12354
      · exact prior i early
      · obtain ⟨p,hp⟩ := h2 i (by omega) hi
        apply h1 i hi p hp
        intro j hj
        exact ih j hj (Nat.lt_trans hj hi)
  exact h3 (all 12358 (by decide))
