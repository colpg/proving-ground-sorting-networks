import Sorting.Statements

theorem Sorting.nine_head_by_evidence (h1 : Sorting.nine_witness_sound.Statement) (h2 : Sorting.nine_w0_12354.Statement) : Sorting.nine_head.Statement := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨p,hp⟩ := h2 i (Nat.zero_le _) hi
    apply h1 i (by omega) p hp
    intro j hj
    exact ih j hj (Nat.lt_trans hj hi)
