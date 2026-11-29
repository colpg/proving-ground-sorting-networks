import Sorting.Statements
open Sorting

theorem Sorting.low_2 : Sorting.low_2.Statement := by
  rintro ⟨net, hl, _, hs⟩
  have hnil : net = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
  subst hnil
  have h := hs [1, 0] rfl
  simp [run] at h
