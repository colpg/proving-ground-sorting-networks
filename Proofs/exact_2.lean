import Sorting.Statements

/-!
Two values take exactly one comparator. One comparator on the two wires sorts every pair. With no
comparator the network leaves `[1, 0]` as it is, and that is not sorted.
-/

open Sorting in
theorem Sorting.exact_2 : Sorting.exact_2.Statement := by
  refine ⟨⟨[(0, 1)], by decide, by decide, ?_⟩, ?_⟩
  · intro v hv
    match v, hv with
    | [a, b], _ =>
      simp only [run, List.foldl, step, List.length_cons, List.length_nil, List.getD_cons_zero,
        List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      simp
      omega
  · intro h
    obtain ⟨net, hlen, _, hs⟩ := h
    have hnil : net = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact absurd (hs [1, 0] rfl) (by decide)
