import Sorting.Statements
open Sorting

namespace Sorting.Small3

/-- All comparators in standard form on `n` wires. -/
def comps (n : Nat) : List Comparator :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

/-- All networks of exactly `s` comparators in standard form on `n` wires. -/
def nets (n : Nat) : Nat → List Network
  | 0 => [[]]
  | s + 1 => (nets n s).flatMap fun net => (comps n).map fun c => c :: net

/-- All lists of `n` zeros and ones. -/
def inputs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (inputs n).flatMap fun v => [0 :: v, 1 :: v]

/-- Never decreasing, as a computation. -/
def sortedB : List Nat → Bool
  | a :: b :: rest => decide (a ≤ b) && sortedB (b :: rest)
  | _ => true

/-- The network leaves some list of zeros and ones unsorted. -/
def fails (n : Nat) (net : Network) : Bool := (inputs n).any fun v => !sortedB (run net v)

theorem mem_comps {n : Nat} {c : Comparator} (h : c.1 < c.2 ∧ c.2 < n) : c ∈ comps n := by
  simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨c.2, h.2, c.1, h.1, rfl⟩

theorem mem_nets {n : Nat} : ∀ net : Network, (∀ c ∈ net, c.1 < c.2 ∧ c.2 < n) → net ∈ nets n net.length
  | [], _ => by simp [nets]
  | c :: rest, h => by
    simp only [List.length_cons, nets, List.mem_flatMap, List.mem_map]
    exact ⟨rest, mem_nets rest (fun d hd => h d (List.mem_cons_of_mem _ hd)), c,
      mem_comps (h c (List.mem_cons_self ..)), rfl⟩

theorem length_inputs : ∀ (n : Nat), ∀ v ∈ inputs n, v.length = n
  | 0, v, h => by simp [inputs] at h; simp [h]
  | n + 1, v, h => by
    simp only [inputs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨u, hu, rfl | rfl⟩ := h <;> simp [length_inputs n u hu]

theorem sortedB_of_pairwise : ∀ v : List Nat, v.Pairwise (· ≤ ·) → sortedB v = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [List.pairwise_cons] at h
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1 b (List.mem_cons_self ..), sortedB_of_pairwise (b :: rest) (List.pairwise_cons.mpr h.2)⟩

/-- A network that fails the computation does not sort. -/
theorem not_sorts_of_fails {n : Nat} {net : Network} (h : fails n net = true) : ¬ Sorts n net := by
  intro hs
  simp only [fails, List.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨v, hv, hbad⟩ := h
  have := sortedB_of_pairwise _ (hs v (length_inputs n v hv))
  rw [this] at hbad
  exact Bool.noConfusion hbad

/-- If every network of at most `s` comparators fails, there is no sorter of that size. -/
theorem no_sorter {n s : Nat}
    (h : ((List.range (s + 1)).all fun k => (nets n k).all fun net => fails n net) = true) : ¬ HasSorter n s := by
  rintro ⟨net, hl, hr, hs⟩
  simp only [List.all_eq_true, List.mem_range] at h
  exact not_sorts_of_fails (h net.length (Nat.lt_succ_of_le hl) net (mem_nets net hr)) hs

end Sorting.Small3

theorem Sorting.low_3 : Sorting.low_3.Statement :=
  Sorting.Small3.no_sorter (by decide +kernel)
