import Sorting.Statements

/-!
Three values take exactly three comparators.

Enough: the first two wires, the last two, and the first two again, checked on every list of three
natural numbers by `omega`.

Not fewer: a network in standard form on three wires uses only the comparators `(0, 1)`, `(0, 2)`
and `(1, 2)`, so a network of at most two of them is one of 13 lists. The kernel runs each of the
13 on the eight lists of zeros and ones and finds, for each, one that it leaves unsorted.
-/

namespace Sorting.Exact3Proof
open Sorting

/-- Every comparator in standard form on `n` wires. -/
def stdComps (n : Nat) : List Comparator :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

theorem mem_stdComps (n : Nat) (c : Comparator) (h1 : c.1 < c.2) (h2 : c.2 < n) : c ∈ stdComps n := by
  simp only [stdComps, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨c.2, h2, c.1, h1, rfl⟩

/-- Every list of at most `s` entries taken from `L`. -/
def netsOver (L : List Comparator) : Nat → List Network
  | 0 => [[]]
  | s + 1 => [] :: L.flatMap fun c => (netsOver L s).map (c :: ·)

theorem mem_netsOver (L : List Comparator) :
    ∀ (s : Nat) (net : Network), net.length ≤ s → (∀ c ∈ net, c ∈ L) → net ∈ netsOver L s
  | 0, net, hlen, _ => by
    have : net = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [netsOver, this]
  | s + 1, [], _, _ => by simp [netsOver]
  | s + 1, c :: net, hlen, hmem => by
    simp only [netsOver, List.mem_cons, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨c, hmem c (by simp), net, ?_, rfl⟩
    exact mem_netsOver L s net (by simp at hlen; omega) (fun d hd => hmem d (by simp [hd]))

/-- Every list of `n` zeros and ones. -/
def zeroOne : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (zeroOne n).flatMap fun v => [0 :: v, 1 :: v]

theorem length_of_mem_zeroOne : ∀ (n : Nat) (v : List Nat), v ∈ zeroOne n → v.length = n
  | 0, v, h => by simp [zeroOne] at h; simp [h]
  | n + 1, v, h => by
    simp only [zeroOne, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨w, hw, rfl | rfl⟩ := h <;> simp [length_of_mem_zeroOne n w hw]

/-- A lower bound from a finite check: every candidate network leaves some list of zeros and ones
unsorted. -/
theorem not_hasSorter (n s : Nat)
    (hcheck : ∀ net ∈ netsOver (stdComps n) s, ∃ v ∈ zeroOne n, ¬ (run net v).Pairwise (· ≤ ·)) :
    ¬ HasSorter n s := by
  intro h
  obtain ⟨net, hlen, hstd, hs⟩ := h
  have hmem := mem_netsOver (stdComps n) s net hlen
    (fun c hc => mem_stdComps n c (hstd c hc).1 (hstd c hc).2)
  obtain ⟨v, hv, hns⟩ := hcheck net hmem
  exact hns (hs v (length_of_mem_zeroOne n v hv))

end Sorting.Exact3Proof

open Sorting Sorting.Exact3Proof in
theorem Sorting.exact_3 : Sorting.exact_3.Statement := by
  refine ⟨⟨[(0, 1), (1, 2), (0, 1)], by decide, by decide, ?_⟩, ?_⟩
  · intro v hv
    match v, hv with
    | [a, b, c], _ =>
      simp only [run, List.foldl, step, List.length_cons, List.length_nil, List.getD_cons_zero,
        List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      simp
      omega
  · exact not_hasSorter 3 2 (by decide +kernel)
