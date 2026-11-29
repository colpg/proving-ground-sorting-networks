import Sorting.Statements

/-!
The zero-one principle, by the threshold argument.

A monotone map applied to every wire commutes with each comparator, and so with the whole network.
If two outputs come out in the wrong order, the map that sends every value at least the larger of
them to 1 and every other value to 0 sends the input to a list of zeros and ones whose output is
also in the wrong order at the same two wires.
-/

namespace Sorting.ZeroOneProof
open Sorting

theorem getD_map_of_lt (f : Nat → Nat) (v : List Nat) (i : Nat) (h : i < v.length) :
    (v.map f).getD i 0 = f (v.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem min_of_mono (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) :
    min (f a) (f b) = f (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h, Nat.min_eq_left (hf a b h)]
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.min_eq_right h', Nat.min_eq_right (hf b a h')]

theorem max_of_mono (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) :
    max (f a) (f b) = f (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (hf a b h)]
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.max_eq_left h', Nat.max_eq_left (hf b a h')]

theorem step_map (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (c : Comparator) (v : List Nat) :
    step c (v.map f) = (step c v).map f := by
  unfold step
  simp only [List.length_map]
  split
  · rename_i h
    rw [getD_map_of_lt f v c.1 h.1, getD_map_of_lt f v c.2 h.2, min_of_mono f hf, max_of_mono f hf,
      ← List.map_set, ← List.map_set]
  · rfl

theorem run_map (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (net : Network) :
    ∀ v : List Nat, run net (v.map f) = (run net v).map f := by
  induction net with
  | nil => intro v; rfl
  | cons c net ih =>
    intro v
    show run net (step c (v.map f)) = (run net (step c v)).map f
    rw [step_map f hf, ih]

end Sorting.ZeroOneProof

open Sorting Sorting.ZeroOneProof in
theorem Sorting.zero_one : Sorting.zero_one.Statement := by
  intro n net h v hv
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  refine Nat.not_lt.mp ?_
  intro hlt
  let a := (run net v)[i]
  let f : Nat → Nat := fun x => if a ≤ x then 1 else 0
  have hf : ∀ x y, x ≤ y → f x ≤ f y := by
    intro x y hxy
    simp only [f]
    split <;> split <;> omega
  have h01 := h (v.map f) (by simp [hv]) (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    simp only [f]
    split <;> omega)
  rw [run_map f hf, List.pairwise_iff_getElem] at h01
  have hi' : i < ((run net v).map f).length := by simp [hi]
  have hj' : j < ((run net v).map f).length := by simp [hj]
  have hle := h01 i j hi' hj' hij
  simp only [List.getElem_map] at hle
  have h1 : f (run net v)[i] = 1 := by simp [f, a]
  have h0 : f (run net v)[j] = 0 := by
    simp only [f]
    split
    · rename_i hge; exact absurd hge (Nat.not_le.mpr hlt)
    · rfl
  omega
