import Sorting.Statements
open Sorting

namespace Sorting.ZeroOne

/-- A map that keeps order commutes with `min`. -/
theorem map_min (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) :
    f (min a b) = min (f a) (f b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (hf a b h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (hf b a h)]

/-- A map that keeps order commutes with `max`. -/
theorem map_max (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) :
    f (max a b) = max (f a) (f b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (hf a b h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (hf b a h)]

theorem getD_map (f : Nat → Nat) (v : List Nat) (i : Nat) (h : i < v.length) :
    (v.map f).getD i 0 = f (v.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A map that keeps order commutes with a comparator. -/
theorem step_map (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (c : Comparator) (v : List Nat) :
    step c (v.map f) = (step c v).map f := by
  unfold step
  simp only [List.length_map]
  split
  · rename_i h
    rw [List.map_set, List.map_set, getD_map f v c.1 h.1, getD_map f v c.2 h.2, map_min f hf, map_max f hf]
  · rfl

/-- A map that keeps order commutes with a network. -/
theorem run_map (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (net : Network) (v : List Nat) :
    run net (v.map f) = (run net v).map f := by
  unfold run
  induction net generalizing v with
  | nil => rfl
  | cons c rest ih => simp only [List.foldl_cons]; rw [step_map f hf, ih]

end Sorting.ZeroOne

open Sorting.ZeroOne in
theorem Sorting.zero_one : Sorting.zero_one.Statement := by
  intro n net h v hv
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  apply Nat.le_of_not_lt
  intro hlt
  -- Replace every value by 1 if it is at least the larger of the two outputs, and by 0 otherwise.
  have hf : ∀ a b : Nat, a ≤ b →
      (fun x => if (run net v)[i] ≤ x then 1 else 0) a ≤ (fun x => if (run net v)[i] ≤ x then 1 else 0) b := by
    intro a b hab
    show (if (run net v)[i] ≤ a then 1 else 0) ≤ (if (run net v)[i] ≤ b then 1 else 0)
    split <;> split <;> omega
  have h01 := h (v.map fun x => if (run net v)[i] ≤ x then 1 else 0) (by simp [hv]) (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    split <;> omega)
  rw [run_map _ hf, List.pairwise_iff_getElem] at h01
  have key := h01 i j (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_map] at key
  split at key <;> split at key <;> omega
