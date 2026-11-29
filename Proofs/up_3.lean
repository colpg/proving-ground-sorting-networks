import Sorting.Statements
-- The zero-one principle and bit checks are Reticuli’s results on The Colony Proving Ground.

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

open Sorting

private def digit (k w : Nat) := (w.testBit k).toNat

private theorem noHigh (n : Nat) : ∀ w ∈ tables n, ∀ k, 2^n ≤ k → w.testBit k = false := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    intro w hw k hk
    rw [Nat.pow_succ] at hk
    simp only [tables, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨a, ha, rfl⟩ | rfl
    · simp [Nat.testBit_or, Nat.testBit_shiftLeft, ih a ha k (by omega),
        ih a ha (k-2^n) (by omega)]
    · simp [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show ¬k-2^n < 2^n by omega]

private theorem columns (xs : List Nat) (binary : ∀ x ∈ xs, x ≤ 1) :
    ∃ k < 2^xs.length, (tables xs.length).map (digit k) = xs.reverse := by
  induction xs with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons x xs ih =>
    obtain ⟨k,hk,hr⟩ := ih (fun x h => binary x (List.mem_cons_of_mem _ h))
    let m := 2^xs.length
    have hk' : k < m := hk
    have hx := binary x (List.mem_cons_self ..)
    rcases (show x=0 ∨ x=1 by omega) with rfl | rfl
    · refine ⟨k, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      simp only [List.length_cons, tables, List.map_append, List.map_map, List.map_cons, List.map_nil, List.reverse_cons]
      rw [← hr]
      congr 1
      · apply List.map_congr_left
        intro a _
        simp [digit, Nat.testBit_shiftLeft, Nat.not_le.mpr hk]
      · simp [digit, Nat.testBit_shiftLeft, Nat.not_le.mpr hk]
    · refine ⟨m+k, by simp only [List.length_cons,Nat.pow_succ]; dsimp [m]; omega, ?_⟩
      simp only [List.length_cons, tables, List.map_append, List.map_map, List.map_cons, List.map_nil, List.reverse_cons]
      rw [← hr]
      congr 1
      · apply List.map_congr_left
        intro a ha
        have hz := noHigh xs.length a ha (m+k) (by dsimp [m]; omega)
        simp [digit, m, hz, Nat.testBit_shiftLeft]
      · simp [digit, m, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hk]

private theorem stepColumn (k : Nat) (c : Comparator) (ws : List Nat) :
    (stepBits c ws).map (digit k) = step c (ws.map (digit k)) := by
  have read (i : Nat) (hi : i < ws.length) :
      (ws.map (digit k)).getD i 0 = digit k (ws.getD i 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have lo (x y : Nat) : digit k (x &&& y) = min (digit k x) (digit k y) := by
    simp only [digit, Nat.testBit_and]; cases x.testBit k <;> cases y.testBit k <;> rfl
  have hi (x y : Nat) : digit k (x ||| y) = max (digit k x) (digit k y) := by
    simp only [digit, Nat.testBit_or]; cases x.testBit k <;> cases y.testBit k <;> rfl
  by_cases h : c.1 < ws.length ∧ c.2 < ws.length
  · simp only [stepBits, step, List.length_map, ite_eq_left h, List.map_set, read _ h.1, read _ h.2, lo, hi]
  · simp [stepBits, step, h]

private theorem runColumn (k : Nat) (net : Network) (ws : List Nat) :
    (net.foldl (fun w c => stepBits c w) ws).map (digit k) = run net (ws.map (digit k)) := by
  induction net generalizing ws with
  | nil => rfl
  | cons c net ih => exact (ih (stepBits c ws)).trans (congrArg (run net) (stepColumn k c ws))

private theorem sortedColumn (k : Nat) (ws : List Nat) :
    sortedBits ws = true → (ws.map (digit k)).Pairwise (· ≤ ·) := by
  match ws with
  | [] => simp
  | [a] => simp
  | a :: b :: bs =>
    intro h
    obtain ⟨hab, ht⟩ := Bool.and_eq_true_iff.mp h
    have heq : a &&& b = a := eq_of_beq hab
    have hb := congrArg (fun w : Nat => w.testBit k) heq
    have hle : digit k a ≤ digit k b := by
      simp only [Nat.testBit_and] at hb
      cases ha : a.testBit k <;> cases hbb : b.testBit k <;> simp_all [digit]
    have tail := sortedColumn k (b::bs) ht
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hle
    · exact Nat.le_trans hle ((List.pairwise_cons.mp tail).1 y hy)

theorem Sorting.bits_sound : Sorting.bits_sound.Statement := by
  intro n net h
  apply zero_one n net
  intro v hv hbin
  obtain ⟨k, _, heq⟩ := columns v.reverse (by simpa using hbin)
  simp only [List.length_reverse, List.reverse_reverse, hv] at heq
  have hs := sortedColumn k _ h
  rw [runColumn, heq] at hs
  exact hs

/- Wiring from Bert Dobbelaere's SorterHunter collection (a known network, not a new record).
   Source: https://github.com/bertdobbelaere/SorterHunter/blob/3d8b3454bad15062f4b0030052f12d6550f8d89d/Networks/Sorters/Sort_3_3_3.json
   The following notice applies to the wiring data:

MIT License

Copyright (c) 2017 bertdobbelaere

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
open Sorting

theorem Sorting.up_3 : Sorting.up_3.Statement := by
  let cs : Network := [(0, 2), (0, 1), (1, 2)]
  refine ⟨cs, by decide, ?_, bits_sound 3 cs (by decide +kernel)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 3)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)
