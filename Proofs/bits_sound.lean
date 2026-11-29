import Sorting.Statements
import Proofs.zero_one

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
