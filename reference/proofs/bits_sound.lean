import Sorting.Statements
import Proofs.zero_one
open Sorting

namespace Sorting.Bits

/-- The value that bit `k` of a table entry stands for. -/
def bit (k a : Nat) : Nat := if a.testBit k then 1 else 0

theorem bit_and (k a b : Nat) : bit k (a &&& b) = min (bit k a) (bit k b) := by
  unfold bit
  rw [Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem bit_or (k a b : Nat) : bit k (a ||| b) = max (bit k a) (bit k b) := by
  unfold bit
  rw [Nat.testBit_or]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem bit_le (k a b : Nat) (h : a &&& b = a) : bit k a ≤ bit k b := by
  have e : (a.testBit k && b.testBit k) = a.testBit k := by rw [← Nat.testBit_and, h]
  unfold bit
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

theorem getD_map (f : Nat → Nat) (v : List Nat) (i : Nat) (h : i < v.length) :
    (v.map f).getD i 0 = f (v.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- One comparator on the tables is one comparator on the values, at every input. -/
theorem step_bits (k : Nat) (c : Comparator) (w : List Nat) :
    (stepBits c w).map (bit k) = step c (w.map (bit k)) := by
  unfold stepBits step
  simp only [List.length_map]
  split
  · rename_i h
    rw [List.map_set, List.map_set, getD_map _ w c.1 h.1, getD_map _ w c.2 h.2, bit_and, bit_or]
  · rfl

/-- The network on the tables is the network on the values, at every input. -/
theorem run_bits (k : Nat) (net : Network) (w : List Nat) :
    (net.foldl (fun w c => stepBits c w) w).map (bit k) = run net (w.map (bit k)) := by
  unfold run
  induction net generalizing w with
  | nil => rfl
  | cons c rest ih => simp only [List.foldl_cons]; rw [ih, step_bits]

/-- If the last check of the test passes, the values are sorted at every input. -/
theorem sorted_of_sortedBits (k : Nat) : ∀ w : List Nat, sortedBits w = true → (w.map (bit k)).Pairwise (· ≤ ·)
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: rest, h => by
    simp only [sortedBits, Bool.and_eq_true, beq_iff_eq] at h
    have ih := sorted_of_sortedBits k (b :: rest) h.2
    have hab := bit_le k a b h.1
    simp only [List.map_cons, List.pairwise_cons] at ih ⊢
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact Nat.le_trans hab (ih.1 x hx)

/-- Every entry of `tables n` has `2 ^ n` bits. -/
theorem tables_lt : ∀ (n : Nat), ∀ w ∈ tables n, w < 2 ^ 2 ^ n
  | 0, w, h => by simp [tables] at h
  | n + 1, w, h => by
    have ih := tables_lt n
    have two : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    have pos : 0 < 2 ^ 2 ^ n := Nat.pow_pos (by decide)
    simp only [tables, List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨u, hu, rfl⟩ | rfl
    · have hu' := ih u hu
      apply Nat.or_lt_two_pow
      · rw [two]; exact Nat.lt_of_lt_of_le hu' (Nat.le_mul_of_pos_right _ pos)
      · rw [Nat.shiftLeft_eq, two]; exact Nat.mul_lt_mul_of_pos_right hu' pos
    · rw [Nat.shiftLeft_eq, two]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt pos (by decide)) pos

/-- Every list of `n` zeros and ones is the column of `tables n` at some input `k`. -/
theorem tables_col : ∀ (n : Nat) (v : List Nat), v.length = n → (∀ x ∈ v, x ≤ 1) →
    ∃ k, k < 2 ^ n ∧ (tables n).map (bit k) = v
  | 0, v, hv, _ => ⟨0, by decide, by simp [tables, List.length_eq_zero_iff.mp hv]⟩
  | n + 1, v, hv, h01 => by
    have hne : v ≠ [] := by intro e; rw [e] at hv; simp at hv
    obtain ⟨u, x, rfl⟩ : ∃ u x, v = u ++ [x] :=
      ⟨v.dropLast, v.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hu : u.length = n := by simpa using hv
    have hx : x ≤ 1 := h01 x (by simp)
    obtain ⟨k', hk', hcol⟩ := tables_col n u hu (fun y hy => h01 y (by simp [hy]))
    have hlt := tables_lt n
    refine ⟨k' + x * 2 ^ n, ?_, ?_⟩
    · rw [Nat.pow_succ]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with e | e <;> rw [e] <;> omega
    · show List.map (bit (k' + x * 2 ^ n)) (tables (n + 1)) = u ++ [x]
      simp only [tables, List.map_append, List.map_map, List.map_cons, List.map_nil]
      congr 1
      · rw [← hcol]
        apply List.map_congr_left
        intro w hw
        have hw' := hlt w hw
        show bit _ (w ||| (w <<< 2 ^ n)) = bit k' w
        unfold bit
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with e | e
        · rw [e, Nat.zero_mul, Nat.add_zero]
          have hnot : ¬ (2 ^ n ≤ k') := by omega
          simp [hnot]
        · rw [e, Nat.one_mul]
          have hbig : w.testBit (k' + 2 ^ n) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw' (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hbig]
      · congr 1
        show bit _ ((2 ^ 2 ^ n - 1) <<< 2 ^ n) = x
        unfold bit
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with e | e
        · rw [e, Nat.zero_mul, Nat.add_zero]
          have hnot : ¬ (2 ^ n ≤ k') := by omega
          simp [hnot]
        · rw [e, Nat.one_mul]
          simp [hk']

end Sorting.Bits

open Sorting.Bits in
theorem Sorting.bits_sound : Sorting.bits_sound.Statement := by
  intro n net h
  apply Sorting.zero_one n net
  intro v hv h01
  obtain ⟨k, _, hk⟩ := tables_col n v hv h01
  rw [← hk, ← run_bits]
  exact sorted_of_sortedBits k _ h
