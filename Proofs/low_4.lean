import Sorting.Statements
open Sorting
namespace SmallSortingLower

def pairs (n : Nat) := (List.range n).flatMap fun b => (List.range b).map fun a => (a,b)

def networks (n : Nat) : Nat → List Network
  | 0 => [[]]
  | k + 1 => [] :: ((pairs n).flatMap fun p => (networks n k).map (p :: ·))

theorem covers {n : Nat} : ∀ k (cs : Network), cs.length ≤ k →
    (∀ p ∈ cs, p.1 < p.2 ∧ p.2 < n) → cs ∈ networks n k := by
  intro k
  induction k with
  | zero =>
    intro cs short _
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, networks]
  | succ k ih =>
    intro cs short good
    cases cs with
    | nil => simp [networks]
    | cons p rest =>
      obtain ⟨a,b⟩ := p
      obtain ⟨ab,bn⟩ := good (a,b) (by simp)
      have mem : (a,b) ∈ pairs n := List.mem_flatMap.mpr
        ⟨b, List.mem_range.mpr bn, List.mem_map.mpr ⟨a,List.mem_range.mpr ab,rfl⟩⟩
      have sub := ih rest (by simpa using short) (fun q h => good q (List.mem_cons_of_mem _ h))
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨(a,b),mem,List.mem_map.mpr ⟨rest,sub,rfl⟩⟩)

def row (n k : Nat) := (List.range n).map fun i => (k.testBit i).toNat

def fails (n : Nat) (cs : Network) :=
  (List.range (2^n)).any fun k => !decide ((Sorting.run cs (row n k)).Pairwise (· ≤ ·))

theorem exclude (n k : Nat) (checked : (networks n k).all (fails n) = true) : ¬ HasSorter n k := by
  rintro ⟨cs,short,good,sorts⟩
  have bad := List.all_eq_true.mp checked cs (covers _ cs short good)
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp bad
  have ok := sorts (row n i) (by simp [row])
  simp [ok] at hi
end SmallSortingLower

theorem Sorting.low_4 : Sorting.low_4.Statement :=
  SmallSortingLower.exclude 4 4 (by decide +kernel)
