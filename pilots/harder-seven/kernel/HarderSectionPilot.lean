import Proofs.HarderRootPilot

namespace SortingCapacityPilot
namespace Sections
structure Row where
  wires : Nat
  bound : Nat
  bitmap : Nat
def Claim (table : Nat → Row) (i : Nat) : Prop :=
  lowerBound (table i).wires (table i).bound (bitmapDomain (table i).wires (table i).bitmap)
def Prefix (table : Nat → Row) (stop : Nat) := ∀ i, i < stop → Claim table i
def sectionOK (rowOK : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun j => rowOK (start+j))
theorem emptyPrefix (table : Nat → Row) : Prefix table 0 := by intro i hi;omega
/-- The checker is obliged to establish this implication from the actual
    rules. A hash or a true bit with no soundness theorem does not supply it. -/
def Sound (table : Nat → Row) (rowOK : Nat → Bool) :=
  ∀ i, rowOK i=true → Prefix table i → Claim table i
theorem extend (table : Nat → Row) (rowOK : Nat → Bool) (sound : Sound table rowOK)
    (start count : Nat) (prior : Prefix table start) (checked : sectionOK rowOK start count=true) :
    Prefix table (start+count) := by
  have all := List.all_eq_true.mp checked
  intro i hi
  suffices h : ∀ j, j < start+count → Claim table j from h i hi
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro stop
    by_cases p : j<start
    · exact prior j p
    · have r : j-start∈List.range count := List.mem_range.mpr (by omega)
      have ok := all _ r
      have eqn : start+(j-start)=j := by omega
      change rowOK (start+(j-start))=true at ok
      rw [eqn] at ok
      exact sound j ok (fun k hk=>ih k hk (by omega))
theorem finish9 (table : Nat → Row) (last : Nat) (done : Prefix table (last+1))
    (w : (table last).wires=9) (b : (table last).bound=25) : Sorting.low_9.Statement := by
  have fact := done last (by omega)
  unfold Claim at fact;rw [w,b] at fact
  exact low9_of_bitmap _ fact
end Sections
end SortingCapacityPilot
