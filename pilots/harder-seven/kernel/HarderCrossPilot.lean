import Proofs.HarderFirstRecord

namespace SortingCapacityPilot
structure CrossHint where
  u : Nat
  v : Nat
  i : Nat
  j : Nat
def crossOK (n bitmap : Nat) (h : CrossHint) : Bool :=
  decide (h.u < 2^n ∧ h.v < 2^n ∧ h.i < n ∧ h.j < n) &&
  bitmap.testBit h.u && bitmap.testBit h.v &&
  h.u.testBit h.i && !h.v.testBit h.i && h.v.testBit h.j && !h.u.testBit h.j
theorem rowDigit (n x i : Nat) (hi : i<n) : asRow n x i=(x/2^i)%2 := by
  simp [asRow,bitList,List.getD_eq_getElem?_getD,hi]
theorem crossing_sound (n bitmap : Nat) (h : CrossHint) (ok : crossOK n bitmap h=true) :
    incomparablePair (bitmapDomain n bitmap) := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',and_assoc] at ok
  obtain ⟨hu,hv,hi,hj,mu,mv,ui,vi,vj,uj⟩:=ok
  refine ⟨asRow n h.u,⟨h.u,hu,mu,rfl⟩,asRow n h.v,⟨h.v,hv,mv,rfl⟩,?_⟩
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,decide_eq_false_iff_not] at ui vi vj uj
  intro ordered; rcases ordered with le|ge
  · have q:=le h.i;rw [rowDigit _ _ _ hi,rowDigit _ _ _ hi] at q;omega
  · have q:=ge h.j;rw [rowDigit _ _ _ hj,rowDigit _ _ _ hj] at q;omega
def trivialFloor (n bitmap : Nat) (h : CrossHint) := if crossOK n bitmap h then 1 else 0
theorem trivialFloor_sound (n bitmap : Nat) (h : CrossHint) :
    lowerBound n (trivialFloor n bitmap h) (bitmapDomain n bitmap) := by
  unfold trivialFloor;split
  next ok => exact trivial_witness n _ (crossing_sound n bitmap h ok)
  next => intro _ _ _;exact Nat.zero_le _
end SortingCapacityPilot
