import Proofs.HarderPrunePacket
import Proofs.HarderSectionPilot

namespace SortingCapacityPilot
namespace Checked
open Sections
inductive Ref where
  | trivial : CrossHint → Ref
  | earlier : Nat → Nat → Bool → Ref
def witnessOK (tab : Nat→Row) (i w mask b : Nat) : Ref→Bool
  | .trivial hint => decide (b≤trivialFloor w mask hint)
  | .earlier j rank flip =>
      decide (j<i ∧ (tab j).wires=w ∧ b≤(tab j).bound) && rankOK w (tab j).bitmap mask rank flip
theorem weaker {w b c : Nat} {E : Domain} (le : b≤c) (old : lowerBound w c E) : lowerBound w b E :=
  fun net std works=>Nat.le_trans le (old net std works)
theorem witness_sound (tab : Nat→Row) (i w mask b : Nat) (r : Ref)
    (prior : Prefix tab i) (ok : witnessOK tab i w mask b r=true) : lowerBound w b (bitmapDomain w mask) := by
  cases r with
  | trivial hint => exact weaker (of_decide_eq_true ok) (trivialFloor_sound _ _ _)
  | earlier j rank flip =>
    simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨past,sw,le⟩,mapped⟩:=ok
    have f:=prior j past;unfold Claim at f;rw [sw] at f
    exact weaker le (rankOK_sound _ _ _ _ _ _ mapped f)
inductive Packet where
  | prune : Bool → Nat → List (PruneKid × Ref) → Packet
  | successor : CrossHint → List (GateChild × Ref) → Packet
def rowOK (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) : Bool :=
  let r:=tab i
  match packets i with
  | .prune pos anchor kids =>
    let n:=r.wires-1
    decide (r.wires=n+1) && pruneOK n r.bitmap r.bound anchor pos (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i n k.mask k.bound ref)
  | .successor hint kids =>
    crossOK r.wires r.bitmap hint && coverOK r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i r.wires k.mask k.bound ref)
theorem row_sound (tab : Nat→Row) (packets : Nat→Packet) : Sound tab (rowOK tab packets) := by
  intro i checked prior;unfold Claim
  unfold rowOK at checked;dsimp only at checked
  cases eq : packets i with
  | prune pos anchor kids =>
    rw [eq] at checked
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨width,check⟩,refs⟩:=checked
    have answer:=prune_checked ((tab i).wires-1) (tab i).bitmap (tab i).bound anchor pos (kids.map Prod.fst)
      check (by
        intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
        exact witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem))
    rw [←width] at answer;exact answer
  | successor hint kids =>
    rw [eq] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨cross,cover⟩,refs⟩:=checked
    apply successor_checked _ _ _ hint cross (kids.map Prod.fst) cover
    intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
    exact witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem)
/-- The only per-section obligation is a successful executable Boolean check.
    No independent section may manufacture its starting prefix. -/
theorem checked_section (tab : Nat→Row) (packets : Nat→Packet) (start count : Nat)
    (prior : Prefix tab start) (passed : sectionOK (rowOK tab packets) start count=true) :
    Prefix tab (start+count) := extend tab _ (row_sound tab packets) start count prior passed
end Checked
end SortingCapacityPilot
