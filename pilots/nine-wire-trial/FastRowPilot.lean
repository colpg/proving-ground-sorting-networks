import Proofs.FastGatePilot
namespace SortingCapacityPilot.Checked
open Sections
def fasterRow (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) : Bool :=
  let r:=tab i
  match packets i with
  | .prune .. => rowOK tab packets i
  | .successor hint kids =>
    crossOK r.wires r.bitmap hint && fastCover r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i r.wires k.mask k.bound ref)
theorem fast_implies (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) (ok : fasterRow tab packets i=true) :
    rowOK tab packets i=true := by
  unfold fasterRow at ok;dsimp only at ok
  cases h : packets i with
  | prune pos anchor kids => simpa only [h] using ok
  | successor hint kids =>
    rw [h] at ok;simp only [Bool.and_eq_true] at ok
    simp only [rowOK,h,Bool.and_eq_true]
    exact ⟨⟨ok.1.1,cover_fast_sound _ _ _ _ ok.1.2⟩,ok.2⟩
theorem fast_sound (tab : Nat→Row) (packets : Nat→Packet) : Sound tab (fasterRow tab packets) :=
  fun i checked=>row_sound tab packets i (fast_implies tab packets i checked)
end SortingCapacityPilot.Checked
