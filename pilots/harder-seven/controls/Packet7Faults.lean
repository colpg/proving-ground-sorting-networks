import Proofs.Packet7Table
namespace SortingCapacityPilot.Packet7
open Sections Checked
set_option maxHeartbeats 0
-- These run the *row checker*, not an external hash test.
def atOne (r : Ref) : Nat → Packet := fun _=>
  .prune true 0 [(⟨0,255,3⟩,r),(⟨3,171,1⟩,.trivial ⟨3,5,1,2⟩)]
example : rowOK tbl (atOne (.earlier 0 0 false)) 1=true := by decide +kernel
example : rowOK tbl (atOne (.earlier 1 0 false)) 1=false := by decide +kernel
example : rowOK tbl (atOne (.earlier 0 6 false)) 1=false := by decide +kernel
def raised (i : Nat) : Row := if i=0 then {tbl i with bound:=4} else tbl i
example : rowOK raised pkt 0=false := by decide +kernel
def broken (i : Nat) : Row := if i=0 then {tbl i with bitmap:=0} else tbl i
example : rowOK broken pkt 0=false := by decide +kernel
def noComparators : Nat→Packet := fun _=>.successor ⟨0,0,0,0⟩ []
example : rowOK tbl noComparators 13=false := by decide +kernel
-- Keep the *genuine* incomparability hint; missing children are still rejected.
def missing (i : Nat) : Packet := match pkt i with
  | .successor hint _ => .successor hint []
  | p => p
example : rowOK tbl missing 13=false := by decide +kernel
end SortingCapacityPilot.Packet7
