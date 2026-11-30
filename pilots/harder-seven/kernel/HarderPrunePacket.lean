import Proofs.HarderGatePilot
namespace SortingCapacityPilot
structure PruneKid where
  slot : Nat
  mask : Nat
  bound : Nat
def boundAt (kids : List PruneKid) (i : Nat) :=
  ((kids.find? (fun e=>e.slot==i)).map PruneKid.bound).getD 0
def phys (n : Nat) (positive : Bool) (i : Nat) := if positive then i else mirror (n+1) i
def pruneOK (n source b anchor : Nat) (positive : Bool) (kids : List PruneKid) :=
  let s:=kids.map PruneKid.slot
  decide (s.Nodup ∧ anchor∈s ∧ 2^b<2*(s.map (fun i=>2^(boundAt kids i))).sum) &&
  kids.all (fun e=>let j:=phys n positive e.slot
    decide (e.slot≤n ∧ boundAt kids e.slot=e.bound) &&
    extremeOK (n+1) source j positive && childOK n source e.mask j positive)
theorem prune_checked (n source b anchor : Nat) (positive : Bool) (kids : List PruneKid)
    (ok : pruneOK n source b anchor positive kids=true)
    (valid : ∀ e∈kids,lowerBound n e.bound (bitmapDomain n e.mask)) :
    lowerBound (n+1) b (bitmapDomain (n+1) source) := by
  simp only [pruneOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨nodup,anc,power⟩,all⟩:=ok
  have each e (mem : e∈kids) := List.all_eq_true.mp all e mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at each
  have lim : ∀ i∈kids.map PruneKid.slot,i≤n := by
    intro i hi;obtain ⟨e,mem,rfl⟩:=List.mem_map.mp hi;exact (each e mem).1.1.1
  cases positive with
  | true =>
    apply positive_huffman_rule n _ _ nodup _ anc lim _ _ _ b power
    · intro i hi;obtain ⟨e,mem,rfl⟩:=List.mem_map.mp hi
      exact hot_checked _ _ _ (Nat.lt_succ_of_le (each e mem).1.1.1) (each e mem).1.2
    · intro i hi;obtain ⟨e,mem,rfl⟩:=List.mem_map.mp hi
      rw [(each e mem).1.1.2]
      exact high_child_checked _ _ _ _ _ (each e mem).1.1.1 (each e mem).2 (valid e mem)
  | false =>
    apply negative_huffman_rule n _ (bitmap_canonical _ _) _ nodup _ anc lim _ _ _ b power
    · intro i hi;obtain ⟨e,mem,rfl⟩:=List.mem_map.mp hi
      exact cold_checked _ _ _ (each e mem).1.2
    · intro i hi;obtain ⟨e,mem,rfl⟩:=List.mem_map.mp hi
      rw [(each e mem).1.1.2]
      have h:mirror (n+1) e.slot≤n := by unfold mirror;omega
      exact low_child_checked _ _ _ _ _ h (each e mem).2 (valid e mem)
end SortingCapacityPilot
