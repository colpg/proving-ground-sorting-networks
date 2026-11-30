import Proofs.HarderChildPilot
namespace SortingCapacityPilot
open Sorting
def gateWord (n a b x : Nat) := packRow n (fun i=>
  if i=a then x.testBit a && x.testBit b else if i=b then x.testBit a || x.testBit b else x.testBit i)
theorem gate_bits (n a b x : Nat) (ha : a<n) (hb : b<n) :
    VV.fstep (a,b) (asRow n x)=asRow n (gateWord n a b x) := by
  funext i
  by_cases h : i<n
  · by_cases p : i=a <;> by_cases q : i=b <;>
      cases u : x.testBit a <;> cases v : x.testBit b <;>
      simp_all [VV.fstep,asRow_read,gateWord,pack_bit]
  · have p : i≠a := by omega
    have q : i≠b := by omega
    simp [VV.fstep,p,q,asRow_read,h]
def swapWord (n a b y : Nat) := packRow n (fun i=>
  if i=a then y.testBit b else if i=b then y.testBit a else y.testBit i)
def pre (n source a b y : Nat) := if source.testBit y then y else swapWord n a b y
def preOK (n source small a b : Nat) := (List.range (2^n)).all fun y=>
  let x:=pre n source a b y
  !small.testBit y || (decide (x<2^n) && source.testBit x && decide (gateWord n a b x=y))
theorem viaGate (n source small a b k : Nat) (ha : a<n) (hb : b<n) (ok : preOK n source small a b=true)
    (old : lowerBound n k (bitmapDomain n small)) :
    lowerBound n k (afterGate (bitmapDomain n source) (a,b)) := by
  apply lower_mono old
  rintro _ ⟨y,hy,my,rfl⟩
  have h:=List.all_eq_true.mp ok y (List.mem_range.mpr hy)
  simp only [my,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  let x:=pre n source a b y
  refine ⟨asRow n x,⟨x,h.1.1,h.1.2,rfl⟩,?_⟩
  exact (gate_bits n a b x ha hb).trans (congrArg (asRow n) h.2)
def dirBit (n source a b : Nat) := (List.range (2^n)).any fun x=>source.testBit x && !x.testBit a && x.testBit b
theorem dirBit_of (n source a b : Nat) (ha : a<n) (hb : b<n) (h : direction (bitmapDomain n source) a b) :
    dirBit n source a b=true := by
  obtain ⟨_,⟨x,hx,mx,rfl⟩,lt⟩:=h
  change asRow n x a<asRow n x b at lt
  apply List.any_eq_true.mpr;refine ⟨x,List.mem_range.mpr hx,?_⟩
  cases u : x.testBit a <;> cases v : x.testBit b <;> simp_all [asRow_read]
structure GateChild where
  a : Nat
  b : Nat
  mask : Nat
  bound : Nat
def coverOK (n source bound : Nat) (kids : List GateChild) := (List.range n).all fun a=>(List.range n).all fun b=>
  if a<b ∧ dirBit n source a b=true ∧ dirBit n source b a=true then
    kids.any (fun k=>decide (k.a=a ∧ k.b=b ∧ bound≤k.bound+1) && preOK n source k.mask a b) else true
theorem successor_checked (n source bound : Nat) (hint : CrossHint) (cross : crossOK n source hint=true)
    (kids : List GateChild) (cover : coverOK n source bound kids=true)
    (valid : ∀ k∈kids,lowerBound n k.bound (bitmapDomain n k.mask)) :
    lowerBound n bound (bitmapDomain n source) := by
  apply successor_rule n bound _ (crossing_sound n source _ cross)
  intro c lt hi ab ba
  have ha : c.1<n := by omega
  have h:=List.all_eq_true.mp (List.all_eq_true.mp cover c.1 (List.mem_range.mpr ha)) c.2 (List.mem_range.mpr hi)
  rw [if_pos ⟨lt,dirBit_of _ _ _ _ ha hi ab,dirBit_of _ _ _ _ hi ha ba⟩] at h
  obtain ⟨k,mem,ok⟩:=List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨k.bound,ok.1.2.2,viaGate n source k.mask c.1 c.2 k.bound ha hi ok.2 (valid k mem)⟩
end SortingCapacityPilot
