import Proofs.HarderCheckedRow
namespace SortingCapacityPilot
def fastSwap (a b y : Nat) :=
  if y.testBit a == y.testBit b then y else y ^^^ ((2^a) ||| (2^b))
def fastGate (a b x : Nat) :=
  if x.testBit a && !x.testBit b then x ^^^ ((2^a) ||| (2^b)) else x
theorem beyond {n x i : Nat} (h : x<2^n) (hi : ¬i<n) : x.testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
theorem swap_agrees (n a b x : Nat) (ha : a<n) (hb : b<n) (hx : x<2^n) :
    swapWord n a b x=fastSwap a b x := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi : i<n
  · have ea : (a=i) ↔ (i=a) := eq_comm
    have eb : (b=i) ↔ (i=b) := eq_comm
    simp only [swapWord,pack_bit,hi,decide_true,Bool.true_and]
    by_cases pa : i=a <;> by_cases pb : i=b <;> cases ua : x.testBit a <;> cases ub : x.testBit b <;>
      (simp only [fastSwap,ua,ub] <;> try simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,ea,eb]) <;>
      simp_all [Ne.symm]
  · have na : a≠i := by omega
    have nb : b≠i := by omega
    cases ua : x.testBit a <;> cases ub : x.testBit b <;>
      simp [swapWord,pack_bit,hi,fastSwap,ua,ub,Nat.testBit_two_pow,beyond hx hi,na,nb]
theorem gate_agrees (n a b x : Nat) (ha : a<n) (hb : b<n) (hx : x<2^n) :
    gateWord n a b x=fastGate a b x := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi : i<n
  · have ea : (a=i) ↔ (i=a) := eq_comm
    have eb : (b=i) ↔ (i=b) := eq_comm
    simp only [gateWord,pack_bit,hi,decide_true,Bool.true_and]
    by_cases pa : i=a <;> by_cases pb : i=b <;> cases ua : x.testBit a <;> cases ub : x.testBit b <;>
      (simp only [fastGate,ua,ub] <;> try simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,ea,eb]) <;>
      simp_all [Ne.symm]
  · have na : a≠i := by omega
    have nb : b≠i := by omega
    cases ua : x.testBit a <;> cases ub : x.testBit b <;>
      simp [gateWord,pack_bit,hi,fastGate,ua,ub,Nat.testBit_two_pow,beyond hx hi,na,nb]
def fastPreOK (n source small a b : Nat) := (List.range (2^n)).all fun y=>
  let x:=if source.testBit y then y else fastSwap a b y
  !small.testBit y || (decide (x<2^n) && source.testBit x && decide (fastGate a b x=y))
theorem pre_fast_sound (n source small a b : Nat) (ha : a<n) (hb : b<n)
    (ok : fastPreOK n source small a b=true) : preOK n source small a b=true := by
  apply List.all_eq_true.mpr;intro y hy
  have bound:=List.mem_range.mp hy
  have h:=List.all_eq_true.mp ok y hy
  by_cases contained : small.testBit y=true
  · simp only [contained,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    let x:=if source.testBit y then y else fastSwap a b y
    have same : pre n source a b y=x := by simp only [pre,x,swap_agrees n a b y ha hb bound]
    rw [same];exact ⟨h.1,(gate_agrees n a b x ha hb h.1.1).trans h.2⟩
  · simp_all
def fastCover (n source bound : Nat) (kids : List GateChild) := (List.range n).all fun a=>(List.range n).all fun b=>
  if a<b ∧ dirBit n source a b=true ∧ dirBit n source b a=true then
    kids.any (fun k=>decide (k.a=a ∧ k.b=b ∧ bound≤k.bound+1) && fastPreOK n source k.mask a b) else true
theorem cover_fast_sound (n source b : Nat) (kids : List GateChild) (ok : fastCover n source b kids=true) :
    coverOK n source b kids=true := by
  apply List.all_eq_true.mpr;intro i hi;apply List.all_eq_true.mpr;intro j hj
  have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  split <;> rename_i cond
  · rw [if_pos cond] at h
    obtain ⟨k,hk,yes⟩:=List.any_eq_true.mp h
    apply List.any_eq_true.mpr;refine ⟨k,hk,?_⟩
    simp only [Bool.and_eq_true] at yes ⊢
    exact ⟨yes.1,pre_fast_sound _ _ _ _ _ (List.mem_range.mp hi) (List.mem_range.mp hj) yes.2⟩
  · rfl
end SortingCapacityPilot
