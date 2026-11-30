import Proofs.HarderCrossPilot
namespace SortingCapacityPilot
def coord (n : Nat) (p : List Nat) (i : Nat) := if i<n then p[i]?.getD n else i
def permOK (n : Nat) (p q : List Nat) := (List.range n).all fun i =>
  decide (coord n p i<n ∧ coord n q i<n ∧ coord n p (coord n q i)=i ∧ coord n q (coord n p i)=i)
def certifiedPerm (n : Nat) (p q : List Nat) (ok : permOK n p q=true) : WirePerm n := by
  have h i (hi : i<n) := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  have l i : coord n q (coord n p i)=i := by
    by_cases hi : i<n
    · exact (h i hi).2.2.2
    · simp [coord,hi]
  have r i : coord n p (coord n q i)=i := by
    by_cases hi : i<n
    · exact (h i hi).2.2.1
    · simp [coord,hi]
  exact ⟨coord n p,fun i j e=> (l i).symm.trans ((congrArg (coord n q) e).trans (l j)),
    fun i=>⟨coord n q i,r i⟩,fun i hi=>(h i hi).1⟩
def fact : Nat→Nat | 0=>1 | n+1=>(n+1)*fact n
def unrank : Nat→List Nat→Nat→List Nat
  | 0,_,_ => []
  | k+1,avail,r =>
    let d := r/fact k
    (avail[d]?.getD (k+1)) :: unrank k (avail.eraseIdx d) (r%fact k)
def invTable (n : Nat) (p : List Nat) := (List.range n).map (fun k=>p.idxOf k)
def packRow : Nat→(Nat→Bool)→Nat
  | 0,_ => 0
  | k+1,f => packRow k f ||| (if f k then 2^k else 0)
theorem pack_bit (n : Nat) (f : Nat→Bool) (i : Nat) :
    (packRow n f).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [packRow]
  | succ k ih =>
    by_cases less : i<k
    · have ne : k≠i := by omega
      have lt : i<k+1 := by omega
      cases h : f k <;> simp [packRow,ih,Nat.testBit_two_pow,h,ne,lt,less]
    · by_cases eqn : i=k
      · subst i;cases h : f k <;> simp [packRow,ih,Nat.testBit_two_pow,h]
      · have ne : k≠i := Ne.symm eqn
        have gt : ¬i<k+1 := by omega
        cases h : f k <;> simp [packRow,ih,Nat.testBit_two_pow,h,ne,gt,less]
theorem asRow_read (n x i : Nat) : asRow n x i = (if i<n then (x.testBit i).toNat else 0) := by
  by_cases h : i<n
  · rw [rowDigit _ _ _ h];simp only [h,ite_true,Nat.testBit_eq_decide_div_mod_eq]
    by_cases eq : x / 2^i % 2 = 1 <;> simp [eq] <;> omega
  · have hh : (bitList n x).length ≤ i := by simp [bitList];omega
    simp [asRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none hh,h]
def imageWord (n : Nat) (p : List Nat) (flip : Bool) (x : Nat) :=
  packRow n (fun i=> (x.testBit (coord n p i)) ^^ flip)
def imageOK (n source target : Nat) (p : List Nat) (flip : Bool) := (List.range (2^n)).all fun x =>
  !source.testBit x || (let y:=imageWord n p flip x; decide (y<2^n) && target.testBit y)
theorem image_mem (n source target : Nat) (p : List Nat) (flip : Bool)
    (ok : imageOK n source target p flip=true) (x : Nat) (hx : x<2^n) (bx : source.testBit x=true) :
    bitmapDomain n target (asRow n (imageWord n p flip x)) := by
  have z:=List.all_eq_true.mp ok x (List.mem_range.mpr hx)
  simp only [bx,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at z
  exact ⟨_,z.1,z.2,rfl⟩
theorem image_regular (n x : Nat) (p q : List Nat) (ok : permOK n p q=true) :
    asRow n (imageWord n p false x) = (fun i=>asRow n x ((certifiedPerm n p q ok).atWire i)) := by
  funext i;change asRow _ _ _=asRow _ _ (coord n p i)
  by_cases hi : i<n
  · have h: coord n p i<n:=(certifiedPerm n p q ok).inside i hi
    simp [asRow_read,hi,h,imageWord,pack_bit]
  · simp [asRow_read,coord,hi]
theorem direct_table_sound (n source target b : Nat)
    (p : List Nat)
    (ok : permOK n p (invTable n p)=true) (inc : imageOK n source target p false=true)
    (old : lowerBound n b (bitmapDomain n source)) : lowerBound n b (bitmapDomain n target) := by
  apply lower_of_witness (certifiedPerm n p (invTable n p) ok) _ _ old
  rintro _ ⟨x,hx,mx,rfl⟩
  exact image_regular n x p (invTable n p) ok ▸ image_mem n source target p false inc x hx mx

def reflectWire (n i : Nat) := if i<n then mirror n i else i
theorem reflect_twice (n i : Nat) : reflectWire n (reflectWire n i)=i := by
  by_cases hi : i<n
  · simp [reflectWire,hi,mir_lt hi,mir_twice hi]
  · simp [reflectWire,hi]
def reversedPerm {n : Nat} (p : WirePerm n) : WirePerm n where
  atWire := fun i=>reflectWire n (p.atWire i)
  inject := by
    intro i j e; apply p.inject
    simpa only [reflect_twice] using congrArg (reflectWire n) e
  onto := by
    intro j;obtain ⟨i,hi⟩:=p.onto (reflectWire n j);exact ⟨i,hi ▸ reflect_twice n j⟩
  inside := by intro i hi;have q:=p.inside i hi;simp [reflectWire,q,mir_lt q]
theorem bitmap_canonical (n m : Nat) (f : Nat→Nat) (hf : bitmapDomain n m f) : canonical n f := by
  obtain ⟨x,_,_,rfl⟩:=hf
  refine ⟨bitList_bounded n x,?_⟩
  intro j hj;change asRow n x j=0;simp [asRow_read,Nat.not_lt.mpr hj]
theorem canonical_dual_twice (n : Nat) (f : Nat→Nat) (hf : canonical n f) : dualRow n (dualRow n f)=f := by
  funext i;by_cases hi : i<n
  · simp only [dualRow,hi,ite_true,mir_lt hi,mir_twice hi];have :=hf.1 i;omega
  · simp [dualRow,hi,hf.2 i (Nat.le_of_not_gt hi)]
theorem bitmap_lower_dual (n m b : Nat) (old : lowerBound n b (bitmapDomain n m)) :
    lowerBound n b (dualDomain n (bitmapDomain n m)) := by
  apply lower_of_dual;apply lower_mono old
  intro f hf;exact ⟨dualRow n f,⟨f,hf,rfl⟩,canonical_dual_twice n f (bitmap_canonical n m f hf)⟩
theorem image_flipped (n x : Nat) (p q : List Nat) (ok : permOK n p q=true) :
    asRow n (imageWord n p true x) =
      fun i=>dualRow n (asRow n x) ((reversedPerm (certifiedPerm n p q ok)).atWire i) := by
  funext i
  change asRow _ _ i=dualRow _ _ (reflectWire n (coord n p i))
  by_cases hi : i<n
  · have h : coord n p i<n := (certifiedPerm n p q ok).inside i hi
    simp only [asRow_read,hi,ite_true,imageWord,pack_bit,decide_true,Bool.true_and,
      reflectWire,h,dualRow,mir_lt h,mir_twice h]
    cases (x.testBit (coord n p i)) <;> rfl
  · simp [asRow_read,hi,reflectWire,coord,dualRow]
theorem flipped_table_sound (n source target b : Nat) (p : List Nat)
    (ok : permOK n p (invTable n p)=true) (inc : imageOK n source target p true=true)
    (old : lowerBound n b (bitmapDomain n source)) : lowerBound n b (bitmapDomain n target) := by
  apply lower_of_witness (reversedPerm (certifiedPerm n p (invTable n p) ok)) _ _ (bitmap_lower_dual _ _ _ old)
  rintro _ ⟨_,⟨x,hx,mx,rfl⟩,rfl⟩
  exact image_flipped n x p (invTable n p) ok ▸ image_mem n source target p true inc x hx mx
def rankOK (n source target rank : Nat) (flip : Bool) : Bool :=
  let p:=unrank n (List.range n) rank
  decide (rank<fact n) && permOK n p (invTable n p) && imageOK n source target p flip
theorem rankOK_sound (n source target rank b : Nat) (flip : Bool) (ok : rankOK n source target rank flip=true)
    (old : lowerBound n b (bitmapDomain n source)) : lowerBound n b (bitmapDomain n target) := by
  simp only [rankOK,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨_,inv⟩,inc⟩
  cases flip
  · exact direct_table_sound _ _ _ _ _ inv inc old
  · exact flipped_table_sound _ _ _ _ _ inv inc old
end SortingCapacityPilot
