import Proofs.HarderRankPilot
namespace SortingCapacityPilot
open Sorting
def insertWord (n i : Nat) (hiBit : Bool) (y : Nat) :=
  packRow (n+1) (fun t=>if t=i then hiBit else y.testBit (if t<i then t else t-1))
theorem insert_at (n i : Nat) (hi : i≤n) (hiBit : Bool) (y : Nat) :
    asRow (n+1) (insertWord n i hiBit y) i=hiBit.toNat := by
  have h : i<n+1 := by omega
  simp [asRow_read,h,insertWord,pack_bit]
theorem inserted_child (n i : Nat) (hi : i≤n) (hiBit : Bool) (y : Nat) :
    (fun j=>asRow (n+1) (insertWord n i hiBit y) (VV.spread i j))=asRow n y := by
  funext j
  by_cases before : j<i
  · have l : j<n := by omega
    have h : j<n+1 := by omega
    have ne : j≠i := by omega
    simp [VV.spread,before,asRow_read,insertWord,pack_bit,h,l,ne]
  · have ne : j+1≠i := by omega
    have ge : ¬j+1<i := by omega
    by_cases l : j<n
    · have h : j+1<n+1 := by omega
      simp [VV.spread,before,asRow_read,insertWord,pack_bit,h,l,ne,ge]
    · have h : ¬j+1<n+1 := by omega
      simp [VV.spread,before,asRow_read,h,l]
def childOK (n source small i : Nat) (high : Bool) := (List.range (2^n)).all fun y=>
  !small.testBit y || (let x:=insertWord n i high y; decide (x<2^(n+1)) && source.testBit x)
theorem from_childOK (n source small i : Nat) (high : Bool) (ok : childOK n source small i high=true)
    (y : Nat) (hy : y<2^n) (m : small.testBit y=true) :
    bitmapDomain (n+1) source (asRow (n+1) (insertWord n i high y)) := by
  have got:=List.all_eq_true.mp ok y (List.mem_range.mpr hy)
  simp only [m,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at got
  exact ⟨_,got.1,got.2,rfl⟩
theorem high_child_checked (n source small i b : Nat) (hi : i≤n) (ok : childOK n source small i true=true)
    (prior : lowerBound n b (bitmapDomain n small)) :
    lowerBound n b (highChild (bitmapDomain (n+1) source) i) := by
  apply lower_mono prior
  rintro _ ⟨y,hy,my,rfl⟩
  exact ⟨_,from_childOK n source small i true ok y hy my,insert_at n i hi true y,
    bitList_bounded _ _,inserted_child n i hi true y⟩
theorem low_child_checked (n source small i b : Nat) (hi : i≤n) (ok : childOK n source small i false=true)
    (prior : lowerBound n b (bitmapDomain n small)) :
    lowerBound n b (lowChild (bitmapDomain (n+1) source) i) := by
  apply lower_mono prior
  rintro _ ⟨y,hy,my,rfl⟩
  exact ⟨_,from_childOK n source small i false ok y hy my,insert_at n i hi false y,inserted_child n i hi false y⟩
def extremeWord (n i : Nat) (positive : Bool) := packRow n (fun k=>decide (k=i) == positive)
def extremeOK (n bitmap i : Nat) (positive : Bool) :=
  let w:=extremeWord n i positive
  decide (w<2^n) && bitmap.testBit w
theorem hot_checked (n bitmap i : Nat) (hi : i<n) (ok : extremeOK n bitmap i true=true) :
    bitmapDomain n bitmap (hot i) := by
  simp only [extremeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨_,ok.1,ok.2,?_⟩
  funext k;change hot i k=asRow n (extremeWord n i true) k
  by_cases hk : k<n <;> by_cases e : k=i <;> simp_all [asRow_read,extremeWord,hot,pack_bit]
theorem cold_checked (n bitmap i : Nat) (ok : extremeOK n bitmap i false=true) :
    bitmapDomain n bitmap (cold n i) := by
  simp only [extremeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨_,ok.1,ok.2,?_⟩
  funext k;change cold n i k=asRow n (extremeWord n i false) k
  by_cases hk : k<n <;> by_cases e : k=i <;> simp_all [asRow_read,extremeWord,cold,pack_bit]
end SortingCapacityPilot
