import Proofs.HarderSuccessorPilot
import Proofs.HarderSectionPilot
namespace SortingCapacityPilot
open Sorting
def asRow (n x i : Nat) := (bitList n x).getD i 0
theorem trivial_witness (n : Nat) (E : Domain) (h : incomparablePair E) : lowerBound n 1 E := by
  intro net _ ok;cases net with
  | nil =>
    obtain ⟨f,hf,g,hg,no⟩:=h;exact False.elim (no (ok _ hf _ hg))
  | cons g gs => simp
theorem high_child_crossing (n bitmap i u v a b : Nat)
    (hu : u<2^n) (hv : v<2^n) (mu : bitmap.testBit u=true) (mv : bitmap.testBit v=true)
    (pu : asRow n u i=1) (pv : asRow n v i=1)
    (ab : asRow n v (VV.spread i a)<asRow n u (VV.spread i a))
    (ba : asRow n u (VV.spread i b)<asRow n v (VV.spread i b)) :
    incomparablePair (highChild (bitmapDomain n bitmap) i) := by
  refine ⟨_,⟨asRow n u,⟨u,hu,mu,rfl⟩,pu,bitList_bounded n u,rfl⟩,
    _,⟨asRow n v,⟨v,hv,mv,rfl⟩,pv,bitList_bounded n v,rfl⟩,?_⟩
  intro h
  rcases h with le|ge
  · exact (Nat.not_le_of_gt ab) (le a)
  · exact (Nat.not_le_of_gt ba) (ge b)
theorem firstHot (i : Nat) (hi : i∈([0,1,2]:List Nat)) : bitmapDomain 3 255 (hot i) := by
  have e : i=0 ∨ i=1 ∨ i=2 := by simpa using hi
  rcases e with rfl|rfl|rfl
  all_goals
    first
      | refine ⟨1,by decide,by decide,?_⟩
        funext j;change hot 0 j = (bitList 3 1).getD j 0
      | refine ⟨2,by decide,by decide,?_⟩
        funext j;change hot 1 j = (bitList 3 2).getD j 0
      | refine ⟨4,by decide,by decide,?_⟩
        funext j;change hot 2 j = (bitList 3 4).getD j 0
  all_goals
    by_cases a : j=0 <;> by_cases b : j=1 <;> by_cases c : j=2
    all_goals first | subst j;decide | (
      have hh : ∀ x, (bitList 3 x).length≤j := by intro x;simp [bitList];omega
      simp [hot,a,b,c,List.getD_eq_getElem?_getD,List.getElem?_eq_none (hh _)])

/-- Both upstream files begin with the identical row: n=3, bound=3,
    positive-extremum, bitmap bytes [127,1] (i.e. 255), three trivial
    witnesses. No prior record or unverified external result is used. -/
theorem certified_first_record : lowerBound 3 3 (bitmapDomain 3 255) := by
  apply positive_huffman_rule 2 _ [0,1,2] (by decide) 0 (by decide) _ firstHot (fun _=>1) _ 3 (by decide)
  · intro i hi; simp at hi;omega
  · intro i hi;apply trivial_witness;simp at hi
    rcases hi with rfl|rfl|rfl
    · apply high_child_crossing 3 255 0 3 5 0 1 <;> decide
    · apply high_child_crossing 3 255 1 3 6 0 1 <;> decide
    · apply high_child_crossing 3 255 2 5 6 0 1 <;> decide
end SortingCapacityPilot
