import Proofs.HarderPruningPilot

/-! Local pilot: a checked bound for the bitmap containing all binary inputs
    suffices for the goal's list-of-naturals sorter. No assumption about the
    output wire order of a certificate witness is required. -/
namespace SortingCapacityPilot
open Sorting

def bitList (n x : Nat) : List Nat :=
  (List.range n).map (fun i => (x / 2^i) % 2)

def bitmapDomain (n bitmap : Nat) : Domain := fun f =>
  ∃ x, x < 2^n ∧ bitmap.testBit x = true ∧ f = (fun i => (bitList n x).getD i 0)

theorem bitList_bounded (n x i : Nat) : (bitList n x).getD i 0 ≤ 1 := by
  by_cases hi : i < n
  · simp [List.getD_eq_getElem?_getD,bitList,hi]
    omega
  · have h : (bitList n x).length ≤ i := by simpa [bitList] using Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem frun_bounded (net : Network) (f : Nat → Nat) (hb : ∀ i,f i ≤ 1) :
    ∀ i,VV.frun net f i ≤ 1 := by
  induction net generalizing f with
  | nil => exact hb
  | cons c rest ih =>
    rw [VV.frun_cons]
    apply ih; intro k
    simp only [VV.fstep]
    repeat' split
    · exact Nat.le_trans (Nat.min_le_left ..) (hb _)
    · exact Nat.max_le.mpr ⟨hb _, hb _⟩
    · exact hb _

theorem sorted_binary_chain (u v : List Nat) (n : Nat) (hu : u.length=n) (hv : v.length=n)
    (us : u.Pairwise (· ≤ ·)) (vs : v.Pairwise (· ≤ ·))
    (ub : ∀ i,u.getD i 0 ≤ 1) (vb : ∀ i,v.getD i 0 ≤ 1) :
    comparable (fun i=>u.getD i 0) (fun i=>v.getD i 0) := by
  classical
  by_cases h : ∀ i,u.getD i 0 ≤ v.getD i 0
  · exact Or.inl h
  · apply Or.inr
    obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    have iu : i < u.length := by
      by_cases hh : u.length ≤ i
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hh] at hi
      · omega
    intro j
    change v.getD j 0 ≤ u.getD j 0
    by_cases jn : j<n
    · by_cases ji : j<i
      · have a:=VV.le_of_pairwise v vs j i ji (by omega); have b:=ub i; omega
      · by_cases eq : i=j
        · subst j;omega
        · have a:=VV.le_of_pairwise u us i j (by omega) (by omega);have b:=vb j;omega
    · have hh : v.length ≤ j := by omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hh]

theorem sorter_works_bitmap (n bitmap : Nat) (net : Network)
    (hg : ∀ g∈net,g.1<g.2 ∧ g.2<n) (hs : Sorts n net) :
    works net (bitmapDomain n bitmap) := by
  have reg : ∀ c∈net,c.1<n ∧ c.2<n ∧ c.1≠c.2 := by
    intro c hc;obtain ⟨l,r⟩:=hg c hc;omega
  have len (x : Nat) : (bitList n x).length = n := by simp [bitList]
  have eqv (x : Nat) : VV.frun net (fun i => (bitList n x).getD i 0) =
      (fun i => (run net (bitList n x)).getD i 0) :=
    funext fun i => (VV.run_getD n net reg _ (len x) i).symm
  have hb (x i : Nat) : (run net (bitList n x)).getD i 0 ≤ 1 := by
    rw [VV.run_getD n net reg _ (len x)];exact frun_bounded _ _ (bitList_bounded n x) i
  rintro _ ⟨x,_,_,rfl⟩ _ ⟨y,_,_,rfl⟩
  rw [eqv,eqv]
  exact sorted_binary_chain _ _ n ((VV.length_run ..).trans (len x)) ((VV.length_run ..).trans (len y))
    (hs _ (len x)) (hs _ (len y)) (hb x) (hb y)

theorem bitmap_excludes_short_sorter (n bitmap b s : Nat) (h : lowerBound n b (bitmapDomain n bitmap))
    (short : s<b) : ¬ HasSorter n s := by
  rintro ⟨net,hlen,hstd,hs⟩
  have := h net hstd (sorter_works_bitmap n bitmap net hstd hs);omega

theorem low9_of_bitmap (bitmap : Nat) (h : lowerBound 9 25 (bitmapDomain 9 bitmap)) :
    Sorting.low_9.Statement := bitmap_excludes_short_sorter 9 bitmap 25 24 h (by decide)
end SortingCapacityPilot
