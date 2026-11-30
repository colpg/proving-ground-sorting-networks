import Proofs.HarderRootPilot

namespace SortingCapacityPilot
open Sorting
/- Reflect both order and wire labels: merely flipping input bits would turn a
   standard-form comparator into a descending comparator. -/
def mirror (n i : Nat) := n-1-i
def dualRow (n : Nat) (f : Nat→Nat) := fun i => if i<n then 1-f (mirror n i) else 0
def dualGate (n : Nat) (g : Comparator) : Comparator := (mirror n g.2,mirror n g.1)
def dualDomain (n : Nat) (E : Domain) : Domain := fun u => ∃ f,E f ∧ dualRow n f=u
theorem mir_lt {n i : Nat} (h : i<n) : mirror n i<n := by unfold mirror;omega
theorem mir_twice {n i : Nat} (h : i<n) : mirror n (mirror n i)=i := by unfold mirror;omega
theorem dual_step (n : Nat) (c : Comparator) (hc : c.1<c.2 ∧ c.2<n) (f : Nat→Nat) :
    VV.fstep (dualGate n c) (dualRow n f) = dualRow n (VV.fstep c f) := by
  have a : c.1<n := by omega
  have b := hc.2
  have ne : mirror n c.1 ≠ mirror n c.2 := by unfold mirror;omega
  funext i
  by_cases hi : i<n
  · have e1 : (mirror n i=c.1) ↔ i=mirror n c.1 := by unfold mirror;omega
    have e2 : (mirror n i=c.2) ↔ i=mirror n c.2 := by unfold mirror;omega
    by_cases u : i=mirror n c.1 <;> by_cases v : i=mirror n c.2 <;>
      simp_all [VV.fstep,dualGate,dualRow,mir_lt,mir_twice] <;> omega
  · have e1 : i≠mirror n c.1 := by have := mir_lt a;omega
    have e2 : i≠mirror n c.2 := by have := mir_lt b;omega
    simp [VV.fstep,dualGate,e1,e2,dualRow,hi]

theorem dual_run (net : Network) (n : Nat) (std : ∀ g∈net,g.1<g.2 ∧ g.2<n) (f : Nat→Nat) :
    VV.frun (net.map (dualGate n)) (dualRow n f)=dualRow n (VV.frun net f) := by
  induction net generalizing f with
  | nil => rfl
  | cons g net ih =>
    simp only [List.map_cons,VV.frun_cons]
    rw [dual_step n g (std g (List.mem_cons_self ..))]
    exact ih (fun c hc=>std c (List.mem_cons_of_mem g hc)) _
theorem comparable_dual (n : Nat) (f g : Nat→Nat) (h : comparable f g) :
    comparable (dualRow n f) (dualRow n g) := by
  have anti (a b : Nat→Nat) (h : ∀ i,a i≤b i) (i : Nat) : dualRow n b i ≤ dualRow n a i := by
    by_cases hi : i<n
    · simp only [dualRow,hi,ite_true];have := h (mirror n i);omega
    · simp [dualRow,hi]
  exact h.elim (fun x=>Or.inr (anti _ _ x)) (fun x=>Or.inl (anti _ _ x))
theorem lower_of_dual (n b : Nat) (E : Domain) (lower : lowerBound n b (dualDomain n E)) :
    lowerBound n b E := by
  intro net std sorts
  have ok : ∀ g∈net.map (dualGate n),g.1<g.2 ∧ g.2<n := by
    intro g hg;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hg
    obtain ⟨l,r⟩:=std c hc;simp only [dualGate,mirror];omega
  have s : works (net.map (dualGate n)) (dualDomain n E) := by
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    rw [dual_run _ _ std,dual_run _ _ std];exact comparable_dual _ _ _ (sorts _ hf _ hg)
  simpa using lower _ ok s

/-- A row with one zero on a finite set of wires, padded with zeros outside. -/
def cold (n j i : Nat) := if i<n ∧ i≠j then 1 else 0
theorem cold_becomes_hot (n j : Nat) (hj : j<n) : dualRow n (cold n j) = hot (mirror n j) := by
  funext i
  by_cases hi : i<n
  · have r:=mir_lt hi
    have e : (mirror n i=j) ↔ (i=mirror n j) := by unfold mirror;omega
    by_cases h : i=mirror n j <;> simp_all [dualRow,cold,hot]
  · have ne : i≠mirror n j := by have := mir_lt hj;omega
    simp [dualRow,hi,hot,ne]

/-- Version of the negative rule in the positive checker's coordinates.
    An executable checker must additionally connect its *stored* negative
    child bitmaps/wire permutations to these reflected high children. -/
theorem negative_huffman_reflected (n : Nat) (E : Domain) (s : List Nat) (hs : s.Nodup)
    (a : Nat) (ha : a∈s) (valid : ∀ i∈s,i≤n)
    (extremal : ∀ i∈s,E (cold (n+1) (mirror (n+1) i)))
    (bounds : Nat→Nat)
    (children : ∀ i∈s,lowerBound n (bounds i) (highChild (dualDomain (n+1) E) i))
    (b : Nat) (test : 2^b < 2*(s.map (fun i => 2^(bounds i))).sum) : lowerBound (n+1) b E := by
  apply lower_of_dual
  apply positive_huffman_rule n _ s hs a ha valid _ bounds children b test
  intro i hi
  have lt : i<n+1 := Nat.lt_succ_of_le (valid i hi)
  exact ⟨_,extremal i hi,by rw [cold_becomes_hot _ _ (mir_lt lt),mir_twice lt]⟩

def canonical (n : Nat) (f : Nat→Nat) := (∀ j, f j≤1) ∧ ∀ j, n≤j → f j=0
def lowChild (E : Domain) (x : Nat) : Domain := fun r =>
  ∃ f,E f ∧ f x=0 ∧ (fun i=>f (VV.spread x i))=r
theorem lower_mono {n b : Nat} {E F : Domain} (h : lowerBound n b E)
    (incl : ∀ f,E f → F f) : lowerBound n b F := by
  intro net std ok
  exact h net std (fun f hf g hg=>ok f (incl f hf) g (incl g hg))
theorem spread_mirror (n i j : Nat) (hi : i≤n) (hj : j<n) :
    mirror (n+1) (VV.spread i (mirror n j)) = VV.spread (mirror (n+1) i) j := by
  unfold mirror VV.spread;split <;> split <;> omega
/-- Reflecting a child of a reflected row restores the original (zero-deleted)
    child. This handles both the wire renumbering and the off-end padding. -/
theorem child_dual_twice (n i : Nat) (hi : i≤n) (f : Nat→Nat) (hf : canonical (n+1) f) :
    dualRow n (fun k=>dualRow (n+1) f (VV.spread i k)) =
    fun j=>f (VV.spread (mirror (n+1) i) j) := by
  funext j
  by_cases hj : j<n
  · have hsp : VV.spread i (mirror n j)<n+1 := by unfold VV.spread mirror;split <;> omega
    simp only [dualRow,hj,ite_true,hsp,spread_mirror n i j hi hj]
    have := hf.1 (VV.spread (mirror (n+1) i) j);omega
  · have hsp : n+1≤VV.spread (mirror (n+1) i) j := by unfold VV.spread mirror;split <;> omega
    simp [dualRow,hj,hf.2 _ hsp]
theorem negative_huffman_rule (n : Nat) (E : Domain) (bits : ∀ f,E f → canonical (n+1) f)
    (s : List Nat) (hs : s.Nodup) (a : Nat) (ha : a∈s) (valid : ∀ i∈s,i≤n)
    (extremal : ∀ i∈s,E (cold (n+1) (mirror (n+1) i))) (bounds : Nat→Nat)
    (children : ∀ i∈s,lowerBound n (bounds i) (lowChild E (mirror (n+1) i)))
    (b : Nat) (test : 2^b < 2*(s.map (fun i => 2^(bounds i))).sum) : lowerBound (n+1) b E := by
  apply negative_huffman_reflected n E s hs a ha valid extremal bounds _ b test
  intro i hi
  apply lower_of_dual
  apply lower_mono (children i hi)
  rintro _ ⟨f,hf,fx,rfl⟩
  have lt : i<n+1 := Nat.lt_succ_of_le (valid i hi)
  refine ⟨_, ⟨dualRow (n+1) f, ⟨f,hf,rfl⟩, ?_, ?_,rfl⟩,child_dual_twice n i (valid i hi) f (bits f hf)⟩
  · simp [dualRow,lt,fx]
  · intro j;unfold dualRow;split <;> omega
end SortingCapacityPilot
