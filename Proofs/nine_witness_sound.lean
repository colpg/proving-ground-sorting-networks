import Sorting.Statements
import Proofs.vv
namespace SortingCapacityPilot

abbrev Origin := Nat × Nat

def advance (g : Sorting.Comparator) (o : Origin) : Origin :=
  if o.1=g.1 ∨ o.1=g.2 then (g.2,o.2) else (o.1,2*o.2)

def mass : List Origin → Nat → Nat
  | [],_ => 0
  | (w,v)::os,j => (if w=j then v else 0) + mass os j

def after (net : Sorting.Network) (os : List Origin) :=
  net.foldl (fun acc g => acc.map (advance g)) os

theorem gate_mass (a b j : Nat) (ne : a≠b) (os : List Origin) :
    mass (os.map (advance (a,b))) j =
      if j=b then mass os a + mass os b else if j=a then 0 else 2*mass os j := by
  induction os with
  | nil => simp [mass]
  | cons o os ih =>
    rcases o with ⟨w,v⟩
    simp only [List.map_cons]
    by_cases ja : j=a <;> by_cases jb : j=b <;> by_cases wa : w=a <;> by_cases wb : w=b <;>
      by_cases wj : w=j <;> simp_all [advance,mass,Nat.mul_add] <;> omega

theorem congestion (net : Sorting.Network) (hg : ∀ g∈net,g.1≠g.2) (os : List Origin)
    (C : Nat) (initial : ∀ j,mass os j≤C) : ∀ j,mass (after net os) j ≤ (2^net.length)*C := by
  induction net generalizing os C with
  | nil => simpa [after] using initial
  | cons g gs ih =>
    have one : ∀ j,mass (os.map (advance g)) j≤2*C := by
      intro j
      rw [gate_mass g.1 g.2 j (hg g (List.mem_cons_self ..))]
      split
      · have := initial g.1;have := initial g.2;omega
      · split
        · omega
        · exact Nat.mul_le_mul_left 2 (initial j)
    have tail := ih (fun q hq => hg q (List.mem_cons_of_mem g hq)) _ _ one
    intro j
    simpa only [after,List.foldl_cons,List.length_cons,Nat.pow_succ,Nat.mul_assoc] using tail j

-- A three-origin example: the front and middle origins each pass through two
-- gates; the last passes through one. The final mass 1+1+2 reaches the bound.
example : mass (after [(0,1),(1,2)] [(0,1),(1,1),(2,1)]) 2 = 4 := by decide +kernel
example : mass (after [(0,1),(1,2)] [(0,1),(1,1),(2,1)]) 2 ≠ 5 := by decide +kernel

-- The second field counts precisely the gates that do NOT touch this origin
-- of an extremal value. Such gates remain after pruning that path.

def path : Sorting.Network → Nat → Nat × Nat
  | [],w => (w,0)
  | g::gs,w =>
    if w=g.1 ∨ w=g.2 then path gs g.2
    else let z:=path gs w; (z.1,z.2+1)

def route (net : Sorting.Network) (o : Origin) : Origin :=
  let z:=path net o.1; (z.1,2^z.2*o.2)

theorem routed (net : Sorting.Network) (os : List Origin) : after net os = os.map (route net) := by
  induction net generalizing os with
  | nil =>
    have e : route [] = id := by funext o;rcases o with ⟨w,v⟩;simp [route,path]
    simp [after,e]
  | cons g gs ih =>
    change after gs (os.map (advance g)) = _
    rw [ih,List.map_map]
    apply List.map_congr_left
    intro o _;rcases o with ⟨w,v⟩
    by_cases hit : w=g.1 ∨ w=g.2 <;> simp [Function.comp_def,advance,route,path,hit,Nat.pow_succ,Nat.mul_assoc]

private theorem unitMass (s : List Nat) (h : s.Nodup) (w : Nat) :
    mass (s.map (fun i => (i,1))) w = if w∈s then 1 else 0 := by
  induction s with
  | nil => simp [mass]
  | cons i s ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp h
    by_cases e : i=w
    · subst w;simp [mass,ih tail,notmem]
    · simp [mass,ih tail,e,Ne.symm e]

private theorem ending (net : Sorting.Network) (s : List Nat) (w : Nat)
    (fin : ∀ i∈s,(path net i).1=w) :
    mass (after net (s.map (fun i => (i,1)))) w = (s.map (fun i => 2^(path net i).2)).sum := by
  rw [routed,List.map_map]
  induction s with
  | nil => rfl
  | cons i s ih =>
    have eq:=fin i (List.mem_cons_self ..)
    have rest:=ih (fun j hj => fin j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons,Function.comp_apply,route,mass,eq,ite_true,Nat.mul_one,List.sum_cons] using
      congrArg (fun t => 2^(path net i).2+t) rest

theorem extremal_capacity (net : Sorting.Network) (hg : ∀ g∈net,g.1≠g.2) (s : List Nat) (hs : s.Nodup)
    (w : Nat) (fin : ∀ i∈s,(path net i).1=w) :
    (s.map (fun i => 2^(path net i).2)).sum ≤ 2^net.length := by
  have h:=congestion net hg (s.map (fun i => (i,1))) 1
    (fun j => by rw [unitMass s hs];split <;> decide) w
  simpa only [ending net s w fin,Nat.mul_one] using h

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting

theorem path_vv (net : Network) (p : Nat) :
    (path net p).1 = VV.pos net p ∧ (path net p).2 + VV.met net p = net.length := by
  induction net generalizing p with
  | nil => simp [path,VV.pos,VV.met]
  | cons g gs ih =>
    obtain ⟨u1,u2⟩:=ih p
    obtain ⟨v1,v2⟩:=ih g.2
    by_cases a : p=g.1 <;> by_cases b : p=g.2 <;>
      simp [path,VV.pos,VV.met,a,b] <;> constructor <;> first | solve | assumption | omega

theorem power_sum_lower (s : List Nat) (a b : Nat→Nat) (h : ∀ i∈s,a i≤b i) :
    (s.map (fun i => 2^(a i))).sum ≤ (s.map (fun i => 2^(b i))).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.pow_le_pow_of_le (by decide) (h _ (List.mem_cons_self ..)))
      (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

theorem huffman_length (net : Network) (hg : ∀ g∈net,g.1≠g.2) (s : List Nat) (hs : s.Nodup)
    (target : Nat) (merges : ∀ i∈s,VV.pos net i=target) (bounds : Nat→Nat)
    (lower : ∀ i∈s,bounds i ≤ (VV.small net i).length) (claimed : Nat)
    (test : 2^claimed < 2*(s.map (fun i => 2^(bounds i))).sum) : claimed≤net.length := by
  have cap := extremal_capacity net hg s hs target (fun i hi => (path_vv net i).1.trans (merges i hi))
  have mono:=power_sum_lower s bounds (fun i => (path net i).2) (by
    intro i hi
    have a:=(path_vv net i).2;have b:=VV.small_length net i;have c:=lower i hi;omega)
  by_cases ok : claimed≤net.length
  · exact ok
  · have contra:=Nat.pow_le_pow_of_le (a:=2) (by decide) (show net.length+1≤claimed by omega)
    rw [Nat.pow_succ] at contra;omega


def comparable (f g : Nat→Nat) := (∀ i,f i≤g i) ∨ (∀ i,g i≤f i)

theorem fin_onto (net : Network) (x : Nat) (f : Nat→Nat) (hf : ∀ j,∃ i,f i=j) :
    ∀ j,∃ i,VV.fin net x f i=j := by
  have flip (a b j : Nat) : VV.sw a b (VV.sw a b j)=j := by
    by_cases u : j=a <;> by_cases v : j=b <;> by_cases e : a=b <;> simp_all [VV.sw]
  induction net generalizing x f with
  | nil => exact hf
  | cons g gs ih =>
    have swapped : ∀ j,∃ i,f (VV.sw g.1 g.2 i)=j := by
      intro j;obtain ⟨i,hi⟩:=hf j;exact ⟨VV.sw g.1 g.2 i,by rw [flip,hi]⟩
    rw [VV.fin_cons]
    repeat' split
    all_goals first | exact ih _ _ hf | exact ih _ _ swapped

theorem trim_comparable (n : Nat) (net : Network)
    (hg : ∀ c∈net,c.1<n+1 ∧ c.2<n+1 ∧ c.1≠c.2) (x : Nat) (f g : Nat→Nat)
    (fx : f x=1) (gx : g x=1) (fb : ∀ i,f i≤1) (gb : ∀ i,g i≤1)
    (ordered : comparable (VV.frun net f) (VV.frun net g)) :
    comparable (VV.frun (VV.small net x) (fun i => f (VV.spread x i)))
      (VV.frun (VV.small net x) (fun i => g (VV.spread x i))) := by
  have reg (z : Nat→Nat) (zx : z x=1) (zb : ∀ i,z i≤1) :=
    VV.red_inv x 1 net (fun c hc => (hg c hc).2.2) x (fun i=>i) z z
      ⟨fun _ _ h=>h,fun _=>rfl,rfl,zx,zb⟩
  have forward (u v : Nat→Nat) (ux : u x=1) (ub : ∀ i,u i≤1) (vx : v x=1) (vb : ∀ i,v i≤1)
      (hh : ∀ i,VV.frun net u i≤VV.frun net v i) (j : Nat) :
      VV.frun (VV.small net x) (fun i => u (VV.spread x i)) j ≤
      VV.frun (VV.small net x) (fun i => v (VV.spread x i)) j := by
    obtain ⟨i,hi⟩ := fin_onto net x (fun k=>k) (fun k=>⟨k,rfl⟩) (VV.spread x j)
    have h:=hh i
    rw [(reg u ux ub).rel i,(reg v vx vb).rel i,hi,← VV.small_spread n net hg x,
      VV.frun_relabel (VV.spread x) (VV.spread_inj x),VV.frun_relabel (VV.spread x) (VV.spread_inj x)] at h
    exact h
  exact ordered.elim (fun h => Or.inl (forward f g fx fb gx gb h))
    (fun h => Or.inr (forward g f gx gb fx fb h))

def hot (w j : Nat) := if j=w then 1 else 0

theorem hot_route (net : Network) (hg : ∀ c∈net,c.1≠c.2) (w : Nat) :
    VV.frun net (hot w)=hot (VV.pos net w) := by
  induction net generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have ne: g.1≠g.2:=hg g (List.mem_cons_self ..)
    have hop: VV.fstep g (hot w)=hot (if w=g.1 then g.2 else w) := by
      funext i;by_cases a:w=g.1 <;> by_cases b:w=g.2 <;> by_cases c:i=g.1 <;> by_cases d:i=g.2 <;>
        simp_all [hot,VV.fstep] <;> (repeat' split) <;> (try simp_all) <;> omega
    rw [VV.frun_cons,VV.pos_cons,hop,ih (fun c h=>hg c (List.mem_cons_of_mem g h))]

theorem hot_merge (net : Network) (hg : ∀ c∈net,c.1≠c.2) (u v : Nat)
    (h : comparable (VV.frun net (hot u)) (VV.frun net (hot v))) : VV.pos net u=VV.pos net v := by
  rw [hot_route net hg,hot_route net hg] at h
  by_cases eq : VV.pos net u=VV.pos net v
  · exact eq
  · rcases h with h|h
    · have k:=h (VV.pos net u);simp [hot,eq] at k
    · have k:=h (VV.pos net v);simp [hot,Ne.symm eq] at k

abbrev Domain := (Nat→Nat)→Prop

def works (net : Network) (E : Domain) :=
  ∀ f,E f → ∀ g,E g → comparable (VV.frun net f) (VV.frun net g)

def highChild (E : Domain) (x : Nat) : Domain := fun r =>
  ∃ f,E f ∧ f x=1 ∧ (∀ i,f i≤1) ∧ (fun i=>f (VV.spread x i))=r

def lowerBound (n b : Nat) (E : Domain) :=
  ∀ net : Network,(∀ g∈net,g.1<g.2 ∧ g.2<n) → works net E → b≤net.length

theorem positive_huffman_rule (n : Nat) (E : Domain) (s : List Nat) (hs : s.Nodup)
    (a : Nat) (ha : a∈s) (valid : ∀ i∈s,i≤n) (extremal : ∀ i∈s,E (hot i))
    (bounds : Nat→Nat) (children : ∀ i∈s,lowerBound n (bounds i) (highChild E i))
    (b : Nat) (test : 2^b < 2*(s.map (fun i => 2^(bounds i))).sum) : lowerBound (n+1) b E := by
  intro net hnet sorted
  have hg : ∀ g∈net,g.1<n+1 ∧ g.2<n+1 ∧ g.1≠g.2 := by
    intro g h;obtain ⟨l,r⟩ := hnet g h;omega
  have diff := fun g h => (hg g h).2.2
  apply huffman_length net diff s hs (VV.pos net a) _ bounds _ b test
  · intro i hi
    exact hot_merge net diff i a (sorted _ (extremal i hi) _ (extremal a ha))
  · intro i hi
    apply children i hi _ (VV.small_std n net hg i (valid i hi))
    rintro _ ⟨f,hf,fx,fb,rfl⟩ _ ⟨g,hg',gx,gb,rfl⟩
    exact trim_comparable n net hg i f g fx gx fb gb (sorted f hf g hg')

end SortingCapacityPilot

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

namespace SortingCapacityPilot

open Sorting
/- Reflect both order and wire labels: merely flipping input bits would turn a
   standard-form comparator into a descending comparator. -/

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

namespace SortingCapacityPilot

open Sorting

structure WirePerm (n : Nat) where
  atWire : Nat → Nat
  inject : ∀ i j, atWire i=atWire j → i=j
  onto : ∀ j,∃ i,atWire i=j
  inside : ∀ i,i<n → atWire i<n

def switched {n : Nat} (p : WirePerm n) (a b : Nat) (ha : a<n) (hb : b<n) : WirePerm n where
  atWire := fun i=>p.atWire (VV.sw a b i)
  inject := fun i j h=>VV.sw_inj a b i j (p.inject _ _ h)
  inside := fun i hi=>p.inside _ (VV.sw_lt a b i n ha hb hi)
  onto := by
    intro j;obtain ⟨i,rfl⟩:=p.onto j
    refine ⟨VV.sw a b i,?_⟩
    have h : VV.sw a b (VV.sw a b i)=i := by
      by_cases x : i=a <;> by_cases y : i=b <;> by_cases e : a=b <;> simp_all [VV.sw]
    rw [h]

theorem perm_step {n : Nat} (p : WirePerm n) (a b : Nat) (ha : a<n) (hb : b<n) (ne : a≠b) :
    ∃ (gate : Comparator) (q : WirePerm n),gate.1<gate.2 ∧ gate.2<n ∧
      ∀ f, VV.fstep (a,b) (fun i=>f (p.atWire i)) = fun i=> VV.fstep gate f (q.atWire i) := by
  have neq : p.atWire a ≠ p.atWire b := fun h=>ne (p.inject _ _ h)
  have ia := p.inside a ha;have ib := p.inside b hb
  have eqn (i j : Nat) : (p.atWire i=p.atWire j) ↔ i=j := ⟨p.inject i j,fun h=>congrArg p.atWire h⟩
  by_cases direct : p.atWire a<p.atWire b
  · refine ⟨(p.atWire a,p.atWire b),p,direct,ib,?_⟩
    intro f; funext i;simp only [VV.fstep,eqn]
  · refine ⟨(p.atWire b,p.atWire a),switched p a b ha hb,by omega,ia,?_⟩
    intro f;funext i
    by_cases x : i=a <;> by_cases y : i=b <;>
      simp_all [VV.fstep,switched,VV.sw,Nat.min_comm,Nat.max_comm]

/-- Simulate the arbitrary relabeling by a standard-form network of the
    *same* length. When a comparator flips we exchange the names in the
    residual permutation, rather than leave an illegal descending gate. -/

theorem perm_run (n : Nat) (net : Network) (std : ∀ g∈net,g.1<g.2 ∧ g.2<n) (p : WirePerm n) :
    ∃ (other : Network) (q : WirePerm n),other.length=net.length ∧
      (∀ g∈other,g.1<g.2 ∧ g.2<n) ∧ ∀ f,
      VV.frun net (fun i=>f (p.atWire i)) = fun i=>VV.frun other f (q.atWire i) := by
  induction net generalizing p with
  | nil => exact ⟨[],p,rfl,by simp,fun _=>rfl⟩
  | cons c net ih =>
    obtain ⟨lt,hi⟩:=std c (List.mem_cons_self ..)
    obtain ⟨g,p',ga,gb,hop⟩:=perm_step p c.1 c.2 (by omega) hi (by omega)
    obtain ⟨tail,q,len,legal,sim⟩:=ih (fun k hk=>std k (List.mem_cons_of_mem _ hk)) p'
    refine ⟨g::tail,q,by simp [len],?_,?_⟩
    · intro k hk;rcases List.mem_cons.mp hk with rfl|h
      · exact ⟨ga,gb⟩
      · exact legal _ h
    · intro f;simp only [VV.frun_cons];rw [hop f];exact sim _

theorem comparable_of_onto {n : Nat} (p : WirePerm n) (f g : Nat→Nat)
    (h : comparable (fun i=>f (p.atWire i)) (fun i=>g (p.atWire i))) : comparable f g := by
  have rel (u v : Nat → Nat) (hh : ∀ j,u (p.atWire j)≤v (p.atWire j)) (i : Nat) : u i≤v i := by
    obtain ⟨j,rfl⟩:=p.onto i;exact hh j
  exact h.elim (fun x=>Or.inl (rel _ _ x)) (fun x=>Or.inr (rel _ _ x))

theorem lower_of_witness {n b : Nat} (p : WirePerm n) (E T : Domain) (prior : lowerBound n b E)
    (subset : ∀ f,E f→T (fun i=>f (p.atWire i))) : lowerBound n b T := by
  intro net std ht
  obtain ⟨other,q,len,legal,sim⟩:=perm_run n net std p
  have sorts : works other E := by
    intro f hf g hg
    have h:=ht _ (subset f hf) _ (subset g hg)
    rw [sim f,sim g] at h;exact comparable_of_onto q _ _ h
  simpa [len] using prior other legal sorts

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting

def afterGate (E : Domain) (c : Comparator) : Domain := fun v => ∃ f,E f ∧ VV.fstep c f=v

def direction (E : Domain) (a b : Nat) := ∃ f,E f ∧ f a < f b

def incomparablePair (E : Domain) := ∃ f,E f ∧ ∃ g,E g ∧ ¬ comparable f g

theorem frun_tail_after (c : Comparator) (tail : Network) (E : Domain) (ok : works (c::tail) E) :
    works tail (afterGate E c) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
  exact ok _ hf _ hg

def identityPerm (n : Nat) : WirePerm n := ⟨id,fun _ _ h=>h,fun i=>⟨i,rfl⟩,fun _ h=>h⟩

theorem compress_first (n : Nat) (c : Comparator) (std : c.1<c.2 ∧ c.2<n)
    (tail : Network) (legal : ∀ g∈tail,g.1<g.2 ∧ g.2<n) (E : Domain)
    (ok : works (c::tail) E) (unused : ¬(direction E c.1 c.2 ∧ direction E c.2 c.1)) :
    ∃ net : Network,net.length=tail.length ∧ (∀ g∈net,g.1<g.2 ∧ g.2<n) ∧ works net E := by
  classical
  by_cases both : direction E c.1 c.2
  · have no : ¬direction E c.2 c.1 := fun h=>unused ⟨both,h⟩
    have unchanged (f : Nat→Nat) (hf : E f) : VV.fstep c f=f := by
      have le : f c.1 ≤ f c.2 := Nat.le_of_not_gt (fun h=>no ⟨f,hf,h⟩)
      funext i;by_cases a : i=c.1 <;> by_cases b : i=c.2 <;>
        simp_all [VV.fstep,Nat.min_eq_left,Nat.max_eq_right]
    refine ⟨tail,rfl,legal,?_⟩
    intro f hf g hg;have h:=ok f hf g hg
    rw [VV.frun_cons,VV.frun_cons,unchanged f hf,unchanged g hg] at h;exact h
  · let p := switched (identityPerm n) c.1 c.2 (by omega) std.2
    have swapped (f : Nat→Nat) (hf : E f) : VV.fstep c f=fun i=>f (p.atWire i) := by
      have le : f c.2 ≤ f c.1 := Nat.le_of_not_gt (fun h=>both ⟨f,hf,h⟩)
      have ne : c.1≠c.2 := by omega
      funext i;by_cases a : i=c.1 <;> by_cases b : i=c.2 <;>
        simp_all [p,identityPerm,switched,VV.sw,VV.fstep,Nat.min_eq_right,Nat.max_eq_left]
    obtain ⟨net,q,len,std',sim⟩:=perm_run n tail legal p
    refine ⟨net,len,std',?_⟩
    intro f hf g hg;have h:=ok f hf g hg
    rw [VV.frun_cons,VV.frun_cons,swapped f hf,swapped g hg,sim f,sim g] at h
    exact comparable_of_onto q _ _ h
/-- Check only the gates for which *both* strict orientations actually occur.
    If a gate changes every row by the same swap it is not effective either:
    remove it by renaming the suffix. -/

theorem successor_rule (n b : Nat) (E : Domain) (nontrivial : incomparablePair E)
    (child : ∀ c : Comparator,c.1<c.2 → c.2<n → direction E c.1 c.2 → direction E c.2 c.1 →
      ∃ k,b≤k+1 ∧ lowerBound n k (afterGate E c)) : lowerBound n b E := by
  have main (l : Nat) : ∀ net : Network,net.length=l → (∀ g∈net,g.1<g.2 ∧ g.2<n) →
      works net E → b≤net.length := by
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro net len std ok
      cases net with
      | nil =>
        obtain ⟨f,hf,g,hg,no⟩:=nontrivial;exact False.elim (no (ok _ hf _ hg))
      | cons c tail =>
        have hc:=std c (List.mem_cons_self ..)
        have st : ∀ g∈tail,g.1<g.2 ∧ g.2<n := fun g hg=>std g (List.mem_cons_of_mem c hg)
        by_cases e : direction E c.1 c.2 ∧ direction E c.2 c.1
        · obtain ⟨k,lim,lo⟩:=child c hc.1 hc.2 e.1 e.2
          have bound:=lo tail st (frun_tail_after c tail E ok);simp only [List.length_cons];omega
        · obtain ⟨net,eq,std',works'⟩:=compress_first n c hc tail st E ok e
          simp only [List.length_cons] at len ⊢
          have bound:=ih tail.length (by omega) net eq std' works';omega
  intro net;exact main net.length net rfl

end SortingCapacityPilot

namespace SortingCapacityPilot

namespace Sections

def Claim (table : Nat → Row) (i : Nat) : Prop :=
  lowerBound (table i).wires (table i).bound (bitmapDomain (table i).wires (table i).bitmap)

def Prefix (table : Nat → Row) (stop : Nat) := ∀ i, i < stop → Claim table i

def sectionOK (rowOK : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun j => rowOK (start+j))

theorem emptyPrefix (table : Nat → Row) : Prefix table 0 := by intro i hi;omega
/-- The checker is obliged to establish this implication from the actual
    rules. A hash or a true bit with no soundness theorem does not supply it. -/

def Sound (table : Nat → Row) (rowOK : Nat → Bool) :=
  ∀ i, rowOK i=true → Prefix table i → Claim table i

theorem extend (table : Nat → Row) (rowOK : Nat → Bool) (sound : Sound table rowOK)
    (start count : Nat) (prior : Prefix table start) (checked : sectionOK rowOK start count=true) :
    Prefix table (start+count) := by
  have all := List.all_eq_true.mp checked
  intro i hi
  suffices h : ∀ j, j < start+count → Claim table j from h i hi
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro stop
    by_cases p : j<start
    · exact prior j p
    · have r : j-start∈List.range count := List.mem_range.mpr (by omega)
      have ok := all _ r
      have eqn : start+(j-start)=j := by omega
      change rowOK (start+(j-start))=true at ok
      rw [eqn] at ok
      exact sound j ok (fun k hk=>ih k hk (by omega))

theorem finish9 (table : Nat → Row) (last : Nat) (done : Prefix table (last+1))
    (w : (table last).wires=9) (b : (table last).bound=25) : Sorting.low_9.Statement := by
  have fact := done last (by omega)
  unfold Claim at fact;rw [w,b] at fact
  exact low9_of_bitmap _ fact

end Sections

end SortingCapacityPilot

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

namespace SortingCapacityPilot

theorem rowDigit (n x i : Nat) (hi : i<n) : asRow n x i=(x/2^i)%2 := by
  simp [asRow,bitList,List.getD_eq_getElem?_getD,hi]

theorem crossing_sound (n bitmap : Nat) (h : CrossHint) (ok : crossOK n bitmap h=true) :
    incomparablePair (bitmapDomain n bitmap) := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',and_assoc] at ok
  obtain ⟨hu,hv,hi,hj,mu,mv,ui,vi,vj,uj⟩:=ok
  refine ⟨asRow n h.u,⟨h.u,hu,mu,rfl⟩,asRow n h.v,⟨h.v,hv,mv,rfl⟩,?_⟩
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,decide_eq_false_iff_not] at ui vi vj uj
  intro ordered; rcases ordered with le|ge
  · have q:=le h.i;rw [rowDigit _ _ _ hi,rowDigit _ _ _ hi] at q;omega
  · have q:=ge h.j;rw [rowDigit _ _ _ hj,rowDigit _ _ _ hj] at q;omega

theorem trivialFloor_sound (n bitmap : Nat) (h : CrossHint) :
    lowerBound n (trivialFloor n bitmap h) (bitmapDomain n bitmap) := by
  unfold trivialFloor;split
  next ok => exact trivial_witness n _ (crossing_sound n bitmap h ok)
  next => intro _ _ _;exact Nat.zero_le _

end SortingCapacityPilot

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

def invTable (n : Nat) (p : List Nat) := (List.range n).map (fun k=>p.idxOf k)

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

namespace SortingCapacityPilot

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

namespace SortingCapacityPilot

namespace Checked

open Sections

def witnessOK (tab : Nat→Row) (i w mask b : Nat) : Ref→Bool
  | .trivial hint => decide (b≤trivialFloor w mask hint)
  | .earlier j rank flip =>
      decide (j<i ∧ (tab j).wires=w ∧ b≤(tab j).bound) && rankOK w (tab j).bitmap mask rank flip

theorem weaker {w b c : Nat} {E : Domain} (le : b≤c) (old : lowerBound w c E) : lowerBound w b E :=
  fun net std works=>Nat.le_trans le (old net std works)

theorem witness_sound (tab : Nat→Row) (i w mask b : Nat) (r : Ref)
    (prior : Prefix tab i) (ok : witnessOK tab i w mask b r=true) : lowerBound w b (bitmapDomain w mask) := by
  cases r with
  | trivial hint => exact weaker (of_decide_eq_true ok) (trivialFloor_sound _ _ _)
  | earlier j rank flip =>
    simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨past,sw,le⟩,mapped⟩:=ok
    have f:=prior j past;unfold Claim at f;rw [sw] at f
    exact weaker le (rankOK_sound _ _ _ _ _ _ mapped f)

def rowOK (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) : Bool :=
  let r:=tab i
  match packets i with
  | .prune pos anchor kids =>
    let n:=r.wires-1
    decide (r.wires=n+1) && pruneOK n r.bitmap r.bound anchor pos (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i n k.mask k.bound ref)
  | .successor hint kids =>
    crossOK r.wires r.bitmap hint && coverOK r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i r.wires k.mask k.bound ref)

theorem row_sound (tab : Nat→Row) (packets : Nat→Packet) : Sound tab (rowOK tab packets) := by
  intro i checked prior;unfold Claim
  unfold rowOK at checked;dsimp only at checked
  cases eq : packets i with
  | prune pos anchor kids =>
    rw [eq] at checked
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨width,check⟩,refs⟩:=checked
    have answer:=prune_checked ((tab i).wires-1) (tab i).bitmap (tab i).bound anchor pos (kids.map Prod.fst)
      check (by
        intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
        exact witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem))
    rw [←width] at answer;exact answer
  | successor hint kids =>
    rw [eq] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨cross,cover⟩,refs⟩:=checked
    apply successor_checked _ _ _ hint cross (kids.map Prod.fst) cover
    intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
    exact witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem)
/-- The only per-section obligation is a successful executable Boolean check.
    No independent section may manufacture its starting prefix. -/

theorem checked_section (tab : Nat→Row) (packets : Nat→Packet) (start count : Nat)
    (prior : Prefix tab start) (passed : sectionOK (rowOK tab packets) start count=true) :
    Prefix tab (start+count) := extend tab _ (row_sound tab packets) start count prior passed

end Checked

end SortingCapacityPilot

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

namespace SortingCapacityPilot.WordGate

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

def good (n a b : Nat) (l : Layout) := (List.range (2^n)).all fun y =>
  decide ((l.down.testBit y = (y.testBit a && !y.testBit b)) ∧
          (l.up.testBit y = (!y.testBit a && y.testBit b)) ∧
          (l.kept.testBit y = true → fastGate a b y = y) ∧
          (l.shift ≤ y → l.down.testBit (y-l.shift) = true →
             fastSwap a b y = y-l.shift ∧ fastGate a b (y-l.shift) = y ∧ fastGate a b y = y))

theorem from_image (n s m a b : Nat) (l : Layout) (hl : good n a b l=true)
    (inc : contains (image s l) m=true) : fastPreOK n s m a b=true := by
  apply List.all_eq_true.mpr; intro y hy
  have h:=of_decide_eq_true (List.all_eq_true.mp hl y hy)
  have bound:=List.mem_range.mp hy
  have eqn : ((image s l) &&& m)=m := of_decide_eq_true inc
  by_cases hm : m.testBit y=true
  · have e:=congrArg (fun v : Nat=>v.testBit y) eqn
    simp only [image,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,hm,Bool.and_true,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    simp only [hm,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq]
    rcases e with left | right
    · simp [left.1,bound,h.2.2.1 left.2]
    · obtain ⟨distance,old,mask⟩:=right
      obtain ⟨swap,gate,stay⟩:=h.2.2.2 distance mask
      have small : y-l.shift<2^n := by omega
      cases src : s.testBit y <;> simp [src,bound,small,old,swap,gate,stay]
  · simp_all

theorem dir_nonempty (n s a b mask : Nat) (agree : ∀ x,x<2^n →
    mask.testBit x=(!x.testBit a && x.testBit b)) (d : dirBit n s a b = true) :
    s &&& mask ≠ 0 := by
  obtain ⟨x,hx,yes⟩:=List.any_eq_true.mp d
  intro e
  have h:=agree x (List.mem_range.mp hx)
  have : (s &&& mask).testBit x = true := by
    simp only [Nat.testBit_and,h,Bool.and_eq_true] at *
    exact ⟨yes.1.1,yes.1.2,yes.2⟩
  simp [e] at this

theorem cover_sound (n s B : Nat) (kids : List GateChild)
    (valid : ∀ a b,a<b → b<n → good n a b (layout n a b)=true)
    (ok : wordCover n s B kids=true) : fastCover n s B kids=true := by
  apply List.all_eq_true.mpr;intro a ha;apply List.all_eq_true.mpr;intro b hb
  have got:=List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb
  split <;> rename_i cond
  · obtain ⟨lt,dab,dba⟩:=cond
    have v:=valid a b lt (List.mem_range.mp hb)
    have info y (hy : y<2^n) := of_decide_eq_true (List.all_eq_true.mp v y (List.mem_range.mpr hy))
    have up:=dir_nonempty n s a b _ (fun y hy=>(info y hy).2.1) dab
    have dn:=dir_nonempty n s b a _ (fun y hy=>((info y hy).1.trans (Bool.and_comm ..))) dba
    have hd : ((s &&& (layout n a b).down) != 0) = true := bne_iff_ne.mpr dn
    have hu : ((s &&& (layout n a b).up) != 0) = true := bne_iff_ne.mpr up
    simp only [lt,ite_true,hd,hu,Bool.true_and] at got
    obtain ⟨k,hk,yk⟩:=List.any_eq_true.mp got
    apply List.any_eq_true.mpr; refine ⟨k,hk,?_⟩
    simp only [Bool.and_eq_true] at yk ⊢
    exact ⟨yk.1,from_image n s k.mask a b _ v yk.2⟩
  · rfl

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

def dimensionOK (n : Nat) := (List.range n).all fun a => (List.range n).all fun b =>
  if a < b then good n a b (layout n a b) else true

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim0 : dimensionOK 0 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim1 : dimensionOK 1 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim2 : dimensionOK 2 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim3 : dimensionOK 3 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim4 : dimensionOK 4 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim5 : dimensionOK 5 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim6 : dimensionOK 6 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim7 : dimensionOK 7 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim8 : dimensionOK 8 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem dim9 : dimensionOK 9 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem valid (n : Nat) (hn : n≤9) (a b : Nat) (hab : a<b) (hb : b<n) :
    good n a b (layout n a b)=true := by
  have d : dimensionOK n = true := by
    have v : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dim0
    · exact dim1
    · exact dim2
    · exact dim3
    · exact dim4
    · exact dim5
    · exact dim6
    · exact dim7
    · exact dim8
    · exact dim9
  simpa [hab] using (List.all_eq_true.mp (List.all_eq_true.mp d a (List.mem_range.mpr (Nat.lt_trans hab hb))) b (List.mem_range.mpr hb))

def packed (t : Nat → Row) (ps : Nat → Packet) (i : Nat) : Bool :=
  let r:=t i
  match ps i with
  | .prune .. => fasterRow t ps i
  | .successor h kids =>
    (decide (r.wires≤9) && crossOK r.wires r.bitmap h && wordCover r.wires r.bitmap r.bound (kids.map Prod.fst)) &&
      kids.all (fun (k,ref)=>witnessOK t i r.wires k.mask k.bound ref)

theorem packed_sound (t : Nat → Row) (ps : Nat → Packet) : Sound t (packed t ps) := by
  intro i test
  apply fast_sound t ps i
  cases h : ps i with
  | prune pos a ks => simpa only [packed,h] using test
  | successor x ks =>
    simp only [packed,h,Bool.and_eq_true,decide_eq_true_eq] at test
    simp only [fasterRow,h,Bool.and_eq_true]
    exact ⟨⟨test.1.1.2,cover_sound _ _ _ _ (valid _ test.1.1.1) test.1.2⟩,test.2⟩

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked Sorting

def swapOK (n a b : Nat) :=
  let l:=layout n a b
  (List.range (2^n)).all fun x=>decide (fastSwap a b x<2^n ∧
    ((fixed n l).testBit x=true → fastSwap a b x=x) ∧
    (l.down.testBit x=true → fastSwap a b x=l.shift+x) ∧
    (l.up.testBit x=true → fastSwap a b x=x-l.shift))

def swp (n a b : Nat) (ha : a<n) (hb : b<n) : WirePerm n where
  atWire:=VV.sw a b
  inject:=VV.sw_inj a b
  inside:=fun i hi=>VV.sw_lt a b i n ha hb hi
  onto:=by
    intro i;exact ⟨VV.sw a b i,by
      by_cases l : i=a <;> by_cases r : i=b <;> by_cases e : a=b <;> simp_all [VV.sw]⟩

theorem under_swap (n a b S k : Nat) (ha : a<n) (hb : b<n) (checked : swapOK n a b=true)
    (prior : lowerBound n k (bitmapDomain n (pull n a b S))) : lowerBound n k (bitmapDomain n S) := by
  apply lower_of_witness (swp n a b ha hb) _ _ prior
  rintro _ ⟨x,hx,mem,rfl⟩
  have info:=of_decide_eq_true (List.all_eq_true.mp checked x (List.mem_range.mpr hx))
  refine ⟨fastSwap a b x,info.1,?_,?_⟩
  · simp only [pull,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Bool.or_eq_true] at mem
    rcases mem with ((⟨s,l⟩|⟨s,l⟩)|⟨⟨_,s⟩,l⟩)
    · rwa [info.2.1 l]
    · rwa [info.2.2.1 l]
    · rwa [info.2.2.2 l]
  · funext j
    change asRow n x (VV.sw a b j) = asRow n (fastSwap a b x) j
    rw [←swap_agrees n a b x ha hb hx]
    by_cases hj : j<n
    · have hj' := VV.sw_lt a b j n ha hb hj
      by_cases l : j=a <;> by_cases r : j=b <;> simp_all [asRow_read,swapWord,pack_bit,VV.sw]
    · have l : j≠a := by omega
      have r : j≠b := by omega
      simp [asRow_read,VV.sw,l,r,hj]

theorem steps_sound (n T k : Nat) (ops : List (Nat×Nat))
    (valid : ∀ a b,a<b → b<n → swapOK n a b=true)
    (legal : ∀ g∈ops, g.1<g.2 ∧ g.2<n)
    (old : lowerBound n k (bitmapDomain n (pullAll n ops T))) : lowerBound n k (bitmapDomain n T) := by
  induction ops with
  | nil => exact old
  | cons h r ih =>
    have e := legal h (by simp)
    exact ih (fun g hg=>legal g (by simp [hg])) (under_swap n h.1 h.2 (pullAll n r T) k (Nat.lt_trans e.1 e.2) e.2 (valid _ _ e.1 e.2) old)

theorem route_sound (n S T rank k : Nat) (valid : ∀ a b,a<b → b<n → swapOK n a b=true)
    (ok : byRoute n S T rank=true) (old : lowerBound n k (bitmapDomain n S)) : lowerBound n k (bitmapDomain n T) := by
  simp only [byRoute,Bool.and_eq_true] at ok
  apply steps_sound n T k (route n rank) valid (fun g hg=>of_decide_eq_true (List.all_eq_true.mp ok.1 g hg))
  apply lower_mono old
  rintro _ ⟨x,hx,m,rfl⟩
  obtain e := of_decide_eq_true ok.2
  have h := congrArg (fun v : Nat => v.testBit x) e
  simp only [Nat.testBit_and,m,Bool.and_true] at h
  exact ⟨x,hx,h,rfl⟩

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

def addr (j x : Nat) := if x.testBit j then x-2^j else x+2^j

def axisOK (n j : Nat) := (List.range (2^n)).all fun x =>
  decide (addr j x < 2^n ∧
    (((2^(2^n)-1) ^^^ plane n j).testBit x=true → addr j x=2^j+x) ∧
    ((plane n j).testBit x=true → addr j x=x-2^j))

theorem axis_mem (n j S x : Nat) (ok : axisOK n j=true) (hx : x<2^n)
    (m : (reflectStep n j S).testBit x=true) : S.testBit (addr j x)=true := by
  have h := of_decide_eq_true (List.all_eq_true.mp ok x (List.mem_range.mpr hx))
  simp only [reflectStep,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.or_eq_true] at m
  rcases m with ⟨v,b⟩ | ⟨⟨_,v⟩,b⟩
  · rwa [h.2.1 b]
  · rwa [h.2.2 b]

def addrList (js : List Nat) (x : Nat) := js.foldl (fun y j=>addr j y) x

theorem reflect_mem (n T : Nat) (js : List Nat) (valid : ∀ j∈js, axisOK n j=true) (x : Nat) (hx : x<2^n)
    (m : (reflected n js T).testBit x=true) : T.testBit (addrList js x)=true := by
  induction js generalizing x with
  | nil => exact m
  | cons j js ih =>
    have v := valid j (by simp)
    have hh := of_decide_eq_true (List.all_eq_true.mp v x (List.mem_range.mpr hx))
    exact ih (fun j h=>valid j (by simp [h])) (addr j x) hh.1 (axis_mem n j _ x v hx m)

def reflectOK (n : Nat) :=
  (List.range n).all (axisOK n) &&
  (List.range (2^n)).all (fun x=>decide (addrList (List.range n) x=2^n-(x+1))) &&
  permOK n (List.range n) (invTable n (List.range n))

theorem inversion (n x : Nat) (hx : x<2^n) :
    imageWord n (List.range n) true x = 2^n-(x+1) := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j<n
  · simp [imageWord,pack_bit,Nat.testBit_two_pow_sub_succ hx,coord,hj,List.getElem?_range]
  · simp [imageWord,pack_bit,Nat.testBit_two_pow_sub_succ hx,hj]

theorem reflected_bound (n T k : Nat) (ok : reflectOK n=true)
    (old : lowerBound n k (bitmapDomain n (reflected n (List.range n) T))) : lowerBound n k (bitmapDomain n T) := by
  simp only [reflectOK,Bool.and_eq_true] at ok
  apply flipped_table_sound n _ T k (List.range n) ok.2 _ old
  apply List.all_eq_true.mpr;intro x hx
  have h:=List.mem_range.mp hx
  cases v : (reflected n (List.range n) T).testBit x with
  | false => simp [v]
  | true =>
    have m:=reflect_mem n T (List.range n) (fun j hj =>List.all_eq_true.mp ok.1.1 j hj) x h v
    have f:=of_decide_eq_true (List.all_eq_true.mp ok.1.2 x hx)
    rw [f] at m
    have small : 2^n-(x+1)<2^n := by omega
    simp [v,inversion n x h,small,m]

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

def geom (n : Nat) :=
  reflectOK n && (List.range n).all (fun a=>(List.range n).all fun b=>if a<b then swapOK n a b else true)

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom0 : geom 0 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom1 : geom 1 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom2 : geom 2 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom3 : geom 3 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom4 : geom 4 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom5 : geom 5 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom6 : geom 6 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom7 : geom 7 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom8 : geom 8 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geom9 : geom 9 = true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem geomOK (n : Nat) (hn : n≤9) : geom n = true := by
  have v : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact geom0
  · exact geom1
  · exact geom2
  · exact geom3
  · exact geom4
  · exact geom5
  · exact geom6
  · exact geom7
  · exact geom8
  · exact geom9


theorem routed_sound (n S T r k : Nat) (f : Bool) (ok : routed n S T r f = true) (old : lowerBound n k (bitmapDomain n S)) :
    lowerBound n k (bitmapDomain n T) := by
  simp only [routed,Bool.and_eq_true,decide_eq_true_eq] at ok
  have gg:=geomOK n ok.1.1
  simp only [geom,Bool.and_eq_true] at gg
  have sw (a b : Nat) (hab : a<b) (hb : b<n) : swapOK n a b=true := by
    simpa [hab] using List.all_eq_true.mp (List.all_eq_true.mp gg.2 a (List.mem_range.mpr (Nat.lt_trans hab hb))) b (List.mem_range.mpr hb)
  have h:=route_sound _ _ _ _ _ sw ok.2 old
  cases f with
  | false => exact h
  | true => exact reflected_bound n T k gg.1 h

theorem route_witness_sound (t : Nat→Row) (i w m b : Nat) (r : Ref) (p : Prefix t i) (ok : routeWitness t i w m b r=true) :
    lowerBound w b (bitmapDomain w m) := by
  cases r with
  | trivial h => exact weaker (of_decide_eq_true ok) (trivialFloor_sound _ _ _)
  | earlier j rank flip =>
    simp only [routeWitness,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h:=p j ok.1.1
    unfold Claim at h
    rw [ok.1.2.1] at h
    exact routed_sound _ _ _ _ _ flip ok.2 (weaker ok.1.2.2 h)

def newRow (t : Nat→Row) (p : Nat→Packet) (i : Nat) :=
  let r:=t i
  match p i with
  | .prune pos anchor kids =>
    let n:=r.wires-1
    decide (r.wires=n+1) && pruneOK n r.bitmap r.bound anchor pos (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>routeWitness t i n k.mask k.bound ref)
  | .successor h kids =>
    decide (r.wires≤9) && crossOK r.wires r.bitmap h && wordCover r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>routeWitness t i r.wires k.mask k.bound ref)

theorem new_sound (tab : Nat→Row) (packets : Nat→Packet) : Sound tab (newRow tab packets) := by
  intro i checked prior
  unfold Claim
  cases eq : packets i with
  | prune pos anchor kids =>
    simp only [newRow,eq,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨width,check⟩,refs⟩:=checked
    have ans:=prune_checked ((tab i).wires-1) (tab i).bitmap (tab i).bound anchor pos (kids.map Prod.fst) check (by
      intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
      exact route_witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem))
    rw [←width] at ans;exact ans
  | successor hint kids =>
    simp only [newRow,eq,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨size,cross⟩,cover⟩,refs⟩:=checked
    apply successor_checked _ _ _ hint cross (kids.map Prod.fst)
      (cover_fast_sound _ _ _ _ (cover_sound _ _ _ _ (valid _ size) cover))
    intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
    exact route_witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem)

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

def walkAddr (ops : List (Nat×Nat)) (x : Nat) := ops.foldl (fun y ab=>fastSwap ab.1 ab.2 y) x

theorem pull_point (n a b S x : Nat) (ok : swapOK n a b=true) (hx : x<2^n)
    (mem : (pull n a b S).testBit x=true) : S.testBit (fastSwap a b x)=true := by
  have info:=of_decide_eq_true (List.all_eq_true.mp ok x (List.mem_range.mpr hx))
  simp only [pull,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.or_eq_true] at mem
  rcases mem with ((⟨s,l⟩|⟨s,l⟩)|⟨⟨_,s⟩,l⟩)
  · rwa [info.2.1 l]
  · rwa [info.2.2.1 l]
  · rwa [info.2.2.2 l]

theorem walk_point (n S : Nat) (ops : List (Nat×Nat)) (checked : ∀ g∈ops,swapOK n g.1 g.2=true)
    (x : Nat) (hx : x<2^n) (m : (pullAll n ops S).testBit x=true) :
    walkAddr ops x<2^n ∧ S.testBit (walkAddr ops x)=true := by
  induction ops generalizing x with
  | nil => exact ⟨hx,m⟩
  | cons g gs ih =>
    have ok:=checked g (by simp)
    have pair:=of_decide_eq_true (List.all_eq_true.mp ok x (List.mem_range.mpr hx))
    exact ih (fun g h=>checked g (by simp [h])) (fastSwap g.1 g.2 x) pair.1 (pull_point _ _ _ _ _ ok hx m)

def projectOK (n j : Nat) (hi : Bool) :=
  (List.range (2^n)).all fun y=>decide (walkAddr (shifts n j) (offset n hi + y)=insertWord n j hi y)

def projections (n : Nat) := (List.range (n+1)).all fun j=>projectOK n j false && projectOK n j true

theorem project_sound (n j src sm : Nat) (hi : Bool) (v : ∀ a b,a<b → b<n+1 → swapOK (n+1) a b=true)
    (pj : projectOK n j hi=true) (inc : contains (project n j hi src) sm=true) : childOK n src sm j hi=true := by
  apply List.all_eq_true.mpr;intro y hy
  have h:=List.mem_range.mp hy
  by_cases m : sm.testBit y=true
  · have eqn := of_decide_eq_true inc
    have e:=congrArg (fun x : Nat=>x.testBit y) eqn
    simp only [Nat.testBit_and,m,Bool.and_true,project,Nat.testBit_shiftRight] at e
    have bound : offset n hi+y<2^(n+1) := by
      cases hi <;> simp [offset,Nat.pow_succ] <;> omega
    have ok (g : Nat×Nat) (hg : g∈shifts n j) : swapOK (n+1) g.1 g.2=true := by
      simp only [shifts,List.mem_map,List.mem_reverse,List.mem_filter,List.mem_range] at hg
      obtain ⟨i,⟨lim,_⟩,rfl⟩:=hg
      exact v i (i+1) (by omega) (by omega)
    have u:=walk_point _ _ _ ok _ bound e
    rw [of_decide_eq_true (List.all_eq_true.mp pj y hy)] at u
    simp [m,u.1,u.2]
  · simp_all

theorem prune_word_sound (n src b anc : Nat) (pos : Bool) (ks : List PruneKid) (d : projections n=true)
    (v : ∀ a b,a<b → b<n+1 → swapOK (n+1) a b=true) (ok : pruneWord n src b anc pos ks=true) :
    pruneOK n src b anc pos ks=true := by
  simp only [pruneWord,Bool.and_eq_true] at ok
  simp only [pruneOK,Bool.and_eq_true]
  refine ⟨ok.1,List.all_eq_true.mpr ?_⟩;intro e he
  have each:=List.all_eq_true.mp ok.2 e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at each ⊢
  have lim:=each.1.1.1
  have inside : phys n pos e.slot<n+1 := by
    cases pos <;> simp [phys,mirror] <;> omega
  have dh:=List.all_eq_true.mp d _ (List.mem_range.mpr inside)
  have good : projectOK n (phys n pos e.slot) pos=true := by
    cases pos <;> simp only [Bool.and_eq_true] at dh <;> first | exact dh.1 | exact dh.2
  exact ⟨each.1,project_sound n (phys n pos e.slot) src e.mask pos v good each.2⟩

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj0 : projections 0=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj1 : projections 1=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj2 : projections 2=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj3 : projections 3=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj4 : projections 4=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj5 : projections 5=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj6 : projections 6=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj7 : projections 7=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem proj8 : projections 8=true := by decide +kernel

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem allProj (n : Nat) (hn : n≤8) : projections n = true := by
  have z : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proj0
  · exact proj1
  · exact proj2
  · exact proj3
  · exact proj4
  · exact proj5
  · exact proj6
  · exact proj7
  · exact proj8


def wholeRow (t : Nat→Row) (p : Nat→Packet) (i : Nat) :=
  let r:=t i
  match p i with
  | .successor .. => newRow t p i
  | .prune pos anchor kids =>
    let n:=r.wires-1
    decide (r.wires=n+1 ∧ n≤8) && pruneWord n r.bitmap r.bound anchor pos (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>routeWitness t i n k.mask k.bound ref)

theorem whole_sound (t : Nat→Row) (p : Nat→Packet) : Sound t (wholeRow t p) := by
  intro i checked prior
  cases eq : p i with
  | successor h ks => exact new_sound t p i (by simpa only [wholeRow,eq] using checked) prior
  | prune pos anc ks =>
    simp only [wholeRow,eq,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨width,lim⟩,ok⟩,refs⟩:=checked
    let n:=(t i).wires-1
    have gg:=geomOK (n+1) (by dsimp [n];omega)
    simp only [geom,Bool.and_eq_true] at gg
    have sw (a b : Nat) (hab : a<b) (hb : b<n+1) : swapOK (n+1) a b=true := by
      simpa [hab] using List.all_eq_true.mp (List.all_eq_true.mp gg.2 a (List.mem_range.mpr (Nat.lt_trans hab hb))) b (List.mem_range.mpr hb)
    have check:=prune_word_sound n (t i).bitmap (t i).bound anc pos (ks.map Prod.fst) (allProj n lim) sw ok
    have ans:=prune_checked n (t i).bitmap (t i).bound anc pos (ks.map Prod.fst) check (by
      intro k hk;obtain ⟨⟨_,ref⟩,mem,rfl⟩:=List.mem_map.mp hk
      exact route_witness_sound _ _ _ _ _ ref prior (List.all_eq_true.mp refs _ mem))
    change lowerBound (t i).wires (t i).bound (bitmapDomain (t i).wires (t i).bitmap)
    dsimp [n] at ans;rw [←width] at ans;exact ans

end SortingCapacityPilot.WordGate

open SortingCapacityPilot SortingCapacityPilot.Sections SortingCapacityPilot.Checked SortingCapacityPilot.WordGate
open Sorting.Nine.Compute
theorem Sorting.nine_witness_sound : Sorting.nine_witness_sound.Statement := by
  intro i _ p ok prior
  have converted : wholeRow rows (fun _ => p) i = true := by
    cases p <;> exact ok
  exact whole_sound rows (fun _ => p) i converted prior
