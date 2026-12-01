import Sorting.Statements
import Proofs.vv
namespace BudgetFinalBridge

/- A portable ingredient for the nine-wire Huffman rule. This is not low_9.
   A possible origin of the largest selected input carries one unit initially.
   After d gates an origin carries 2^(d - number of gates on its path).
   A gate touching its path preserves that weight and sends the origin to the
   high output; every untouched path doubles its weight. The mass at each wire
   can at most double in one step, including when two groups coalesce. -/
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


/- Local integration pilot, not an answer under low_9's current allowed
   imports. VV.pos, VV.met, VV.small and VV.small_length are the maintainer's
   published and officially accepted Van Voorhis construction. -/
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

end BudgetFinalBridge

theorem Sorting.nine_root_bridge : Sorting.nine_root_bridge.Statement := by
  intro row
  exact BudgetFinalBridge.SortingCapacityPilot.bitmap_excludes_short_sorter 9 (Sorting.Nine.table 12358).bitmap 25 24 row (by decide)
