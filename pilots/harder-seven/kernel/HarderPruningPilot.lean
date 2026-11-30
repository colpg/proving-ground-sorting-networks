import Proofs.vv
import Proofs.HarderCapacityPilot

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
