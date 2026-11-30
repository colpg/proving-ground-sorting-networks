import Proofs.HarderShufflePilot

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
