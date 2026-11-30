import Proofs.HarderPolarityPilot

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
