import Sorting.Statements
namespace KardashevTwoValueCut


def asPair {n} (c : Sortnet.Comparator n) : Sorting.Comparator := (c.i.val,c.j.val)

theorem step_eq {n} (c : Sortnet.Comparator n) (v : Fin n → Nat) :
    Sorting.step (asPair c) (List.ofFn v) = List.ofFn (c.apply v) := by
  have ci := c.i.isLt
  have cj := c.j.isLt
  have less : c.i.val<c.j.val := c.lt
  have getD (q : Fin n) : (List.ofFn v).getD q.val 0 = v q := by
    simp [List.getD_eq_getElem?_getD,q.isLt]
  simp only [Sorting.step, asPair,List.length_ofFn, ci,cj,and_self,ite_true,getD]
  apply List.ext_getElem
  · simp
  · intro k left right
    have hk : k<n := by simpa using right
    by_cases a : k=c.i.val
    · subst k
      simp [List.getElem_ofFn,Sortnet.Comparator.apply,Nat.ne_of_gt less]
    · by_cases b : k=c.j.val
      · subst k
        simp [List.getElem_ofFn,Sortnet.Comparator.apply,Fin.ext_iff,a]
      · simp [List.getElem_ofFn,Sortnet.Comparator.apply,Fin.ext_iff,a,b,Ne.symm a,Ne.symm b]

theorem run_eq {n} (net : Sortnet.Network n) (v : Fin n → Nat) :
    Sorting.run (net.map asPair) (List.ofFn v) = List.ofFn (net.eval v) := by
  induction net generalizing v with
  | nil => rfl
  | cons hd tl ih =>
    change Sorting.run (tl.map asPair) (Sorting.step (asPair hd) (List.ofFn v)) = List.ofFn (Sortnet.Network.eval tl (hd.apply v))
    rw [step_eq,ih]

theorem sorted_iff {n} (f : Fin n → Nat) :
    (List.ofFn f).Pairwise (· ≤ ·) ↔ ∀ a b : Fin n, a≤b → f a≤f b := by
  constructor
  · intro sorted a b le
    rcases Nat.eq_or_lt_of_le le with e|lt
    · have eq : a=b := Fin.ext e
      simp [eq]
    · have pair:=List.pairwise_iff_getElem.mp sorted a.val b.val
        (by simp) (by simp) lt
      simpa only [List.getElem_ofFn] using pair
  · intro mono
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa only [List.getElem_ofFn] using mono
      ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (Nat.le_of_lt lt)

theorem agrees {n} (net : Sortnet.Network n) :
    Sorting.Sorts n (net.map asPair) ↔ net.Sorts := by
  constructor
  · intro sorts v
    apply (sorted_iff _).mp
    rw [← run_eq]
    exact sorts _ (List.length_ofFn)
  · intro sorts v len
    let f : Fin n → Nat := fun i=>v[i.val]'(by omega)
    have hv : List.ofFn f=v := by
      apply List.ext_getElem
      · simp [len]
      · intro i h h';simp [f,List.getElem_ofFn]
    rw [← hv,run_eq]
    exact (sorted_iff _).mpr (sorts f)

theorem lift_net {n} (net : Sorting.Network) (valid : ∀ c∈net,c.1<c.2 ∧ c.2<n) :
    ∃ w : Sortnet.Network n, w.map asPair=net := by
  induction net with
  | nil => exact ⟨[],rfl⟩
  | cons c rest ih =>
    obtain ⟨lt,hn⟩:=valid c (by simp)
    obtain ⟨w,hw⟩:=ih (fun c mem=>valid c (by simp [mem]))
    let k : Sortnet.Comparator n := ⟨⟨c.1,Nat.lt_trans lt hn⟩,⟨c.2,hn⟩,lt⟩
    exact ⟨k::w,by simp [hw,asPair,k]⟩

theorem lower_iff (n m : Nat) :
    (¬ Sorting.HasSorter n m) ↔ ∀ net : Sortnet.Network n, net.Sorts → m<net.length := by
  constructor
  · intro lower net sorts
    by_cases le : net.length≤m
    · apply False.elim (lower ?_)
      exact ⟨net.map asPair,by simpa using le,by
        intro c mem
        obtain ⟨x,_,rfl⟩:=List.mem_map.mp mem
        exact ⟨x.lt,x.j.isLt⟩,(agrees net).mpr sorts⟩
    · omega
  · rintro bound ⟨net,le,valid,sorts⟩
    obtain ⟨w,rfl⟩:=lift_net net valid
    have lt:=bound w ((agrees w).mp sorts)
    simp only [List.length_map] at le
    omega

theorem bridge (h : Sortnet.MainStatement) (low : Sorting.low_11.Statement) : Sorting.s13_ge_44.Statement :=
  (lower_iff 13 43).mpr (h ((lower_iff 11 34).mp low))

end KardashevTwoValueCut
theorem Sorting.s13_44_by_two_values (eleven : Sorting.low_11.Statement) (two : Sorting.s13_two_value.Statement)
    (prune : Sorting.s13_pruning.Statement) : Sorting.s13_ge_44.Statement :=
  KardashevTwoValueCut.bridge (prune two) eleven
