import Sorting.Statements

open Sorting

private def sgInputs : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (sgInputs n).map (0 :: ·) ++ (sgInputs n).map (1 :: ·)

private theorem sgLength : ∀ n v, v ∈ sgInputs n → v.length = n := by
  intro n
  induction n with
  | zero => simp [sgInputs]
  | succ n ih =>
    intro v h
    simp only [sgInputs, List.mem_append, List.mem_map] at h
    rcases h with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩ <;> simp [ih w hw]

private def sgGates (n : Nat) : List Comparator :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i,j)

private theorem sgMember {c : Comparator} {n : Nat} (h : c.1 < c.2 ∧ c.2 < n) :
    c ∈ sgGates n := by
  exact List.mem_flatMap.mpr ⟨c.2,List.mem_range.mpr h.2,
    List.mem_map.mpr ⟨c.1,List.mem_range.mpr h.1,rfl⟩⟩

private def sgFails (gs : List Comparator) (rows : List (List Nat)) : Nat → Bool
  | 0 => rows.any fun r => !decide (r.Pairwise (· ≤ ·))
  | k+1 => (rows.any fun r => !decide (r.Pairwise (· ≤ ·))) &&
      gs.all fun c => sgFails gs (rows.map (step c)) k

private theorem sgWitness {gs : List Comparator} {rows : List (List Nat)} {k : Nat}
    (hf : sgFails gs rows k = true) (cs : Network) (hl : cs.length ≤ k)
    (hg : ∀ c ∈ cs, c ∈ gs) : ∃ row ∈ rows, ¬ (run cs row).Pairwise (· ≤ ·) := by
  induction k generalizing cs rows with
  | zero =>
    have hnil : cs = [] := by simpa using hl
    subst cs
    simpa [sgFails, run] using hf
  | succ k ih =>
    obtain ⟨now, next⟩ := Bool.and_eq_true_iff.mp hf
    cases cs with
    | nil => simpa [run] using now
    | cons c cs =>
      have stepOK := List.all_eq_true.mp next c (hg c (by simp))
      obtain ⟨w,hw,hn⟩ := ih stepOK cs (by simpa using hl)
        (fun d hd => hg d (List.mem_cons_of_mem _ hd))
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact ⟨v,hv,hn⟩

private theorem sgLower (n s : Nat) (h : sgFails (sgGates n) (sgInputs n) s = true) :
    ¬ HasSorter n s := by
  intro ⟨cs,hl,hg,hs⟩
  obtain ⟨v,hv,hn⟩ := sgWitness h cs hl (fun c hc => sgMember (hg c hc))
  exact hn (hs v (sgLength n v hv))

private theorem upper : HasSorter 4 5 := by
  refine ⟨[(0,1), (2,3), (0,2), (1,3), (1,2)], by decide, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro v hv
    cases v with
    | nil => simp_all
    | cons a v =>
      cases v with
      | nil => simp_all
      | cons b v =>
        cases v with
        | nil => simp_all
        | cons c v =>
          cases v with
          | nil => simp_all
          | cons d v =>
            cases v with
            | cons z zs => simp_all
            | nil =>
              simp [run, step, List.set, List.getD]
              repeat' constructor <;> omega

theorem Sorting.exact_4 : Sorting.exact_4.Statement :=
  ⟨upper, sgLower 4 4 (by decide +kernel)⟩
