import Sorting.TraceSoundStatements


namespace TraceWitnessGlue
open S11K Sorting.TraceSound
private theorem zeroBound (w set : Nat) : Lower w 0 set := by
  intro net _ _; exact Nat.zero_le _
private theorem selectN (b : Bool) (x y : Nat) : selN b x y = (if b then x else y) := by cases b <;> rfl
private theorem natBeq (x y : Nat) : Nat.beq x y = decide (x=y) := by
  cases h : Nat.beq x y
  · simp [Nat.ne_of_beq_eq_false h]
  · simp [Nat.eq_of_beq_eq_true h]
theorem assemble (collision : Sorting.low9_step_collision.Statement) (refs : Sorting.low9_step_refs.Statement)
    (t i) (prior : Prior t i) : Witnesses t i := by
  intro w hw set v
  by_cases ref : v.1 ≤ 1
  · exact refs t i prior w hw set v ref
  · unfold S11K.wbound
    simp only [selectN,Nat.ble_eq,natBeq,decide_eq_true_eq,if_neg ref,S11K.andB_eq]
    by_cases two : v.1 = 2
    · simp only [if_pos two]; exact zeroBound _ _
    · simp only [if_neg two]
      split
      · next ok =>
          have : S11K.colOK w set (Nat.div v.2.1 4096) (Nat.mod v.2.1 4096)=true :=
            (Bool.and_eq_true_iff.mp ok).2
          exact collision _ _ _ _ this
      · exact zeroBound _ _
end TraceWitnessGlue

theorem Sorting.low9_trace_sound_by_rules
    (collision : Sorting.low9_step_collision.Statement)
    (refs : Sorting.low9_step_refs.Statement)
    (succ : Sorting.low9_step_successor.Statement)
    (prune : Sorting.low9_step_prune.Statement)
    (readout : Sorting.low9_step_readout.Statement) : Sorting.low9_trace_sound.Statement := by
  intro t checks width cost
  have all (i : Nat) (hi : i < 12349) : Sorting.TraceSound.Claim t i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨d,checked⟩ := checks i (Nat.zero_le _) hi
      have witnesses := TraceWitnessGlue.assemble collision refs t i (fun j hj => ih j hj (Nat.lt_trans hj hi))
      by_cases isSucc : d.1 = 2
      · exact succ collision t i d isSucc checked witnesses
      · exact prune t i d isSucc checked witnesses
  have root := all 12348 (by decide)
  unfold Sorting.TraceSound.Claim at root
  rw [width,cost] at root
  exact readout _ root
