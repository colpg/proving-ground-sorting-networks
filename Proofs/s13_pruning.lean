import Sorting.Statements
/- Core-Lean port of the two-value proof by Tejasvi Singh Tomar, Apache-2.0, tejasvi/sortnet13-two-value at 198b4237afe8cffd55c5fb1470912ec83de57d07. Port and registry adapter by kardashev. -/


namespace Sortnet

variable {n : Nat}


def GNetwork.SortsBy (G : GNetwork n) (ψ : Fin n → Nat) : Prop :=
  ∀ v : Fin n → Nat, ∀ i j : Fin n, ψ i ≤ ψ j → G.eval v i ≤ G.eval v j

theorem Network.eval_cons (c : Comparator n) (S : Network n) (v : Fin n → Nat) :
    Network.eval (c :: S) v = Network.eval S (c.apply v) := rfl

theorem GNetwork.eval_cons' (c : GComparator n) (G : GNetwork n) (v : Fin n → Nat) :
    GNetwork.eval (c :: G) v = GNetwork.eval G (c.apply v) := rfl


theorem untangle_step (c : GComparator n) (ρ0 : WirePerm (Fin n)) :
    ∃ (c' : Comparator n) (ρ1 : WirePerm (Fin n)),
      ∀ w : Fin n → Nat, ∀ k, c'.apply w (ρ1 k) = c.apply (w ∘ ρ0) k := by
  have hne : ρ0 c.lo ≠ ρ0 c.hi := fun h => c.ne (ρ0.injective h)
  rcases Fin.lt_or_lt_of_ne hne with hlt | hgt
  · refine ⟨⟨ρ0 c.lo, ρ0 c.hi, hlt⟩, ρ0, fun w k => ?_⟩
    simp only [Comparator.apply, GComparator.apply, Function.comp, ρ0.eq_iff]
  · refine ⟨⟨ρ0 c.hi, ρ0 c.lo, hgt⟩, (WirePerm.swap c.lo c.hi).trans ρ0, fun w k => ?_⟩
    simp only [Comparator.apply, GComparator.apply, Function.comp, WirePerm.trans_apply,
      ρ0.eq_iff]
    by_cases h1 : k = c.lo
    · subst h1
      simp [WirePerm.swap_apply_left, Nat.min_comm]
    · by_cases h2 : k = c.hi
      · subst h2
        simp [WirePerm.swap_apply_right, Nat.max_comm, c.ne, Ne.symm c.ne]
      · rw [WirePerm.swap_apply_of_ne_of_ne h1 h2]
        simp [h1, h2]


theorem untangle (G : GNetwork n) (ρ0 : WirePerm (Fin n)) :
    ∃ (S : Network n) (ρ : WirePerm (Fin n)), S.length = G.length ∧
      ∀ w : Fin n → Nat, ∀ k, S.eval w (ρ k) = G.eval (w ∘ ρ0) k := by
  induction G generalizing ρ0 with
  | nil => exact ⟨[], ρ0, rfl, fun w k => rfl⟩
  | cons c G ih =>
    obtain ⟨c', ρ1, hc⟩ := untangle_step c ρ0
    obtain ⟨S, ρ, hlen, hS⟩ := ih ρ1
    refine ⟨c' :: S, ρ, by simp [hlen], fun w k => ?_⟩
    rw [Network.eval_cons, hS, GNetwork.eval_cons']
    congr 1
    funext k'
    exact hc w k'


theorem Network.eval_val (S : Network n) : S.eval (fun k : Fin n => (k : Nat)) = fun k : Fin n => (k : Nat) := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    rw [Network.eval_cons]
    have : c.apply (fun k : Fin n => (k : Nat)) = fun k : Fin n => (k : Nat) := by
      funext k
      have hlt : (c.i : Nat) < c.j := c.lt
      simp only [Comparator.apply]
      split
      · rename_i h1; subst h1; exact Nat.min_eq_left (Nat.le_of_lt hlt)
      · split
        · rename_i h2; subst h2; exact Nat.max_eq_right (Nat.le_of_lt hlt)
        · rfl
    rw [this, ih]


theorem exists_sorts_of_sortsBy (G : GNetwork n) (ψ : Fin n → Nat) (hG : G.SortsBy ψ) :
    ∃ S : Network n, S.length = G.length ∧ S.Sorts := by
  obtain ⟨S, ρ, hlen, hS⟩ := untangle G 1
  refine ⟨S, hlen, ?_⟩
  have hS' : ∀ w a, S.eval w a = G.eval w (ρ.symm a) := by
    intro w a
    have := hS w (ρ.symm a)
    rw [WirePerm.apply_symm_apply] at this
    rw [this]; rfl
  let π : Fin n → Nat := fun a => ψ (ρ.symm a)
  have hA : ∀ w a b, π a ≤ π b → S.eval w a ≤ S.eval w b := by
    intro w a b hab
    rw [hS', hS']
    exact hG w _ _ hab
  have hB : ∀ a b, π a ≤ π b → a ≤ b := by
    intro a b hab
    have := hA (fun k : Fin n => (k : Nat)) a b hab
    rw [Network.eval_val] at this
    exact this
  intro w a b hab
  apply hA
  apply Classical.byContradiction
  intro h
  have h := Nat.not_le.mp h
  have := Fin.le_antisymm hab (hB b a (Nat.le_of_lt h))
  subst this
  exact Nat.lt_irrefl _ h

end Sortnet




namespace Sortnet

variable {n : Nat}


def Comparator.toG (c : Comparator n) : GComparator n := ⟨c.i, c.j, Fin.ne_of_lt c.lt⟩

theorem Network.toG_nil : Network.toG ([] : Network n) = [] := rfl

theorem Network.toG_cons (c : Comparator n) (net : Network n) :
    Network.toG (c :: net) = c.toG :: net.toG := rfl

theorem Comparator.toG_apply (c : Comparator n) (v : Fin n → Nat) : c.toG.apply v = c.apply v := rfl

theorem Network.eval_toG (net : Network n) (v : Fin n → Nat) : net.toG.eval v = net.eval v := by
  induction net generalizing v with
  | nil => rfl
  | cons c net ih =>
    rw [Network.toG_cons, GNetwork.eval_cons', Comparator.toG_apply, ih]; rfl




def Comparator.Swaps (c : Comparator n) (pM pm : Fin n) : Prop := pM = c.i ∨ (pm = c.i ∧ pM ≠ c.j)

instance (c : Comparator n) (pM pm : Fin n) : Decidable (c.Swaps pM pm) := by
  unfold Comparator.Swaps; infer_instance


def Comparator.tau (c : Comparator n) (pM pm : Fin n) : WirePerm (Fin n) :=
  if c.Swaps pM pm then WirePerm.swap c.i c.j else 1

theorem Comparator.tau_tau (c : Comparator n) (pM pm x : Fin n) :
    c.tau pM pm (c.tau pM pm x) = x := by
  unfold Comparator.tau; split <;> simp

theorem Comparator.touch_spec (c : Comparator n) {M m : Nat} {v : Fin n → Nat} {pM pm : Fin n}
    (hv : Config M m v pM pm) (ht : c.toG.Touch pM pm) :
    c.toG.moveM pM = c.tau pM pm pM ∧ c.toG.movem pM pm = c.tau pM pm pm ∧
      ∀ z, c.apply v z = v (c.tau pM pm z) := by
  obtain ⟨hne, hM, hm, hlt, hoth⟩ := hv
  have hij : c.i ≠ c.j := Fin.ne_of_lt c.lt
  simp only [GComparator.Touch, GComparator.moveM, GComparator.movem, Comparator.toG] at ht ⊢
  by_cases hs : c.Swaps pM pm
  · rw [Comparator.tau, ite_eq_left hs]
    rcases hs with h | ⟨h1, h2⟩
    · subst h
      have hvj : c.apply v c.j = v c.i ∧ c.apply v c.i = v c.j := by
        have : v c.j < M := by
          by_cases hj : c.j = pm
          · rw [hj, hm]; exact hlt
          · have := hoth c.j (Ne.symm hij) hj; omega
        simp only [Comparator.apply, ite_eq_right (Ne.symm hij)]
        constructor <;> simp <;> omega
      refine ⟨by simp, ?_, ?_⟩
      · by_cases hpj : pm = c.j
        · subst hpj; simp
        · have hpi : pm ≠ c.i := Ne.symm hne
          simp [hpj, hpi, WirePerm.swap_apply_of_ne_of_ne hpi hpj]
      · intro z
        by_cases hzi : z = c.i
        · subst hzi; simp [hvj.2]
        · by_cases hzj : z = c.j
          · subst hzj; simp [hvj.1]
          · rw [WirePerm.swap_apply_of_ne_of_ne hzi hzj]
            simp [Comparator.apply, hzi, hzj]
    · subst h1
      have hpMi : pM ≠ c.i := hne
      have hvj : v c.j < m := hoth c.j (Ne.symm h2) (Ne.symm hij)
      refine ⟨by simp [hpMi, h2, WirePerm.swap_apply_of_ne_of_ne hpMi h2], by simp [hpMi, h2], ?_⟩
      intro z
      by_cases hzi : z = c.i
      · subst hzi; simp [Comparator.apply]; omega
      · by_cases hzj : z = c.j
        · subst hzj; simp [Comparator.apply, Ne.symm hij]; omega
        · rw [WirePerm.swap_apply_of_ne_of_ne hzi hzj]
          simp [Comparator.apply, hzi, hzj]
  · rw [Comparator.tau, ite_eq_right hs]
    simp only [Comparator.Swaps, not_or, not_and, Decidable.not_not] at hs
    obtain ⟨hpMi, hs2⟩ := hs
    have hfix : ∀ z, c.apply v z = v z := by
      have hle : v c.i ≤ v c.j := by
        by_cases hpMj : pM = c.j
        · rw [← hpMj, hM]
          by_cases hi : c.i = pm
          · rw [hi, hm]; exact Nat.le_of_lt hlt
          · have := hoth c.i (Ne.symm hpMi) hi; omega
        · have hpmi : pm ≠ c.i := fun h => hpMj (hs2 h)
          have hpmj : pm = c.j := by
            rcases ht with h | h | h | h
            · exact absurd h hpMi
            · exact absurd h hpMj
            · exact absurd h hpmi
            · exact h
          rw [← hpmj, hm]
          exact Nat.le_of_lt (hoth c.i (Ne.symm hpMi) (Ne.symm hpmi))
      intro z
      simp only [Comparator.apply]
      split
      · rename_i h1; subst h1; exact Nat.min_eq_left hle
      · split
        · rename_i h2; subst h2; exact Nat.max_eq_right hle
        · rfl
    refine ⟨?_, ?_, fun z => by simp [hfix z]⟩
    · by_cases hpMj : pM = c.j
      · simp [hpMj]
      · simp [hpMi, hpMj]
    · by_cases hpMj : pM = c.j
      · by_cases hpmi : pm = c.i
        · simp [hpMj, hpmi]
        · have hpmj : pm ≠ c.j := fun h => hne (hpMj.trans h.symm)
          simp [hpMj, hpmi, hpmj]
      · have hpmi : pm ≠ c.i := fun h => hpMj (hs2 h)
        have hpmj : pm = c.j := by
          rcases ht with h | h | h | h
          · exact absurd h hpMi
          · exact absurd h hpMj
          · exact absurd h hpmi
          · exact h
        simp [hpMi, hpMj, hpmj]

theorem Comparator.notouch_spec (c : Comparator n) {pM pm : Fin n} (ht : ¬ c.toG.Touch pM pm) :
    c.toG.moveM pM = pM ∧ c.toG.movem pM pm = pm := by
  simp only [GComparator.Touch, not_or] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  simp [GComparator.moveM, GComparator.movem, h1, h2, h3, h4]




def emb : Fin n → Fin (n + 2) := Fin.castLE (Nat.le_add_right n 2)

theorem emb_val (k : Fin n) : (emb k).val = k.val := rfl


def keptC (φ : WirePerm (Fin (n + 2))) (c : Comparator (n + 2)) (h1 : (φ c.i).val < n)
    (h2 : (φ c.j).val < n) : GComparator n :=
  ⟨⟨(φ c.i).val, h1⟩, ⟨(φ c.j).val, h2⟩, fun e => by
    have h : (φ c.i).val = (φ c.j).val := Fin.mk.inj e
    exact Fin.ne_of_lt c.lt (φ.injective (Fin.ext h))⟩


def pruneFrom : Network (n + 2) → WirePerm (Fin (n + 2)) → Fin (n + 2) → Fin (n + 2) → GNetwork n
  | [], _, _, _ => []
  | c :: net, φ, pM, pm =>
    if c.toG.Touch pM pm then
      pruneFrom net (φ * c.tau pM pm) (c.toG.moveM pM) (c.toG.movem pM pm)
    else if h : (φ c.i).val < n ∧ (φ c.j).val < n then
      keptC φ c h.1 h.2 :: pruneFrom net φ pM pm
    else pruneFrom net φ pM pm


def finalPerm : Network (n + 2) → WirePerm (Fin (n + 2)) → Fin (n + 2) → Fin (n + 2) →
    WirePerm (Fin (n + 2))
  | [], φ, _, _ => φ
  | c :: net, φ, pM, pm =>
    if c.toG.Touch pM pm then
      finalPerm net (φ * c.tau pM pm) (c.toG.moveM pM) (c.toG.movem pM pm)
    else finalPerm net φ pM pm

theorem val_lt_of_ne {φ : WirePerm (Fin (n + 2))} {pM pm z : Fin (n + 2)}
    (hφ : φ pM = Fin.last (n + 1) ∧ φ pm = (Fin.last n).castSucc) (h1 : z ≠ pM) (h2 : z ≠ pm) :
    (φ z).val < n := by
  have a1 : φ z ≠ Fin.last (n + 1) := fun h => h1 (φ.injective (h.trans hφ.1.symm))
  have a2 : φ z ≠ (Fin.last n).castSucc := fun h => h2 (φ.injective (h.trans hφ.2.symm))
  have b1 : (φ z).val ≠ n + 1 := fun h => a1 (Fin.ext (by simp [h]))
  have b2 : (φ z).val ≠ n := fun h => a2 (Fin.ext (by simp [h]))
  have := (φ z).isLt
  omega

theorem pruneFrom_spec (net : Network (n + 2)) :
    ∀ (φ : WirePerm (Fin (n + 2))) (pM pm : Fin (n + 2)),
      (φ pM = Fin.last (n + 1) ∧ φ pm = (Fin.last n).castSucc) →
      ∀ {M m : Nat} (v : Fin (n + 2) → Nat), Config M m v pM pm →
      ∀ (u : Fin n → Nat), (∀ k, u k = v (φ.symm (emb k))) →
      (pruneFrom net φ pM pm).length + costFrom net.toG pM pm = net.length ∧
        ∀ k, (pruneFrom net φ pM pm).eval u k = net.eval v ((finalPerm net φ pM pm).symm (emb k)) := by
  induction net with
  | nil =>
    intro φ pM pm _ M m v _ u hu
    exact ⟨rfl, fun k => hu k⟩
  | cons c net ih =>
    intro φ pM pm hφ M m v hv u hu
    by_cases ht : c.toG.Touch pM pm
    · obtain ⟨e1, e2, e3⟩ := c.touch_spec hv ht
      have hφ' : (φ * c.tau pM pm) (c.toG.moveM pM) = Fin.last (n + 1) ∧
          (φ * c.tau pM pm) (c.toG.movem pM pm) = (Fin.last n).castSucc := by
        rw [WirePerm.mul_apply, WirePerm.mul_apply, e1, e2, c.tau_tau, c.tau_tau]
        exact hφ
      have hv' : Config M m (c.apply v) (c.toG.moveM pM) (c.toG.movem pM pm) := hv.step c.toG
      have hu' : ∀ k, u k = c.apply v ((φ * c.tau pM pm).symm (emb k)) := by
        intro k
        rw [e3, WirePerm.mul_def, WirePerm.symm_trans_apply, WirePerm.apply_symm_apply, hu k]
      obtain ⟨hlen, heval⟩ := ih _ _ _ hφ' (c.apply v) hv' u hu'
      simp only [pruneFrom, finalPerm, ite_eq_left ht, Network.toG_cons, costFrom, List.length_cons]
      refine ⟨by omega, fun k => ?_⟩
      rw [heval k, Network.eval_cons]
    · obtain ⟨e1, e2⟩ := c.notouch_spec ht
      have ht' := ht
      simp only [GComparator.Touch, Comparator.toG, not_or] at ht'
      obtain ⟨n1, n2, n3, n4⟩ := ht'
      have h1 : (φ c.i).val < n := val_lt_of_ne hφ (Ne.symm n1) (Ne.symm n3)
      have h2 : (φ c.j).val < n := val_lt_of_ne hφ (Ne.symm n2) (Ne.symm n4)
      have hv' : Config M m (c.apply v) pM pm := by
        have := hv.step c.toG; rwa [e1, e2] at this
      have key : ∀ (x : Fin (n + 2)) (hx : (φ x).val < n) (k : Fin n),
          φ.symm (emb k) = x ↔ k = ⟨(φ x).val, hx⟩ := by
        intro x hx k
        rw [WirePerm.symm_apply_eq, Fin.ext_iff, Fin.ext_iff, emb_val]
      have hu' : ∀ k, (keptC φ c h1 h2).apply u k = c.apply v (φ.symm (emb k)) := by
        intro k
        have ui : u ⟨(φ c.i).val, h1⟩ = v c.i := by
          rw [hu]; congr 1; rw [WirePerm.symm_apply_eq]; exact Fin.ext rfl
        have uj : u ⟨(φ c.j).val, h2⟩ = v c.j := by
          rw [hu]; congr 1; rw [WirePerm.symm_apply_eq]; exact Fin.ext rfl
        simp only [GComparator.apply, keptC, Comparator.apply, key c.i h1, key c.j h2, ui, uj]
        split <;> (first | rfl | exact hu k | (split <;> first | rfl | exact hu k))
      obtain ⟨hlen, heval⟩ := ih φ pM pm hφ (c.apply v) hv' _ hu'
      simp only [pruneFrom, finalPerm, ite_eq_right ht, dite_eq_left (And.intro h1 h2), Network.toG_cons,
        costFrom, List.length_cons, e1, e2]
      refine ⟨by omega, fun k => ?_⟩
      rw [GNetwork.eval_cons', heval k, Network.eval_cons]


theorem exists_perm_two {x y : Fin (n + 2)} (hxy : x ≠ y) :
    ∃ φ : WirePerm (Fin (n + 2)), φ x = Fin.last (n + 1) ∧ φ y = (Fin.last n).castSucc := by
  let σ1 := WirePerm.swap x (Fin.last (n + 1))
  let y1 := σ1 y
  have hy1 : y1 ≠ Fin.last (n + 1) := by
    intro h
    have : y = σ1 (Fin.last (n + 1)) := by rw [← h]; simp [y1, σ1]
    rw [this] at hxy
    simp [σ1] at hxy
  have hl : (Fin.last n).castSucc ≠ Fin.last (n + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  refine ⟨σ1.trans (WirePerm.swap y1 (Fin.last n).castSucc), ?_, ?_⟩
  · simp only [WirePerm.trans_apply, σ1, WirePerm.swap_apply_left]
    exact WirePerm.swap_apply_of_ne_of_ne (Ne.symm hy1) (Ne.symm hl)
  · simp only [WirePerm.trans_apply]
    exact WirePerm.swap_apply_left _ _


theorem prune (net : Network (n + 2)) (hs : net.Sorts) {x y : Fin (n + 2)} (hxy : x ≠ y) :
    ∃ net' : Network n, net'.Sorts ∧ net'.length + (net.toG.W x y).length = net.length := by
  obtain ⟨φ0, hφ0⟩ := exists_perm_two hxy
  let inp : (Fin n → Nat) → Fin (n + 2) → Nat := fun z w =>
    if w = x then (wireTotal z) + 2 else if w = y then (wireTotal z) + 1 else
      if h : (φ0 w).val < n then z ⟨(φ0 w).val, h⟩ else 0
  have hcfg : ∀ z, Config ((wireTotal z) + 2) ((wireTotal z) + 1) (inp z) x y := by
    intro z
    refine ⟨hxy, by simp [inp], by simp [inp, Ne.symm hxy], by omega, fun w hwx hwy => ?_⟩
    simp only [inp, ite_eq_right hwx, ite_eq_right hwy]
    split
    · rename_i h
      have := wire_le_total z (⟨(φ0 w).val,h⟩ : Fin n)
      omega
    · omega
  have hinp : ∀ z k, z k = inp z (φ0.symm (emb k)) := by
    intro z k
    have hw : φ0 (φ0.symm (emb k)) = emb k := WirePerm.apply_symm_apply _ _
    have hwx : φ0.symm (emb k) ≠ x := by
      intro h; rw [h, hφ0.1] at hw; have := congrArg Fin.val hw; simp [emb_val] at this; omega
    have hwy : φ0.symm (emb k) ≠ y := by
      intro h; rw [h, hφ0.2] at hw; have := congrArg Fin.val hw; simp [emb_val] at this; omega
    simp only [inp, ite_eq_right hwx, ite_eq_right hwy, hw, emb_val, k.isLt, dite_eq_left]
  let G := pruneFrom net φ0 x y
  let ψ : Fin n → Nat := fun k => ((finalPerm net φ0 x y).symm (emb k)).val
  have hG : G.SortsBy ψ := by
    intro z i j hij
    obtain ⟨-, heval⟩ := pruneFrom_spec net φ0 x y hφ0 (inp z) (hcfg z) z (hinp z)
    rw [heval i, heval j]
    exact hs _ _ _ hij
  obtain ⟨S, hlen, hS⟩ := exists_sorts_of_sortsBy G ψ hG
  obtain ⟨hlenG, -⟩ := pruneFrom_spec net φ0 x y hφ0 (inp (fun _ => 0)) (hcfg _) _ (hinp _)
  refine ⟨S, hS, ?_⟩
  rw [hlen, W_length _ hxy]
  exact hlenG

end Sortnet




namespace Sortnet


theorem top2_of_sorts {n : Nat} (net : Network (n + 2)) (hs : net.Sorts) : net.toG.Top2Correct := by
  have hl : (Fin.last n).castSucc ≠ Fin.last (n + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  refine ⟨Fin.last (n + 1), (Fin.last n).castSucc, Ne.symm hl, fun x y hxy => ?_⟩
  have hc := (config_run net.toG (config_runInput hxy)).1
  rw [Network.eval_toG] at hc ⊢
  let v := net.eval (runInput (n + 2) x y)
  let pM := (posFrom net.toG x y).1
  let pm := (posFrom net.toG x y).2
  change Config (n+2+1) (n+2) v pM pm at hc
  change v _ = _ ∧ v _ = _
  have hlast : Fin.last (n + 1) = pM := by
    apply hc.eq_pM
    rw [← hc.hM]
    exact hs _ _ _ (Fin.le_last _)
  have hpm : pm ≤ (Fin.last n).castSucc := by
    have hne : pm ≠ Fin.last (n + 1) := fun h => hc.ne (hlast.symm.trans h.symm)
    rw [Fin.le_def]
    have h1 := pm.isLt
    have h2 : pm.val ≠ n + 1 := fun h => hne (Fin.ext (by simp [h]))
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  have h2 : n + 2 ≤ v (Fin.last n).castSucc := by
    rw [← hc.hm]; exact hs _ _ _ hpm
  rcases (hc.le_iff _).1 h2 with h | h
  · exact absurd (h.trans hlast.symm) hl
  · refine ⟨?_, ?_⟩
    · rw [hlast]; exact hc.hM
    · rw [h]; exact hc.hm


theorem mainStatement_of_P2 (hP : P2AtLeast 13 9) : MainStatement := by
  intro h11 net hs
  obtain ⟨x, y, hxy, hW⟩ := hP net.toG (top2_of_sorts (n := 11) net hs)
  obtain ⟨net', hs', hlen⟩ := prune (n := 11) net hs hxy
  have := h11 net' hs'
  omega

end Sortnet

theorem Sorting.s13_pruning : Sorting.s13_pruning.Statement := Sortnet.mainStatement_of_P2
