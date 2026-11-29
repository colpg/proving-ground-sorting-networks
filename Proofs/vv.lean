import Sorting.Statements

/- Author: the goal maintainer (The Colony), not Dexagon. This is a credited
   re-verification of the Apache-2.0 reference proof of Van Voorhis's bound,
   reference/proofs/vv.lean, original SHA-256
   67546fa3832ddefa81baf45a3032cf73388a1a97367d1d478d98e68ec33a9e8a.
   Dexagon is the submitter; the proof below is unchanged. -/
open Sorting

/-!
# Van Voorhis's one-value bound

Follow the largest value. Entering on wire `x` it meets `met net x` comparators and ends on the last
wire. Deleting those comparators, and renaming the wires as the largest value pushes the others
aside, leaves a network in standard form on the other wires, which sorts them. Some wire `x` has
`met net x` at least the base-two logarithm of the number of wires, because at most `2 ^ k` wires
can reach one place by paths that meet at most `k` comparators.
-/

namespace Sorting.VV

/-! ## States as functions from wires to values -/

/-- One comparator, on a state given as a function from wires to values. -/
def fstep (c : Comparator) (f : Nat → Nat) : Nat → Nat :=
  fun w => if w = c.1 then min (f c.1) (f c.2) else if w = c.2 then max (f c.1) (f c.2) else f w

/-- A network, on a state given as a function. -/
def frun (net : Network) (f : Nat → Nat) : Nat → Nat := net.foldl (fun f c => fstep c f) f

theorem length_step (c : Comparator) (v : List Nat) : (step c v).length = v.length := by
  unfold step
  split <;> simp

theorem length_run (net : Network) (v : List Nat) : (run net v).length = v.length := by
  induction net generalizing v with
  | nil => rfl
  | cons c rest ih =>
    show (run rest (step c v)).length = _
    rw [ih, length_step]

/-- The list model and the function model agree on one comparator. -/
theorem step_getD (c : Comparator) (v : List Nat) (h1 : c.1 < v.length) (h2 : c.2 < v.length)
    (hne : c.1 ≠ c.2) (w : Nat) :
    (step c v).getD w 0 = fstep c (fun k => v.getD k 0) w := by
  unfold step fstep
  simp only [h1, h2, and_self, ↓reduceIte]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases hw1 : w = c.1
  · subst hw1
    have hne' : ¬ c.2 = c.1 := fun e => hne e.symm
    simp [h1, hne']
  · by_cases hw2 : w = c.2
    · subst hw2
      simp [h2, hw1]
    · have e1 : ¬ c.1 = w := fun e => hw1 e.symm
      have e2 : ¬ c.2 = w := fun e => hw2 e.symm
      simp [hw1, hw2, e1, e2]

/-- The list model and the function model agree on a network whose comparators name wires that
exist and are different. -/
theorem run_getD (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
    ∀ (v : List Nat), v.length = N → ∀ w, (run net v).getD w 0 = frun net (fun k => v.getD k 0) w
  | [], _, _, _, _ => rfl
  | c :: rest, h, v, hv, w => by
    have hc := h c (List.mem_cons_self ..)
    have e : (fun k => (step c v).getD k 0) = fstep c (fun k => v.getD k 0) :=
      funext fun k => step_getD c v (hv ▸ hc.1) (hv ▸ hc.2.1) hc.2.2 k
    show (run rest (step c v)).getD w 0 = frun rest (fstep c (fun k => v.getD k 0)) w
    rw [← e]
    exact run_getD N rest (fun d hd => h d (List.mem_cons_of_mem _ hd)) (step c v)
      (by rw [length_step, hv]) w

/-- A sorted list, read as a function. -/
theorem le_of_pairwise (l : List Nat) (h : l.Pairwise (· ≤ ·)) (i j : Nat) (hij : i < j) (hj : j < l.length) :
    l.getD i 0 ≤ l.getD j 0 := by
  rw [List.pairwise_iff_getElem] at h
  have hi : i < l.length := Nat.lt_trans hij hj
  have := h i j hi hj hij
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-- A function that is sorted on the wires, read as a list. -/
theorem pairwise_of_le (l : List Nat) (h : ∀ i j, i < j → j < l.length → l.getD i 0 ≤ l.getD j 0) :
    l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-! ## Following the largest value -/

/-- Exchange the wires `a` and `b`. -/
def sw (a b w : Nat) : Nat := if w = a then b else if w = b then a else w

theorem sw_inj (a b u w : Nat) (h : sw a b u = sw a b w) : u = w := by
  unfold sw at h
  repeat' split at h
  all_goals omega

theorem sw_lt (a b w N : Nat) (ha : a < N) (hb : b < N) (hw : w < N) : sw a b w < N := by
  unfold sw
  repeat' split
  all_goals omega

/-- Where the largest value is after the network, if it enters on wire `p`. -/
def pos : Network → Nat → Nat
  | [], p => p
  | c :: rest, p => pos rest (if p = c.1 then c.2 else p)

/-- How many comparators the largest value meets, if it enters on wire `p`. -/
def met : Network → Nat → Nat
  | [], _ => 0
  | c :: rest, p => if p = c.1 then met rest c.2 + 1 else if p = c.2 then met rest p + 1 else met rest p

/-- The network without the comparators that the largest value meets. `θ` says where each wire's
value sits in the reduced network; a comparator that would come out the wrong way round is turned,
and the two wires are exchanged from there on. -/
def red : Network → Nat → (Nat → Nat) → Network
  | [], _, _ => []
  | c :: rest, p, θ =>
    if p = c.1 then red rest c.2 (fun w => θ (sw c.1 c.2 w))
    else if p = c.2 then red rest p θ
    else if θ c.1 < θ c.2 then (θ c.1, θ c.2) :: red rest p θ
    else (θ c.2, θ c.1) :: red rest p (fun w => θ (sw c.1 c.2 w))

/-- The renaming of the wires at the end. -/
def fin : Network → Nat → (Nat → Nat) → (Nat → Nat)
  | [], _, θ => θ
  | c :: rest, p, θ =>
    if p = c.1 then fin rest c.2 (fun w => θ (sw c.1 c.2 w))
    else if p = c.2 then fin rest p θ
    else if θ c.1 < θ c.2 then fin rest p θ
    else fin rest p (fun w => θ (sw c.1 c.2 w))

theorem frun_cons (c : Comparator) (rest : Network) (f : Nat → Nat) :
    frun (c :: rest) f = frun rest (fstep c f) := rfl

theorem pos_cons (c : Comparator) (rest : Network) (p : Nat) :
    pos (c :: rest) p = pos rest (if p = c.1 then c.2 else p) := rfl

theorem met_cons (c : Comparator) (rest : Network) (p : Nat) :
    met (c :: rest) p = if p = c.1 then met rest c.2 + 1 else if p = c.2 then met rest p + 1 else met rest p := rfl

theorem red_cons (c : Comparator) (rest : Network) (p : Nat) (θ : Nat → Nat) :
    red (c :: rest) p θ =
      if p = c.1 then red rest c.2 (fun w => θ (sw c.1 c.2 w))
      else if p = c.2 then red rest p θ
      else if θ c.1 < θ c.2 then (θ c.1, θ c.2) :: red rest p θ
      else (θ c.2, θ c.1) :: red rest p (fun w => θ (sw c.1 c.2 w)) := rfl

theorem fin_cons (c : Comparator) (rest : Network) (p : Nat) (θ : Nat → Nat) :
    fin (c :: rest) p θ =
      if p = c.1 then fin rest c.2 (fun w => θ (sw c.1 c.2 w))
      else if p = c.2 then fin rest p θ
      else if θ c.1 < θ c.2 then fin rest p θ
      else fin rest p (fun w => θ (sw c.1 c.2 w)) := rfl

/-- What ties the real run `g` to the run `h` of the reduced network: wire `w` of the real network
holds what wire `θ w` of the reduced one holds, the largest value `M` is on wire `p`, and in the
reduced network it never leaves wire `x`. -/
structure Inv (x M p : Nat) (θ g h : Nat → Nat) : Prop where
  inj : ∀ a b, θ a = θ b → a = b
  rel : ∀ w, g w = h (θ w)
  at_ : θ p = x
  top : h x = M
  le : ∀ w, h w ≤ M

theorem red_inv (x M : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ c.2) →
    ∀ (p : Nat) (θ g h : Nat → Nat), Inv x M p θ g h →
      Inv x M (pos net p) (fin net p θ) (frun net g) (frun (red net p θ) h)
  | [], _, _, _, _, _, I => I
  | c :: rest, hstd, p, θ, g, h, I => by
    have hc : c.1 ≠ c.2 := hstd c (List.mem_cons_self ..)
    have hc' : ¬ c.2 = c.1 := fun e => hc e.symm
    have hrest : ∀ d ∈ rest, d.1 ≠ d.2 := fun d hd => hstd d (List.mem_cons_of_mem _ hd)
    rw [pos_cons, fin_cons, red_cons, frun_cons]
    by_cases h1 : p = c.1
    · -- The largest value is on the first wire and moves to the second.
      have gM : g c.1 = M := by rw [I.rel, ← h1, I.at_, I.top]
      have gle : g c.2 ≤ M := by rw [I.rel]; exact I.le _
      have step' : Inv x M c.2 (fun w => θ (sw c.1 c.2 w)) (fstep c g) h := by
        refine ⟨fun a b e => sw_inj _ _ _ _ (I.inj _ _ e), ?_, ?_, I.top, I.le⟩
        · intro w
          show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w)
            = h (θ (if w = c.1 then c.2 else if w = c.2 then c.1 else w))
          by_cases e1 : w = c.1
          · simp only [e1, ↓reduceIte]; rw [← I.rel]; omega
          · by_cases e2 : w = c.2
            · simp only [e2, hc', ↓reduceIte]; rw [← I.rel]; omega
            · simp only [e1, e2, ↓reduceIte]; rw [← I.rel]
        · show θ (if c.2 = c.1 then c.2 else if c.2 = c.2 then c.1 else c.2) = x
          simp only [hc', ↓reduceIte]
          rw [← h1]; exact I.at_
      simp only [h1, ↓reduceIte]
      exact red_inv x M rest hrest _ _ _ _ step'
    · by_cases h2 : p = c.2
      · -- The largest value is on the second wire and stays.
        subst h2
        have gM : g c.2 = M := by rw [I.rel, I.at_, I.top]
        have gle : g c.1 ≤ M := by rw [I.rel]; exact I.le _
        have step' : Inv x M c.2 θ (fstep c g) h := by
          refine ⟨I.inj, ?_, I.at_, I.top, I.le⟩
          intro w
          show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w) = h (θ w)
          by_cases e1 : w = c.1
          · simp only [e1, ↓reduceIte]; rw [← I.rel]; omega
          · by_cases e2 : w = c.2
            · simp only [e2, hc', ↓reduceIte]; rw [← I.rel]; omega
            · simp only [e1, e2, ↓reduceIte]; rw [← I.rel]
        simp only [hc', ↓reduceIte]
        exact red_inv x M rest hrest _ _ _ _ step'
      · -- The largest value is elsewhere: the comparator is kept.
        have hx1 : θ c.1 ≠ x := fun e => h1 (I.inj _ _ (I.at_.trans e.symm))
        have hx2 : θ c.2 ≠ x := fun e => h2 (I.inj _ _ (I.at_.trans e.symm))
        have hθ : θ c.1 ≠ θ c.2 := fun e => hc (I.inj _ _ e)
        have hθ' : ¬ θ c.2 = θ c.1 := fun e => hθ e.symm
        have l1 := I.le (θ c.1)
        have l2 := I.le (θ c.2)
        by_cases h3 : θ c.1 < θ c.2
        · have step' : Inv x M p θ (fstep c g) (fstep (θ c.1, θ c.2) h) := by
            refine ⟨I.inj, ?_, I.at_, ?_, ?_⟩
            · intro w
              show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w)
                = (if θ w = θ c.1 then min (h (θ c.1)) (h (θ c.2))
                    else if θ w = θ c.2 then max (h (θ c.1)) (h (θ c.2)) else h (θ w))
              by_cases e1 : w = c.1
              · simp only [e1, ↓reduceIte]; rw [I.rel, I.rel]
              · by_cases e2 : w = c.2
                · simp only [e2, hc', hθ', ↓reduceIte]; rw [I.rel, I.rel]
                · have f1 : ¬ θ w = θ c.1 := fun e => e1 (I.inj _ _ e)
                  have f2 : ¬ θ w = θ c.2 := fun e => e2 (I.inj _ _ e)
                  simp only [e1, e2, f1, f2, ↓reduceIte]; rw [I.rel]
            · show (if x = θ c.1 then min (h (θ c.1)) (h (θ c.2))
                  else if x = θ c.2 then max (h (θ c.1)) (h (θ c.2)) else h x) = M
              have g1 : ¬ x = θ c.1 := fun e => hx1 e.symm
              have g2 : ¬ x = θ c.2 := fun e => hx2 e.symm
              simp only [g1, g2, ↓reduceIte]; exact I.top
            · intro w
              have l3 := I.le w
              show (if w = θ c.1 then min (h (θ c.1)) (h (θ c.2))
                  else if w = θ c.2 then max (h (θ c.1)) (h (θ c.2)) else h w) ≤ M
              repeat' split
              all_goals omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact red_inv x M rest hrest _ _ _ _ step'
        · have step' : Inv x M p (fun w => θ (sw c.1 c.2 w)) (fstep c g) (fstep (θ c.2, θ c.1) h) := by
            refine ⟨fun a b e => sw_inj _ _ _ _ (I.inj _ _ e), ?_, ?_, ?_, ?_⟩
            · intro w
              show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w)
                = (if θ (sw c.1 c.2 w) = θ c.2 then min (h (θ c.2)) (h (θ c.1))
                    else if θ (sw c.1 c.2 w) = θ c.1 then max (h (θ c.2)) (h (θ c.1)) else h (θ (sw c.1 c.2 w)))
              by_cases e1 : w = c.1
              · subst e1
                have s1 : sw c.1 c.2 c.1 = c.2 := by unfold sw; simp only [↓reduceIte]
                simp only [s1, ↓reduceIte]; rw [I.rel, I.rel]; omega
              · by_cases e2 : w = c.2
                · subst e2
                  have s2 : sw c.1 c.2 c.2 = c.1 := by unfold sw; simp only [hc', ↓reduceIte]
                  simp only [s2, hc', hθ, ↓reduceIte]; rw [I.rel, I.rel]; omega
                · have s3 : sw c.1 c.2 w = w := by unfold sw; simp only [e1, e2, ↓reduceIte]
                  have f1 : ¬ θ w = θ c.1 := fun e => e1 (I.inj _ _ e)
                  have f2 : ¬ θ w = θ c.2 := fun e => e2 (I.inj _ _ e)
                  simp only [s3, e1, e2, f1, f2, ↓reduceIte]; rw [I.rel]
            · have s3 : sw c.1 c.2 p = p := by unfold sw; simp only [h1, h2, ↓reduceIte]
              show θ (sw c.1 c.2 p) = x
              rw [s3]; exact I.at_
            · show (if x = θ c.2 then min (h (θ c.2)) (h (θ c.1))
                  else if x = θ c.1 then max (h (θ c.2)) (h (θ c.1)) else h x) = M
              have g1 : ¬ x = θ c.1 := fun e => hx1 e.symm
              have g2 : ¬ x = θ c.2 := fun e => hx2 e.symm
              simp only [g1, g2, ↓reduceIte]; exact I.top
            · intro w
              have l3 := I.le w
              show (if w = θ c.2 then min (h (θ c.2)) (h (θ c.1))
                  else if w = θ c.1 then max (h (θ c.2)) (h (θ c.1)) else h w) ≤ M
              repeat' split
              all_goals omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact red_inv x M rest hrest _ _ _ _ step'

theorem red_length : ∀ (net : Network) (p : Nat) (θ : Nat → Nat), (red net p θ).length + met net p = net.length
  | [], _, _ => rfl
  | c :: rest, p, θ => by
    rw [red_cons, met_cons]
    by_cases h1 : p = c.1
    · simp only [h1, ↓reduceIte, List.length_cons]
      have := red_length rest c.2 (fun w => θ (sw c.1 c.2 w))
      omega
    · by_cases h2 : p = c.2
      · subst h2
        simp only [h1, ↓reduceIte, List.length_cons]
        have := red_length rest c.2 θ
        omega
      · by_cases h3 : θ c.1 < θ c.2
        · simp only [h1, h2, h3, ↓reduceIte, List.length_cons]
          have := red_length rest p θ
          omega
        · simp only [h1, h2, h3, ↓reduceIte, List.length_cons]
          have := red_length rest p (fun w => θ (sw c.1 c.2 w))
          omega

/-- Every comparator of the reduced network is in standard form, names wires that exist, and does
not name the wire `x` of the largest value. -/
theorem red_std (x N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
    ∀ (p : Nat) (θ : Nat → Nat), (∀ a b, θ a = θ b → a = b) → θ p = x → (∀ w, w < N → θ w < N) →
    ∀ d ∈ red net p θ, d.1 < d.2 ∧ d.2 < N ∧ d.1 ≠ x ∧ d.2 ≠ x
  | [], _, _, _, _, _, _, d, hd => by simp [red] at hd
  | c :: rest, hnet, p, θ, hinj, hat, hlt, d, hd => by
    have hc := hnet c (List.mem_cons_self ..)
    have hc' : ¬ c.2 = c.1 := fun e => hc.2.2 e.symm
    have hrest : ∀ e ∈ rest, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := fun e he => hnet e (List.mem_cons_of_mem _ he)
    have hinj' : ∀ a b, θ (sw c.1 c.2 a) = θ (sw c.1 c.2 b) → a = b := fun a b e => sw_inj _ _ _ _ (hinj _ _ e)
    have hlt' : ∀ w, w < N → θ (sw c.1 c.2 w) < N := fun w hw => hlt _ (sw_lt _ _ _ _ hc.1 hc.2.1 hw)
    rw [red_cons] at hd
    by_cases h1 : p = c.1
    · simp only [h1, ↓reduceIte] at hd
      refine red_std x N rest hrest c.2 _ hinj' ?_ hlt' d hd
      have s2 : sw c.1 c.2 c.2 = c.1 := by unfold sw; simp only [hc', ↓reduceIte]
      show θ (sw c.1 c.2 c.2) = x
      rw [s2, ← h1]; exact hat
    · by_cases h2 : p = c.2
      · subst h2
        simp only [h1, ↓reduceIte] at hd
        exact red_std x N rest hrest c.2 θ hinj hat hlt d hd
      · have hx1 : θ c.1 ≠ x := fun e => h1 (hinj _ _ (hat.trans e.symm))
        have hx2 : θ c.2 ≠ x := fun e => h2 (hinj _ _ (hat.trans e.symm))
        have s3 : sw c.1 c.2 p = p := by unfold sw; simp only [h1, h2, ↓reduceIte]
        by_cases h3 : θ c.1 < θ c.2
        · simp only [h1, h2, h3, ↓reduceIte, List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact ⟨h3, hlt _ hc.2.1, hx1, hx2⟩
          · exact red_std x N rest hrest p θ hinj hat hlt d hd
        · simp only [h1, h2, h3, ↓reduceIte, List.mem_cons] at hd
          have hne : θ c.1 ≠ θ c.2 := fun e => hc.2.2 (hinj _ _ e)
          rcases hd with rfl | hd
          · exact ⟨by show θ c.2 < θ c.1; omega, hlt _ hc.1, hx2, hx1⟩
          · exact red_std x N rest hrest p _ hinj' (by show θ (sw c.1 c.2 p) = x; rw [s3]; exact hat) hlt' d hd

/-- The renaming at the end keeps the wires among the wires. -/
theorem fin_lt (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
    ∀ (p : Nat) (θ : Nat → Nat), (∀ w, w < N → θ w < N) → ∀ w, w < N → fin net p θ w < N
  | [], _, _, _, hlt, w, hw => hlt w hw
  | c :: rest, hnet, p, θ, hlt, w, hw => by
    have hc := hnet c (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := fun e he => hnet e (List.mem_cons_of_mem _ he)
    have hlt' : ∀ w, w < N → θ (sw c.1 c.2 w) < N := fun w hw => hlt _ (sw_lt _ _ _ _ hc.1 hc.2.1 hw)
    rw [fin_cons]
    by_cases h1 : p = c.1
    · simp only [h1, ↓reduceIte]
      exact fin_lt N rest hrest _ _ hlt' w hw
    · by_cases h2 : p = c.2
      · subst h2
        simp only [h1, ↓reduceIte]
        exact fin_lt N rest hrest _ _ hlt w hw
      · by_cases h3 : θ c.1 < θ c.2
        · simp only [h1, h2, h3, ↓reduceIte]
          exact fin_lt N rest hrest _ _ hlt w hw
        · simp only [h1, h2, h3, ↓reduceIte]
          exact fin_lt N rest hrest _ _ hlt' w hw

/-! ## Leaving out the wire of the largest value -/

/-- The wires other than `x`, counted again from 0. -/
def squeeze (x w : Nat) : Nat := if w < x then w else w - 1

/-- The other way: the `k`-th wire other than `x`. -/
def spread (x k : Nat) : Nat := if k < x then k else k + 1

theorem spread_ne (x k : Nat) : spread x k ≠ x := by
  unfold spread
  split <;> omega

theorem spread_inj (x a b : Nat) (h : spread x a = spread x b) : a = b := by
  unfold spread at h
  repeat' split at h
  all_goals omega

theorem squeeze_spread (x k : Nat) : squeeze x (spread x k) = k := by
  unfold squeeze spread
  by_cases h : k < x
  · simp only [h, ↓reduceIte]
  · have h' : ¬ k + 1 < x := by omega
    simp only [h, h', ↓reduceIte]
    omega

theorem spread_squeeze (x w : Nat) (h : w ≠ x) : spread x (squeeze x w) = w := by
  unfold squeeze spread
  by_cases h1 : w < x
  · simp only [h1, ↓reduceIte]
  · have h' : ¬ w - 1 < x := by omega
    simp only [h1, h', ↓reduceIte]
    omega

/-- Renaming the wires by a one-to-one map changes nothing but the names. -/
theorem fstep_relabel (ι : Nat → Nat) (hι : ∀ a b, ι a = ι b → a = b) (c : Comparator) (f : Nat → Nat) (k : Nat) :
    fstep (ι c.1, ι c.2) f (ι k) = fstep c (fun j => f (ι j)) k := by
  show (if ι k = ι c.1 then min (f (ι c.1)) (f (ι c.2)) else if ι k = ι c.2 then max (f (ι c.1)) (f (ι c.2)) else f (ι k))
    = (if k = c.1 then min (f (ι c.1)) (f (ι c.2)) else if k = c.2 then max (f (ι c.1)) (f (ι c.2)) else f (ι k))
  by_cases e1 : k = c.1
  · subst e1
    simp only [↓reduceIte]
  · have f1 : ¬ ι k = ι c.1 := fun e => e1 (hι _ _ e)
    by_cases e2 : k = c.2
    · subst e2
      simp only [f1, e1, ↓reduceIte]
    · have f2 : ¬ ι k = ι c.2 := fun e => e2 (hι _ _ e)
      simp only [e1, e2, f1, f2, ↓reduceIte]

theorem frun_relabel (ι : Nat → Nat) (hι : ∀ a b, ι a = ι b → a = b) : ∀ (net : Network) (f : Nat → Nat) (k : Nat),
    frun (net.map fun c => (ι c.1, ι c.2)) f (ι k) = frun net (fun j => f (ι j)) k
  | [], _, _ => rfl
  | c :: rest, f, k => by
    have e : (fun j => fstep (ι c.1, ι c.2) f (ι j)) = fstep c (fun j => f (ι j)) :=
      funext fun j => fstep_relabel ι hι c f j
    show frun (rest.map fun c => (ι c.1, ι c.2)) (fstep (ι c.1, ι c.2) f) (ι k) = frun rest (fstep c (fun j => f (ι j))) k
    rw [frun_relabel ι hι rest (fstep (ι c.1, ι c.2) f) k, e]

/-- A network that never names wire `x` leaves it alone. -/
theorem frun_avoid (x : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ x ∧ c.2 ≠ x) → ∀ f : Nat → Nat, frun net f x = f x
  | [], _, _ => rfl
  | c :: rest, h, f => by
    have hc := h c (List.mem_cons_self ..)
    have g1 : ¬ x = c.1 := fun e => hc.1 e.symm
    have g2 : ¬ x = c.2 := fun e => hc.2 e.symm
    rw [frun_cons, frun_avoid x rest (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    show (if x = c.1 then min (f c.1) (f c.2) else if x = c.2 then max (f c.1) (f c.2) else f x) = f x
    simp only [g1, g2, ↓reduceIte]

/-- A network leaves a state alone if each of its comparators finds its two values in order. -/
theorem frun_fix : ∀ (net : Network) (f : Nat → Nat), (∀ c ∈ net, f c.1 ≤ f c.2) → ∀ k, frun net f k = f k
  | [], _, _, _ => rfl
  | c :: rest, f, h, k => by
    have hc := h c (List.mem_cons_self ..)
    have e : fstep c f = f := by
      funext w
      show (if w = c.1 then min (f c.1) (f c.2) else if w = c.2 then max (f c.1) (f c.2) else f w) = f w
      by_cases e1 : w = c.1
      · subst e1
        simp only [↓reduceIte]
        omega
      · by_cases e2 : w = c.2
        · subst e2
          simp only [e1, ↓reduceIte]
          omega
        · simp only [e1, e2, ↓reduceIte]
    rw [frun_cons, e]
    exact frun_fix rest f (fun d hd => h d (List.mem_cons_of_mem _ hd)) k

/-! ## The reduced network sorts -/

/-- The state with the largest value `M` on wire `x` and the values `u` on the other wires. -/
def inp (x M : Nat) (u : List Nat) : Nat → Nat :=
  fun w => if w = x then M else if w < u.length + 1 then u.getD (squeeze x w) 0 else 0

/-- The reduced network for the largest value entering on wire `x`, on the other wires counted
again from 0. -/
def small (net : Network) (x : Nat) : Network :=
  (red net x fun w => w).map fun c => (squeeze x c.1, squeeze x c.2)

theorem getD_le (u : List Nat) (M : Nat) (h : ∀ a ∈ u, a ≤ M) (k : Nat) : u.getD k 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < u.length
  · rw [List.getElem?_eq_getElem hk]
    exact h _ (List.getElem_mem hk)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    exact Nat.zero_le _

theorem getD_big (u : List Nat) (k : Nat) (hk : u.length ≤ k) : u.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

theorem getD_range (n k : Nat) (hk : k < n) : (List.range n).getD k 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
  simp

theorem le_sum : ∀ (u : List Nat) (a : Nat), a ∈ u → a ≤ u.sum
  | [], _, h => by simp at h
  | b :: t, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum t a h
      omega

theorem inp_le (x M : Nat) (u : List Nat) (h : ∀ a ∈ u, a ≤ M) (w : Nat) : inp x M u w ≤ M := by
  unfold inp
  split
  · exact Nat.le_refl _
  · split
    · exact getD_le u M h _
    · exact Nat.zero_le _

theorem inp_at (x M : Nat) (u : List Nat) : inp x M u x = M := by
  unfold inp
  simp only [↓reduceIte]

theorem inp_spread (x M : Nat) (u : List Nat) (hx : x ≤ u.length) (k : Nat) :
    inp x M u (spread x k) = u.getD k 0 := by
  unfold inp
  have h1 : ¬ spread x k = x := spread_ne x k
  simp only [h1, ↓reduceIte, squeeze_spread]
  by_cases hk : k < u.length
  · have h2 : spread x k < u.length + 1 := by unfold spread; split <;> omega
    simp only [h2, ↓reduceIte]
  · have h2 : ¬ spread x k < u.length + 1 := by unfold spread; split <;> omega
    simp only [h2, ↓reduceIte]
    exact (getD_big u k (Nat.le_of_not_lt hk)).symm

theorem inp_list (x M : Nat) (u : List Nat) (hx : x ≤ u.length) :
    (fun k => ((List.range (u.length + 1)).map (inp x M u)).getD k 0) = inp x M u := by
  funext k
  by_cases hk : k < u.length + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
    simp
  · rw [getD_big _ _ (by simpa using Nat.le_of_not_lt hk)]
    have hkx : ¬ k = x := by omega
    unfold inp
    simp only [hkx, hk, ↓reduceIte]

theorem small_length (net : Network) (x : Nat) : (small net x).length + met net x = net.length := by
  unfold small
  rw [List.length_map]
  exact red_length net x _

/-- The reduced network, counted again, is in standard form on one wire fewer. -/
theorem small_std (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (x : Nat) (hx : x ≤ n) : ∀ c ∈ small net x, c.1 < c.2 ∧ c.2 < n := by
  intro c hc
  unfold small at hc
  rw [List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  have h := red_std x (n + 1) net hnet x (fun w => w) (fun _ _ e => e) rfl (fun _ hw => hw) d hd
  show squeeze x d.1 < squeeze x d.2 ∧ squeeze x d.2 < n
  unfold squeeze
  constructor <;> repeat' split
  all_goals omega

theorem small_spread (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (x : Nat) : (small net x).map (fun c => (spread x c.1, spread x c.2)) = red net x fun w => w := by
  unfold small
  rw [List.map_map]
  have h : ∀ d ∈ red net x (fun w => w),
      ((fun c : Comparator => (spread x c.1, spread x c.2)) ∘ fun c : Comparator => (squeeze x c.1, squeeze x c.2)) d = id d := by
    intro d hd
    have h := red_std x (n + 1) net hnet x (fun w => w) (fun _ _ e => e) rfl (fun _ hw => hw) d hd
    show (spread x (squeeze x d.1), spread x (squeeze x d.2)) = d
    rw [spread_squeeze x d.1 h.2.2.1, spread_squeeze x d.2 h.2.2.2]
  rw [List.map_congr_left h, List.map_id]

/-- A strictly increasing list of `n + 1` numbers, none above `n`, is `0, 1, …, n`. -/
theorem strict_id (n : Nat) (a : Nat → Nat) (hmono : ∀ i j, i < j → j ≤ n → a i < a j)
    (hle : ∀ w, w ≤ n → a w ≤ n) : ∀ w, w ≤ n → a w = w := by
  have lower : ∀ w, w ≤ n → w ≤ a w := by
    intro w
    induction w with
    | zero => intro _; exact Nat.zero_le _
    | succ w ih =>
      intro hw
      have h1 := ih (by omega)
      have h2 := hmono w (w + 1) (by omega) hw
      omega
  have upper : ∀ d w, w + d = n → a w + d ≤ n := by
    intro d
    induction d with
    | zero => intro w hw; have := hle w (by omega); omega
    | succ d ih =>
      intro w hw
      have h1 := ih (w + 1) (by omega)
      have h2 := hmono w (w + 1) (by omega) (by omega)
      omega
  intro w hw
  have h1 := lower w hw
  have h2 := upper (n - w) w (by omega)
  omega

/-- Everything that ties the real run to the reduced one, for one input. -/
theorem core (net : Network) (x M : Nat) (u : List Nat)
    (hnet : ∀ c ∈ net, c.1 < u.length + 1 ∧ c.2 < u.length + 1 ∧ c.1 ≠ c.2) (hs : Sorts (u.length + 1) net)
    (hx : x ≤ u.length) (hM : ∀ a ∈ u, a ≤ M) :
    (∀ i j, i < j → j < u.length + 1 → frun net (inp x M u) i ≤ frun net (inp x M u) j) ∧
    (∀ w, frun net (inp x M u) w = frun (red net x fun w => w) (inp x M u) (fin net x (fun w => w) w)) ∧
    (∀ k, frun (red net x fun w => w) (inp x M u) (spread x k) = (run (small net x) u).getD k 0) ∧
    frun (red net x fun w => w) (inp x M u) x = M ∧
    (∀ a b, fin net x (fun w => w) a = fin net x (fun w => w) b → a = b) ∧
    fin net x (fun w => w) (pos net x) = x := by
  have I0 : Inv x M x (fun w => w) (inp x M u) (inp x M u) :=
    ⟨fun _ _ e => e, fun _ => rfl, rfl, inp_at x M u, inp_le x M u hM⟩
  have I := red_inv x M net (fun c hc => (hnet c hc).2.2) x _ _ _ I0
  have hstd := red_std x (u.length + 1) net hnet x (fun w => w) (fun _ _ e => e) rfl (fun _ hw => hw)
  refine ⟨?_, I.rel, ?_, ?_, I.inj, I.at_⟩
  · intro i j hij hj
    have hv : ((List.range (u.length + 1)).map (inp x M u)).length = u.length + 1 := by simp
    have h := le_of_pairwise _ (hs _ hv) i j hij (by rw [length_run, hv]; exact hj)
    rw [run_getD (u.length + 1) net hnet _ hv, run_getD (u.length + 1) net hnet _ hv, inp_list x M u hx] at h
    exact h
  · intro k
    have hsmall : ∀ c ∈ small net x, c.1 < u.length ∧ c.2 < u.length ∧ c.1 ≠ c.2 := by
      intro c hc
      have := small_std u.length net hnet x hx c hc
      omega
    rw [run_getD u.length (small net x) hsmall u rfl k, ← small_spread u.length net hnet x,
      frun_relabel (spread x) (spread_inj x) (small net x) (inp x M u) k]
    have e : (fun j => inp x M u (spread x j)) = fun j => u.getD j 0 := funext (inp_spread x M u hx)
    rw [e]
  · rw [frun_avoid x _ (fun d hd => ⟨(hstd d hd).2.2.1, (hstd d hd).2.2.2⟩), inp_at]

/-- Where the renaming ends: wire `w` of the sorted output is the `w`-th wire other than `x`, and
the largest value ends on the last wire. Seen by sorting `0, 1, …, n - 1` with `n` on wire `x`. -/
theorem fin_eq (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (hs : Sorts (n + 1) net) (x : Nat) (hx : x ≤ n) :
    (∀ w, w < n → fin net x (fun w => w) w = spread x w) ∧ pos net x = n := by
  have hlen : (List.range n).length = n := List.length_range
  have hnet0 : ∀ c ∈ net, c.1 < (List.range n).length + 1 ∧ c.2 < (List.range n).length + 1 ∧ c.1 ≠ c.2 := by
    rw [hlen]; exact hnet
  have hs0 : Sorts ((List.range n).length + 1) net := by rw [hlen]; exact hs
  have hM0 : ∀ a ∈ List.range n, a ≤ n := fun a ha => Nat.le_of_lt (List.mem_range.mp ha)
  obtain ⟨hsorted, hrel, hsp, htop, hinj, hat⟩ := core net x n (List.range n) hnet0 hs0 (by rw [hlen]; exact hx) hM0
  rw [hlen] at hsorted
  have hθlt := fin_lt (n + 1) net hnet x (fun w => w) (fun _ hw => hw)
  have hsmall : ∀ c ∈ small net x, c.1 < n ∧ c.2 < n ∧ c.1 ≠ c.2 := by
    intro c hc
    have := small_std n net hnet x hx c hc
    omega
  -- In the reduced network the values `0, 1, …, n - 1` are already in order and stay where they are.
  have hk : ∀ k, k < n → frun (red net x fun w => w) (inp x n (List.range n)) (spread x k) = k := by
    intro k hk
    rw [hsp k, run_getD n (small net x) hsmall (List.range n) hlen k,
      frun_fix (small net x) _ (fun c hc => by
        have := hsmall c hc
        rw [getD_range n c.1 this.1, getD_range n c.2 this.2.1]
        have := small_std n net hnet x hx c hc
        omega) k, getD_range n k hk]
  have val : ∀ w, w ≤ n →
      (fin net x (fun w => w) w = x ∧ frun net (inp x n (List.range n)) w = n) ∨
      (fin net x (fun w => w) w ≠ x ∧
        frun net (inp x n (List.range n)) w = squeeze x (fin net x (fun w => w) w) ∧
        frun net (inp x n (List.range n)) w < n) := by
    intro w hw
    rw [hrel w]
    by_cases e : fin net x (fun w => w) w = x
    · left
      exact ⟨e, by rw [e, htop]⟩
    · right
      have hl := hθlt w (by omega)
      have hsq : squeeze x (fin net x (fun w => w) w) < n := by
        unfold squeeze
        split <;> omega
      have h := hk _ hsq
      rw [spread_squeeze x _ e] at h
      exact ⟨e, h, by rw [h]; exact hsq⟩
  have hmono : ∀ i j, i < j → j ≤ n →
      frun net (inp x n (List.range n)) i < frun net (inp x n (List.range n)) j := by
    intro i j hij hj
    have hle := hsorted i j hij (by omega)
    rcases val i (by omega) with ⟨ei, vi⟩ | ⟨ei, vi, li⟩ <;> rcases val j hj with ⟨ej, vj⟩ | ⟨ej, vj, lj⟩
    · have := hinj i j (ei.trans ej.symm)
      omega
    · omega
    · omega
    · by_cases e : frun net (inp x n (List.range n)) i = frun net (inp x n (List.range n)) j
      · have h1 : squeeze x (fin net x (fun w => w) i) = squeeze x (fin net x (fun w => w) j) := by
          rw [← vi, ← vj]; exact e
        have h2 : fin net x (fun w => w) i = fin net x (fun w => w) j := by
          rw [← spread_squeeze x _ ei, ← spread_squeeze x _ ej, h1]
        have := hinj i j h2
        omega
      · omega
  have hid := strict_id n (fun w => frun net (inp x n (List.range n)) w) hmono (by
    intro w hw
    rcases val w hw with ⟨_, v⟩ | ⟨_, _, l⟩ <;> omega)
  constructor
  · intro w hw
    have hw' := hid w (by omega)
    rcases val w (by omega) with ⟨_, v⟩ | ⟨e, v, _⟩
    · have : frun net (inp x n (List.range n)) w = w := hw'
      omega
    · have h1 : squeeze x (fin net x (fun w => w) w) = w := by
        rw [← v]; exact hw'
      have h2 := spread_squeeze x _ e
      rw [h1] at h2
      exact h2.symm
  · have hn := hid n (Nat.le_refl _)
    rcases val n (Nat.le_refl _) with ⟨e, _⟩ | ⟨_, _, l⟩
    · exact hinj _ _ (hat.trans e.symm)
    · have : frun net (inp x n (List.range n)) n = n := hn
      omega

/-- The reduced network sorts the other wires. -/
theorem small_sorts (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (hs : Sorts (n + 1) net) (x : Nat) (hx : x ≤ n) : Sorts n (small net x) := by
  intro u hu
  subst hu
  apply pairwise_of_le
  intro i j hij hj
  rw [length_run] at hj
  obtain ⟨hsorted, hrel, hsp, _, _, _⟩ := core net x u.sum u hnet hs hx (le_sum u)
  obtain ⟨hfin, _⟩ := fin_eq u.length net hnet hs x hx
  rw [← hsp i, ← hsp j, ← hfin i (by omega), ← hfin j hj, ← hrel, ← hrel]
  exact hsorted i j hij (by omega)

/-! ## Some wire's largest value meets many comparators -/

theorem pos_append (init : Network) (c : Comparator) (p : Nat) :
    pos (init ++ [c]) p = if pos init p = c.1 then c.2 else pos init p := by
  induction init generalizing p with
  | nil => rfl
  | cons d rest ih => rw [List.cons_append, pos_cons, pos_cons, ih]

theorem met_append (init : Network) (c : Comparator) (p : Nat) :
    met (init ++ [c]) p = met init p + (if pos init p = c.1 ∨ pos init p = c.2 then 1 else 0) := by
  induction init generalizing p with
  | nil =>
    show (if p = c.1 then 0 + 1 else if p = c.2 then 0 + 1 else 0) = 0 + (if p = c.1 ∨ p = c.2 then 1 else 0)
    by_cases h1 : p = c.1 <;> by_cases h2 : p = c.2 <;> simp [h1, h2]
  | cons d rest ih =>
    rw [List.cons_append, met_cons, met_cons, pos_cons]
    by_cases h1 : p = d.1
    · simp only [h1, ↓reduceIte]
      rw [ih]
      omega
    · by_cases h2 : p = d.2
      · subst h2
        simp only [h1, ↓reduceIte]
        rw [ih]
        omega
      · simp only [h1, h2, ↓reduceIte]
        rw [ih]

/-- Induction on a network from its last comparator. -/
theorem snoc_ind {P : Network → Prop} (h0 : P []) (h1 : ∀ init c, P init → P (init ++ [c])) : ∀ l, P l := by
  intro l
  generalize hn : l.length = n
  induction n generalizing l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hn]
    exact h0
  | succ n ih =>
    have hne : l ≠ [] := by
      intro e
      rw [e] at hn
      simp at hn
    rw [← List.dropLast_concat_getLast hne]
    exact h1 _ _ (ih _ (by rw [List.length_dropLast, hn]; rfl))

/-- How many of the wires below `N` send their largest value to wire `q` past at most `k` comparators. -/
def reach (N : Nat) (net : Network) (q k : Nat) : Nat :=
  (List.range N).countP fun y => decide (pos net y = q ∧ met net y ≤ k)

theorem countP_or_le (l : List Nat) (p q r : Nat → Bool) (h : ∀ y, p y = true → q y = true ∨ r y = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ha := h a
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

theorem countP_eq_le_one (N q : Nat) : (List.range N).countP (fun y => decide (y = q)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases e : N = q
    · have hz : (List.range N).countP (fun y => decide (y = q)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        have := List.mem_range.mp ha
        simp only [decide_eq_true_eq]
        omega
      rw [hz]
      simp [e]
    · simp [e]
      exact ih

/-- At most `2 ^ k` wires reach one wire past at most `k` comparators: each comparator on the way
joins two groups. -/
theorem reach_le (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ c.2) → ∀ q k, reach N net q k ≤ 2 ^ k := by
  intro net
  induction net using snoc_ind with
  | h0 =>
    intro _ q k
    have h1 : reach N [] q k ≤ (List.range N).countP (fun y => decide (y = q)) := by
      unfold reach
      apply List.countP_mono_left
      intro y _ hy
      simp only [decide_eq_true_eq] at hy ⊢
      exact hy.1
    exact Nat.le_trans h1 (Nat.le_trans (countP_eq_le_one N q) (Nat.one_le_two_pow))
  | h1 init c ih =>
    intro hstd q k
    have hc : c.1 ≠ c.2 := hstd c (by simp)
    have ih' := ih (fun d hd => hstd d (by simp [hd]))
    by_cases hq2 : q = c.2
    · cases k with
      | zero =>
        have hz : reach N (init ++ [c]) q 0 = 0 := by
          unfold reach
          rw [List.countP_eq_zero]
          intro y _
          simp only [decide_eq_true_eq]
          rw [pos_append, met_append]
          intro ⟨hp, hm⟩
          by_cases e1 : pos init y = c.1
          · simp [e1] at hm
          · simp only [e1, ↓reduceIte] at hp
            have e2 : pos init y = c.2 := by rw [hp, hq2]
            simp [e2] at hm
        rw [hz]
        exact Nat.zero_le _
      | succ k =>
        have h := countP_or_le (List.range N)
          (fun y => decide (pos (init ++ [c]) y = q ∧ met (init ++ [c]) y ≤ k + 1))
          (fun y => decide (pos init y = c.1 ∧ met init y ≤ k))
          (fun y => decide (pos init y = c.2 ∧ met init y ≤ k)) (by
            intro y hy
            simp only [decide_eq_true_eq] at hy ⊢
            rw [pos_append, met_append] at hy
            obtain ⟨hp, hm⟩ := hy
            by_cases e1 : pos init y = c.1
            · left
              simp [e1] at hm
              exact ⟨e1, hm⟩
            · right
              simp only [e1, ↓reduceIte] at hp
              have e2 : pos init y = c.2 := by rw [hp, hq2]
              simp [e2] at hm
              exact ⟨e2, hm⟩)
        have ha := ih' c.1 k
        have hb := ih' c.2 k
        unfold reach at ha hb ⊢
        rw [Nat.pow_succ]
        omega
    · by_cases hq1 : q = c.1
      · have hz : reach N (init ++ [c]) q k = 0 := by
          unfold reach
          rw [List.countP_eq_zero]
          intro y _
          simp only [decide_eq_true_eq]
          rw [pos_append]
          intro ⟨hp, _⟩
          by_cases e1 : pos init y = c.1
          · simp only [e1, ↓reduceIte] at hp
            exact hc (hq1 ▸ hp).symm
          · simp only [e1, ↓reduceIte] at hp
            exact e1 (hp.trans hq1)
        rw [hz]
        exact Nat.zero_le _
      · have h : reach N (init ++ [c]) q k ≤ reach N init q k := by
          unfold reach
          apply List.countP_mono_left
          intro y _ hy
          simp only [decide_eq_true_eq] at hy ⊢
          rw [pos_append, met_append] at hy
          obtain ⟨hp, hm⟩ := hy
          by_cases e1 : pos init y = c.1
          · simp only [e1, ↓reduceIte] at hp
            exact absurd hp.symm hq2
          · simp only [e1, ↓reduceIte] at hp
            have e2 : ¬ pos init y = c.2 := fun e => hq2 (hp.symm.trans e)
            simp [e1, e2] at hm
            exact ⟨hp, hm⟩
        exact Nat.le_trans h (ih' q k)

theorem clog2_le (m k : Nat) (h : m ≤ 2 ^ k) : clog2 m ≤ k := by
  unfold clog2
  cases hf : (List.range m).find? (fun j => decide (m ≤ 2 ^ j)) with
  | none => exact Nat.zero_le _
  | some j =>
    show j ≤ k
    have hj := List.find?_range_eq_some.mp hf
    apply Nat.le_of_not_lt
    intro hkj
    have := hj.2.2 k hkj
    simp [h] at this

/-- If every largest value ends on the same wire, one of them meets at least `clog2 N` comparators. -/
theorem exists_deep (N : Nat) (hN : 0 < N) (net : Network) (hstd : ∀ c ∈ net, c.1 ≠ c.2) (q : Nat)
    (hall : ∀ y, y < N → pos net y = q) : ∃ x, x < N ∧ clog2 N ≤ met net x := by
  apply Classical.byContradiction
  intro hno
  have hlt : ∀ y, y < N → met net y < clog2 N := fun y hy => Nat.lt_of_not_le fun hle => hno ⟨y, hy, hle⟩
  have hpos := hlt 0 hN
  have hcount : reach N net q (clog2 N - 1) = N := by
    unfold reach
    have hfull : ∀ y ∈ List.range N, decide (pos net y = q ∧ met net y ≤ clog2 N - 1) = true := by
      intro y hy
      have hy' := List.mem_range.mp hy
      have := hlt y hy'
      simp only [decide_eq_true_eq]
      exact ⟨hall y hy', by omega⟩
    rw [List.countP_eq_length.mpr hfull, List.length_range]
  have hle := reach_le N net hstd q (clog2 N - 1)
  rw [hcount] at hle
  have := clog2_le N (clog2 N - 1) hle
  omega

end Sorting.VV

open Sorting.VV in
theorem Sorting.vv : Sorting.vv.Statement := by
  rintro n s ⟨net, hlen, hstd, hs⟩
  have hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2 := fun c hc => by
    have := hstd c hc
    omega
  -- Wherever the largest value enters, it ends on the last wire.
  have hall : ∀ y, y < n + 1 → pos net y = n := fun y hy => (fin_eq n net hnet hs y (by omega)).2
  obtain ⟨x, hx, hdeep⟩ := exists_deep (n + 1) (by omega) net (fun c hc => (hnet c hc).2.2) n hall
  refine ⟨small net x, ?_, small_std n net hnet x (by omega), small_sorts n net hnet hs x (by omega)⟩
  have := small_length net x
  omega
