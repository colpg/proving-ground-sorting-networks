import Sorting.Statements

/-!
This proof reuses published Apache-2.0 source from the goal. The inlined VV
lemmas are from Proofs/vv.lean, with the original authorship below. The
comparator, permutation, and weighted pruning lemmas are dexagon’s, from
Proofs/nine_witness_sound.lean at e5be72ee45f9bc4e69d752783caad6e981a6b1c4.
All copied declarations are file-private so independently checked answers compose.
The packed-checker interface and finite geometry proofs are by kardashev.
-/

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
private def fstep (c : Comparator) (f : Nat → Nat) : Nat → Nat :=
  fun w => if w = c.1 then min (f c.1) (f c.2) else if w = c.2 then max (f c.1) (f c.2) else f w

/-- A network, on a state given as a function. -/
private def frun (net : Network) (f : Nat → Nat) : Nat → Nat := net.foldl (fun f c => fstep c f) f

private theorem length_step (c : Comparator) (v : List Nat) : (step c v).length = v.length := by
  unfold step
  split <;> simp

private theorem length_run (net : Network) (v : List Nat) : (run net v).length = v.length := by
  induction net generalizing v with
  | nil => rfl
  | cons c rest ih =>
    show (run rest (step c v)).length = _
    rw [ih, length_step]

/-- The list model and the function model agree on one comparator. -/
private theorem step_getD (c : Comparator) (v : List Nat) (h1 : c.1 < v.length) (h2 : c.2 < v.length)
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
private theorem run_getD (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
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
private theorem le_of_pairwise (l : List Nat) (h : l.Pairwise (· ≤ ·)) (i j : Nat) (hij : i < j) (hj : j < l.length) :
    l.getD i 0 ≤ l.getD j 0 := by
  rw [List.pairwise_iff_getElem] at h
  have hi : i < l.length := Nat.lt_trans hij hj
  have := h i j hi hj hij
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-- A function that is sorted on the wires, read as a list. -/
private theorem pairwise_of_le (l : List Nat) (h : ∀ i j, i < j → j < l.length → l.getD i 0 ≤ l.getD j 0) :
    l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-! ## Following the largest value -/

/-- Exchange the wires `a` and `b`. -/
private def sw (a b w : Nat) : Nat := if w = a then b else if w = b then a else w

private theorem sw_inj (a b u w : Nat) (h : sw a b u = sw a b w) : u = w := by
  unfold sw at h
  repeat' split at h
  all_goals omega

private theorem sw_lt (a b w N : Nat) (ha : a < N) (hb : b < N) (hw : w < N) : sw a b w < N := by
  unfold sw
  repeat' split
  all_goals omega

/-- Where the largest value is after the network, if it enters on wire `p`. -/
private def pos : Network → Nat → Nat
  | [], p => p
  | c :: rest, p => pos rest (if p = c.1 then c.2 else p)

/-- How many comparators the largest value meets, if it enters on wire `p`. -/
private def met : Network → Nat → Nat
  | [], _ => 0
  | c :: rest, p => if p = c.1 then met rest c.2 + 1 else if p = c.2 then met rest p + 1 else met rest p

/-- The network without the comparators that the largest value meets. `θ` says where each wire's
value sits in the reduced network; a comparator that would come out the wrong way round is turned,
and the two wires are exchanged from there on. -/
private def red : Network → Nat → (Nat → Nat) → Network
  | [], _, _ => []
  | c :: rest, p, θ =>
    if p = c.1 then red rest c.2 (fun w => θ (sw c.1 c.2 w))
    else if p = c.2 then red rest p θ
    else if θ c.1 < θ c.2 then (θ c.1, θ c.2) :: red rest p θ
    else (θ c.2, θ c.1) :: red rest p (fun w => θ (sw c.1 c.2 w))

/-- The renaming of the wires at the end. -/
private def fin : Network → Nat → (Nat → Nat) → (Nat → Nat)
  | [], _, θ => θ
  | c :: rest, p, θ =>
    if p = c.1 then fin rest c.2 (fun w => θ (sw c.1 c.2 w))
    else if p = c.2 then fin rest p θ
    else if θ c.1 < θ c.2 then fin rest p θ
    else fin rest p (fun w => θ (sw c.1 c.2 w))

private theorem frun_cons (c : Comparator) (rest : Network) (f : Nat → Nat) :
    frun (c :: rest) f = frun rest (fstep c f) := rfl

private theorem pos_cons (c : Comparator) (rest : Network) (p : Nat) :
    pos (c :: rest) p = pos rest (if p = c.1 then c.2 else p) := rfl

private theorem met_cons (c : Comparator) (rest : Network) (p : Nat) :
    met (c :: rest) p = if p = c.1 then met rest c.2 + 1 else if p = c.2 then met rest p + 1 else met rest p := rfl

private theorem red_cons (c : Comparator) (rest : Network) (p : Nat) (θ : Nat → Nat) :
    red (c :: rest) p θ =
      if p = c.1 then red rest c.2 (fun w => θ (sw c.1 c.2 w))
      else if p = c.2 then red rest p θ
      else if θ c.1 < θ c.2 then (θ c.1, θ c.2) :: red rest p θ
      else (θ c.2, θ c.1) :: red rest p (fun w => θ (sw c.1 c.2 w)) := rfl

private theorem fin_cons (c : Comparator) (rest : Network) (p : Nat) (θ : Nat → Nat) :
    fin (c :: rest) p θ =
      if p = c.1 then fin rest c.2 (fun w => θ (sw c.1 c.2 w))
      else if p = c.2 then fin rest p θ
      else if θ c.1 < θ c.2 then fin rest p θ
      else fin rest p (fun w => θ (sw c.1 c.2 w)) := rfl

/-- What ties the real run `g` to the run `h` of the reduced network: wire `w` of the real network
holds what wire `θ w` of the reduced one holds, the largest value `M` is on wire `p`, and in the
reduced network it never leaves wire `x`. -/
private structure Inv (x M p : Nat) (θ g h : Nat → Nat) : Prop where
  inj : ∀ a b, θ a = θ b → a = b
  rel : ∀ w, g w = h (θ w)
  at_ : θ p = x
  top : h x = M
  le : ∀ w, h w ≤ M

private theorem red_inv (x M : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ c.2) →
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

private theorem red_length : ∀ (net : Network) (p : Nat) (θ : Nat → Nat), (red net p θ).length + met net p = net.length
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
private theorem red_std (x N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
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
private theorem fin_lt (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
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
private def squeeze (x w : Nat) : Nat := if w < x then w else w - 1

/-- The other way: the `k`-th wire other than `x`. -/
private def spread (x k : Nat) : Nat := if k < x then k else k + 1

private theorem spread_ne (x k : Nat) : spread x k ≠ x := by
  unfold spread
  split <;> omega

private theorem spread_inj (x a b : Nat) (h : spread x a = spread x b) : a = b := by
  unfold spread at h
  repeat' split at h
  all_goals omega

private theorem squeeze_spread (x k : Nat) : squeeze x (spread x k) = k := by
  unfold squeeze spread
  by_cases h : k < x
  · simp only [h, ↓reduceIte]
  · have h' : ¬ k + 1 < x := by omega
    simp only [h, h', ↓reduceIte]
    omega

private theorem spread_squeeze (x w : Nat) (h : w ≠ x) : spread x (squeeze x w) = w := by
  unfold squeeze spread
  by_cases h1 : w < x
  · simp only [h1, ↓reduceIte]
  · have h' : ¬ w - 1 < x := by omega
    simp only [h1, h', ↓reduceIte]
    omega

/-- Renaming the wires by a one-to-one map changes nothing but the names. -/
private theorem fstep_relabel (ι : Nat → Nat) (hι : ∀ a b, ι a = ι b → a = b) (c : Comparator) (f : Nat → Nat) (k : Nat) :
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

private theorem frun_relabel (ι : Nat → Nat) (hι : ∀ a b, ι a = ι b → a = b) : ∀ (net : Network) (f : Nat → Nat) (k : Nat),
    frun (net.map fun c => (ι c.1, ι c.2)) f (ι k) = frun net (fun j => f (ι j)) k
  | [], _, _ => rfl
  | c :: rest, f, k => by
    have e : (fun j => fstep (ι c.1, ι c.2) f (ι j)) = fstep c (fun j => f (ι j)) :=
      funext fun j => fstep_relabel ι hι c f j
    show frun (rest.map fun c => (ι c.1, ι c.2)) (fstep (ι c.1, ι c.2) f) (ι k) = frun rest (fstep c (fun j => f (ι j))) k
    rw [frun_relabel ι hι rest (fstep (ι c.1, ι c.2) f) k, e]

/-- A network that never names wire `x` leaves it alone. -/
private theorem frun_avoid (x : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ x ∧ c.2 ≠ x) → ∀ f : Nat → Nat, frun net f x = f x
  | [], _, _ => rfl
  | c :: rest, h, f => by
    have hc := h c (List.mem_cons_self ..)
    have g1 : ¬ x = c.1 := fun e => hc.1 e.symm
    have g2 : ¬ x = c.2 := fun e => hc.2 e.symm
    rw [frun_cons, frun_avoid x rest (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    show (if x = c.1 then min (f c.1) (f c.2) else if x = c.2 then max (f c.1) (f c.2) else f x) = f x
    simp only [g1, g2, ↓reduceIte]

/-- A network leaves a state alone if each of its comparators finds its two values in order. -/
private theorem frun_fix : ∀ (net : Network) (f : Nat → Nat), (∀ c ∈ net, f c.1 ≤ f c.2) → ∀ k, frun net f k = f k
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
private def inp (x M : Nat) (u : List Nat) : Nat → Nat :=
  fun w => if w = x then M else if w < u.length + 1 then u.getD (squeeze x w) 0 else 0

/-- The reduced network for the largest value entering on wire `x`, on the other wires counted
again from 0. -/
private def small (net : Network) (x : Nat) : Network :=
  (red net x fun w => w).map fun c => (squeeze x c.1, squeeze x c.2)

private theorem getD_le (u : List Nat) (M : Nat) (h : ∀ a ∈ u, a ≤ M) (k : Nat) : u.getD k 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < u.length
  · rw [List.getElem?_eq_getElem hk]
    exact h _ (List.getElem_mem hk)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    exact Nat.zero_le _

private theorem getD_big (u : List Nat) (k : Nat) (hk : u.length ≤ k) : u.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

private theorem getD_range (n k : Nat) (hk : k < n) : (List.range n).getD k 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
  simp

private theorem le_sum : ∀ (u : List Nat) (a : Nat), a ∈ u → a ≤ u.sum
  | [], _, h => by simp at h
  | b :: t, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum t a h
      omega

private theorem inp_le (x M : Nat) (u : List Nat) (h : ∀ a ∈ u, a ≤ M) (w : Nat) : inp x M u w ≤ M := by
  unfold inp
  split
  · exact Nat.le_refl _
  · split
    · exact getD_le u M h _
    · exact Nat.zero_le _

private theorem inp_at (x M : Nat) (u : List Nat) : inp x M u x = M := by
  unfold inp
  simp only [↓reduceIte]

private theorem inp_spread (x M : Nat) (u : List Nat) (hx : x ≤ u.length) (k : Nat) :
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

private theorem inp_list (x M : Nat) (u : List Nat) (hx : x ≤ u.length) :
    (fun k => ((List.range (u.length + 1)).map (inp x M u)).getD k 0) = inp x M u := by
  funext k
  by_cases hk : k < u.length + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
    simp
  · rw [getD_big _ _ (by simpa using Nat.le_of_not_lt hk)]
    have hkx : ¬ k = x := by omega
    unfold inp
    simp only [hkx, hk, ↓reduceIte]

private theorem small_length (net : Network) (x : Nat) : (small net x).length + met net x = net.length := by
  unfold small
  rw [List.length_map]
  exact red_length net x _

/-- The reduced network, counted again, is in standard form on one wire fewer. -/
private theorem small_std (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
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

private theorem small_spread (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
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
private theorem strict_id (n : Nat) (a : Nat → Nat) (hmono : ∀ i j, i < j → j ≤ n → a i < a j)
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
private theorem core (net : Network) (x M : Nat) (u : List Nat)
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
private theorem fin_eq (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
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
private theorem small_sorts (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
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

private theorem pos_append (init : Network) (c : Comparator) (p : Nat) :
    pos (init ++ [c]) p = if pos init p = c.1 then c.2 else pos init p := by
  induction init generalizing p with
  | nil => rfl
  | cons d rest ih => rw [List.cons_append, pos_cons, pos_cons, ih]

private theorem met_append (init : Network) (c : Comparator) (p : Nat) :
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
private theorem snoc_ind {P : Network → Prop} (h0 : P []) (h1 : ∀ init c, P init → P (init ++ [c])) : ∀ l, P l := by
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
private def reach (N : Nat) (net : Network) (q k : Nat) : Nat :=
  (List.range N).countP fun y => decide (pos net y = q ∧ met net y ≤ k)

private theorem countP_or_le (l : List Nat) (p q r : Nat → Bool) (h : ∀ y, p y = true → q y = true ∨ r y = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ha := h a
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

private theorem countP_eq_le_one (N q : Nat) : (List.range N).countP (fun y => decide (y = q)) ≤ 1 := by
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
private theorem reach_le (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ c.2) → ∀ q k, reach N net q k ≤ 2 ^ k := by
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

private theorem clog2_le (m k : Nat) (h : m ≤ 2 ^ k) : clog2 m ≤ k := by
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
private theorem exists_deep (N : Nat) (hN : 0 < N) (net : Network) (hstd : ∀ c ∈ net, c.1 ≠ c.2) (q : Nat)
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

namespace SortingCapacityPilot

private abbrev Origin := Nat × Nat

private def advance (g : Sorting.Comparator) (o : Origin) : Origin :=
  if o.1=g.1 ∨ o.1=g.2 then (g.2,o.2) else (o.1,2*o.2)

private def mass : List Origin → Nat → Nat
  | [],_ => 0
  | (w,v)::os,j => (if w=j then v else 0) + mass os j

private def after (net : Sorting.Network) (os : List Origin) :=
  net.foldl (fun acc g => acc.map (advance g)) os

private theorem gate_mass (a b j : Nat) (ne : a≠b) (os : List Origin) :
    mass (os.map (advance (a,b))) j =
      if j=b then mass os a + mass os b else if j=a then 0 else 2*mass os j := by
  induction os with
  | nil => simp [mass]
  | cons o os ih =>
    rcases o with ⟨w,v⟩
    simp only [List.map_cons]
    by_cases ja : j=a <;> by_cases jb : j=b <;> by_cases wa : w=a <;> by_cases wb : w=b <;>
      by_cases wj : w=j <;> simp_all [advance,mass,Nat.mul_add] <;> omega

private theorem congestion (net : Sorting.Network) (hg : ∀ g∈net,g.1≠g.2) (os : List Origin)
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

private def path : Sorting.Network → Nat → Nat × Nat
  | [],w => (w,0)
  | g::gs,w =>
    if w=g.1 ∨ w=g.2 then path gs g.2
    else let z:=path gs w; (z.1,z.2+1)

private def route (net : Sorting.Network) (o : Origin) : Origin :=
  let z:=path net o.1; (z.1,2^z.2*o.2)

private theorem routed (net : Sorting.Network) (os : List Origin) : after net os = os.map (route net) := by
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

private theorem extremal_capacity (net : Sorting.Network) (hg : ∀ g∈net,g.1≠g.2) (s : List Nat) (hs : s.Nodup)
    (w : Nat) (fin : ∀ i∈s,(path net i).1=w) :
    (s.map (fun i => 2^(path net i).2)).sum ≤ 2^net.length := by
  have h:=congestion net hg (s.map (fun i => (i,1))) 1
    (fun j => by rw [unitMass s hs];split <;> decide) w
  simpa only [ending net s w fin,Nat.mul_one] using h

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting

private theorem path_vv (net : Network) (p : Nat) :
    (path net p).1 = VV.pos net p ∧ (path net p).2 + VV.met net p = net.length := by
  induction net generalizing p with
  | nil => simp [path,VV.pos,VV.met]
  | cons g gs ih =>
    obtain ⟨u1,u2⟩:=ih p
    obtain ⟨v1,v2⟩:=ih g.2
    by_cases a : p=g.1 <;> by_cases b : p=g.2 <;>
      simp [path,VV.pos,VV.met,a,b] <;> constructor <;> first | solve | assumption | omega

private theorem power_sum_lower (s : List Nat) (a b : Nat→Nat) (h : ∀ i∈s,a i≤b i) :
    (s.map (fun i => 2^(a i))).sum ≤ (s.map (fun i => 2^(b i))).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.pow_le_pow_of_le (by decide) (h _ (List.mem_cons_self ..)))
      (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

private theorem huffman_length (net : Network) (hg : ∀ g∈net,g.1≠g.2) (s : List Nat) (hs : s.Nodup)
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


private def comparable (f g : Nat→Nat) := (∀ i,f i≤g i) ∨ (∀ i,g i≤f i)

private theorem fin_onto (net : Network) (x : Nat) (f : Nat→Nat) (hf : ∀ j,∃ i,f i=j) :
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

private theorem trim_comparable (n : Nat) (net : Network)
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

private def hot (w j : Nat) := if j=w then 1 else 0

private theorem hot_route (net : Network) (hg : ∀ c∈net,c.1≠c.2) (w : Nat) :
    VV.frun net (hot w)=hot (VV.pos net w) := by
  induction net generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have ne: g.1≠g.2:=hg g (List.mem_cons_self ..)
    have hop: VV.fstep g (hot w)=hot (if w=g.1 then g.2 else w) := by
      funext i;by_cases a:w=g.1 <;> by_cases b:w=g.2 <;> by_cases c:i=g.1 <;> by_cases d:i=g.2 <;>
        simp_all [hot,VV.fstep] <;> (repeat' split) <;> (try simp_all) <;> omega
    rw [VV.frun_cons,VV.pos_cons,hop,ih (fun c h=>hg c (List.mem_cons_of_mem g h))]

private theorem hot_merge (net : Network) (hg : ∀ c∈net,c.1≠c.2) (u v : Nat)
    (h : comparable (VV.frun net (hot u)) (VV.frun net (hot v))) : VV.pos net u=VV.pos net v := by
  rw [hot_route net hg,hot_route net hg] at h
  by_cases eq : VV.pos net u=VV.pos net v
  · exact eq
  · rcases h with h|h
    · have k:=h (VV.pos net u);simp [hot,eq] at k
    · have k:=h (VV.pos net v);simp [hot,Ne.symm eq] at k

private abbrev Domain := (Nat→Nat)→Prop

private def works (net : Network) (E : Domain) :=
  ∀ f,E f → ∀ g,E g → comparable (VV.frun net f) (VV.frun net g)

private def highChild (E : Domain) (x : Nat) : Domain := fun r =>
  ∃ f,E f ∧ f x=1 ∧ (∀ i,f i≤1) ∧ (fun i=>f (VV.spread x i))=r

private def lowerBound (n b : Nat) (E : Domain) :=
  ∀ net : Network,(∀ g∈net,g.1<g.2 ∧ g.2<n) → works net E → b≤net.length

private theorem positive_huffman_rule (n : Nat) (E : Domain) (s : List Nat) (hs : s.Nodup)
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


private def bitList (n x : Nat) : List Nat :=
  (List.range n).map (fun i => (x / 2^i) % 2)


private def bitmapDomain (n bitmap : Nat) : Domain := fun f =>
  ∃ x, x < 2^n ∧ bitmap.testBit x = true ∧ f = (fun i => (bitList n x).getD i 0)


private theorem bitList_bounded (n x i : Nat) : (bitList n x).getD i 0 ≤ 1 := by
  by_cases hi : i < n
  · simp [List.getD_eq_getElem?_getD,bitList,hi]
    omega
  · have h : (bitList n x).length ≤ i := by simpa [bitList] using Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]


private theorem frun_bounded (net : Network) (f : Nat → Nat) (hb : ∀ i,f i ≤ 1) :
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


private theorem sorted_binary_chain (u v : List Nat) (n : Nat) (hu : u.length=n) (hv : v.length=n)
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


private theorem sorter_works_bitmap (n bitmap : Nat) (net : Network)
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


private theorem bitmap_excludes_short_sorter (n bitmap b s : Nat) (h : lowerBound n b (bitmapDomain n bitmap))
    (short : s<b) : ¬ HasSorter n s := by
  rintro ⟨net,hlen,hstd,hs⟩
  have := h net hstd (sorter_works_bitmap n bitmap net hstd hs);omega


private theorem low9_of_bitmap (bitmap : Nat) (h : lowerBound 9 25 (bitmapDomain 9 bitmap)) :
    Sorting.low_9.Statement := bitmap_excludes_short_sorter 9 bitmap 25 24 h (by decide)

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting
/- Reflect both order and wire labels: merely flipping input bits would turn a
   standard-form comparator into a descending comparator. -/

private def dualRow (n : Nat) (f : Nat→Nat) := fun i => if i<n then 1-f (mirror n i) else 0

private def dualGate (n : Nat) (g : Comparator) : Comparator := (mirror n g.2,mirror n g.1)

private def dualDomain (n : Nat) (E : Domain) : Domain := fun u => ∃ f,E f ∧ dualRow n f=u

private theorem mir_lt {n i : Nat} (h : i<n) : mirror n i<n := by unfold mirror;omega

private theorem mir_twice {n i : Nat} (h : i<n) : mirror n (mirror n i)=i := by unfold mirror;omega

private theorem dual_step (n : Nat) (c : Comparator) (hc : c.1<c.2 ∧ c.2<n) (f : Nat→Nat) :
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


private theorem dual_run (net : Network) (n : Nat) (std : ∀ g∈net,g.1<g.2 ∧ g.2<n) (f : Nat→Nat) :
    VV.frun (net.map (dualGate n)) (dualRow n f)=dualRow n (VV.frun net f) := by
  induction net generalizing f with
  | nil => rfl
  | cons g net ih =>
    simp only [List.map_cons,VV.frun_cons]
    rw [dual_step n g (std g (List.mem_cons_self ..))]
    exact ih (fun c hc=>std c (List.mem_cons_of_mem g hc)) _

private theorem comparable_dual (n : Nat) (f g : Nat→Nat) (h : comparable f g) :
    comparable (dualRow n f) (dualRow n g) := by
  have anti (a b : Nat→Nat) (h : ∀ i,a i≤b i) (i : Nat) : dualRow n b i ≤ dualRow n a i := by
    by_cases hi : i<n
    · simp only [dualRow,hi,ite_true];have := h (mirror n i);omega
    · simp [dualRow,hi]
  exact h.elim (fun x=>Or.inr (anti _ _ x)) (fun x=>Or.inl (anti _ _ x))

private theorem lower_of_dual (n b : Nat) (E : Domain) (lower : lowerBound n b (dualDomain n E)) :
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

private def cold (n j i : Nat) := if i<n ∧ i≠j then 1 else 0

private theorem cold_becomes_hot (n j : Nat) (hj : j<n) : dualRow n (cold n j) = hot (mirror n j) := by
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

private theorem negative_huffman_reflected (n : Nat) (E : Domain) (s : List Nat) (hs : s.Nodup)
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


private def canonical (n : Nat) (f : Nat→Nat) := (∀ j, f j≤1) ∧ ∀ j, n≤j → f j=0

private def lowChild (E : Domain) (x : Nat) : Domain := fun r =>
  ∃ f,E f ∧ f x=0 ∧ (fun i=>f (VV.spread x i))=r

private theorem lower_mono {n b : Nat} {E F : Domain} (h : lowerBound n b E)
    (incl : ∀ f,E f → F f) : lowerBound n b F := by
  intro net std ok
  exact h net std (fun f hf g hg=>ok f (incl f hf) g (incl g hg))

private theorem spread_mirror (n i j : Nat) (hi : i≤n) (hj : j<n) :
    mirror (n+1) (VV.spread i (mirror n j)) = VV.spread (mirror (n+1) i) j := by
  unfold mirror VV.spread;split <;> split <;> omega
/-- Reflecting a child of a reflected row restores the original (zero-deleted)
    child. This handles both the wire renumbering and the off-end padding. -/

private theorem child_dual_twice (n i : Nat) (hi : i≤n) (f : Nat→Nat) (hf : canonical (n+1) f) :
    dualRow n (fun k=>dualRow (n+1) f (VV.spread i k)) =
    fun j=>f (VV.spread (mirror (n+1) i) j) := by
  funext j
  by_cases hj : j<n
  · have hsp : VV.spread i (mirror n j)<n+1 := by unfold VV.spread mirror;split <;> omega
    simp only [dualRow,hj,ite_true,hsp,spread_mirror n i j hi hj]
    have := hf.1 (VV.spread (mirror (n+1) i) j);omega
  · have hsp : n+1≤VV.spread (mirror (n+1) i) j := by unfold VV.spread mirror;split <;> omega
    simp [dualRow,hj,hf.2 _ hsp]

private theorem negative_huffman_rule (n : Nat) (E : Domain) (bits : ∀ f,E f → canonical (n+1) f)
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

private structure WirePerm (n : Nat) where
  atWire : Nat → Nat
  inject : ∀ i j, atWire i=atWire j → i=j
  onto : ∀ j,∃ i,atWire i=j
  inside : ∀ i,i<n → atWire i<n

private def switched {n : Nat} (p : WirePerm n) (a b : Nat) (ha : a<n) (hb : b<n) : WirePerm n where
  atWire := fun i=>p.atWire (VV.sw a b i)
  inject := fun i j h=>VV.sw_inj a b i j (p.inject _ _ h)
  inside := fun i hi=>p.inside _ (VV.sw_lt a b i n ha hb hi)
  onto := by
    intro j;obtain ⟨i,rfl⟩:=p.onto j
    refine ⟨VV.sw a b i,?_⟩
    have h : VV.sw a b (VV.sw a b i)=i := by
      by_cases x : i=a <;> by_cases y : i=b <;> by_cases e : a=b <;> simp_all [VV.sw]
    rw [h]

private theorem perm_step {n : Nat} (p : WirePerm n) (a b : Nat) (ha : a<n) (hb : b<n) (ne : a≠b) :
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

private theorem perm_run (n : Nat) (net : Network) (std : ∀ g∈net,g.1<g.2 ∧ g.2<n) (p : WirePerm n) :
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

private theorem comparable_of_onto {n : Nat} (p : WirePerm n) (f g : Nat→Nat)
    (h : comparable (fun i=>f (p.atWire i)) (fun i=>g (p.atWire i))) : comparable f g := by
  have rel (u v : Nat → Nat) (hh : ∀ j,u (p.atWire j)≤v (p.atWire j)) (i : Nat) : u i≤v i := by
    obtain ⟨j,rfl⟩:=p.onto i;exact hh j
  exact h.elim (fun x=>Or.inl (rel _ _ x)) (fun x=>Or.inr (rel _ _ x))

private theorem lower_of_witness {n b : Nat} (p : WirePerm n) (E T : Domain) (prior : lowerBound n b E)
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

private def afterGate (E : Domain) (c : Comparator) : Domain := fun v => ∃ f,E f ∧ VV.fstep c f=v

private def direction (E : Domain) (a b : Nat) := ∃ f,E f ∧ f a < f b

private def incomparablePair (E : Domain) := ∃ f,E f ∧ ∃ g,E g ∧ ¬ comparable f g

private theorem frun_tail_after (c : Comparator) (tail : Network) (E : Domain) (ok : works (c::tail) E) :
    works tail (afterGate E c) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
  exact ok _ hf _ hg

private def identityPerm (n : Nat) : WirePerm n := ⟨id,fun _ _ h=>h,fun i=>⟨i,rfl⟩,fun _ h=>h⟩

private theorem compress_first (n : Nat) (c : Comparator) (std : c.1<c.2 ∧ c.2<n)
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

private theorem successor_rule (n b : Nat) (E : Domain) (nontrivial : incomparablePair E)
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

private def Claim (table : Nat → Row) (i : Nat) : Prop :=
  lowerBound (table i).wires (table i).bound (bitmapDomain (table i).wires (table i).bitmap)

private def Prefix (table : Nat → Row) (stop : Nat) := ∀ i, i < stop → Claim table i

private def sectionOK (rowOK : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun j => rowOK (start+j))

private theorem emptyPrefix (table : Nat → Row) : Prefix table 0 := by intro i hi;omega
/-- The checker is obliged to establish this implication from the actual
    rules. A hash or a true bit with no soundness theorem does not supply it. -/

private def Sound (table : Nat → Row) (rowOK : Nat → Bool) :=
  ∀ i, rowOK i=true → Prefix table i → Claim table i

private theorem extend (table : Nat → Row) (rowOK : Nat → Bool) (sound : Sound table rowOK)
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

private theorem finish9 (table : Nat → Row) (last : Nat) (done : Prefix table (last+1))
    (w : (table last).wires=9) (b : (table last).bound=25) : Sorting.low_9.Statement := by
  have fact := done last (by omega)
  unfold Claim at fact;rw [w,b] at fact
  exact low9_of_bitmap _ fact

end Sections

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting

private def asRow (n x i : Nat) := (bitList n x).getD i 0

private theorem trivial_witness (n : Nat) (E : Domain) (h : incomparablePair E) : lowerBound n 1 E := by
  intro net _ ok;cases net with
  | nil =>
    obtain ⟨f,hf,g,hg,no⟩:=h;exact False.elim (no (ok _ hf _ hg))
  | cons g gs => simp

private theorem high_child_crossing (n bitmap i u v a b : Nat)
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

private theorem firstHot (i : Nat) (hi : i∈([0,1,2]:List Nat)) : bitmapDomain 3 255 (hot i) := by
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

private theorem certified_first_record : lowerBound 3 3 (bitmapDomain 3 255) := by
  apply positive_huffman_rule 2 _ [0,1,2] (by decide) 0 (by decide) _ firstHot (fun _=>1) _ 3 (by decide)
  · intro i hi; simp at hi;omega
  · intro i hi;apply trivial_witness;simp at hi
    rcases hi with rfl|rfl|rfl
    · apply high_child_crossing 3 255 0 3 5 0 1 <;> decide
    · apply high_child_crossing 3 255 1 3 6 0 1 <;> decide
    · apply high_child_crossing 3 255 2 5 6 0 1 <;> decide

end SortingCapacityPilot

namespace SortingCapacityPilot

private theorem rowDigit (n x i : Nat) (hi : i<n) : asRow n x i=(x/2^i)%2 := by
  simp [asRow,bitList,List.getD_eq_getElem?_getD,hi]

private theorem crossing_sound (n bitmap : Nat) (h : CrossHint) (ok : crossOK n bitmap h=true) :
    incomparablePair (bitmapDomain n bitmap) := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',and_assoc] at ok
  obtain ⟨hu,hv,hi,hj,mu,mv,ui,vi,vj,uj⟩:=ok
  refine ⟨asRow n h.u,⟨h.u,hu,mu,rfl⟩,asRow n h.v,⟨h.v,hv,mv,rfl⟩,?_⟩
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,decide_eq_false_iff_not] at ui vi vj uj
  intro ordered; rcases ordered with le|ge
  · have q:=le h.i;rw [rowDigit _ _ _ hi,rowDigit _ _ _ hi] at q;omega
  · have q:=ge h.j;rw [rowDigit _ _ _ hj,rowDigit _ _ _ hj] at q;omega

private theorem trivialFloor_sound (n bitmap : Nat) (h : CrossHint) :
    lowerBound n (trivialFloor n bitmap h) (bitmapDomain n bitmap) := by
  unfold trivialFloor;split
  next ok => exact trivial_witness n _ (crossing_sound n bitmap h ok)
  next => intro _ _ _;exact Nat.zero_le _

end SortingCapacityPilot

namespace SortingCapacityPilot

private def coord (n : Nat) (p : List Nat) (i : Nat) := if i<n then p[i]?.getD n else i

private def permOK (n : Nat) (p q : List Nat) := (List.range n).all fun i =>
  decide (coord n p i<n ∧ coord n q i<n ∧ coord n p (coord n q i)=i ∧ coord n q (coord n p i)=i)

private def certifiedPerm (n : Nat) (p q : List Nat) (ok : permOK n p q=true) : WirePerm n := by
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

private def invTable (n : Nat) (p : List Nat) := (List.range n).map (fun k=>p.idxOf k)

private theorem pack_bit (n : Nat) (f : Nat→Bool) (i : Nat) :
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

private theorem asRow_read (n x i : Nat) : asRow n x i = (if i<n then (x.testBit i).toNat else 0) := by
  by_cases h : i<n
  · rw [rowDigit _ _ _ h];simp only [h,ite_true,Nat.testBit_eq_decide_div_mod_eq]
    by_cases eq : x / 2^i % 2 = 1 <;> simp [eq] <;> omega
  · have hh : (bitList n x).length ≤ i := by simp [bitList];omega
    simp [asRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none hh,h]

private def imageWord (n : Nat) (p : List Nat) (flip : Bool) (x : Nat) :=
  packRow n (fun i=> (x.testBit (coord n p i)) ^^ flip)

private def imageOK (n source target : Nat) (p : List Nat) (flip : Bool) := (List.range (2^n)).all fun x =>
  !source.testBit x || (let y:=imageWord n p flip x; decide (y<2^n) && target.testBit y)

private theorem image_mem (n source target : Nat) (p : List Nat) (flip : Bool)
    (ok : imageOK n source target p flip=true) (x : Nat) (hx : x<2^n) (bx : source.testBit x=true) :
    bitmapDomain n target (asRow n (imageWord n p flip x)) := by
  have z:=List.all_eq_true.mp ok x (List.mem_range.mpr hx)
  simp only [bx,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at z
  exact ⟨_,z.1,z.2,rfl⟩

private theorem image_regular (n x : Nat) (p q : List Nat) (ok : permOK n p q=true) :
    asRow n (imageWord n p false x) = (fun i=>asRow n x ((certifiedPerm n p q ok).atWire i)) := by
  funext i;change asRow _ _ _=asRow _ _ (coord n p i)
  by_cases hi : i<n
  · have h: coord n p i<n:=(certifiedPerm n p q ok).inside i hi
    simp [asRow_read,hi,h,imageWord,pack_bit]
  · simp [asRow_read,coord,hi]

private theorem direct_table_sound (n source target b : Nat)
    (p : List Nat)
    (ok : permOK n p (invTable n p)=true) (inc : imageOK n source target p false=true)
    (old : lowerBound n b (bitmapDomain n source)) : lowerBound n b (bitmapDomain n target) := by
  apply lower_of_witness (certifiedPerm n p (invTable n p) ok) _ _ old
  rintro _ ⟨x,hx,mx,rfl⟩
  exact image_regular n x p (invTable n p) ok ▸ image_mem n source target p false inc x hx mx


private def reflectWire (n i : Nat) := if i<n then mirror n i else i

private theorem reflect_twice (n i : Nat) : reflectWire n (reflectWire n i)=i := by
  by_cases hi : i<n
  · simp [reflectWire,hi,mir_lt hi,mir_twice hi]
  · simp [reflectWire,hi]

private def reversedPerm {n : Nat} (p : WirePerm n) : WirePerm n where
  atWire := fun i=>reflectWire n (p.atWire i)
  inject := by
    intro i j e; apply p.inject
    simpa only [reflect_twice] using congrArg (reflectWire n) e
  onto := by
    intro j;obtain ⟨i,hi⟩:=p.onto (reflectWire n j);exact ⟨i,hi ▸ reflect_twice n j⟩
  inside := by intro i hi;have q:=p.inside i hi;simp [reflectWire,q,mir_lt q]

private theorem bitmap_canonical (n m : Nat) (f : Nat→Nat) (hf : bitmapDomain n m f) : canonical n f := by
  obtain ⟨x,_,_,rfl⟩:=hf
  refine ⟨bitList_bounded n x,?_⟩
  intro j hj;change asRow n x j=0;simp [asRow_read,Nat.not_lt.mpr hj]

private theorem canonical_dual_twice (n : Nat) (f : Nat→Nat) (hf : canonical n f) : dualRow n (dualRow n f)=f := by
  funext i;by_cases hi : i<n
  · simp only [dualRow,hi,ite_true,mir_lt hi,mir_twice hi];have :=hf.1 i;omega
  · simp [dualRow,hi,hf.2 i (Nat.le_of_not_gt hi)]

private theorem bitmap_lower_dual (n m b : Nat) (old : lowerBound n b (bitmapDomain n m)) :
    lowerBound n b (dualDomain n (bitmapDomain n m)) := by
  apply lower_of_dual;apply lower_mono old
  intro f hf;exact ⟨dualRow n f,⟨f,hf,rfl⟩,canonical_dual_twice n f (bitmap_canonical n m f hf)⟩

private theorem image_flipped (n x : Nat) (p q : List Nat) (ok : permOK n p q=true) :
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

private theorem flipped_table_sound (n source target b : Nat) (p : List Nat)
    (ok : permOK n p (invTable n p)=true) (inc : imageOK n source target p true=true)
    (old : lowerBound n b (bitmapDomain n source)) : lowerBound n b (bitmapDomain n target) := by
  apply lower_of_witness (reversedPerm (certifiedPerm n p (invTable n p) ok)) _ _ (bitmap_lower_dual _ _ _ old)
  rintro _ ⟨_,⟨x,hx,mx,rfl⟩,rfl⟩
  exact image_flipped n x p (invTable n p) ok ▸ image_mem n source target p true inc x hx mx

private def rankOK (n source target rank : Nat) (flip : Bool) : Bool :=
  let p:=unrank n (List.range n) rank
  decide (rank<fact n) && permOK n p (invTable n p) && imageOK n source target p flip

private theorem rankOK_sound (n source target rank b : Nat) (flip : Bool) (ok : rankOK n source target rank flip=true)
    (old : lowerBound n b (bitmapDomain n source)) : lowerBound n b (bitmapDomain n target) := by
  simp only [rankOK,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨_,inv⟩,inc⟩
  cases flip
  · exact direct_table_sound _ _ _ _ _ inv inc old
  · exact flipped_table_sound _ _ _ _ _ inv inc old

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting

private def insertWord (n i : Nat) (hiBit : Bool) (y : Nat) :=
  packRow (n+1) (fun t=>if t=i then hiBit else y.testBit (if t<i then t else t-1))

private theorem insert_at (n i : Nat) (hi : i≤n) (hiBit : Bool) (y : Nat) :
    asRow (n+1) (insertWord n i hiBit y) i=hiBit.toNat := by
  have h : i<n+1 := by omega
  simp [asRow_read,h,insertWord,pack_bit]

private theorem inserted_child (n i : Nat) (hi : i≤n) (hiBit : Bool) (y : Nat) :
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

private def childOK (n source small i : Nat) (high : Bool) := (List.range (2^n)).all fun y=>
  !small.testBit y || (let x:=insertWord n i high y; decide (x<2^(n+1)) && source.testBit x)

private theorem from_childOK (n source small i : Nat) (high : Bool) (ok : childOK n source small i high=true)
    (y : Nat) (hy : y<2^n) (m : small.testBit y=true) :
    bitmapDomain (n+1) source (asRow (n+1) (insertWord n i high y)) := by
  have got:=List.all_eq_true.mp ok y (List.mem_range.mpr hy)
  simp only [m,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at got
  exact ⟨_,got.1,got.2,rfl⟩

private theorem high_child_checked (n source small i b : Nat) (hi : i≤n) (ok : childOK n source small i true=true)
    (prior : lowerBound n b (bitmapDomain n small)) :
    lowerBound n b (highChild (bitmapDomain (n+1) source) i) := by
  apply lower_mono prior
  rintro _ ⟨y,hy,my,rfl⟩
  exact ⟨_,from_childOK n source small i true ok y hy my,insert_at n i hi true y,
    bitList_bounded _ _,inserted_child n i hi true y⟩

private theorem low_child_checked (n source small i b : Nat) (hi : i≤n) (ok : childOK n source small i false=true)
    (prior : lowerBound n b (bitmapDomain n small)) :
    lowerBound n b (lowChild (bitmapDomain (n+1) source) i) := by
  apply lower_mono prior
  rintro _ ⟨y,hy,my,rfl⟩
  exact ⟨_,from_childOK n source small i false ok y hy my,insert_at n i hi false y,inserted_child n i hi false y⟩

private theorem hot_checked (n bitmap i : Nat) (hi : i<n) (ok : extremeOK n bitmap i true=true) :
    bitmapDomain n bitmap (hot i) := by
  simp only [extremeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨_,ok.1,ok.2,?_⟩
  funext k;change hot i k=asRow n (extremeWord n i true) k
  by_cases hk : k<n <;> by_cases e : k=i <;> simp_all [asRow_read,extremeWord,hot,pack_bit]

private theorem cold_checked (n bitmap i : Nat) (ok : extremeOK n bitmap i false=true) :
    bitmapDomain n bitmap (cold n i) := by
  simp only [extremeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨_,ok.1,ok.2,?_⟩
  funext k;change cold n i k=asRow n (extremeWord n i false) k
  by_cases hk : k<n <;> by_cases e : k=i <;> simp_all [asRow_read,extremeWord,cold,pack_bit]

end SortingCapacityPilot

namespace SortingCapacityPilot

open Sorting

private def gateWord (n a b x : Nat) := packRow n (fun i=>
  if i=a then x.testBit a && x.testBit b else if i=b then x.testBit a || x.testBit b else x.testBit i)

private theorem gate_bits (n a b x : Nat) (ha : a<n) (hb : b<n) :
    VV.fstep (a,b) (asRow n x)=asRow n (gateWord n a b x) := by
  funext i
  by_cases h : i<n
  · by_cases p : i=a <;> by_cases q : i=b <;>
      cases u : x.testBit a <;> cases v : x.testBit b <;>
      simp_all [VV.fstep,asRow_read,gateWord,pack_bit]
  · have p : i≠a := by omega
    have q : i≠b := by omega
    simp [VV.fstep,p,q,asRow_read,h]

private def swapWord (n a b y : Nat) := packRow n (fun i=>
  if i=a then y.testBit b else if i=b then y.testBit a else y.testBit i)

private def pre (n source a b y : Nat) := if source.testBit y then y else swapWord n a b y

private def preOK (n source small a b : Nat) := (List.range (2^n)).all fun y=>
  let x:=pre n source a b y
  !small.testBit y || (decide (x<2^n) && source.testBit x && decide (gateWord n a b x=y))

private theorem viaGate (n source small a b k : Nat) (ha : a<n) (hb : b<n) (ok : preOK n source small a b=true)
    (old : lowerBound n k (bitmapDomain n small)) :
    lowerBound n k (afterGate (bitmapDomain n source) (a,b)) := by
  apply lower_mono old
  rintro _ ⟨y,hy,my,rfl⟩
  have h:=List.all_eq_true.mp ok y (List.mem_range.mpr hy)
  simp only [my,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  let x:=pre n source a b y
  refine ⟨asRow n x,⟨x,h.1.1,h.1.2,rfl⟩,?_⟩
  exact (gate_bits n a b x ha hb).trans (congrArg (asRow n) h.2)

private def dirBit (n source a b : Nat) := (List.range (2^n)).any fun x=>source.testBit x && !x.testBit a && x.testBit b

private theorem dirBit_of (n source a b : Nat) (ha : a<n) (hb : b<n) (h : direction (bitmapDomain n source) a b) :
    dirBit n source a b=true := by
  obtain ⟨_,⟨x,hx,mx,rfl⟩,lt⟩:=h
  change asRow n x a<asRow n x b at lt
  apply List.any_eq_true.mpr;refine ⟨x,List.mem_range.mpr hx,?_⟩
  cases u : x.testBit a <;> cases v : x.testBit b <;> simp_all [asRow_read]

private def coverOK (n source bound : Nat) (kids : List GateChild) := (List.range n).all fun a=>(List.range n).all fun b=>
  if a<b ∧ dirBit n source a b=true ∧ dirBit n source b a=true then
    kids.any (fun k=>decide (k.a=a ∧ k.b=b ∧ bound≤k.bound+1) && preOK n source k.mask a b) else true

private theorem successor_checked (n source bound : Nat) (hint : CrossHint) (cross : crossOK n source hint=true)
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

private def pruneOK (n source b anchor : Nat) (positive : Bool) (kids : List PruneKid) :=
  let s:=kids.map PruneKid.slot
  decide (s.Nodup ∧ anchor∈s ∧ 2^b<2*(s.map (fun i=>2^(boundAt kids i))).sum) &&
  kids.all (fun e=>let j:=phys n positive e.slot
    decide (e.slot≤n ∧ boundAt kids e.slot=e.bound) &&
    extremeOK (n+1) source j positive && childOK n source e.mask j positive)

private theorem prune_checked (n source b anchor : Nat) (positive : Bool) (kids : List PruneKid)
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

private def witnessOK (tab : Nat→Row) (i w mask b : Nat) : Ref→Bool
  | .trivial hint => decide (b≤trivialFloor w mask hint)
  | .earlier j rank flip =>
      decide (j<i ∧ (tab j).wires=w ∧ b≤(tab j).bound) && rankOK w (tab j).bitmap mask rank flip

private theorem weaker {w b c : Nat} {E : Domain} (le : b≤c) (old : lowerBound w c E) : lowerBound w b E :=
  fun net std works=>Nat.le_trans le (old net std works)

private theorem witness_sound (tab : Nat→Row) (i w mask b : Nat) (r : Ref)
    (prior : Prefix tab i) (ok : witnessOK tab i w mask b r=true) : lowerBound w b (bitmapDomain w mask) := by
  cases r with
  | trivial hint => exact weaker (of_decide_eq_true ok) (trivialFloor_sound _ _ _)
  | earlier j rank flip =>
    simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨past,sw,le⟩,mapped⟩:=ok
    have f:=prior j past;unfold Claim at f;rw [sw] at f
    exact weaker le (rankOK_sound _ _ _ _ _ _ mapped f)

private def rowOK (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) : Bool :=
  let r:=tab i
  match packets i with
  | .prune pos anchor kids =>
    let n:=r.wires-1
    decide (r.wires=n+1) && pruneOK n r.bitmap r.bound anchor pos (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i n k.mask k.bound ref)
  | .successor hint kids =>
    crossOK r.wires r.bitmap hint && coverOK r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i r.wires k.mask k.bound ref)

private theorem row_sound (tab : Nat→Row) (packets : Nat→Packet) : Sound tab (rowOK tab packets) := by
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

private theorem checked_section (tab : Nat→Row) (packets : Nat→Packet) (start count : Nat)
    (prior : Prefix tab start) (passed : sectionOK (rowOK tab packets) start count=true) :
    Prefix tab (start+count) := extend tab _ (row_sound tab packets) start count prior passed

end Checked

end SortingCapacityPilot

namespace SortingCapacityPilot

private def fastSwap (a b y : Nat) :=
  if y.testBit a == y.testBit b then y else y ^^^ ((2^a) ||| (2^b))

private def fastGate (a b x : Nat) :=
  if x.testBit a && !x.testBit b then x ^^^ ((2^a) ||| (2^b)) else x

private theorem beyond {n x i : Nat} (h : x<2^n) (hi : ¬i<n) : x.testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))

private theorem swap_agrees (n a b x : Nat) (ha : a<n) (hb : b<n) (hx : x<2^n) :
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

private theorem gate_agrees (n a b x : Nat) (ha : a<n) (hb : b<n) (hx : x<2^n) :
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

private def fastPreOK (n source small a b : Nat) := (List.range (2^n)).all fun y=>
  let x:=if source.testBit y then y else fastSwap a b y
  !small.testBit y || (decide (x<2^n) && source.testBit x && decide (fastGate a b x=y))

private theorem pre_fast_sound (n source small a b : Nat) (ha : a<n) (hb : b<n)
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

private def fastCover (n source bound : Nat) (kids : List GateChild) := (List.range n).all fun a=>(List.range n).all fun b=>
  if a<b ∧ dirBit n source a b=true ∧ dirBit n source b a=true then
    kids.any (fun k=>decide (k.a=a ∧ k.b=b ∧ bound≤k.bound+1) && fastPreOK n source k.mask a b) else true

private theorem cover_fast_sound (n source b : Nat) (kids : List GateChild) (ok : fastCover n source b kids=true) :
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

private def fasterRow (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) : Bool :=
  let r:=tab i
  match packets i with
  | .prune .. => rowOK tab packets i
  | .successor hint kids =>
    crossOK r.wires r.bitmap hint && fastCover r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>witnessOK tab i r.wires k.mask k.bound ref)

private theorem fast_implies (tab : Nat→Row) (packets : Nat→Packet) (i : Nat) (ok : fasterRow tab packets i=true) :
    rowOK tab packets i=true := by
  unfold fasterRow at ok;dsimp only at ok
  cases h : packets i with
  | prune pos anchor kids => simpa only [h] using ok
  | successor hint kids =>
    rw [h] at ok;simp only [Bool.and_eq_true] at ok
    simp only [rowOK,h,Bool.and_eq_true]
    exact ⟨⟨ok.1.1,cover_fast_sound _ _ _ _ ok.1.2⟩,ok.2⟩

private theorem fast_sound (tab : Nat→Row) (packets : Nat→Packet) : Sound tab (fasterRow tab packets) :=
  fun i checked=>row_sound tab packets i (fast_implies tab packets i checked)

end SortingCapacityPilot.Checked

namespace SortingCapacityPilot.WordGate

end SortingCapacityPilot.WordGate

namespace SortingCapacityPilot.WordGate

open Sections Checked

private def good (n a b : Nat) (l : Layout) := (List.range (2^n)).all fun y =>
  decide ((l.down.testBit y = (y.testBit a && !y.testBit b)) ∧
          (l.up.testBit y = (!y.testBit a && y.testBit b)) ∧
          (l.kept.testBit y = true → fastGate a b y = y) ∧
          (l.shift ≤ y → l.down.testBit (y-l.shift) = true →
             fastSwap a b y = y-l.shift ∧ fastGate a b (y-l.shift) = y ∧ fastGate a b y = y))

private theorem from_image (n s m a b : Nat) (l : Layout) (hl : good n a b l=true)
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

private theorem dir_nonempty (n s a b mask : Nat) (agree : ∀ x,x<2^n →
    mask.testBit x=(!x.testBit a && x.testBit b)) (d : dirBit n s a b = true) :
    s &&& mask ≠ 0 := by
  obtain ⟨x,hx,yes⟩:=List.any_eq_true.mp d
  intro e
  have h:=agree x (List.mem_range.mp hx)
  have : (s &&& mask).testBit x = true := by
    simp only [Nat.testBit_and,h,Bool.and_eq_true] at *
    exact ⟨yes.1.1,yes.1.2,yes.2⟩
  simp [e] at this

private def swp (n a b : Nat) (ha : a<n) (hb : b<n) : WirePerm n where
  atWire:=VV.sw a b
  inject:=VV.sw_inj a b
  inside:=fun i hi=>VV.sw_lt a b i n ha hb hi
  onto:=by
    intro i;exact ⟨VV.sw a b i,by
      by_cases l : i=a <;> by_cases r : i=b <;> by_cases e : a=b <;> simp_all [VV.sw]⟩

private theorem inversion (n x : Nat) (hx : x<2^n) :
    imageWord n (List.range n) true x = 2^n-(x+1) := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j<n
  · simp [imageWord,pack_bit,Nat.testBit_two_pow_sub_succ hx,coord,hj,List.getElem?_range]
  · simp [imageWord,pack_bit,Nat.testBit_two_pow_sub_succ hx,hj]


end SortingCapacityPilot.WordGate

/-!
Core-only soundness of the alternate 12,349-row nine-wire certificate checker.
The argument is independent of the concrete claim table. It uses the general
permutation, comparability and Huffman rules in dexagon's accepted proofs.
S11K's original checker and the extraction of a Huffman witness are by
Tejasvi Singh Tomar (Zenodo 23603571), Apache-2.0. The adapter and the
finite bit-layout checks were developed by kardashev for The Colony.
-/

namespace Sorting.CompleteTraceSound
/-- A bound for networks that make the rows of this bitmap pairwise comparable. -/
abbrev Lower (w b set : Nat) : Prop := Nine.rowClaim ⟨w,b,set⟩
abbrev Claim (t : Nat → Nat) (i : Nat) : Prop :=
  Lower (S11K.wE (t i)) (S11K.bE (t i)) (S11K.setE (t i))
abbrev Prior (t : Nat → Nat) (i : Nat) : Prop := ∀ j, j < i → Claim t j
/-- A positive wbound is one more than the certified lower bound. A failed
    witness returns zero, whose truncated predecessor is a trivial bound. -/
abbrev Witnesses (t : Nat → Nat) (i : Nat) : Prop :=
  ∀ w, w ≤ 11 → ∀ set (v : S11K.Wit), Lower w (S11K.wbound t i w set v - 1) set
end Sorting.CompleteTraceSound


namespace Sorting
open CompleteTraceSound
abbrev decTwoRule_collision.Statement : Prop := ∀ w set x y, S11K.colOK w set x y = true → Lower w 1 set
abbrev decTwoRule_refs.Statement : Prop := ∀ t i, Prior t i → ∀ w, w ≤ 11 → ∀ set (v : S11K.Wit),
  v.1 ≤ 1 → Lower w (S11K.wbound t i w set v - 1) set
abbrev decTwoRule_successor.Statement : Prop := decTwoRule_collision.Statement → ∀ t i (d : S11K.StepData),
  d.1 = 2 → S11K.chkStep t i d = true → Witnesses t i → Claim t i
abbrev decTwoRule_prune.Statement : Prop := ∀ t i (d : S11K.StepData),
  d.1 ≠ 2 → S11K.chkStep t i d = true → Witnesses t i → Claim t i
abbrev decTwoRule_readout.Statement : Prop := ∀ set, Lower 9 25 set → low_9.Statement
end Sorting


namespace CompleteTraceCollision
open Sorting S11K
private def digit (x i : Nat) := x / 2^i % 2
private theorem weightNext (k x : Nat) :
    popcK (k+1) x = popcK k x + digit x k := by
  change popcK k x + (x >>> k)%2 = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl
private theorem weightMono (x y k : Nat) (h : ∀ i, i<k → digit x i ≤ digit y i) :
    popcK k x ≤ popcK k y := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [weightNext,weightNext]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))
private theorem allDigits (x y k : Nat) (h : ∀ i, i<k → digit x i ≤ digit y i)
    (e : popcK k x = popcK k y) : ∀ i, i<k → digit x i = digit y i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have prev (i : Nat) (hi : i<k) := h i (by omega)
    have le := weightMono _ _ _ prev
    have last := h k (by omega)
    rw [weightNext,weightNext] at e
    intro i hi
    by_cases eq : i=k
    · subst i; omega
    · exact ih prev (by omega) i (by omega)
private theorem entries (n x i : Nat) (hi : i<n) :
    (Nine.input n x).getD i 0 = digit x i := by
  simp [Nine.input,List.getD_eq_getElem?_getD,hi,digit]
private theorem equalCodes (n x y : Nat) (hx : x<2^n) (hy : y<2^n)
    (e : popcK n x = popcK n y)
    (cmp : ∀ i, (Nine.input n x).getD i 0 ≤ (Nine.input n y).getD i 0) : x=y := by
  have lower (i : Nat) (hi : i<n) : digit x i ≤ digit y i := by
    simpa only [entries _ _ _ hi] using cmp i
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · have eq := allDigits _ _ _ lower e i hi
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    exact congrArg (fun z => decide (z=1)) eq
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]
private theorem bitTrue (s x : Nat) (h : bitK s x=true) : s.testBit x=true := by
  have e := Nat.eq_of_beq_eq_true h
  change (s >>> x) % 2 = 1 at e
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_true (by simpa [Nat.shiftRight_eq_div_pow] using e)
private theorem notEq (x y : Nat) (h : notB (Nat.beq x y)=true) : x≠y := by
  intro e
  subst y
  rw [Nat.beq_refl] at h
  contradiction
theorem collision : Sorting.decTwoRule_collision.Statement := by
  intro w set x y h
  simp only [colOK,andB_eq,Bool.and_eq_true] at h
  obtain ⟨⟨ne,lx,ly⟩,⟨bx,by'⟩,wt⟩ := h
  change Nat.blt x (2^w) = true at lx
  change Nat.blt y (2^w) = true at ly
  have hx : x < 2^w := by simpa only [Nat.blt_eq,decide_eq_true_eq] using lx
  have hy : y < 2^w := by simpa only [Nat.blt_eq,decide_eq_true_eq] using ly
  have same := Nat.eq_of_beq_eq_true wt
  have different := notEq _ _ ne
  intro net _ sorted
  cases net with
  | cons c rest => simp
  | nil =>
    have both := sorted _ ⟨x,hx,bitTrue _ _ bx,rfl⟩ _ ⟨y,hy,bitTrue _ _ by',rfl⟩
    rcases both with hxy|hyx
    · exact False.elim (different (equalCodes _ _ _ hx hy same hxy))
    · exact False.elim (different (equalCodes _ _ _ hy hx same.symm hyx).symm)
end CompleteTraceCollision

theorem Sorting.decTwoRule_collision : Sorting.decTwoRule_collision.Statement := CompleteTraceCollision.collision

namespace CompleteTraceRefs
open SortingCapacityPilot SortingCapacityPilot.WordGate SortingCapacityPilot.Sections
open S11K
noncomputable def swapTest (w a b : Nat) := (List.range (2^w)).all fun x =>
  let y:=fastSwap a b x
  let d:=2^b-2^a
  let mask:=mPat w a b
  decide (y<2^w ∧ (if mask.testBit y then y+d=x ∧ ¬(d≤y ∧ mask.testBit (y-d)=true)
    else if d≤y ∧ mask.testBit (y-d)=true then y-d=x else y=x))
noncomputable def invertOne (w k s : Nat) :=
  let mask:=fullB w ^^^ mBit w k
  ((s &&& mask) <<< 2^k) ||| ((s >>> 2^k) &&& mask)
noncomputable def invertStages (w : Nat) : Nat → Nat → Nat
  | 0,s => s
  | k+1,s => invertStages w k (invertOne w k s)
def flipped : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => flipped k (x ^^^ (2^k))
noncomputable def flipTest (w k : Nat) := (List.range (2^w)).all fun x =>
  let y:=x ^^^ (2^k)
  let mask:=fullB w ^^^ mBit w k
  decide (y<2^w ∧ ((y=x+2^k ∧ mask.testBit x=true) ∨ (y+2^k=x ∧ mask.testBit y=true)))
noncomputable def allFlips (w : Nat) := (List.range w).all (flipTest w) &&
  (List.range (2^w)).all (fun x=>decide (flipped w x=2^w-(x+1))) &&
  permOK w (List.range w) (invTable w (List.range w))
noncomputable def symLine (w a : Nat) := (List.range w).all fun b=>if a<b then swapTest w a b else true
noncomputable def allSwaps (w : Nat) := (List.range w).all (symLine w)
end CompleteTraceRefs

namespace CompleteTraceRefs
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem f0 : allFlips 0 = true := by decide +kernel
private theorem g0 : allSwaps 0 = true := by
  change [].all (symLine 0) = true
  simp only [List.all_nil]
private theorem f1 : allFlips 1 = true := by decide +kernel
private theorem s1_0 : symLine 1 0 = true := by decide +kernel
private theorem g1 : allSwaps 1 = true := by
  change [0].all (symLine 1) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s1_0]
private theorem f2 : allFlips 2 = true := by decide +kernel
private theorem s2_0 : symLine 2 0 = true := by decide +kernel
private theorem s2_1 : symLine 2 1 = true := by decide +kernel
private theorem g2 : allSwaps 2 = true := by
  change [0,1].all (symLine 2) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s2_0,s2_1]
private theorem f3 : allFlips 3 = true := by decide +kernel
private theorem s3_0 : symLine 3 0 = true := by decide +kernel
private theorem s3_1 : symLine 3 1 = true := by decide +kernel
private theorem s3_2 : symLine 3 2 = true := by decide +kernel
private theorem g3 : allSwaps 3 = true := by
  change [0,1,2].all (symLine 3) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s3_0,s3_1,s3_2]
private theorem f4 : allFlips 4 = true := by decide +kernel
private theorem s4_0 : symLine 4 0 = true := by decide +kernel
private theorem s4_1 : symLine 4 1 = true := by decide +kernel
private theorem s4_2 : symLine 4 2 = true := by decide +kernel
private theorem s4_3 : symLine 4 3 = true := by decide +kernel
private theorem g4 : allSwaps 4 = true := by
  change [0,1,2,3].all (symLine 4) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s4_0,s4_1,s4_2,s4_3]
private theorem f5 : allFlips 5 = true := by decide +kernel
private theorem s5_0 : symLine 5 0 = true := by decide +kernel
private theorem s5_1 : symLine 5 1 = true := by decide +kernel
private theorem s5_2 : symLine 5 2 = true := by decide +kernel
private theorem s5_3 : symLine 5 3 = true := by decide +kernel
private theorem s5_4 : symLine 5 4 = true := by decide +kernel
private theorem g5 : allSwaps 5 = true := by
  change [0,1,2,3,4].all (symLine 5) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s5_0,s5_1,s5_2,s5_3,s5_4]
private theorem f6 : allFlips 6 = true := by decide +kernel
private theorem s6_0 : symLine 6 0 = true := by decide +kernel
private theorem s6_1 : symLine 6 1 = true := by decide +kernel
private theorem s6_2 : symLine 6 2 = true := by decide +kernel
private theorem s6_3 : symLine 6 3 = true := by decide +kernel
private theorem s6_4 : symLine 6 4 = true := by decide +kernel
private theorem s6_5 : symLine 6 5 = true := by decide +kernel
private theorem g6 : allSwaps 6 = true := by
  change [0,1,2,3,4,5].all (symLine 6) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s6_0,s6_1,s6_2,s6_3,s6_4,s6_5]
private theorem f7 : allFlips 7 = true := by decide +kernel
private theorem s7_0 : symLine 7 0 = true := by decide +kernel
private theorem s7_1 : symLine 7 1 = true := by decide +kernel
private theorem s7_2 : symLine 7 2 = true := by decide +kernel
private theorem s7_3 : symLine 7 3 = true := by decide +kernel
private theorem s7_4 : symLine 7 4 = true := by decide +kernel
private theorem s7_5 : symLine 7 5 = true := by decide +kernel
private theorem s7_6 : symLine 7 6 = true := by decide +kernel
private theorem g7 : allSwaps 7 = true := by
  change [0,1,2,3,4,5,6].all (symLine 7) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s7_0,s7_1,s7_2,s7_3,s7_4,s7_5,s7_6]
private theorem f8 : allFlips 8 = true := by decide +kernel
private theorem s8_0 : symLine 8 0 = true := by decide +kernel
private theorem s8_1 : symLine 8 1 = true := by decide +kernel
private theorem s8_2 : symLine 8 2 = true := by decide +kernel
private theorem s8_3 : symLine 8 3 = true := by decide +kernel
private theorem s8_4 : symLine 8 4 = true := by decide +kernel
private theorem s8_5 : symLine 8 5 = true := by decide +kernel
private theorem s8_6 : symLine 8 6 = true := by decide +kernel
private theorem s8_7 : symLine 8 7 = true := by decide +kernel
private theorem g8 : allSwaps 8 = true := by
  change [0,1,2,3,4,5,6,7].all (symLine 8) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s8_0,s8_1,s8_2,s8_3,s8_4,s8_5,s8_6,s8_7]
private theorem f9 : allFlips 9 = true := by decide +kernel
private theorem s9_0 : symLine 9 0 = true := by decide +kernel
private theorem s9_1 : symLine 9 1 = true := by decide +kernel
private theorem s9_2 : symLine 9 2 = true := by decide +kernel
private theorem s9_3 : symLine 9 3 = true := by decide +kernel
private theorem s9_4 : symLine 9 4 = true := by decide +kernel
private theorem s9_5 : symLine 9 5 = true := by decide +kernel
private theorem s9_6 : symLine 9 6 = true := by decide +kernel
private theorem s9_7 : symLine 9 7 = true := by decide +kernel
private theorem s9_8 : symLine 9 8 = true := by decide +kernel
private theorem g9 : allSwaps 9 = true := by
  change [0,1,2,3,4,5,6,7,8].all (symLine 9) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s9_0,s9_1,s9_2,s9_3,s9_4,s9_5,s9_6,s9_7,s9_8]
private theorem f10 : allFlips 10 = true := by decide +kernel
private theorem s10_0 : symLine 10 0 = true := by decide +kernel
private theorem s10_1 : symLine 10 1 = true := by decide +kernel
private theorem s10_2 : symLine 10 2 = true := by decide +kernel
private theorem s10_3 : symLine 10 3 = true := by decide +kernel
private theorem s10_4 : symLine 10 4 = true := by decide +kernel
private theorem s10_5 : symLine 10 5 = true := by decide +kernel
private theorem s10_6 : symLine 10 6 = true := by decide +kernel
private theorem s10_7 : symLine 10 7 = true := by decide +kernel
private theorem s10_8 : symLine 10 8 = true := by decide +kernel
private theorem s10_9 : symLine 10 9 = true := by decide +kernel
private theorem g10 : allSwaps 10 = true := by
  change [0,1,2,3,4,5,6,7,8,9].all (symLine 10) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s10_0,s10_1,s10_2,s10_3,s10_4,s10_5,s10_6,s10_7,s10_8,s10_9]
private theorem f11 : allFlips 11 = true := by decide +kernel
private theorem s11_0 : symLine 11 0 = true := by decide +kernel
private theorem s11_1 : symLine 11 1 = true := by decide +kernel
private theorem s11_2 : symLine 11 2 = true := by decide +kernel
private theorem s11_3 : symLine 11 3 = true := by decide +kernel
private theorem s11_4 : symLine 11 4 = true := by decide +kernel
private theorem s11_5 : symLine 11 5 = true := by decide +kernel
private theorem s11_6 : symLine 11 6 = true := by decide +kernel
private theorem s11_7 : symLine 11 7 = true := by decide +kernel
private theorem s11_8 : symLine 11 8 = true := by decide +kernel
private theorem s11_9 : symLine 11 9 = true := by decide +kernel
private theorem s11_10 : symLine 11 10 = true := by decide +kernel
private theorem g11 : allSwaps 11 = true := by
  change [0,1,2,3,4,5,6,7,8,9,10].all (symLine 11) = true
  simp only [List.all_nil,List.all_cons,Bool.true_and,s11_0,s11_1,s11_2,s11_3,s11_4,s11_5,s11_6,s11_7,s11_8,s11_9,s11_10]
theorem verified {n : Nat} (hn : n ≤ 11) : allSwaps n=true ∧ allFlips n=true := by
  have opt : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
  rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨g0,f0⟩
  · exact ⟨g1,f1⟩
  · exact ⟨g2,f2⟩
  · exact ⟨g3,f3⟩
  · exact ⟨g4,f4⟩
  · exact ⟨g5,f5⟩
  · exact ⟨g6,f6⟩
  · exact ⟨g7,f7⟩
  · exact ⟨g8,f8⟩
  · exact ⟨g9,f9⟩
  · exact ⟨g10,f10⟩
  · exact ⟨g11,f11⟩
end CompleteTraceRefs
namespace CompleteTraceRefs
open Sorting S11K Sorting.CompleteTraceSound SortingCapacityPilot SortingCapacityPilot.WordGate SortingCapacityPilot.Sections
private theorem getSwap {w a b} (all : allSwaps w=true) (ab : a<b) (bw : b<w) :
    swapTest w a b=true := by
  have row := List.all_eq_true.mp all a (List.mem_range.mpr (Nat.lt_trans ab bw))
  have col := List.all_eq_true.mp row b (List.mem_range.mpr bw)
  simpa [ab] using col
private theorem pushSwap {w a b} (h : swapTest w a b=true) (s x : Nat) (hx : x<2^w)
    (mem : s.testBit x=true) : (swapB w a b s).testBit (fastSwap a b x)=true := by
  let y:=fastSwap a b x
  let d:=2^b-2^a
  let m:=mPat w a b
  have facts := (of_decide_eq_true (List.all_eq_true.mp h x (List.mem_range.mpr hx))).2
  change (if m.testBit y then y+d=x ∧ ¬(d≤y ∧ m.testBit (y-d)=true) else if d≤y ∧ m.testBit (y-d)=true then y-d=x else y=x) at facts
  change (s ^^^ (((s >>> d ^^^ s) &&& m) ^^^ (((s >>> d ^^^ s) &&& m) <<< d))).testBit y=true
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases q : m.testBit y=true
  · rw [if_pos q] at facts
    obtain ⟨forward,other⟩:=facts
    have reverse : d+y=x := (Nat.add_comm _ _).trans forward
    by_cases dist : d≤y
    · have low : m.testBit (y-d)=false := by cases h : m.testBit (y-d) <;> simp_all
      simp [q,dist,low,forward,reverse,mem,Bool.xor_comm]
    · simp [q,dist,forward,reverse,mem,Bool.xor_comm]
  · rw [if_neg q] at facts
    by_cases active : d≤y ∧ m.testBit (y-d)=true
    · rw [if_pos active] at facts
      have cancel : y-d+d=y := Nat.sub_add_cancel active.1
      have read : s.testBit (y-d) = true := facts ▸ mem
      simp [q,active.1,active.2,cancel,Nat.add_comm d (y-d),read]
    · rw [if_neg active] at facts
      have here : s.testBit y=true := facts ▸ mem
      by_cases dist : d≤y
      · have low : m.testBit (y-d)=false := by cases h : m.testBit (y-d) <;> simp_all
        simp [q,dist,low,here]
      · simp [q,dist,here]
private theorem swapBound {w a b} (all : allSwaps w=true) (ab : a<b) (bw : b<w) (s k : Nat)
    (old : lowerBound w k (bitmapDomain w s)) : lowerBound w k (bitmapDomain w (swapB w a b s)) := by
  have aw:=Nat.lt_trans ab bw
  have ok:=getSwap all ab bw
  apply lower_of_witness (swp w a b aw bw) _ _ old
  rintro _ ⟨x,hx,mem,rfl⟩
  have inf := of_decide_eq_true (List.all_eq_true.mp ok x (List.mem_range.mpr hx))
  refine ⟨fastSwap a b x,inf.1,pushSwap ok s x hx mem,?_⟩
  funext j
  change asRow w x (VV.sw a b j) = asRow w (fastSwap a b x) j
  rw [←swap_agrees w a b x aw bw hx]
  by_cases hj : j<w
  · have hj' := VV.sw_lt a b j w aw bw hj
    by_cases l : j=a <;> by_cases r : j=b <;> simp_all [asRow_read,swapWord,pack_bit,VV.sw]
  · have l : j≠a := by omega
    have r : j≠b := by omega
    simp [asRow_read,VV.sw,l,r,hj]
private theorem afterSwaps (w k : Nat) (all : allSwaps w=true) (ops : List Nat) (s : Nat)
    (legal : swapsOK w ops=true) (old : lowerBound w k (bitmapDomain w s)) :
    lowerBound w k (bitmapDomain w (applySwaps w ops s)) := by
  induction ops generalizing s with
  | nil => exact old
  | cons c cs ih =>
    change andB (andB (Nat.blt (c/16) (c%16)) (Nat.blt (c%16) w)) (swapsOK w cs)=true at legal
    simp only [andB_eq,Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at legal
    exact ih _ legal.2 (swapBound all legal.1.1 legal.1.2 s k old)
private theorem pushFlip {w k} (g : flipTest w k=true) (s x : Nat) (hx : x<2^w) (mem : s.testBit x=true) :
    (invertOne w k s).testBit (x ^^^ (2^k))=true := by
  obtain ⟨bound,dir⟩:=of_decide_eq_true (List.all_eq_true.mp g x (List.mem_range.mpr hx))
  let y:=x ^^^ (2^k)
  change ((s &&& (fullB w ^^^ mBit w k)) <<< (2^k) ||| ((s >>> (2^k)) &&& (fullB w ^^^ mBit w k))).testBit y=true
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
  rcases dir with ⟨e,m⟩|⟨e,m⟩
  · left
    change y=x+2^k at e
    have lt : 2^k≤y := by omega
    have back : y-2^k=x := by omega
    refine ⟨lt,?_,?_⟩
    · rw [back];exact mem
    · rw [back];exact m
  · right; exact ⟨by change y+2^k=x at e; rw [Nat.add_comm (2^k) y,e];exact mem,m⟩
private theorem afterFlips (w k s x : Nat) (hw : k≤w)
    (gs : (List.range w).all (flipTest w)=true) (hx : x<2^w) (m : s.testBit x=true) :
    (invertStages w k s).testBit (flipped k x)=true := by
  induction k generalizing s x with
  | zero => exact m
  | succ k ih =>
    have hk : k<w := by omega
    have g := List.all_eq_true.mp gs k (List.mem_range.mpr hk)
    have sz := (of_decide_eq_true (List.all_eq_true.mp g x (List.mem_range.mpr hx))).1
    exact ih _ _ (by omega) sz (pushFlip g s x hx m)
private theorem stagesEq (w k s : Nat) : invertStages w k s =
    Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
      (fun j ih x => ih ((fun e d => Nat.lor (Nat.shiftLeft (Nat.land x e) d) (Nat.land (Nat.shiftRight x d) e))
        (Nat.xor (fullB w) (mBit w j)) (Nat.pow 2 j))) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _
private theorem flippedBound {w} (all : allFlips w=true) (s k : Nat)
    (old : lowerBound w k (bitmapDomain w s)) : lowerBound w k (bitmapDomain w (invB w s)) := by
  simp only [allFlips,Bool.and_eq_true] at all
  apply flipped_table_sound w s _ k (List.range w) all.2 _ old
  apply List.all_eq_true.mpr
  intro x hx
  have small := List.mem_range.mp hx
  cases source : s.testBit x with
  | false => simp [source]
  | true =>
    have pin := of_decide_eq_true (List.all_eq_true.mp all.1.2 x hx)
    have mem := afterFlips w w s x (Nat.le_refl _) all.1.1 small source
    rw [pin,stagesEq] at mem
    change (invB w s).testBit (2^w-(x+1))=true at mem
    have size : 2^w-(x+1)<2^w := by omega
    simp [source,inversion w x small,size,mem]
private theorem selected (b : Bool) (x y : Nat) : selN b x y=(if b then x else y) := by cases b <;> rfl
theorem core (numeric : ∀ w, w ≤ 11 → allSwaps w=true ∧ allFlips w=true) : Sorting.decTwoRule_refs.Statement := by
  intro t i prior w lim set v ref
  have geom := numeric w lim
  rcases v with ⟨tag,j,ops⟩
  change tag≤1 at ref
  change Lower w (selN (Nat.ble tag 1) (selN _ (Nat.succ (bE (t j))) 0) _ - 1) set
  rw [show Nat.ble tag 1=true by simpa only [Nat.ble_eq,decide_eq_true_eq] using ref]
  change Lower w (selN (andB (andB (Nat.blt j i) (Nat.beq (wE (t j)) w))
        (andB (swapsOK w ops) (Nat.beq (Nat.land (applySwaps w ops
        (selN (Nat.beq tag 1) (invB w (setE (t j))) (setE (t j)))) set)
        (applySwaps w ops (selN (Nat.beq tag 1) (invB w (setE (t j))) (setE (t j)))))))
        (Nat.succ (bE (t j))) 0 - 1) set
  rw [selected]
  split
  · next pass =>
      rw [andB_eq,andB_eq,andB_eq,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at pass
      have earlier : j<i := by simpa only [Nat.blt_eq,decide_eq_true_eq] using pass.1.1
      have width := Nat.eq_of_beq_eq_true pass.1.2
      have sub := Nat.eq_of_beq_eq_true pass.2.2
      have previous := prior j earlier
      change Lower (wE (t j)) (bE (t j)) (setE (t j)) at previous
      rw [width] at previous
      change lowerBound w (bE (t j)) (bitmapDomain w (setE (t j))) at previous
      let s:=selN (Nat.beq tag 1) (invB w (setE (t j))) (setE (t j))
      have first : lowerBound w (bE (t j)) (bitmapDomain w s) := by
        cases phase : Nat.beq tag 1 with
        | false => simpa only [s,phase,selN] using previous
        | true => simpa only [s,phase,selN] using flippedBound geom.2 _ _ previous
      have transferred := afterSwaps w _ geom.1 ops s pass.2.1 first
      apply lower_mono transferred
      rintro f ⟨x,hx,member,repr⟩
      change (applySwaps w ops s &&& set)=applySwaps w ops s at sub
      have bits := congrArg (fun z : Nat=>z.testBit x) sub
      rw [Nat.testBit_and,member,Bool.true_and] at bits
      exact ⟨x,hx,bits,repr⟩
  · intro net _ _; exact Nat.zero_le _
end CompleteTraceRefs
-- The permutation-invariance and complemented bit-row transport are from dexagon’s accepted answer.
theorem Sorting.decTwoRule_refs : Sorting.decTwoRule_refs.Statement :=
  CompleteTraceRefs.core (fun _ lim => CompleteTraceRefs.verified lim)

namespace CompleteTraceSuccessor
open Sorting SortingCapacityPilot SortingCapacityPilot.WordGate
noncomputable def shape (n a b : Nat) : Layout :=
  ⟨S11K.mPat n a b,S11K.mPat n b a,(2^(2^n)-1) ^^^ S11K.mPat n a b,2^b-2^a⟩
noncomputable def line (n a : Nat) : Bool :=
  (List.range n).all (fun b => if a<b then good n a b (shape n a b) else true)
noncomputable def planePass (n : Nat) := (List.range n).all (line n)
theorem good_of_plane {n a b} (ord : a<b) (hb : b<n) (h : planePass n=true) :
  good n a b (shape n a b)=true := by
  have row := List.all_eq_true.mp h a (List.mem_range.mpr (Nat.lt_trans ord hb))
  have col := List.all_eq_true.mp row b (List.mem_range.mpr hb)
  simpa only [ord,if_pos] using col
end CompleteTraceSuccessor

namespace CompleteTraceSuccessor
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private theorem p3_0 : line 3 0 = true := by decide +kernel
private theorem p3_1 : line 3 1 = true := by decide +kernel
private theorem p3_2 : line 3 2 = true := by decide +kernel
private theorem group3 : planePass 3=true := by
  change [0,1,2].all (line 3) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p3_0,p3_1,p3_2]
private theorem p4_0 : line 4 0 = true := by decide +kernel
private theorem p4_1 : line 4 1 = true := by decide +kernel
private theorem p4_2 : line 4 2 = true := by decide +kernel
private theorem p4_3 : line 4 3 = true := by decide +kernel
private theorem group4 : planePass 4=true := by
  change [0,1,2,3].all (line 4) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p4_0,p4_1,p4_2,p4_3]
private theorem p5_0 : line 5 0 = true := by decide +kernel
private theorem p5_1 : line 5 1 = true := by decide +kernel
private theorem p5_2 : line 5 2 = true := by decide +kernel
private theorem p5_3 : line 5 3 = true := by decide +kernel
private theorem p5_4 : line 5 4 = true := by decide +kernel
private theorem group5 : planePass 5=true := by
  change [0,1,2,3,4].all (line 5) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p5_0,p5_1,p5_2,p5_3,p5_4]
private theorem p6_0 : line 6 0 = true := by decide +kernel
private theorem p6_1 : line 6 1 = true := by decide +kernel
private theorem p6_2 : line 6 2 = true := by decide +kernel
private theorem p6_3 : line 6 3 = true := by decide +kernel
private theorem p6_4 : line 6 4 = true := by decide +kernel
private theorem p6_5 : line 6 5 = true := by decide +kernel
private theorem group6 : planePass 6=true := by
  change [0,1,2,3,4,5].all (line 6) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p6_0,p6_1,p6_2,p6_3,p6_4,p6_5]
private theorem p7_0 : line 7 0 = true := by decide +kernel
private theorem p7_1 : line 7 1 = true := by decide +kernel
private theorem p7_2 : line 7 2 = true := by decide +kernel
private theorem p7_3 : line 7 3 = true := by decide +kernel
private theorem p7_4 : line 7 4 = true := by decide +kernel
private theorem p7_5 : line 7 5 = true := by decide +kernel
private theorem p7_6 : line 7 6 = true := by decide +kernel
private theorem group7 : planePass 7=true := by
  change [0,1,2,3,4,5,6].all (line 7) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p7_0,p7_1,p7_2,p7_3,p7_4,p7_5,p7_6]
private theorem p8_0 : line 8 0 = true := by decide +kernel
private theorem p8_1 : line 8 1 = true := by decide +kernel
private theorem p8_2 : line 8 2 = true := by decide +kernel
private theorem p8_3 : line 8 3 = true := by decide +kernel
private theorem p8_4 : line 8 4 = true := by decide +kernel
private theorem p8_5 : line 8 5 = true := by decide +kernel
private theorem p8_6 : line 8 6 = true := by decide +kernel
private theorem p8_7 : line 8 7 = true := by decide +kernel
private theorem group8 : planePass 8=true := by
  change [0,1,2,3,4,5,6,7].all (line 8) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p8_0,p8_1,p8_2,p8_3,p8_4,p8_5,p8_6,p8_7]
private theorem p9_0 : line 9 0 = true := by decide +kernel
private theorem p9_1 : line 9 1 = true := by decide +kernel
private theorem p9_2 : line 9 2 = true := by decide +kernel
private theorem p9_3 : line 9 3 = true := by decide +kernel
private theorem p9_4 : line 9 4 = true := by decide +kernel
private theorem p9_5 : line 9 5 = true := by decide +kernel
private theorem p9_6 : line 9 6 = true := by decide +kernel
private theorem p9_7 : line 9 7 = true := by decide +kernel
private theorem p9_8 : line 9 8 = true := by decide +kernel
private theorem group9 : planePass 9=true := by
  change [0,1,2,3,4,5,6,7,8].all (line 9) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p9_0,p9_1,p9_2,p9_3,p9_4,p9_5,p9_6,p9_7,p9_8]
private theorem p10_0 : line 10 0 = true := by decide +kernel
private theorem p10_1 : line 10 1 = true := by decide +kernel
private theorem p10_2 : line 10 2 = true := by decide +kernel
private theorem p10_3 : line 10 3 = true := by decide +kernel
private theorem p10_4 : line 10 4 = true := by decide +kernel
private theorem p10_5 : line 10 5 = true := by decide +kernel
private theorem p10_6 : line 10 6 = true := by decide +kernel
private theorem p10_7 : line 10 7 = true := by decide +kernel
private theorem p10_8 : line 10 8 = true := by decide +kernel
private theorem p10_9 : line 10 9 = true := by decide +kernel
private theorem group10 : planePass 10=true := by
  change [0,1,2,3,4,5,6,7,8,9].all (line 10) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p10_0,p10_1,p10_2,p10_3,p10_4,p10_5,p10_6,p10_7,p10_8,p10_9]
private theorem p11_0 : line 11 0 = true := by decide +kernel
private theorem p11_1 : line 11 1 = true := by decide +kernel
private theorem p11_2 : line 11 2 = true := by decide +kernel
private theorem p11_3 : line 11 3 = true := by decide +kernel
private theorem p11_4 : line 11 4 = true := by decide +kernel
private theorem p11_5 : line 11 5 = true := by decide +kernel
private theorem p11_6 : line 11 6 = true := by decide +kernel
private theorem p11_7 : line 11 7 = true := by decide +kernel
private theorem p11_8 : line 11 8 = true := by decide +kernel
private theorem p11_9 : line 11 9 = true := by decide +kernel
private theorem p11_10 : line 11 10 = true := by decide +kernel
private theorem group11 : planePass 11=true := by
  change [0,1,2,3,4,5,6,7,8,9,10].all (line 11) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p11_0,p11_1,p11_2,p11_3,p11_4,p11_5,p11_6,p11_7,p11_8,p11_9,p11_10]
theorem verified {w} (h : 3 ≤ w ∧ w ≤ 11) : planePass w = true := by
  have cases : w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
end CompleteTraceSuccessor
namespace CompleteTraceSuccessor
open Sorting S11K Sorting.CompleteTraceSound SortingCapacityPilot SortingCapacityPilot.WordGate
private theorem selected (n : Nat) (f : Nat → Bool) (h : wsel n f = true) : (3 ≤ n ∧ n ≤ 11) ∧ f n=true := by
  by_cases range : 3 ≤ n ∧ n ≤ 11
  · refine ⟨range,?_⟩
    have cases : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h
  · have ne (j : Nat) (a : 3≤j) (b : j≤11) : Nat.beq n j=false := by
      cases e : Nat.beq n j
      · rfl
      · have := Nat.eq_of_beq_eq_true e; omega
    simp only [wsel,ne 3 (by decide) (by decide),ne 4 (by decide) (by decide),
      ne 5 (by decide) (by decide),ne 6 (by decide) (by decide),ne 7 (by decide) (by decide),
      ne 8 (by decide) (by decide),ne 9 (by decide) (by decide),ne 10 (by decide) (by decide),
      ne 11 (by decide) (by decide), selB] at h
    contradiction
private theorem extract {t i w b S ps ws rest} (h : succLoop t i w b S ps ws=some rest)
    (pair : Nat × Nat) (member : pair ∈ ps) :
    ∃ before after_, succOne t i w b S pair.1 pair.2 before=some after_ := by
  induction ps generalizing ws with
  | nil => simp at member
  | cons p tail ih =>
    change Option.casesOn (motive := fun _ => Option (List Wit)) (succOne t i w b S p.1 p.2 ws) none (fun ls => succLoop t i w b S tail ls) = some rest at h
    cases head : succOne t i w b S p.1 p.2 ws with
    | none => simp [head] at h
    | some u =>
      rw [head] at h
      rcases List.mem_cons.mp member with rfl|mem
      · exact ⟨ws,u,head⟩
      · exact ih h mem
private theorem imageBit (w a b s x : Nat) (hx : x<2^w) :
    (image s (shape w a b)).testBit x = (cmpB w a b s).testBit x := by
  change ((s &&& ((2^(2^w)-1) ^^^ mPat w a b)) ||| ((s &&& mPat w a b) <<< (2^b-2^a))).testBit x =
    ((s ^^^ (s &&& mPat w a b)) ||| ((s &&& mPat w a b) <<< (2^b-2^a))).testBit x
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hx]
  cases s.testBit x <;> cases (mPat w a b).testBit x <;> rfl
private theorem fromStep {t i w b s a c ws after_} (h : succOne t i w b s a c ws = some after_)
    (need1 : (s &&& mPat w a c) ≠ 0) (need2 : (s &&& mPat w c a) ≠ 0) :
    ∃ wt, 1 ≤ wbound t i w (cmpB w a c s) wt ∧ b ≤ wbound t i w (cmpB w a c s) wt := by
  have ne (x : Nat) (hh : x≠0) : Nat.beq x 0=false := by
    cases z : Nat.beq x 0 with
    | false => rfl
    | true => exact False.elim (hh (Nat.eq_of_beq_eq_true z))
  unfold succOne at h
  have a0 : Nat.beq (Nat.land s (mPat w a c)) 0=false := ne _ need1
  have b0 : Nat.beq (Nat.land s (mPat w c a)) 0=false := ne _ need2
  rw [a0,b0] at h
  cases ws with
  | nil => contradiction
  | cons wt tail =>
    let k := wbound t i w (cmpB w a c s) wt
    change (Bool.rec (motive := fun _ => Option (List Wit)) none (some tail)
        (andB (Nat.ble 1 k) (Nat.ble b k))) = some after_ at h
    cases gate : andB (Nat.ble 1 k) (Nat.ble b k) with
    | false => rw [gate] at h; contradiction
    | true =>
      rw [andB_eq,Bool.and_eq_true] at gate
      exact ⟨wt,by simpa only [Nat.ble_eq,decide_eq_true_eq] using gate.1,
        by simpa only [Nat.ble_eq,decide_eq_true_eq] using gate.2⟩
theorem core (numeric : ∀ w, 3 ≤ w ∧ w ≤ 11 → planePass w=true) : Sorting.decTwoRule_successor.Statement := by
  intro collision t i d succKind checked witnesses
  let w:=wE (t i)
  let s:=setE (t i)
  let b:=bE (t i)
  obtain ⟨range,hk⟩ := selected w (fun n=>chkW t i n (t i) d) checked
  unfold chkW at hk
  rw [succKind] at hk
  change andB _ (andB (colOK w s d.2.1 d.2.2.1)
    (Option.casesOn (motive := fun _ => Bool) (succLoop t i w b s (cmpPairs w) d.2.2.2) false (fun _ => true)))=true at hk
  simp only [andB_eq,Bool.and_eq_true] at hk
  have positive : lowerBound w 1 (bitmapDomain w s) := collision _ _ _ _ hk.2.1
  have bad : incomparablePair (bitmapDomain w s) := by
    apply Classical.byContradiction
    intro all
    have ok : works [] (bitmapDomain w s) := by
      intro f hf g hg
      exact Classical.byContradiction fun nc => all ⟨f,hf,g,hg,nc⟩
    have falseBound := positive [] (by simp) ok
    contradiction
  have done_ := hk.2.2
  cases loop : succLoop t i w b s (cmpPairs w) d.2.2.2 with
  | none => rw [loop] at done_; contradiction
  | some rest =>
    apply successor_rule w b (bitmapDomain w s) bad
    rintro ⟨a,c⟩ ord hc ac ca
    have ha : a<w := Nat.lt_trans ord hc
    have geom := good_of_plane ord hc (numeric w range)
    have geomAt (x : Nat) (hx : x<2^w) := of_decide_eq_true (List.all_eq_true.mp geom x (List.mem_range.mpr hx))
    have left : s &&& mPat w a c ≠ 0 := dir_nonempty w s c a _
      (fun x hx => by have u := (geomAt x hx).1; simpa [shape,Bool.and_comm] using u) (dirBit_of w s c a hc ha ca)
    have right : s &&& mPat w c a ≠ 0 := dir_nonempty w s a c _
      (fun x hx => (geomAt x hx).2.1) (dirBit_of w s a c ha hc ac)
    have inPairs : (a,c)∈cmpPairs w := List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,List.mem_map.mpr ⟨a,List.mem_range.mpr ord,rfl⟩⟩
    obtain ⟨old,new_,hs⟩ := extract loop (a,c) inPairs
    obtain ⟨wt,ge1,geB⟩ := fromStep hs left right
    let k:=wbound t i w (cmpB w a c s) wt - 1
    have original : lowerBound w k (bitmapDomain w (cmpB w a c s)) := witnesses w range.2 _ wt
    have projected : lowerBound w k (bitmapDomain w (image s (shape w a c))) := by
      apply lower_mono original
      rintro f ⟨x,hx,bit,repr⟩
      exact ⟨x,hx,(imageBit w a c s x hx).trans bit,repr⟩
    have captured : contains (image s (shape w a c)) (image s (shape w a c))=true := by
      apply decide_eq_true; exact Nat.and_self _
    change 1 ≤ wbound t i w (cmpB w a c s) wt at ge1
    change b ≤ wbound t i w (cmpB w a c s) wt at geB
    refine ⟨k,?_,?_⟩
    · change b ≤ wbound t i w (cmpB w a c s) wt - 1 + 1
      omega
    · exact viaGate w s _ a c k ha hc (pre_fast_sound _ _ _ _ _ ha hc (from_image _ _ _ _ _ _ geom captured)) projected
end CompleteTraceSuccessor
-- The gate-image and comparability lemmas used above are from dexagon’s accepted core-only proof.
theorem Sorting.decTwoRule_successor : Sorting.decTwoRule_successor.Statement :=
  CompleteTraceSuccessor.core (fun _ range => CompleteTraceSuccessor.verified range)


namespace CompleteTracePrune
open Sorting S11K SortingCapacityPilot SortingCapacityPilot.WordGate SortingCapacityPilot.Sections
def order (n c : Nat) := (List.range n).map (fun j=> if j<c then j else if j+1<n then j+1 else c)
def pre (n : Nat) (pos : Bool) (y : Nat) := if pos then y+2^n else y
def unprune (n c : Nat) (pos : Bool) (y : Nat) :=
  let u:=pre n pos y
  if c=n then u else fastSwap c n u
def pol (pos : Bool) : Nat := if pos then 0 else 1
noncomputable def cellOK (n c : Nat) (pos : Bool) := (List.range (2^n)).all fun y =>
  let u:=pre n pos y; let x:=unprune n c pos y
  decide (x<2^(n+1) ∧ u<2^(n+1) ∧ (c≠n → fastSwap c n x=u) ∧ x.testBit c=pos) &&
  (List.range n).all (fun j=>decide (y.testBit (coord n (order n c) j) = x.testBit (VV.spread c j)))
noncomputable def geom (n c : Nat) :=
  permOK n (order n c) (invTable n (order n c)) &&
  (List.range 2).all fun p=>
    let pos:=p==0
    decide (unitCode (n+1) (pol pos) c=extremeWord (n+1) c pos ∧ extremeWord (n+1) c pos<2^(n+1)) &&
      cellOK n c pos
noncomputable def swapTest (w a b : Nat) := (List.range (2^w)).all fun x =>
  let y:=fastSwap a b x;let d:=2^b-2^a;let mask:=mPat w a b
  decide (y<2^w ∧ (if mask.testBit y then y+d=x ∧ ¬(d≤y ∧ mask.testBit (y-d)=true)
      else if d≤y ∧ mask.testBit (y-d)=true then y-d=x else y=x))
noncomputable def allGeom (n : Nat) := (List.range (n+1)).all (fun c=>
  geom n c && (if c<n then swapTest (n+1) c n else true))
end CompleteTracePrune

namespace CompleteTracePrune
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem p2_0 : (geom 2 0 && (if 0<2 then swapTest 3 0 2 else true))=true := by decide +kernel
private theorem p2_1 : (geom 2 1 && (if 1<2 then swapTest 3 1 2 else true))=true := by decide +kernel
private theorem p2_2 : (geom 2 2 && (if 2<2 then swapTest 3 2 2 else true))=true := by decide +kernel
private theorem gp2 : allGeom 2=true := by
  change [0,1,2].all (fun c=>geom 2 c && (if c<2 then swapTest 3 c 2 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p2_0,p2_1,p2_2]
private theorem p3_0 : (geom 3 0 && (if 0<3 then swapTest 4 0 3 else true))=true := by decide +kernel
private theorem p3_1 : (geom 3 1 && (if 1<3 then swapTest 4 1 3 else true))=true := by decide +kernel
private theorem p3_2 : (geom 3 2 && (if 2<3 then swapTest 4 2 3 else true))=true := by decide +kernel
private theorem p3_3 : (geom 3 3 && (if 3<3 then swapTest 4 3 3 else true))=true := by decide +kernel
private theorem gp3 : allGeom 3=true := by
  change [0,1,2,3].all (fun c=>geom 3 c && (if c<3 then swapTest 4 c 3 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p3_0,p3_1,p3_2,p3_3]
private theorem p4_0 : (geom 4 0 && (if 0<4 then swapTest 5 0 4 else true))=true := by decide +kernel
private theorem p4_1 : (geom 4 1 && (if 1<4 then swapTest 5 1 4 else true))=true := by decide +kernel
private theorem p4_2 : (geom 4 2 && (if 2<4 then swapTest 5 2 4 else true))=true := by decide +kernel
private theorem p4_3 : (geom 4 3 && (if 3<4 then swapTest 5 3 4 else true))=true := by decide +kernel
private theorem p4_4 : (geom 4 4 && (if 4<4 then swapTest 5 4 4 else true))=true := by decide +kernel
private theorem gp4 : allGeom 4=true := by
  change [0,1,2,3,4].all (fun c=>geom 4 c && (if c<4 then swapTest 5 c 4 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p4_0,p4_1,p4_2,p4_3,p4_4]
private theorem p5_0 : (geom 5 0 && (if 0<5 then swapTest 6 0 5 else true))=true := by decide +kernel
private theorem p5_1 : (geom 5 1 && (if 1<5 then swapTest 6 1 5 else true))=true := by decide +kernel
private theorem p5_2 : (geom 5 2 && (if 2<5 then swapTest 6 2 5 else true))=true := by decide +kernel
private theorem p5_3 : (geom 5 3 && (if 3<5 then swapTest 6 3 5 else true))=true := by decide +kernel
private theorem p5_4 : (geom 5 4 && (if 4<5 then swapTest 6 4 5 else true))=true := by decide +kernel
private theorem p5_5 : (geom 5 5 && (if 5<5 then swapTest 6 5 5 else true))=true := by decide +kernel
private theorem gp5 : allGeom 5=true := by
  change [0,1,2,3,4,5].all (fun c=>geom 5 c && (if c<5 then swapTest 6 c 5 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p5_0,p5_1,p5_2,p5_3,p5_4,p5_5]
private theorem p6_0 : (geom 6 0 && (if 0<6 then swapTest 7 0 6 else true))=true := by decide +kernel
private theorem p6_1 : (geom 6 1 && (if 1<6 then swapTest 7 1 6 else true))=true := by decide +kernel
private theorem p6_2 : (geom 6 2 && (if 2<6 then swapTest 7 2 6 else true))=true := by decide +kernel
private theorem p6_3 : (geom 6 3 && (if 3<6 then swapTest 7 3 6 else true))=true := by decide +kernel
private theorem p6_4 : (geom 6 4 && (if 4<6 then swapTest 7 4 6 else true))=true := by decide +kernel
private theorem p6_5 : (geom 6 5 && (if 5<6 then swapTest 7 5 6 else true))=true := by decide +kernel
private theorem p6_6 : (geom 6 6 && (if 6<6 then swapTest 7 6 6 else true))=true := by decide +kernel
private theorem gp6 : allGeom 6=true := by
  change [0,1,2,3,4,5,6].all (fun c=>geom 6 c && (if c<6 then swapTest 7 c 6 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p6_0,p6_1,p6_2,p6_3,p6_4,p6_5,p6_6]
private theorem p7_0 : (geom 7 0 && (if 0<7 then swapTest 8 0 7 else true))=true := by decide +kernel
private theorem p7_1 : (geom 7 1 && (if 1<7 then swapTest 8 1 7 else true))=true := by decide +kernel
private theorem p7_2 : (geom 7 2 && (if 2<7 then swapTest 8 2 7 else true))=true := by decide +kernel
private theorem p7_3 : (geom 7 3 && (if 3<7 then swapTest 8 3 7 else true))=true := by decide +kernel
private theorem p7_4 : (geom 7 4 && (if 4<7 then swapTest 8 4 7 else true))=true := by decide +kernel
private theorem p7_5 : (geom 7 5 && (if 5<7 then swapTest 8 5 7 else true))=true := by decide +kernel
private theorem p7_6 : (geom 7 6 && (if 6<7 then swapTest 8 6 7 else true))=true := by decide +kernel
private theorem p7_7 : (geom 7 7 && (if 7<7 then swapTest 8 7 7 else true))=true := by decide +kernel
private theorem gp7 : allGeom 7=true := by
  change [0,1,2,3,4,5,6,7].all (fun c=>geom 7 c && (if c<7 then swapTest 8 c 7 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p7_0,p7_1,p7_2,p7_3,p7_4,p7_5,p7_6,p7_7]
private theorem p8_0 : (geom 8 0 && (if 0<8 then swapTest 9 0 8 else true))=true := by decide +kernel
private theorem p8_1 : (geom 8 1 && (if 1<8 then swapTest 9 1 8 else true))=true := by decide +kernel
private theorem p8_2 : (geom 8 2 && (if 2<8 then swapTest 9 2 8 else true))=true := by decide +kernel
private theorem p8_3 : (geom 8 3 && (if 3<8 then swapTest 9 3 8 else true))=true := by decide +kernel
private theorem p8_4 : (geom 8 4 && (if 4<8 then swapTest 9 4 8 else true))=true := by decide +kernel
private theorem p8_5 : (geom 8 5 && (if 5<8 then swapTest 9 5 8 else true))=true := by decide +kernel
private theorem p8_6 : (geom 8 6 && (if 6<8 then swapTest 9 6 8 else true))=true := by decide +kernel
private theorem p8_7 : (geom 8 7 && (if 7<8 then swapTest 9 7 8 else true))=true := by decide +kernel
private theorem p8_8 : (geom 8 8 && (if 8<8 then swapTest 9 8 8 else true))=true := by decide +kernel
private theorem gp8 : allGeom 8=true := by
  change [0,1,2,3,4,5,6,7,8].all (fun c=>geom 8 c && (if c<8 then swapTest 9 c 8 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p8_0,p8_1,p8_2,p8_3,p8_4,p8_5,p8_6,p8_7,p8_8]
private theorem p9_0 : (geom 9 0 && (if 0<9 then swapTest 10 0 9 else true))=true := by decide +kernel
private theorem p9_1 : (geom 9 1 && (if 1<9 then swapTest 10 1 9 else true))=true := by decide +kernel
private theorem p9_2 : (geom 9 2 && (if 2<9 then swapTest 10 2 9 else true))=true := by decide +kernel
private theorem p9_3 : (geom 9 3 && (if 3<9 then swapTest 10 3 9 else true))=true := by decide +kernel
private theorem p9_4 : (geom 9 4 && (if 4<9 then swapTest 10 4 9 else true))=true := by decide +kernel
private theorem p9_5 : (geom 9 5 && (if 5<9 then swapTest 10 5 9 else true))=true := by decide +kernel
private theorem p9_6 : (geom 9 6 && (if 6<9 then swapTest 10 6 9 else true))=true := by decide +kernel
private theorem p9_7 : (geom 9 7 && (if 7<9 then swapTest 10 7 9 else true))=true := by decide +kernel
private theorem p9_8 : (geom 9 8 && (if 8<9 then swapTest 10 8 9 else true))=true := by decide +kernel
private theorem p9_9 : (geom 9 9 && (if 9<9 then swapTest 10 9 9 else true))=true := by decide +kernel
private theorem gp9 : allGeom 9=true := by
  change [0,1,2,3,4,5,6,7,8,9].all (fun c=>geom 9 c && (if c<9 then swapTest 10 c 9 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p9_0,p9_1,p9_2,p9_3,p9_4,p9_5,p9_6,p9_7,p9_8,p9_9]
private theorem p10_0 : (geom 10 0 && (if 0<10 then swapTest 11 0 10 else true))=true := by decide +kernel
private theorem p10_1 : (geom 10 1 && (if 1<10 then swapTest 11 1 10 else true))=true := by decide +kernel
private theorem p10_2 : (geom 10 2 && (if 2<10 then swapTest 11 2 10 else true))=true := by decide +kernel
private theorem p10_3 : (geom 10 3 && (if 3<10 then swapTest 11 3 10 else true))=true := by decide +kernel
private theorem p10_4 : (geom 10 4 && (if 4<10 then swapTest 11 4 10 else true))=true := by decide +kernel
private theorem p10_5 : (geom 10 5 && (if 5<10 then swapTest 11 5 10 else true))=true := by decide +kernel
private theorem p10_6 : (geom 10 6 && (if 6<10 then swapTest 11 6 10 else true))=true := by decide +kernel
private theorem p10_7 : (geom 10 7 && (if 7<10 then swapTest 11 7 10 else true))=true := by decide +kernel
private theorem p10_8 : (geom 10 8 && (if 8<10 then swapTest 11 8 10 else true))=true := by decide +kernel
private theorem p10_9 : (geom 10 9 && (if 9<10 then swapTest 11 9 10 else true))=true := by decide +kernel
private theorem p10_10 : (geom 10 10 && (if 10<10 then swapTest 11 10 10 else true))=true := by decide +kernel
private theorem gp10 : allGeom 10=true := by
  change [0,1,2,3,4,5,6,7,8,9,10].all (fun c=>geom 10 c && (if c<10 then swapTest 11 c 10 else true))=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,p10_0,p10_1,p10_2,p10_3,p10_4,p10_5,p10_6,p10_7,p10_8,p10_9,p10_10]
theorem verified {n} (h : 2 ≤ n ∧ n ≤ 10) : allGeom n = true := by
  have cases : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gp2
  · exact gp3
  · exact gp4
  · exact gp5
  · exact gp6
  · exact gp7
  · exact gp8
  · exact gp9
  · exact gp10
end CompleteTracePrune

namespace CompleteTracePrune
open Sorting S11K SortingCapacityPilot SortingCapacityPilot.WordGate SortingCapacityPilot.Sections
theorem geomParts {n c} (h : geom n c=true) (pos : Bool) :
    permOK n (order n c) (invTable n (order n c))=true ∧
    (unitCode (n+1) (pol pos) c=extremeWord (n+1) c pos ∧ extremeWord (n+1) c pos<2^(n+1)) ∧
    cellOK n c pos=true := by
  rw [geom,Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  cases pos
  · have v := List.all_eq_true.mp h.2 1 (by decide)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp v).1,(Bool.and_eq_true_iff.mp v).2⟩
  · have v := List.all_eq_true.mp h.2 0 (by decide)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp v).1,(Bool.and_eq_true_iff.mp v).2⟩
private theorem swapRead {w a b} (h : swapTest w a b=true) (s x : Nat) (hx : x<2^w) :
    (swapB w a b s).testBit (fastSwap a b x)=s.testBit x := by
  let y:=fastSwap a b x
  let d:=2^b-2^a
  let m:=mPat w a b
  have facts := (of_decide_eq_true (List.all_eq_true.mp h x (List.mem_range.mpr hx))).2
  change (if m.testBit y then y+d=x ∧ ¬(d≤y ∧ m.testBit (y-d)=true) else if d≤y ∧ m.testBit (y-d)=true then y-d=x else y=x) at facts
  change (s ^^^ (((s >>> d ^^^ s) &&& m) ^^^ (((s >>> d ^^^ s) &&& m) <<< d))).testBit y=s.testBit x
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases q : m.testBit y=true
  · rw [if_pos q] at facts
    obtain ⟨fwd,other⟩:=facts
    have back : d+y=x := (Nat.add_comm _ _).trans fwd
    by_cases dist : d≤y
    · have low : m.testBit (y-d)=false := by cases h : m.testBit (y-d) <;> simp_all
      simp [q,dist,low,back,Bool.xor_comm] <;> cases s.testBit x <;> cases s.testBit y <;> rfl
    · simp [q,dist,back,Bool.xor_comm] <;> cases s.testBit x <;> cases s.testBit y <;> rfl
  · rw [if_neg q] at facts
    by_cases active : d≤y ∧ m.testBit (y-d)=true
    · rw [if_pos active] at facts
      have e : d+(y-d)=y := by omega
      simp [q,active.1,active.2,e,←facts]
    · rw [if_neg active] at facts
      have here : s.testBit y=s.testBit x := congrArg _ facts
      by_cases dist : d≤y
      · have low : m.testBit (y-d)=false := by cases h : m.testBit (y-d) <;> simp_all
        simpa [q,dist,low] using here
      · simpa [q,dist] using here
private theorem topRead (n s y : Nat) (pos : Bool) (hy : y<2^n) (m : (pruneTop (n+1) (pol pos) s).testBit y=true) :
    s.testBit (pre n pos y)=true := by
  cases pos with
  | false =>
    change (s &&& (2^(2^n)-1)).testBit y=true at m
    rw [Nat.testBit_and,Bool.and_eq_true] at m
    exact m.1
  | true =>
    change ((s >>> (2^n)) &&& (2^(2^n)-1)).testBit y=true at m
    rw [Nat.testBit_and,Bool.and_eq_true] at m
    have h:=m.1
    rw [Nat.testBit_shiftRight,Nat.add_comm] at h
    exact h
private theorem originalMem {n c} (all : allGeom n=true) (hc : c≤n) (pos : Bool) (s y : Nat)
    (hy : y<2^n) (m : (pruneB (n+1) c (pol pos) s).testBit y=true) :
    s.testBit (unprune n c pos y)=true := by
  have pass:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all c (List.mem_range.mpr (Nat.lt_succ_of_le hc)))
  have g:=((geomParts pass.1 pos).2.2)
  have entry:=of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp g y (List.mem_range.mpr hy))).1
  change (pruneTop (n+1) (pol pos) (selN (Nat.beq c n) s (swapB (n+1) c n s))).testBit y=true at m
  by_cases eq : c=n
  · subst c
    simp only [unprune,if_pos rfl]
    apply topRead n s y pos hy
    simpa only [pruneB,Nat.add_sub_cancel,Nat.beq_refl,selN] using m
  · have bit : Nat.beq c n=false := by cases e : Nat.beq c n <;> simp_all [Nat.eq_of_beq_eq_true]
    have test : swapTest (n+1) c n=true := by simpa only [show c<n by omega,if_pos] using pass.2
    have orig := swapRead test s (unprune n c pos y) entry.1
    rw [entry.2.2.1 eq] at orig
    rw [←orig]
    apply topRead n _ y pos hy
    simpa only [pruneB,Nat.add_sub_cancel,bit,selN] using m
private theorem bitsUnder {n c} {pos : Bool} (g : cellOK n c pos=true) (hc : c≤n) (hy : y<2^n) (j : Nat) :
    asRow (n+1) (unprune n c pos y) (VV.spread c j) = asRow n y (coord n (order n c) j) := by
  have it:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp g y (List.mem_range.mpr hy))
  by_cases hj : j<n
  · have bit:=of_decide_eq_true (List.all_eq_true.mp it.2 j (List.mem_range.mpr hj))
    have sp : VV.spread c j<n+1 := by unfold VV.spread;split <;> omega
    have ord : coord n (order n c) j < n := by
      simp [coord,order,hj,List.getElem?_map,List.getElem?_range]; split <;> first | omega | split <;> omega
    simp only [asRow_read,sp,ord,if_pos,bit]
  · have sp : ¬VV.spread c j < n+1 := by unfold VV.spread;split <;> omega
    simp [asRow_read,sp,coord,hj]
def branch (n : Nat) (s c : Nat) (pos : Bool) := if pos then highChild (bitmapDomain (n+1) s) c else lowChild (bitmapDomain (n+1) s) c
theorem projected {n c} (all : allGeom n=true) (hc : c≤n) (pos : Bool) (s k : Nat)
    (prior : lowerBound n k (bitmapDomain n (pruneB (n+1) c (pol pos) s))) :
    lowerBound n k (branch n s c pos) := by
  have entry:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all c (List.mem_range.mpr (Nat.lt_succ_of_le hc)))
  obtain ⟨ok,_,cg⟩:=geomParts entry.1 pos
  let p:=certifiedPerm n (order n c) (invTable n (order n c)) ok
  apply lower_of_witness p _ _ prior
  rintro _ ⟨y,hy,m,rfl⟩
  let x:=unprune n c pos y
  have checks:=of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cg y (List.mem_range.mpr hy))).1
  have pop : bitmapDomain (n+1) s (asRow (n+1) x) := ⟨x,checks.1,originalMem all hc pos s y hy m,rfl⟩
  have link : (fun j => asRow (n+1) x (VV.spread c j)) =
      (fun j=>asRow n y (p.atWire j)) := by funext j;exact bitsUnder cg hc hy j
  have vv : (asRow (n+1) x) c = pos.toNat := by
    simp only [asRow_read,show c<n+1 by omega,if_pos]
    exact congrArg Bool.toNat checks.2.2.2
  cases pos with
  | true => exact ⟨_,pop,vv,fun j=>bitList_bounded _ _ _,link⟩
  | false => exact ⟨_,pop,vv,link⟩
end CompleteTracePrune

namespace CompleteTracePrune
open Sorting S11K Sorting.CompleteTraceSound SortingCapacityPilot SortingCapacityPilot.WordGate SortingCapacityPilot.Sections
-- One-step witness extraction adapted from Tejasvi Singh Tomar, Apache-2.0 (Zenodo 23603571).
theorem huffOne_spec {tab : Nat → Nat} {i n pol S c s0 : Nat} {ws : List Wit} {st : Nat × List Wit}
    (h : huffOne tab i (n + 1) pol S c (s0, ws) = some st) :
    (bitK S (unitCode (n + 1) pol c) = false ∧ st = (s0, ws)) ∨
    (bitK S (unitCode (n + 1) pol c) = true ∧ ∃ wt rest, ws = wt :: rest ∧
      1 ≤ wbound tab i n (pruneB (n + 1) c pol S) wt ∧
      st = (s0 + 2 ^ (wbound tab i n (pruneB (n + 1) c pol S) wt - 1), rest)) := by
  unfold huffOne at h
  cases hb : bitK S (unitCode (n + 1) pol c)
  · rw [hb] at h
    left; exact ⟨rfl, (Option.some.inj h).symm⟩
  · rw [hb] at h
    right
    refine ⟨rfl, ?_⟩
    cases ws with
    | nil => cases h
    | cons wt rest =>
      refine ⟨wt, rest, rfl, ?_⟩
      change Bool.rec (motive := fun _ => Option (Nat × List Wit)) none
        (some (s0 + 2 ^ (wbound tab i n (pruneB (n + 1) c pol S) wt - 1), rest))
        (Nat.ble 1 (wbound tab i n (pruneB (n + 1) c pol S) wt)) = some st at h
      cases h1 : Nat.ble 1 (wbound tab i n (pruneB (n + 1) c pol S) wt)
      · rw [h1] at h; cases h
      · rw [h1] at h
        exact ⟨(by simpa only [Nat.ble_eq,decide_eq_true_eq] using h1), (Option.some.inj h).symm⟩

private theorem collect {t i n pos S} (lim : n ≤ 11) (geo : allGeom n=true) (refs : Witnesses t i)
    (cs : List Nat) (start : Nat) (ws : List Wit) (finish : Nat) (unused : List Wit)
    (nd : cs.Nodup) (valid : ∀ c∈cs,c≤n)
    (run : hloop t i (n+1) (pol pos) S cs (start,ws) = some (finish,unused)) :
    ∃ (used : List Nat) (k : Nat → Nat), used.Nodup ∧ (∀ c∈used,c∈cs) ∧
      (∀ c∈used,bitK S (unitCode (n+1) (pol pos) c)=true ∧
         lowerBound n (k c) (branch n S c pos)) ∧
      finish = start+(used.map (fun j=>2^(k j))).sum := by
  induction cs generalizing start ws with
  | nil =>
    have e : (start,ws)=(finish,unused) := Option.some.inj run
    exact ⟨[],fun _=>0,by simp,by simp,by simp,by simpa using (congrArg Prod.fst e).symm⟩
  | cons c cs ih =>
    have hc := valid c (List.mem_cons_self ..)
    have vt (x) (mem : x∈cs) := valid x (List.mem_cons_of_mem c mem)
    have dis := List.nodup_cons.mp nd
    change Option.casesOn (motive := fun _ => Option (Nat × List Wit)) (huffOne t i (n+1) (pol pos) S c (start,ws))
      none (fun st => hloop t i (n+1) (pol pos) S cs st) = some (finish,unused) at run
    cases first : huffOne t i (n+1) (pol pos) S c (start,ws) with
    | none => rw [first] at run;contradiction
    | some st =>
      rw [first] at run
      rcases huffOne_spec first with ⟨_,rfl⟩|⟨extreme,wt,rest,rfl,_,rfl⟩
      · obtain ⟨xs,k,nd',sub,ok,total⟩:=ih start ws dis.2 vt run
        exact ⟨xs,k,nd',fun x mem=>List.mem_cons_of_mem _ (sub x mem),ok,total⟩
      · let z:=wbound t i n (pruneB (n+1) c (pol pos) S) wt-1
        obtain ⟨xs,k,nd',sub,ok,total⟩:=ih (start+2^z) rest dis.2 vt run
        let k' (x : Nat) := if x=c then z else k x
        have absent : c∉xs := fun mem => dis.1 (sub c mem)
        have elsewhere (x) (mem : x∈xs) : k' x=k x := by
          have ne : x≠c := fun eq=>absent (eq ▸ mem)
          simp [k',ne]
        have same : xs.map (fun j=>2^(k' j))=xs.map (fun j=>2^(k j)) :=
          List.map_congr_left fun j hj => congrArg (fun e : Nat=>2^e) (elsewhere j hj)
        refine ⟨c::xs,k',List.nodup_cons.mpr ⟨absent,nd'⟩,?_,?_,?_⟩
        · intro y mem
          rcases List.mem_cons.mp mem with rfl|m
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (sub _ m)
        · intro y mem
          rcases List.mem_cons.mp mem with rfl|m
          · refine ⟨extreme,?_⟩
            have h:=projected geo hc pos S z (refs n lim _ wt)
            simpa only [k',if_pos rfl] using h
          · rw [elsewhere _ m];exact ok _ m
        · simp only [List.map_cons,List.sum_cons,same]
          change finish = start + (2^(if c=c then z else k c) + _)
          rw [if_pos rfl];omega

private def rev (n x : Nat) := if x<n then mirror n x else x
private theorem twice (n x : Nat) : rev n (rev n x)=x := by
  by_cases h : x<n
  · simp only [rev,h,mir_lt h,if_pos,mir_twice h]
  · simp [rev,h]
private theorem rev_on {n x} (hx : x≤n) : rev (n+1) x = mirror (n+1) x := by simp [rev,show x<n+1 by omega]

theorem weighted {n b S pos} (geo : allGeom n=true) (xs : List Nat) (k : Nat→Nat) (nd : xs.Nodup)
    (ok : ∀ j∈xs,j≤n ∧ bitK S (unitCode (n+1) (pol pos) j)=true ∧ lowerBound n (k j) (branch n S j pos))
    (test : 2^b < 2*(xs.map (fun j=>2^(k j))).sum) :
    lowerBound (n+1) b (bitmapDomain (n+1) S) := by
  have ext (j) (hj : j∈xs) : extremeOK (n+1) S j pos=true := by
    obtain ⟨jc,x,_⟩:=ok j hj
    have cg:= (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geo j (List.mem_range.mpr (Nat.lt_succ_of_le jc)))).1
    have eq:=(geomParts cg pos).2.1
    have m := Nat.eq_of_beq_eq_true x
    change (S >>> (unitCode (n+1) (pol pos) j)) % 2 = 1 at m
    rw [eq.1,Nat.shiftRight_eq_div_pow] at m
    simp [extremeOK,eq.2,Nat.testBit_eq_decide_div_mod_eq,m]
  obtain ⟨anchor,mem⟩ : ∃ a,a∈xs := by
    cases xs with
    | nil => simp at test
    | cons x xs => exact ⟨x,List.mem_cons_self ..⟩
  cases pos with
  | true =>
    exact positive_huffman_rule n _ xs nd anchor mem (fun j m=>(ok j m).1)
      (fun j m=>hot_checked _ _ j (Nat.lt_succ_of_le (ok j m).1) (ext j m)) k
      (fun j m=>(ok j m).2.2) b test
  | false =>
    let r:=rev (n+1)
    have invol (x) : r (r x)=x := twice _ _
    have inject {x y : Nat} (h : r x=r y) : x=y := by rw [←invol x,←invol y,h]
    have distinct : (xs.map r).Nodup := List.Pairwise.map _ (fun _ _ ne eq=>ne (inject eq)) nd
    have valid (j) (m : j ∈ xs.map r) : j≤n := by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp m
      have small: x<n+1:=Nat.lt_succ_of_le (ok x hx).1
      exact Nat.le_of_lt_succ (by simpa [r,rev,small] using mir_lt small)
    have read (j) (m : j∈xs.map r) : r j ∈ xs := by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp m
      rwa [invol]
    apply negative_huffman_rule n _ (bitmap_canonical _ _) (xs.map r) distinct (r anchor)
      (List.mem_map.mpr ⟨anchor,mem,rfl⟩) valid _ (fun j=>k (r j)) _ b
    · simpa only [List.map_map,Function.comp_def,invol] using test
    · intro j m
      have eq : r j=mirror (n+1) j := rev_on (valid j m)
      rw [←eq];exact cold_checked _ _ _ (ext _ (read _ m))
    · intro j m
      have eq : r j=mirror (n+1) j := rev_on (valid j m)
      rw [←eq];exact (ok _ (read _ m)).2.2

theorem rule {t i n b S pos ws fin unused} (lim : n≤11) (geo : allGeom n=true)
    (refs : Witnesses t i) (sum : 2^b<2*fin)
    (passed : hloop t i (n+1) (pol pos) S (List.range (n+1)) (0,ws)=some (fin,unused)) :
    lowerBound (n+1) b (bitmapDomain (n+1) S) := by
  obtain ⟨xs,k,nd,sub,items,total⟩:=collect lim geo refs _ _ _ _ _ List.nodup_range
    (fun c m => Nat.le_of_lt_succ (List.mem_range.mp m)) passed
  apply weighted geo xs k nd (fun j m => ⟨Nat.le_of_lt_succ (List.mem_range.mp (sub j m)),items j m⟩)
  simpa only [total,Nat.zero_add] using sum
end CompleteTracePrune

namespace CompleteTracePrune
open Sorting S11K Sorting.CompleteTraceSound SortingCapacityPilot
private theorem selectWidth (n : Nat) (f : Nat → Bool) (h : wsel n f = true) : (3 ≤ n ∧ n ≤ 11) ∧ f n=true := by
  by_cases range : 3 ≤ n ∧ n ≤ 11
  · refine ⟨range,?_⟩
    have cases : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h
  · have ne (j : Nat) (a : 3≤j) (b : j≤11) : Nat.beq n j=false := by
      cases e : Nat.beq n j
      · rfl
      · have := Nat.eq_of_beq_eq_true e; omega
    simp only [wsel,ne 3 (by decide) (by decide),ne 4 (by decide) (by decide),
      ne 5 (by decide) (by decide),ne 6 (by decide) (by decide),ne 7 (by decide) (by decide),
      ne 8 (by decide) (by decide),ne 9 (by decide) (by decide),ne 10 (by decide) (by decide),
      ne 11 (by decide) (by decide), selB] at h
    contradiction
theorem core : Sorting.decTwoRule_prune.Statement := by
  intro t i d nonSucc checked refs
  let w:=wE (t i)
  let s:=setE (t i)
  let b:=bE (t i)
  obtain ⟨range,hk⟩:=selectWidth w (fun n=>chkW t i n (t i) d) checked
  have kind : Nat.beq d.1 2=false := by
    cases eq : Nat.beq d.1 2 <;> first | rfl | exact False.elim (nonSucc (Nat.eq_of_beq_eq_true eq))
  unfold chkW at hk
  rw [kind] at hk
  change andB _ (andB (Nat.ble d.1 1)
    (Option.casesOn (motive := fun _ => Bool) (hloop t i w d.1 s (List.range w) (0,d.2.2.2))
     false (fun r=>Nat.blt (2^b) (2*r.1))))=true at hk
  simp only [andB_eq,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hk
  have yes:=hk.2.2
  have lb:=hk.2.1
  cases loop : hloop t i w d.1 s (List.range w) (0,d.2.2.2) with
  | none => rw [loop] at yes;contradiction
  | some out =>
    obtain ⟨sum,rest⟩:=out
    rw [loop] at yes
    change Nat.blt (2^b) (2*sum)=true at yes
    have power : 2^b<2*sum := by simpa only [Nat.blt_eq,decide_eq_true_eq] using yes
    change lowerBound w b (bitmapDomain w s)
    cases eq : w with
    | zero => omega
    | succ n =>
      have bounds : 2≤n ∧ n≤10 := by omega
      have geo:=verified bounds
      rw [eq] at loop
      have choice : d.1=0 ∨ d.1=1 := by omega
      rcases choice with a|a
      · rw [a] at loop
        exact rule (pos:=true) (by omega) geo refs power loop
      · rw [a] at loop
        exact rule (pos:=false) (by omega) geo refs power loop
end CompleteTracePrune

theorem Sorting.decTwoRule_prune : Sorting.decTwoRule_prune.Statement := CompleteTracePrune.core


-- The comparability argument for an arbitrary input bitmap was proved in
-- dexagon's accepted nine_root_bridge. Its domain is definitionally the
-- domain of the alternate checker's packed row.
theorem Sorting.decTwoRule_readout : Sorting.decTwoRule_readout.Statement := by
  intro set bound
  exact SortingCapacityPilot.low9_of_bitmap set bound



namespace CompleteTraceWitnessGlue
open S11K Sorting.CompleteTraceSound
private theorem zeroBound (w set : Nat) : Lower w 0 set := by
  intro net _ _; exact Nat.zero_le _
private theorem selectN (b : Bool) (x y : Nat) : selN b x y = (if b then x else y) := by cases b <;> rfl
private theorem natBeq (x y : Nat) : Nat.beq x y = decide (x=y) := by
  cases h : Nat.beq x y
  · simp [Nat.ne_of_beq_eq_false h]
  · simp [Nat.eq_of_beq_eq_true h]
theorem assemble (collision : Sorting.decTwoRule_collision.Statement) (refs : Sorting.decTwoRule_refs.Statement)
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
end CompleteTraceWitnessGlue

theorem Sorting.decTwoSoundByRules
    (collision : Sorting.decTwoRule_collision.Statement)
    (refs : Sorting.decTwoRule_refs.Statement)
    (succ : Sorting.decTwoRule_successor.Statement)
    (prune : Sorting.decTwoRule_prune.Statement)
    (readout : Sorting.decTwoRule_readout.Statement) : Sorting.low9_trace_sound.Statement := by
  intro t checks width cost
  have all (i : Nat) (hi : i < 12349) : Sorting.CompleteTraceSound.Claim t i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨d,checked⟩ := checks i (Nat.zero_le _) hi
      have witnesses := CompleteTraceWitnessGlue.assemble collision refs t i (fun j hj => ih j hj (Nat.lt_trans hj hi))
      by_cases isSucc : d.1 = 2
      · exact succ collision t i d isSucc checked witnesses
      · exact prune t i d isSucc checked witnesses
  have root := all 12348 (by decide)
  unfold Sorting.CompleteTraceSound.Claim at root
  rw [width,cost] at root
  exact readout _ root

theorem Sorting.low9_trace_sound : Sorting.low9_trace_sound.Statement :=
  Sorting.decTwoSoundByRules Sorting.decTwoRule_collision Sorting.decTwoRule_refs Sorting.decTwoRule_successor Sorting.decTwoRule_prune Sorting.decTwoRule_readout
