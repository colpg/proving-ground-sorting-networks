import Sorting.Statements
/- Core-Lean port of the two-value proof by Tejasvi Singh Tomar, Apache-2.0, tejasvi/sortnet13-two-value at 198b4237afe8cffd55c5fb1470912ec83de57d07. Port and registry adapter by kardashev. -/

namespace Sortnet.Colony
def total {n : Nat} (g : Fin n → Nat) : Nat := (List.ofFn g).sum

theorem total_zero_size (g : Fin 0 → Nat) : total g = 0 := by simp [total]
theorem total_succ {n : Nat} (g : Fin (n+1) → Nat) :
    total g = g 0 + total (fun q=>g q.succ) := by rw [total,List.ofFn_succ];rfl
theorem total_last {n : Nat} (g : Fin (n+1) → Nat) :
    total g = total (fun q=>g q.castSucc) + g (Fin.last n) := by
  unfold total;rw [List.ofFn_succ_last,List.sum_append];simp
theorem total_congr {n} {f g : Fin n → Nat} (h : ∀ q, f q=g q) : total f = total g :=
  congrArg total (funext h)
theorem total_mono {n} {f g : Fin n → Nat} (h : ∀ q, f q≤g q) : total f ≤ total g := by
  induction n with
  | zero => simp [total_zero_size]
  | succ n ih => rw [total_succ,total_succ g];exact Nat.add_le_add (h 0) (ih fun q=>h q.succ)
theorem total_add {n} (f g : Fin n → Nat) : total (fun q=>f q+g q)=total f+total g := by
  induction n with
  | zero => simp [total_zero_size]
  | succ n ih =>
    rw [total_succ,total_succ f,total_succ g,ih (fun q=>f q.succ) (fun q=>g q.succ)];omega
theorem total_zero {n} : total (fun _ : Fin n=>0)=0 := by
  induction n with
  | zero => simp [total_zero_size]
  | succ n ih => rw [total_succ];exact Nat.zero_add _ |>.trans ih
private theorem succ_ne_zero {n : Nat} (q : Fin n) : q.succ≠0 := by
  intro e; have eq := congrArg Fin.val e;change q.val+1=0 at eq;omega
theorem total_single {n} (p : Fin n) (v : Nat) :
    total (fun q=>if q=p then v else 0)=v := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i=>?_) p
    · rw [total_succ];simp [succ_ne_zero,total_zero]
    · rw [total_succ];simpa only [Ne.symm (succ_ne_zero i),ite_false,Fin.succ_inj,Nat.zero_add] using (ih i)
theorem total_of_single {n} (p : Fin n) (f : Fin n→Nat) (h : ∀ q, q≠p → f q=0) : total f=f p := by
  rw [← total_single p (f p)]
  apply total_congr;intro q;by_cases e : q=p <;> simp [e,h]
theorem total_of_zero {n} (f : Fin n→Nat) (h : ∀ q, f q=0) : total f=0 :=
 (total_congr h).trans total_zero
def rest {n} (a b : Fin n) (f : Fin n→Nat) := total (fun q=>if q=a ∨ q=b then 0 else f q)
theorem split_two {n} (g : Fin n→Nat) {a b : Fin n} (hab : a≠b) : total g=g a+g b+rest a b g := by
  let fa := fun q=>if q=a then g a else 0
  let fb := fun q=>if q=b then g b else 0
  have h : total g=total (fun q=>fa q+fb q+(if q=a ∨ q=b then 0 else g q)) := by
    apply total_congr;intro q
    by_cases ha : q=a <;> by_cases hb : q=b <;> simp_all [fa,fb]
  rw [h,total_add,total_add];change total fa+total fb+rest a b g=_
  rw [show total fa=g a from total_single a _,show total fb=g b from total_single b _]
theorem rest_congr {n} {a b : Fin n} {f g : Fin n → Nat}
    (h : ∀ q,q≠a ∧ q≠b→f q=g q) : rest a b f=rest a b g := by
  apply total_congr;intro q;by_cases w : q=a ∨ q=b <;> simp [w]
  exact h _ (not_or.mp w)
theorem rest_mono {n} {a b : Fin n} {f g : Fin n → Nat}
    (h : ∀ q,q≠a ∧ q≠b→f q≤g q) : rest a b f≤rest a b g := by
  apply total_mono;intro q;by_cases w : q=a ∨ q=b <;> simp [w]
  exact h _ (not_or.mp w)
theorem rest_double {n} (a b : Fin n) (f : Fin n→Nat) : rest a b (fun q=>2*f q)=2*rest a b f := by
  simp only [Nat.two_mul,rest]
  rw [← total_add];apply total_congr;intro q;split <;> simp_all

theorem surj {n} (f : Fin n→Fin n) (inj : Function.Injective f) : Function.Surjective f := by
  induction n with
  | zero => exact fun i=>i.elim0
  | succ n ih =>
    let last := Fin.last n
    let p := WirePerm.swap (f last) last
    let t := fun i=>p (f i)
    have ti : Function.Injective t := fun _ _ e=>inj (p.injective e)
    have fix : t last=last := WirePerm.swap_apply_left _ _
    have lt (i : Fin n) : (t i.castSucc).val<n := by
      have neq : t i.castSucc≠last := by
        intro h
        have eq := congrArg Fin.val (ti (h.trans fix.symm))
        change i.val=n at eq;have := i.isLt;omega
      have hi := (t i.castSucc).isLt
      have hne : (t i.castSucc).val≠n := fun e=>neq (Fin.ext e)
      omega
    let small : Fin n→Fin n := fun i=>⟨(t i.castSucc).val,lt i⟩
    have si : Function.Injective small := by
      intro i j e
      have eq : t i.castSucc=t j.castSucc := Fin.ext (congrArg (fun a : Fin n=>a.val) e)
      exact Fin.ext (congrArg (fun a : Fin (n+1)=>a.val) (ti eq))
    have ts : Function.Surjective t := by
      intro j
      refine Fin.lastCases ?_ (fun k=>?_) j
      · exact ⟨last,fix⟩
      · obtain ⟨i,e⟩ := ih small si k
        exact ⟨i.castSucc,Fin.ext (congrArg (fun a : Fin n=>a.val) e)⟩
    intro j
    obtain ⟨i,e⟩ := ts (p j)
    exact ⟨i,p.injective e⟩
end Sortnet.Colony
namespace Sortnet

open Sortnet.Colony
namespace Comp
def R (s : Nat) := if s=0 then 0 else 2^Nat.log2 (2*s-1)
end Comp


abbrev FState (n : Nat) := Fin n → Fin n → Option Nat


def omax : Option Nat → Option Nat → Option Nat
  | none, o => o
  | some a, none => some a
  | some a, some b => some (max a b)


def oinc (o : Option Nat) : Option Nat := o.map (· + 1)

theorem omax_comm (u v : Option Nat) : omax u v = omax v u := by
  cases u <;> cases v <;> simp [omax, Nat.max_comm]


def fstep {n : Nat} (a b : Fin n) (f : FState n) : FState n := fun p q =>
  if p = b then
    (if q = a then oinc (omax (f a b) (f b a))
     else if q = b then none else oinc (omax (f a q) (f b q)))
  else if p = a then none
  else if q = a then none
  else if q = b then oinc (omax (f p a) (f p b))
  else f p q


def runF {n : Nat} (C : List (GComparator n)) (f : FState n) : FState n :=
  C.foldl (fun g c => fstep c.lo c.hi g) f

@[simp] theorem runF_nil {n : Nat} (f : FState n) : runF [] f = f := rfl

@[simp] theorem runF_cons {n : Nat} (c : GComparator n) (C : List (GComparator n)) (f : FState n) :
    runF (c :: C) f = runF C (fstep c.lo c.hi f) := rfl


def Good {n : Nat} (L : Nat) (f : FState n) : Prop :=
  ∃ oM om : Fin n, ∀ p q c, f p q = some c → p = oM ∧ q = om ∧ c ≤ L


def FeasIn {n : Nat} (L m : Nat) (f : FState n) : Prop :=
  ∃ C : List (GComparator n), C.length ≤ m ∧ Good L (runF C f)


def Feasible {n : Nat} (L : Nat) (f : FState n) : Prop :=
  ∃ C : List (GComparator n), Good L (runF C f)

theorem feasible_iff_exists_feasIn {n L : Nat} {f : FState n} : Feasible L f ↔ ∃ m, FeasIn L m f := by
  constructor
  · rintro ⟨C, hC⟩; exact ⟨C.length, C, (Nat.le_refl _), hC⟩
  · rintro ⟨m, C, -, hC⟩; exact ⟨C, hC⟩




def wt : Option Nat → Nat
  | none => 0
  | some c => 2 ^ c


def rowSum {n : Nat} (f : FState n) (p : Fin n) : Nat := total (fun q=>if q=p then 0 else wt (f p q))


def Phi {n : Nat} (f : FState n) : Nat := total (fun p=>Comp.R (rowSum f p))

namespace Comp

theorem R_zero : R 0 = 0 := rfl

theorem R_of_ne_zero {s : Nat} (hs : s ≠ 0) : R s = 2 ^ Nat.log2 (2 * s - 1) := by
  simp [R, hs]


theorem R_le_pow_iff {s : Nat} (hs : s ≠ 0) (j : Nat) : R s ≤ 2 ^ j ↔ s ≤ 2 ^ j := by
  rw [R_of_ne_zero hs, Nat.pow_le_pow_iff_right (by decide), ← Nat.lt_succ_iff,
    Nat.log2_lt (by omega), Nat.pow_succ]
  omega

theorem le_R (s : Nat) : s ≤ R s := by
  by_cases hs : s = 0
  · simp [hs, R]
  · have h := (R_le_pow_iff hs (Nat.log2 (2 * s - 1))).1 (by rw [R_of_ne_zero hs];exact Nat.le_refl _)
    rwa [← R_of_ne_zero hs] at h

theorem R_mono {s t : Nat} (h : s ≤ t) : R s ≤ R t := by
  by_cases hs : s = 0
  · simp [hs, R]
  · have ht : t ≠ 0 := by omega
    have h1 : t ≤ 2 ^ Nat.log2 (2 * t - 1) := by
      have := le_R t; rwa [R_of_ne_zero ht] at this
    rw [R_of_ne_zero ht]
    exact (R_le_pow_iff hs _).2 (Nat.le_trans h h1)

theorem R_pow (c : Nat) : R (2 ^ c) = 2 ^ c :=
  Nat.le_antisymm ((R_le_pow_iff (by exact Nat.ne_of_gt (Nat.pow_pos (show 0 < 2 by decide))) c).2 (Nat.le_refl _)) (le_R _)

theorem R_le_of_le_pow {s j : Nat} (h : s ≤ 2 ^ j) : R s ≤ 2 ^ j := by
  by_cases hs : s = 0
  · simp [hs, R]
  · exact (R_le_pow_iff hs j).2 h

theorem R_two_mul (s : Nat) : R (2 * s) = 2 * R s := by
  by_cases hs : s = 0
  · simp [hs, R]
  · have h2 : 2 * s ≠ 0 := by omega
    rw [R_of_ne_zero hs, R_of_ne_zero h2]
    let k := Nat.log2 (2 * s - 1)
    change 2 ^ Nat.log2 (2*(2*s)-1) = 2*2^k
    have hlo : 2 ^ k ≤ 2 * s - 1 := (Nat.le_log2 (by omega)).1 (Nat.le_refl _)
    have hhi : 2 * s - 1 < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).1 (Nat.lt_succ_self k)
    have : Nat.log2 (2 * (2 * s) - 1) = k + 1 := by
      apply Nat.le_antisymm
      · rw [← Nat.lt_succ_iff, Nat.log2_lt (by omega)]
        rw [Nat.pow_succ, Nat.pow_succ] at *; omega
      · rw [Nat.le_log2 (by omega)]
        rw [Nat.pow_succ] at *; omega
    rw [this, Nat.pow_succ];omega

theorem R_max (s t : Nat) : R (max s t) = max (R s) (R t) := by
  rcases Nat.le_total s t with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (R_mono h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (R_mono h)]

end Comp

theorem wt_oinc_omax (u v : Option Nat) : wt (oinc (omax u v)) = 2 * max (wt u) (wt v) := by
  cases u <;> cases v <;> simp [wt, oinc, omax, Nat.pow_succ, Nat.mul_comm]
  case some.some a b =>
    rcases Nat.le_total a b with h | h
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.pow_le_pow_right (by decide) h)]
    · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.pow_le_pow_right (by decide) h)]

section step
variable {n : Nat} {a b : Fin n} (f : FState n)

theorem rowSum_fstep_lo (hab : a ≠ b) : rowSum (fstep a b f) a = 0 := by
  unfold rowSum
  apply total_of_zero
  intro q
  simp [fstep, hab, wt]

theorem rowSum_fstep_hi (hab : a ≠ b) :
    rowSum (fstep a b f) b = 2 * max (wt (f a b)) (wt (f b a)) +
      rest a b (fun q=>2 * max (wt (f a q)) (wt (f b q))) := by
  unfold rowSum
  rw [split_two _ hab]
  have e1 : (if a = b then 0 else wt (fstep a b f b a)) = 2 * max (wt (f a b)) (wt (f b a)) := by
    simp [hab, fstep, wt_oinc_omax]
  rw [e1, ite_eq_left rfl, Nat.add_zero]
  congr 1
  apply rest_congr
  intro q hq
  obtain ⟨hqa, hqb⟩ := hq
  simp [hqa, hqb, fstep, wt_oinc_omax]

theorem rowSum_lo_split (hab : a ≠ b) :
    rowSum f a = wt (f a b) + rest a b (fun q=>wt (f a q)) := by
  unfold rowSum
  rw [split_two _ hab, ite_eq_left rfl, Nat.zero_add, ite_eq_right hab.symm]
  congr 1
  apply rest_congr
  intro q hq
  simp [hq.1]

theorem rowSum_hi_split (hab : a ≠ b) :
    rowSum f b = wt (f b a) + rest a b (fun q=>wt (f b q)) := by
  unfold rowSum
  rw [split_two _ hab, ite_eq_left rfl, Nat.add_zero, ite_eq_right hab]
  congr 1
  apply rest_congr
  intro q hq
  simp [hq.2]

theorem rowSum_fstep_hi_ge (hab : a ≠ b) :
    2 * max (rowSum f a) (rowSum f b) ≤ rowSum (fstep a b f) b := by
  rw [rowSum_fstep_hi f hab, rowSum_lo_split f hab, rowSum_hi_split f hab, rest_double, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.max_le.mpr
  constructor
  · apply Nat.add_le_add (Nat.le_max_left _ _)
    exact rest_mono fun q _ => Nat.le_max_left _ _
  · apply Nat.add_le_add (Nat.le_max_right _ _)
    exact rest_mono fun q _ => Nat.le_max_right _ _

theorem rowSum_fstep_other (hab : a ≠ b) {p : Fin n} (hpa : p ≠ a) (hpb : p ≠ b) :
    rowSum f p ≤ rowSum (fstep a b f) p := by
  unfold rowSum
  rw [split_two _ hab, split_two (fun q => if q = p then 0 else wt (fstep a b f p q)) hab]
  have e1 : (if a = p then 0 else wt (fstep a b f p a)) = 0 := by
    simp [fstep, hpa, hpb, wt]
  have e2 : (if b = p then 0 else wt (fstep a b f p b)) = 2 * max (wt (f p a)) (wt (f p b)) := by
    simp [fstep, hpa, hpb, hab.symm, Ne.symm hpb, wt_oinc_omax]
  rw [e1, e2, ite_eq_right (Ne.symm hpa), ite_eq_right (Ne.symm hpb), Nat.zero_add]
  apply Nat.add_le_add
  · omega
  · apply Nat.le_of_eq
    apply rest_congr
    intro q hq
    obtain ⟨hqa, hqb⟩ := hq
    by_cases hqp : q = p
    · simp [hqp]
    · simp [hqp, fstep, hpa, hpb, hqa, hqb]


theorem phi_le_phi_fstep (hab : a ≠ b) : Phi f ≤ Phi (fstep a b f) := by
  unfold Phi
  rw [split_two _ hab, split_two (fun p => Comp.R (rowSum (fstep a b f) p)) hab,
    rowSum_fstep_lo f hab, Comp.R_zero, Nat.zero_add]
  apply Nat.add_le_add
  · calc Comp.R (rowSum f a) + Comp.R (rowSum f b)
        ≤ 2 * max (Comp.R (rowSum f a)) (Comp.R (rowSum f b)) := by omega
      _ = Comp.R (2 * max (rowSum f a) (rowSum f b)) := by rw [Comp.R_two_mul, Comp.R_max]
      _ ≤ Comp.R (rowSum (fstep a b f) b) := Comp.R_mono (rowSum_fstep_hi_ge f hab)
  · apply rest_mono
    intro p hp
    obtain ⟨hpa, hpb⟩ := hp
    exact Comp.R_mono (rowSum_fstep_other f hab hpa hpb)

end step

theorem phi_le_phi_runF {n : Nat} (C : List (GComparator n)) (f : FState n) :
    Phi f ≤ Phi (runF C f) := by
  induction C generalizing f with
  | nil => exact (Nat.le_refl _)
  | cons c C ih => exact Nat.le_trans (phi_le_phi_fstep f c.ne) (ih _)

theorem phi_le_of_good {n L : Nat} {f : FState n} (h : Good L f) : Phi f ≤ 2 ^ L := by
  obtain ⟨oM, om, hg⟩ := h
  have hrow : ∀ p, p ≠ oM → rowSum f p = 0 := by
    intro p hp
    apply total_of_zero
    intro q
    split
    · rfl
    · cases hf : f p q with
      | none => rfl
      | some c => exact absurd (hg p q c hf).1 hp
  unfold Phi
  rw [total_of_single oM _ (fun p hp => by rw [hrow p hp, Comp.R_zero])]
  apply Comp.R_le_of_le_pow
  unfold rowSum
  rw [total_of_single om]
  · split
    · exact Nat.zero_le _
    · cases hf : f oM om with
      | none => exact Nat.zero_le _
      | some c => exact Nat.pow_le_pow_right (by decide) (hg oM om c hf).2.2
  · intro q hq
    split
    · rfl
    · cases hf : f oM q with
      | none => rfl
      | some c => exact absurd (hg oM q c hf).2.1 hq


theorem not_feasible_of_phi {n L : Nat} {f : FState n} (h : 2 ^ L < Phi f) : ¬ Feasible L f := by
  rintro ⟨C, hC⟩
  have := Nat.le_trans (phi_le_phi_runF C f) (phi_le_of_good hC)
  omega




def pull {n : Nat} (σ : Fin n → Fin n) (f : FState n) : FState n := fun p q => f (σ p) (σ q)


def mapC {n : Nat} (τ : Fin n → Fin n) (hτ : Function.Injective τ) (c : GComparator n) :
    GComparator n :=
  ⟨τ c.lo, τ c.hi, fun h => c.ne (hτ h)⟩

section pull
variable {n : Nat} (σ τ : Fin n → Fin n) (hσ : Function.Injective σ) (hστ : ∀ x, σ (τ x) = x)
include hσ hστ

theorem eq_iff_of_inv (x y : Fin n) : x = τ y ↔ σ x = y :=
  ⟨fun h => h ▸ hστ y, fun h => hσ (by rw [h, hστ])⟩

theorem fstep_pull (a b : Fin n) (f : FState n) :
    fstep (τ a) (τ b) (pull σ f) = pull σ (fstep a b f) := by
  funext p q
  simp only [fstep, pull, eq_iff_of_inv σ τ hσ hστ, hστ]

omit hσ in
theorem injective_of_inv : Function.Injective τ := fun x y h => by
  rw [← hστ x, ← hστ y, h]

theorem runF_pull (C : List (GComparator n)) (f : FState n) :
    runF (C.map (mapC τ (injective_of_inv σ τ hστ))) (pull σ f) = pull σ (runF C f) := by
  induction C generalizing f with
  | nil => rfl
  | cons c C ih =>
    simp only [List.map_cons, runF_cons, mapC]
    rw [fstep_pull σ τ hσ hστ, ih]

theorem good_pull {L : Nat} {f : FState n} (h : Good L f) : Good L (pull σ f) := by
  obtain ⟨oM, om, hg⟩ := h
  refine ⟨τ oM, τ om, fun p q c hc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg _ _ c hc
  exact ⟨(eq_iff_of_inv σ τ hσ hστ _ _).2 h1, (eq_iff_of_inv σ τ hσ hστ _ _).2 h2, h3⟩

end pull


theorem feasIn_pull {n L m : Nat} {σ : Fin n → Fin n} (hσ : Function.Injective σ) {f : FState n}
    (h : FeasIn L m f) : FeasIn L m (pull σ f) := by
  have hsurj : Function.Surjective σ := Colony.surj σ hσ
  let τ := fun y=>Classical.choose (hsurj y)
  have hστ : ∀ x, σ (τ x) = x := fun y=>Classical.choose_spec (hsurj y)
  obtain ⟨C, hC, hg⟩ := h
  refine ⟨C.map (mapC τ (injective_of_inv σ τ hστ)), by simpa using hC, ?_⟩
  rw [runF_pull σ τ hσ hστ]
  exact good_pull σ τ hσ hστ hg


theorem fstep_swap {n : Nat} {a b : Fin n} (hab : a ≠ b) (f : FState n) :
    fstep b a f = pull (WirePerm.swap a b) (fstep a b f) := by
  funext p q
  simp only [pull, fstep]
  by_cases hpa : p = a <;> by_cases hpb : p = b <;> by_cases hqa : q = a <;> by_cases hqb : q = b <;>
    subst_vars <;>
    simp_all [WirePerm.swap_apply_of_ne_of_ne, omax_comm, Ne.symm hab]


theorem feasIn_oriented {n L m : Nat} {f : FState n} (c : GComparator n)
    (h : FeasIn L m (fstep c.lo c.hi f)) :
    ∃ a b : Fin n, a < b ∧ FeasIn L m (fstep a b f) := by
  rcases Fin.lt_or_lt_of_ne c.ne with hlt | hgt
  · exact ⟨c.lo, c.hi, hlt, h⟩
  · refine ⟨c.hi, c.lo, hgt, ?_⟩
    rw [fstep_swap (Ne.symm c.ne) f] at h
    have h2 := feasIn_pull (WirePerm.swap c.hi c.lo).injective h
    have hinv : pull (WirePerm.swap c.hi c.lo) (pull (WirePerm.swap c.hi c.lo) (fstep c.hi c.lo f)) =
        fstep c.hi c.lo f := by
      funext p q; simp [pull]
    rwa [hinv] at h2




theorem closure_sound {n : Nat} (L : Nat) (H : FState n → Prop)
    (h1 : ∀ k, H k → ¬ Good L k)
    (h2 : ∀ k, H k → ∀ a b : Fin n, a < b →
      fstep a b k = k ∨ 2 ^ L < Phi (fstep a b k) ∨
        ∃ σ : Fin n → Fin n, Function.Injective σ ∧ H (pull σ (fstep a b k))) :
    ∀ k, H k → ¬ Feasible L k := by
  suffices hm : ∀ m k, H k → ¬ FeasIn L m k by
    intro k hk hf
    obtain ⟨m, hm'⟩ := feasible_iff_exists_feasIn.1 hf
    exact hm m k hk hm'
  intro m
  induction m with
  | zero =>
    rintro k hk ⟨C, hC, hg⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hC)] at hg
    exact h1 k hk hg
  | succ m ih =>
    rintro k hk ⟨C, hC, hg⟩
    cases C with
    | nil => exact h1 k hk hg
    | cons c C =>
      have hc : FeasIn L m (fstep c.lo c.hi k) :=
        ⟨C, by simp at hC; omega, by simpa using hg⟩
      obtain ⟨a, b, hab, hf⟩ := feasIn_oriented c hc
      rcases h2 k hk a b hab with he | hphi | ⟨σ, hσ, hH⟩
      · rw [he] at hf
        exact ih k hk hf
      · obtain ⟨C', -, hg'⟩ := hf
        exact not_feasible_of_phi hphi ⟨C', hg'⟩
      · exact ih _ hH (feasIn_pull hσ hf)

end Sortnet

namespace Sortnet
variable {n : Nat}
def f0 (n : Nat) : FState n := fun p q=>if p=q then none else some 0
def stepRun (c : GComparator n) (r : Fin n × Fin n × Nat) : Fin n × Fin n × Nat :=
  (c.moveM r.1, c.movem r.1 r.2.1, r.2.2 + if c.Touch r.1 r.2.1 then 1 else 0)


def runFrom (C : GNetwork n) (r : Fin n × Fin n × Nat) : Fin n × Fin n × Nat :=
  ((posFrom C r.1 r.2.1).1, (posFrom C r.1 r.2.1).2, r.2.2 + costFrom C r.1 r.2.1)


def Rep (f : FState n) (P : Fin n × Fin n × Nat → Prop) : Prop :=
  ∀ p q k, f p q = some k → P (p, q, k)

theorem oinc_omax_eq_some {u v : Option Nat} {k : Nat} (h : oinc (omax u v) = some k) :
    ∃ j, k = j + 1 ∧ (u = some j ∨ v = some j) := by
  cases u <;> cases v <;> simp [oinc, omax] at h
  · exact ⟨_, h.symm, Or.inr rfl⟩
  · exact ⟨_, h.symm, Or.inl rfl⟩
  case some.some a b =>
    refine ⟨max a b, h.symm, ?_⟩
    rcases Nat.le_total a b with hab | hab
    · right; simp [Nat.max_eq_right hab]
    · left; simp [Nat.max_eq_left hab]

theorem Rep.step {f : FState n} {P : Fin n × Fin n × Nat → Prop} (h : Rep f P) (c : GComparator n) :
    Rep (fstep c.lo c.hi f) (fun r' => ∃ r, P r ∧ stepRun c r = r') := by
  intro p q k hk
  have hab := c.ne
  simp only [fstep] at hk
  by_cases h1 : p=c.hi
  · by_cases h2 : q=c.lo
    · simp only [ite_eq_left h1,ite_eq_left h2] at hk
      obtain ⟨j, rfl, hj | hj⟩ := oinc_omax_eq_some hk
      · exact ⟨_, h _ _ _ hj, by simp [stepRun, GComparator.moveM, GComparator.movem,
          GComparator.Touch, h1, h2]⟩
      · exact ⟨_, h _ _ _ hj, by simp [stepRun, GComparator.moveM, GComparator.movem,
          GComparator.Touch, h1, h2]⟩
    · by_cases h3 : q=c.hi
      · simp [h1,h2,h3,hab,Ne.symm hab] at hk
      · simp only [ite_eq_left h1,ite_eq_right h2,ite_eq_right h3] at hk
        obtain ⟨j, rfl, hj | hj⟩ := oinc_omax_eq_some hk
        · exact ⟨_, h _ _ _ hj, by simp [stepRun, GComparator.moveM, GComparator.movem,
            GComparator.Touch, h1, h2, h3]⟩
        · exact ⟨_, h _ _ _ hj, by simp [stepRun, GComparator.moveM, GComparator.movem,
            GComparator.Touch, h1, h2, h3]⟩
  · by_cases h4 : p=c.lo
    · simp [h1,h4,hab,Ne.symm hab] at hk
    · by_cases h5 : q=c.lo
      · simp [h1,h4,h5] at hk
      · by_cases h6 : q=c.hi
        · simp only [ite_eq_right h1,ite_eq_right h4,ite_eq_right h5,ite_eq_left h6] at hk
          obtain ⟨j, rfl, hj | hj⟩ := oinc_omax_eq_some hk
          · exact ⟨_, h _ _ _ hj, by simp [stepRun, GComparator.moveM, GComparator.movem,
              GComparator.Touch, h1, h4, h6]⟩
          · exact ⟨_, h _ _ _ hj, by simp [stepRun, GComparator.moveM, GComparator.movem,
              GComparator.Touch, h1, h4, h6]⟩
        · simp only [ite_eq_right h1,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6] at hk
          exact ⟨_, h _ _ _ hk, by simp [stepRun, GComparator.moveM, GComparator.movem,
            GComparator.Touch, h1, h4, h5, h6]⟩

theorem Rep.run {f : FState n} {P : Fin n × Fin n × Nat → Prop} (h : Rep f P) (C : GNetwork n) :
    Rep (runF C f) (fun r' => ∃ r, P r ∧ runFrom C r = r') := by
  induction C generalizing f P with
  | nil =>
    intro p q k hk
    exact ⟨_, h _ _ _ hk, by simp [runFrom, posFrom, costFrom]⟩
  | cons c C ih =>
    intro p q k hk
    obtain ⟨r1, ⟨r, hr, rfl⟩, hr1⟩ := ih (h.step c) p q k hk
    refine ⟨r, hr, ?_⟩
    rw [← hr1]
    simp only [runFrom, stepRun, posFrom, costFrom]
    congr 2
    omega

theorem rep_f0 : Rep (f0 n) (fun r => r.1 ≠ r.2.1 ∧ r.2.2 = 0) := by
  intro p q k hk
  simp only [f0] at hk
  by_cases hpq : p=q
  · simp [hpq] at hk
  rw [ite_eq_right hpq] at hk
  exact ⟨hpq, (Option.some.inj hk).symm⟩


theorem good_of_top2 {L : Nat} (net : GNetwork n) (hT : net.Top2Correct)
    (hW : ∀ x y : Fin n, x ≠ y → (net.W x y).length ≤ L) : Good L (runF net (f0 n)) := by
  obtain ⟨oM, om, -, hT⟩ := hT
  refine ⟨oM, om, fun p q k hk => ?_⟩
  obtain ⟨⟨x, y, c0⟩, ⟨hxy, hc0⟩, hr⟩ := rep_f0.run net p q k hk
  simp only at hxy hc0
  subst hc0
  simp only [runFrom, Prod.mk.injEq, Nat.zero_add] at hr
  obtain ⟨hp, hq, hk'⟩ := hr
  have hc := (config_run net (config_runInput hxy)).1
  obtain ⟨hTM, hTm⟩ := hT x y hxy
  refine ⟨?_, ?_, ?_⟩
  · rw [← hp]; exact (hc.eq_pM (Nat.le_of_eq hTM.symm)).symm
  · rw [← hq]; exact (hc.eq_pm hTm).symm
  · rw [← hk', ← W_length net hxy]; exact hW x y hxy


theorem p2AtLeast_of_not_feasible {L : Nat} (h : ¬ Feasible L (f0 n)) : P2AtLeast n (L + 1) := by
  intro net hT
  apply Classical.byContradiction
  intro hcon
  apply h
  refine ⟨net,good_of_top2 net hT (fun x y hxy=>?_)⟩
  by_cases bound : (net.W x y).length ≤ L
  · exact bound
  · exact False.elim (hcon ⟨x,y,hxy,by omega⟩)

end Sortnet

namespace Sortnet.Comp
def cinc (e : Nat) := if e=0 then 0 else e+1
def cwt (e : Nat) := if e=0 then 0 else 2^(e-1)
end Sortnet.Comp
namespace Sortnet
open Sortnet.Comp
def dec : Nat → Option Nat
 | 0=>none
 | e+1=>some e
theorem dec_cinc_max (e1 e2 : Nat) : dec (cinc (max e1 e2)) = oinc (omax (dec e1) (dec e2)) := by
  rcases e1 with _ | e1 <;> rcases e2 with _ | e2 <;>
    simp [dec, cinc, oinc, omax, Nat.succ_max_succ]
theorem cwt_eq (e : Nat) : cwt e = wt (dec e) := by
  rcases e with _ | e <;> simp [cwt, wt, dec]
end Sortnet
open Sortnet Sortnet.Comp Sortnet.Colony
namespace S13K




theorem cincB_eq (e : Nat) : cincB e = cinc e := by
  by_cases h : e = 0 <;> simp [cincB, cinc, selN_eq, Nat.beq_eq, h]

theorem maxB_eq (x y : Nat) : maxB x y = max x y := by
  simp only [maxB, selN_eq, Nat.ble_eq, Nat.max_def]

theorem entryF_eq (g : Nat → Nat → Nat) (a b p q : Nat) :
    entryF g a b p q =
      if p = b then
        (if q = a then cinc (max (g a b) (g b a))
         else if q = b then 0 else cinc (max (g a q) (g b q)))
      else if p = a then 0
      else if q = a then 0
      else if q = b then cinc (max (g p a) (g p b))
      else g p q := by
  simp only [entryF, selN_eq, Nat.beq_eq, cincB_eq, maxB_eq]


def denF (g : Nat → Nat → Nat) : FState 13 := fun p q => dec (g p.val q.val)


noncomputable def den13 (K : Nat) : FState 13 := denF (ent K)

theorem denF_entryF (g : Nat → Nat → Nat) (a b : Fin 13) :
    denF (entryF g a.val b.val) = fstep a b (denF g) := by
  funext p q
  simp only [denF, entryF_eq, fstep, Fin.val_inj]
  (repeat' split) <;> first | rfl | exact dec_cinc_max _ _



theorem sumBelow_eq (g : Nat→Nat) (k : Nat) : sumBelow g k=total (fun q : Fin k=>g q.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumBelow_succ,total_last]
    exact congrArg (fun z=>z+g k) ih

theorem wK_eq' (K p q : Nat) : wK K p q = cwt (ent K p q) := by
  simp only [wK, cwt, selN_eq, Nat.beq_eq, Nat.pow_eq, Nat.sub_eq]

theorem wK_eq (K : Nat) (p q : Fin 13) : wK K p q = wt (den13 K p q) := by
  simp only [wK_eq', den13, denF, cwt_eq]

theorem rsK_eq (K : Nat) (p : Fin 13) : rsK K p.val = rowSum (den13 K) p := by
  rw [rsK,sumBelow_eq]
  apply total_congr
  intro q
  simp only [selN_eq, Nat.beq_eq, Fin.val_inj, wK_eq]


theorem pow_succ_le_R {s j : Nat} (h : 2 ^ j < s) : 2 ^ (j + 1) ≤ R s := by
  have hs : s ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  have hR := R_of_ne_zero hs
  have hle := le_R s
  rw [hR] at hle ⊢
  apply Nat.pow_le_pow_right (by omega)
  apply Classical.byContradiction
  intro hk
  have : 2 ^ Nat.log2 (2 * s - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem npow_le_R (s : Nat) : npow s ≤ R s := by
  simp only [npow, selN_eq, Nat.ble_eq]
  repeat' split
  · exact le_R s
  · exact pow_succ_le_R (j := 1) (by omega)
  · exact pow_succ_le_R (j := 2) (by omega)
  · exact pow_succ_le_R (j := 3) (by omega)
  · exact pow_succ_le_R (j := 4) (by omega)
  · exact pow_succ_le_R (j := 5) (by omega)
  · exact pow_succ_le_R (j := 6) (by omega)
  · exact pow_succ_le_R (j := 7) (by omega)
  · exact pow_succ_le_R (j := 8) (by omega)


theorem rowSum_fstep_other_eq (f : FState 13) {a b p : Fin 13} (hab : a ≠ b) (hpa : p ≠ a)
    (hpb : p ≠ b) :
    rowSum (fstep a b f) p + (wt (f p a) + wt (f p b)) =
      rowSum f p + 2 * max (wt (f p a)) (wt (f p b)) := by
  unfold rowSum
  rw [split_two (fun q => if q = p then 0 else wt (f p q)) hab,
    split_two (fun q => if q = p then 0 else wt (fstep a b f p q)) hab]
  have e1 : (if a = p then 0 else wt (fstep a b f p a)) = 0 := by
    simp [fstep, hpa, hpb, wt]
  have e2 : (if b = p then 0 else wt (fstep a b f p b)) = 2 * max (wt (f p a)) (wt (f p b)) := by
    simp [fstep, hpa, hpb, hab.symm, Ne.symm hpb, wt_oinc_omax]
  have e3 : rest a b (fun q=>if q = p then 0 else wt (fstep a b f p q)) =
      rest a b (fun q=>if q = p then 0 else wt (f p q)) := by
    apply rest_congr
    intro q hq
    obtain ⟨hqa, hqb⟩ := hq
    by_cases hqp : q = p
    · simp [hqp]
    · simp [hqp, fstep, hpa, hpb, hqa, hqb]
  rw [e1, e2, e3, ite_eq_right (Ne.symm hpa), ite_eq_right (Ne.symm hpb)]
  omega

theorem rowHi_eq (K : Nat) {a b : Fin 13} (hab : a ≠ b) :
    rowHi K a.val b.val = rowSum (fstep a b (den13 K)) b := by
  rw [rowSum_fstep_hi _ hab, rowHi, Nat.add_eq, Nat.mul_eq, maxB_eq, wK_eq, wK_eq, sumBelow_eq]
  congr 1
  rw [split_two _ hab]
  simp only [selN_eq, Nat.beq_eq, Fin.val_inj, hab, Ne.symm hab, ite_true, ite_false, Nat.zero_add]
  apply rest_congr
  intro q hq
  obtain ⟨hqa, hqb⟩ := hq
  simp [hqa, hqb, wK_eq, maxB_eq]

theorem rowOther_eq (K : Nat) {a b p : Fin 13} (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) :
    rowOther K a.val b.val p.val = rowSum (fstep a b (den13 K)) p := by
  have h := rowSum_fstep_other_eq (den13 K) hab hpa hpb
  rw [rowOther, Nat.sub_eq, Nat.add_eq, Nat.add_eq, Nat.mul_eq, maxB_eq, wK_eq, wK_eq, rsK_eq]
  omega

theorem phiInc_le (K : Nat) {a b : Fin 13} (hab : a ≠ b) :
    phiInc K a.val b.val ≤ Phi (fstep a b (den13 K)) := by
  rw [phiInc,sumBelow_eq]
  unfold Phi
  apply total_mono
  intro p
  have hx : selN (Nat.beq p.val a.val) 0 (selN (Nat.beq p.val b.val) (rowHi K a b)
      (rowOther K a b p)) = rowSum (fstep a b (den13 K)) p := by
    simp only [selN_eq, Nat.beq_eq, Fin.val_inj]
    by_cases hpa : p = a
    · subst hpa
      simp [rowSum_fstep_lo _ hab]
    · by_cases hpb : p = b
      · subst hpb
        simp [hpa, rowHi_eq K hab]
      · simp [hpa, hpb, rowOther_eq K hab hpa hpb]
  rw [hx]
  exact npow_le_R _



theorem untK_sound (g : Nat → Nat → Nat) (a b : Fin 13) (h : untK g a.val b.val = true) :
    fstep a b (denF g) = denF g := by
  rw [untK, allBelow_iff] at h
  have h' : ∀ q : Fin 13, g a q = 0 ∧ g b q = 0 ∧ g q a = 0 ∧ g q b = 0 := fun q => by
    have := h q.val q.isLt
    simpa only [andB_eq, Bool.and_eq_true, Nat.beq_eq, and_assoc] using this
  funext p q
  simp only [fstep, denF]
  (repeat' split) <;> subst_vars <;>
    simp [(h' _).1, (h' _).2.1, (h' _).2.2.1, (h' _).2.2.2, dec, oinc, omax]



theorem validK_sound {sg tg : Nat} (h : validK sg tg = true) :
    (∀ p, p < 13 → sig sg p < 13) ∧ ∀ p q, p < 13 → q < 13 → sig sg p = sig sg q → p = q := by
  rw [validK, allBelow_iff] at h
  have h' : ∀ p, p < 13 → sig sg p < 13 ∧ sig tg (sig sg p) = p := fun p hp => by
    have := h p hp
    simpa only [andB_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using this
  refine ⟨fun p hp => (h' p hp).1, fun p q hp hq hpq => ?_⟩
  rw [← (h' p hp).2, ← (h' q hq).2, hpq]


noncomputable def sigF (sg tg : Nat) (hv : validK sg tg = true) : Fin 13 → Fin 13 :=
  fun p => ⟨sig sg p.val, (validK_sound hv).1 p.val p.isLt⟩

theorem sigF_injective (sg tg : Nat) (hv : validK sg tg = true) :
    Function.Injective (sigF sg tg hv) := by
  intro p q hpq
  simp only [sigF, Fin.mk.injEq] at hpq
  exact Fin.ext ((validK_sound hv).2 p.val q.val p.isLt q.isLt hpq)

theorem isoK_sound (K' : Nat) (t : Nat → Nat → Nat) (sg tg : Nat) (hv : validK sg tg = true)
    (h : isoK K' t sg = true) : den13 K' = pull (sigF sg tg hv) (denF t) := by
  rw [isoK, allBelow_iff] at h
  funext p q
  have h1 := h p.val p.isLt
  rw [allBelow_iff] at h1
  have h2 := h1 q.val q.isLt
  rw [Nat.beq_eq] at h2
  simp only [den13, denF, pull, sigF, h2]



theorem cntK_sound {L K : Nat} (h : 2 ≤ cntK K) : ¬ Good L (den13 K) := by
  rintro ⟨oM, om, hg⟩
  have hz : ∀ p q : Fin 13, (p ≠ oM ∨ q ≠ om) → ent K p q = 0 := by
    intro p q hpq
    apply Classical.byContradiction
    intro hne
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hd : den13 K p q = some e := by simp only [den13, denF, he, dec]
    obtain ⟨h1, h2, -⟩ := hg p q e hd
    rcases hpq with hpq | hpq
    · exact hpq h1
    · exact hpq h2
  have hrow (p : Fin 13) :
      sumBelow (fun q=>selN (Nat.beq (ent K p q) 0) 0 1) 13 ≤ (if p=oM then 1 else 0) := by
    rw [sumBelow_eq]
    by_cases hp : p=oM
    · rw [ite_eq_left hp]
      rw [total_of_single om]
      · simp only [selN_eq];split <;> omega
      · intro q hq;simp [hz p q (Or.inr hq)]
    · rw [ite_eq_right hp]
      apply Nat.le_of_eq
      apply total_of_zero
      intro q;simp [hz p q (Or.inl hp)]
  have hsum : cntK K ≤ 1 := by
    rw [cntK,sumBelow_eq]
    have step := total_mono hrow
    rw [total_single] at step
    exact step
  omega



theorem startK_sound {K : Nat} (h : startK K = true) : den13 K = f0 13 := by
  rw [startK, allBelow_iff] at h
  funext p q
  have h1 := h p.val p.isLt
  rw [allBelow_iff] at h1
  have h2 := h1 q.val q.isLt
  rw [Nat.beq_eq] at h2
  simp only [den13, denF, f0, h2, selN_eq, Nat.beq_eq, Fin.val_inj]
  (repeat' split) <;> rfl



theorem chkState_sound (S : KT) (N K : Nat) (ce : CertList) (h : chkState S N K ce = true) :
    ¬ Good 8 (den13 K) ∧ ∀ a b : Fin 13, a < b →
      fstep a b (den13 K) = den13 K ∨ 2 ^ 8 < Phi (fstep a b (den13 K)) ∨
        ∃ σ : Fin 13 → Fin 13, Function.Injective σ ∧
          ∃ j, j < N ∧ den13 (getK S j) = pull σ (fstep a b (den13 K)) := by
  rw [chkState, andB_eq, Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨cntK_sound h.1, fun a b hab => ?_⟩
  have hab' : a.val < b.val := hab
  have hp := (allBelow_iff _ _).1 h.2 b.val b.isLt
  have hp2 := (allBelow_iff _ _).1 hp a.val hab'
  unfold chkPair at hp2
  revert hp2
  cases lookC (Nat.add (Nat.mul 16 a.val) b.val) ce with
  | none =>
    intro hp2
    change orB (untK (ent K) a b) (Nat.blt 256 (phiInc K a b)) = true at hp2
    rw [orB_eq, Bool.or_eq_true, Nat.blt_eq] at hp2
    rcases hp2 with hu | hk
    · left
      exact untK_sound (ent K) a b hu
    · right; left
      exact Nat.lt_of_lt_of_le hk (phiInc_le K (Fin.ne_of_lt hab))
  | some w =>
    intro hp2
    change andB (andB (validK w.1 w.2.1) (Nat.blt w.2.2 N))
      (isoK (getK S w.2.2) (entryF (ent K) a b) w.1) = true at hp2
    rw [andB_eq, andB_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at hp2
    obtain ⟨⟨hv, hj⟩, hi⟩ := hp2
    right; right
    refine ⟨sigF w.1 w.2.1 hv, sigF_injective w.1 w.2.1 hv, w.2.2, hj, ?_⟩
    rw [isoK_sound _ _ _ _ hv hi, den13, denF_entryF]




theorem not_feasible_of_cover (S : KT) (N : Nat) (hN : 0 < N) (hcov : RangeOK S N 0 N)
    (h0 : startK (getK S 0) = true) : ¬ Feasible 8 (f0 13) := by
  have key : ∀ k : FState 13, (∃ j, j < N ∧ den13 (getK S j) = k) → ¬ Feasible 8 k := by
    apply closure_sound 8
    · rintro k ⟨j, hj, rfl⟩
      obtain ⟨ce, hce⟩ := hcov j (Nat.zero_le j) hj hj
      exact (chkState_sound S N _ ce hce).1
    · rintro k ⟨j, hj, rfl⟩ a b hab
      obtain ⟨ce, hce⟩ := hcov j (Nat.zero_le j) hj hj
      rcases (chkState_sound S N _ ce hce).2 a b hab with h | h | ⟨σ, hσ, j', hj', he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨σ, hσ, j', hj', he⟩)
  rw [← startK_sound h0]
  exact key _ ⟨0, hN, rfl⟩

end S13K

namespace Sortnet.Colony
theorem core_two {S : S13K.KT} {N : Nat} (hN : 0<N) (closed : S13K.RangeOK S N 0 N)
    (start : S13K.startK (S13K.getK S 0)=true) : P2AtLeast 13 9 :=
  p2AtLeast_of_not_feasible (S13K.not_feasible_of_cover S N hN closed start)
end Sortnet.Colony

theorem Sorting.s13_closure_sound : Sorting.s13_closure_sound.Statement :=
  fun _ _ n r s=>Sortnet.Colony.core_two n r s
