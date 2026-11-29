import Sorting.Statements
-- The Colony Proving Ground, Apache-2.0. Lower-bound components credited to Reticuli (five wires and Van Voorhis) and Dexagon (seven wires where used).

open Sorting

-- Independent forward search certificate. A mask stands for a set of binary rows.
-- A retained subset suffices: a suffix that sorts every actual output must sort that subset.
private structure SGFiveGate where
  c : Comparator
  fixed : Nat
  moved : Nat
  delta : Nat

private def gates5 : List SGFiveGate := [⟨(0,1),3722304989,572662306,1⟩,⟨(0,2),4126537205,168430090,3⟩,⟨(1,2),4092851187,202116108,2⟩,⟨(0,3),4283826005,11141290,7⟩,⟨(1,3),4281597747,13369548,6⟩,⟨(2,3),4279238415,15728880,4⟩,⟨(0,4),4294923605,43690,15⟩,⟨(1,4),4294914867,52428,14⟩,⟨(2,4),4294905615,61680,12⟩,⟨(3,4),4294902015,65280,8⟩]
private def row5 (i : Nat) := (List.range 5).map fun j => (i.testBit j).toNat
private def image5 (g : SGFiveGate) (m : Nat) := (m &&& g.fixed) ||| ((m &&& g.moved) <<< g.delta)
private def sortsMask5 (cs : Network) (m : Nat) :=
  ∀ i < 32, m.testBit i = true → (run cs (row5 i)).Pairwise (· ≤ ·)

private theorem gate5 {c : Comparator} (h : c.1 < c.2 ∧ c.2 < 5) :
    ∃ g ∈ gates5, g.c = c := by
  have table : (List.range 5).all (fun i => (List.range 5).all fun j =>
      decide (j ≤ i) || gates5.any (fun g => g.c == (i,j))) = true := by decide +kernel
  have a := List.all_eq_true.mp table c.1 (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a c.2 (List.mem_range.mpr h.2)
  simpa [show ¬c.2 ≤ c.1 by omega] using b

private theorem tail5 {m q : Nat} {g : SGFiveGate} {cs : Network}
    (hg : g ∈ gates5) (sub : q &&& image5 g m = q) (ok : sortsMask5 (g.c :: cs) m) :
    sortsMask5 cs q := by
  have table : gates5.all (fun d => (List.range 32).all fun i => decide
      ((d.fixed.testBit i = true → step d.c (row5 i) = row5 i) ∧
       (d.delta ≤ i → d.moved.testBit (i-d.delta) = true →
          step d.c (row5 (i-d.delta)) = row5 i))) = true := by decide +kernel
  intro i hi hq
  have law := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table g hg) i (List.mem_range.mpr hi))
  have b := congrArg (fun z : Nat => z.testBit i) sub
  simp only [Nat.testBit_and,hq,Bool.true_and] at b
  simp only [image5,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq] at b
  rcases b with ⟨old,fixed⟩ | ⟨hh,old,moved⟩
  · rw [← law.1 fixed]
    exact ok i hi old
  · rw [← law.2 hh moved]
    exact ok (i-g.delta) (by omega) old

private def bad5 (layer : List Nat) := layer.all fun m => (List.range 32).any fun i =>
  m.testBit i && !decide ((row5 i).Pairwise (· ≤ ·))
private def hop5 (layer next : List Nat) := layer.all fun m => gates5.all fun g =>
  next.any fun q => q &&& image5 g m == q
private def check5 (layer : List Nat) : List (List Nat) → Bool
  | [] => bad5 layer
  | next :: rest => bad5 layer && (hop5 layer next && check5 next rest)

private theorem impossible5 (layer : List Nat) (rest : List (List Nat)) (h : check5 layer rest = true)
    {m : Nat} (hm : m ∈ layer) (cs : Network) (hl : cs.length ≤ rest.length)
    (hg : ∀ c ∈ cs, c.1 < c.2 ∧ c.2 < 5) : ¬ sortsMask5 cs m := by
  intro ok
  have bad : bad5 layer = true := by
    cases rest with
    | nil => exact h
    | cons d ds => exact (Bool.and_eq_true_iff.mp h).1
  induction rest generalizing layer cs m with
  | nil =>
    have e : cs = [] := by simpa using hl
    subst cs
    obtain ⟨i,hi,wi⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad m hm)
    have hi' := List.mem_range.mp hi
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp wi
    exact (by simpa using no : ¬ (row5 i).Pairwise (· ≤ ·)) (ok i hi' yes)
  | cons next rest ih =>
    obtain ⟨hop,chk⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    cases cs with
    | nil =>
      obtain ⟨i,hi,wi⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad m hm)
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp wi
      exact (by simpa using no : ¬ (row5 i).Pairwise (· ≤ ·)) (ok i (List.mem_range.mp hi) yes)
    | cons c cs =>
      obtain ⟨g,mem,rfl⟩ := gate5 (hg c (List.mem_cons_self ..))
      obtain ⟨q,hq,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hop m hm) g mem)
      have tail := tail5 mem (eq_of_beq hs) ok
      have bad' : bad5 next = true := by
        cases rest with
        | nil => exact chk
        | cons b bs => exact (Bool.and_eq_true_iff.mp chk).1
      exact ih next chk hq cs (by simpa using hl) (fun d hd => hg d (List.mem_cons_of_mem _ hd)) tail bad'

private def frontier5 : List (List Nat) := [
  [3722304989,4092851187,4126537205,4279238415,4281597747,4283826005,4294902015,4294905615,4294914867,4294923605],
  [3708673293,3722248413,3722251533,4082234193,4092788979,4092809553,4113691953,4126474485,4126486833,4279186179,4279194885,4281536259,4281554193,4283764485,4283773713,3587560917,3713391957,3722270037,4059165169,4080268083,4092801843,4116051285,4126496085,4278451971,4278583045,4279176975,4279369489,4281545523,4283782485,4294901775,4294901811,4294901845,4294902531,4294903045,4294906129],
  [3587506389,3708620045,3708638469,3713338629,3722248205,4059103473,4080226577,4082184977,4082192721,4092788817,4113641777,4113650961,4116001041,4126474289,4278408449,4278530817,4279177473,4279308033,4281533697,4283761409,3520188881,3578123589,3578910033,3587523909,3587526993,3708148997,3708935441,3713352789,3713357073,3722248277,3722249477,3722252561,3724476433,3741441793,3755933953,4046582065,4048679249,4059115825,4059124049,4077122307,4078039825,4080218163,4080218883,4092788787,4092789507,4092793105,4093575171,4110808325,4111594769,4116009045,4116010245,4126474325,4126475525,4126478609,4127129605,4144101121,4160160001,4278390531,4278399747,4278521605,4278539525,4279173135,4279173891,4279174405,4279317265,4279325969,4281532467,4281533187,4281536785,4282318851,4283760725,4283761925,4283765009,4284416005,4285988881],
  [3520135377,3573667073,3587506433,3708616717,3708621057,3708882177,3713335313,4077080833,4080205827,4082171985,4082172673,4110758145,4113629233,4113630465,4115988485,3587506245,3587506257,3588030469,3589603345,3708095749,3708110085,3708114177,3708617989,3712288005,3713336325,3713336577,3713859589,3741388545,3741406465,3742302465,3746889985,4046532657,4046532881,4046541073,4048630033,4048638033,4048638225,4059103281,4059103313,4059234321,4059365393,4077990161,4077990657,4077998353,4080209937,4080210177,4082176273,4084400145,4111544593,4111552785,4111553793,4113633553,4115730705,4115992593,4115992833,4118085649,4144050945,4144059649,4147314945,4149543169,4278257409,4278260481,4278387969,4278391041,4278518529,4278522113,4278649089,4279304961,4279305473,4279435521,4279566593,3511800145,3520155985,3578086725,3578090757,3578876241,3578877201,3579134037,3579135237,3579138321,3708900625,3722379265,4044484881,4059107601,4060020737,4076991233,4077073155,4092788993,4093050881,4110767365,4126605313,4278387459,4278519045,4279173123,4279173125,4279308561,4280221697,4281532433,4281794561,4283891713],
  [3506557185,3520135425,3707831553,3708092673,3708878865,4046520337,4048617489,4077060099,4077977857,4110487809,4110745605,4111532289,3511763025,3520135249,3520397329,3520921601,3522232337,3573634305,3573895425,3574678785,3578069061,3578073345,3578855505,3578856705,3579117573,3579117585,3579117825,3587506177,3708093445,3708616709,3708747777,3709665281,3712286725,3713335297,3741385473,3741389057,3741516033,3742433537,4044435473,4044435713,4044443665,4044443905,4046524673,4048621825,4076933889,4076941569,4076949761,4077064449,4077981713,4080205825,4082302977,4082434049,4111536145,4113760257,4113891329,4115988481,4144038657,4144039169,4144169217,4144300289,3511767313,3573892357,3574681873,3578070277,3578859793,4059234305,4059365377,4278648833,4279435265,4279566337],
  [3506524417,3511746577,3511746817,3520135169,3573613825,3573616897,3573874693,3573874945,3574661137,3574661377,3707830529,3708092417,3708878849,4043378945,4044423185,4044423425,4046520321,4048617473,4076929281,4077060097,4077977601,4110483713,4110745601,4111532033,3507572753,3579117569,3741515777],
  [3506508033,3507552273,3507552513,3511746561,3573612801,3573874689,3574661121,3707830273,4043374849,4044423169,4076929025,4110483457],
  [3506503937,3507552257,3573612545,4043374593]]

theorem Sorting.low_5 : Sorting.low_5.Statement := by
  intro ⟨cs,hl,hg,sorts⟩
  have cert : check5 [4294967295] frontier5 = true := by decide +kernel
  apply impossible5 [4294967295] frontier5 cert (List.mem_cons_self ..) cs hl hg
  intro i _ _
  exact sorts (row5 i) (by simp [row5])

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

theorem Sorting.low_6 : Sorting.low_6.Statement :=
  fun h => Sorting.low_5 (Sorting.vv 5 8 h)
