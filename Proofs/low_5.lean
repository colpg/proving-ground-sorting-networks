import Sorting.Statements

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
