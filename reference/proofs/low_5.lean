import Sorting.Statements
open Sorting

/-!
# Five values need nine comparators, by a table the kernel checks

By the zero-one view it is enough to follow the 32 lists of zeros and ones. A set of such lists is
a number below 2 ^ 32: bit `v` says that list number `v` is in the set, and list number `v` has bit
`i` of `v` on wire `i`. A comparator sends a set to a set, by two masks and a shift.

The table below holds every set that some network of at most 8 comparators leaves, each with the
fewest comparators that reach it. The kernel checks three things: the set of all 32 lists is in
the table at 0; a comparator takes a set at `k < 8` to a set at `k + 1` or less; and every set in
the table still holds an unsorted list. So after at most 8 comparators some list is unsorted.

The table was computed outside Lean. Nothing here trusts it: a wrong table fails the checks.
-/

namespace Sorting.Five

/-- List number `v`: wire `i` carries bit `i` of `v`. -/
def vec (v : Nat) : List Nat :=
  [(v.testBit 0).toNat, (v.testBit 1).toNat, (v.testBit 2).toNat, (v.testBit 3).toNat, (v.testBit 4).toNat]

/-- For each wire, the lists with a one on it. -/
def ones : List Nat := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]

/-- The lists a comparator changes: a one on its first wire and a zero on its second. -/
def src (c : Comparator) : Nat := ones.getD c.1 0 &&& (4294967295 ^^^ ones.getD c.2 0)

/-- By how much the number of such a list grows: the one moves from the first wire to the second. -/
def sh (c : Comparator) : Nat := 2 ^ c.2 - 2 ^ c.1

/-- The set of lists after a comparator, from the set before it. -/
def stepSet (c : Comparator) (S : Nat) : Nat :=
  (S ^^^ (S &&& src c)) ||| ((S &&& src c) <<< sh c)

/-- The set of lists after a network. -/
def img (net : Network) (S : Nat) : Nat := net.foldl (fun S c => stepSet c S) S

/-- Never decreasing, as a computation. -/
def sortedB : List Nat → Bool
  | a :: b :: rest => decide (a ≤ b) && sortedB (b :: rest)
  | _ => true

theorem sortedB_of_pairwise : ∀ v : List Nat, v.Pairwise (· ≤ ·) → sortedB v = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [List.pairwise_cons] at h
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1 b (List.mem_cons_self ..), sortedB_of_pairwise (b :: rest) (List.pairwise_cons.mpr h.2)⟩

/-! ## One comparator, on the 32 lists -/

/-- The comparators in standard form on 5 wires. -/
def comps : List Comparator :=
  (List.range 5).flatMap fun j => (List.range j).map fun i => (i, j)

theorem mem_comps {c : Comparator} (h : c.1 < c.2 ∧ c.2 < 5) : c ∈ comps := by
  simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨c.2, h.2, c.1, h.1, rfl⟩

/-- For every comparator and every list: a list the comparator changes goes to the list `sh`
further on, and that is one of the 32. -/
def movedB : Bool := comps.all fun c => (List.range 32).all fun v =>
  !(src c).testBit v || (step c (vec v) == vec (v + sh c) && decide (v + sh c < 32))

/-- For every comparator and every list: every other list stays as it is. -/
def staysB : Bool := comps.all fun c => (List.range 32).all fun v =>
  (src c).testBit v || step c (vec v) == vec v

theorem moved (c : Comparator) (hc : c ∈ comps) (v : Nat) (hv : v < 32) (h : (src c).testBit v = true) :
    step c (vec v) = vec (v + sh c) ∧ v + sh c < 32 := by
  have hb : movedB = true := by decide +kernel
  unfold movedB at hb
  rw [List.all_eq_true] at hb
  have h1 := hb c hc
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.mpr hv)
  rw [h] at h2
  simpa using h2

theorem stays (c : Comparator) (hc : c ∈ comps) (v : Nat) (hv : v < 32) (h : (src c).testBit v = false) :
    step c (vec v) = vec v := by
  have hb : staysB = true := by decide +kernel
  unfold staysB at hb
  rw [List.all_eq_true] at hb
  have h1 := hb c hc
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.mpr hv)
  rw [h] at h2
  simpa using h2

/-- Where a member of the set after a comparator came from. -/
theorem stepSet_testBit (c : Comparator) (S w : Nat) (h : (stepSet c S).testBit w = true) :
    (S.testBit w = true ∧ (src c).testBit w = false) ∨
    (sh c ≤ w ∧ S.testBit (w - sh c) = true ∧ (src c).testBit (w - sh c) = true) := by
  unfold stepSet at h
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and] at h
  cases hS : S.testBit w <;> cases hm : (src c).testBit w <;>
    cases hS' : S.testBit (w - sh c) <;> cases hm' : (src c).testBit (w - sh c) <;>
    simp [hS, hm, hS', hm'] at h ⊢ <;> exact h

/-- Every member of the set is one of the 32 lists. -/
def Bnd (S : Nat) : Prop := ∀ v, S.testBit v = true → v < 32

theorem step_sound (c : Comparator) (hc : c.1 < c.2 ∧ c.2 < 5) (S : Nat) (hB : Bnd S) (w : Nat)
    (h : (stepSet c S).testBit w = true) :
    w < 32 ∧ ∃ v, S.testBit v = true ∧ step c (vec v) = vec w := by
  have hmem := mem_comps hc
  rcases stepSet_testBit c S w h with ⟨hS, hm⟩ | ⟨hle, hS, hm⟩
  · have hw := hB w hS
    exact ⟨hw, w, hS, stays c hmem w hw hm⟩
  · have hv := hB _ hS
    have key := moved c hmem _ hv hm
    have e : w - sh c + sh c = w := Nat.sub_add_cancel hle
    rw [e] at key
    exact ⟨key.2, w - sh c, hS, key.1⟩

/-- Every member of the set after a network is what the network makes of a member of the set before. -/
theorem img_sound : ∀ (net : Network), (∀ c ∈ net, c.1 < c.2 ∧ c.2 < 5) → ∀ S, Bnd S → ∀ w,
    (img net S).testBit w = true → ∃ v, S.testBit v = true ∧ run net (vec v) = vec w
  | [], _, _, _, w, h => ⟨w, h, rfl⟩
  | c :: rest, hv, S, hB, w, h => by
    have hc := hv c (List.mem_cons_self ..)
    have hB' : Bnd (stepSet c S) := fun u hu => (step_sound c hc S hB u hu).1
    have h' : (img rest (stepSet c S)).testBit w = true := h
    obtain ⟨u, hu, hrun⟩ := img_sound rest (fun d hd => hv d (List.mem_cons_of_mem _ hd)) (stepSet c S) hB' w h'
    obtain ⟨v, hvS, hstep⟩ := (step_sound c hc S hB u hu).2
    refine ⟨v, hvS, ?_⟩
    show run rest (step c (vec v)) = vec w
    rw [hstep]
    exact hrun

/-! ## The table -/

/-- Every set a network of at most 8 comparators leaves, as `16 * set + k` with `k` the fewest
comparators that reach it, in 67 rows by `set % 67`. -/
def table : List (List Nat) := [
  [57266144596, 57400431891, 59329478742, 59555975188, 68456353812],
  [56187945238, 57194647574, 59325337621, 64694325270, 65283502899, 65771929685, 66023588116, 68504539155, 68540519762],
  [56121692437, 57265885205, 59556024530, 64945984787, 66023589203, 68466782259, 68468936980],
  [56120840215, 57182343189, 57266229332, 59329499157, 59413385300, 65248637203, 68452167700, 68456284182, 68540170324],
  [57194577943, 59864252438, 64744390933, 64782073878, 64945652500, 65232965654, 65247973652, 65484619797, 65855836244, 66357039124, 68466831602, 68575821844],
  [56322163989, 56322232597, 57194926357, 59413434644, 59421753365, 59862216724, 65314751764, 65314820372, 66025685012, 66306703382, 68467814641, 68468867349],
  [57181999126, 57433653269, 59337936916, 65484619828, 65855885588, 68454248499, 68540379410],
  [57182343253, 59329499221, 64710840598, 65281196054, 65785516307, 68455231538, 68456284245, 68504588563, 68718428978],
  [56322162966, 59325632533, 59413365012, 59950239764, 65314750741, 65771950165, 65784578325, 65822261269, 65851625493],
  [56121164054, 57266210132, 57400102932, 59337867286, 59413366100, 59421753428, 64710971413, 65233170484, 65283625235, 65768083477, 65772933203, 65855815957, 66392690708, 68470964245],
  [56188010774, 57195450644, 59346259989, 59878932502, 64710770966, 64744526100, 64778212628, 65247645717, 65283294004, 65485618993, 65855817044, 68468928531, 68504518932, 68540190803, 68718432241],
  [57178132502, 57194598422, 57265950741, 59325288470, 64945655829, 65231065109, 65788710933, 66321383446, 68458385428],
  [56120905751, 57182867540, 59555971093, 59866353685, 64949846292, 65316847637, 65767739414, 65772130324, 68540240147, 68718432275],
  [59337867349, 64778211604, 65233031189, 65247850516, 65350402324, 66308804629, 68452118548],
  [57265881110, 59556320594, 65784713492, 68456304724],
  [56120836120, 57182064662, 57265882197, 57266229524, 59413381204, 59862167573, 64746422549, 65283297301, 68452438036, 68540170516],
  [57266230612, 59555971156, 64745313043, 64811434006, 65232961558, 65818067732, 66304618517, 66357035029, 68454199348, 68540171603],
  [57194647830, 59591622676, 65484621075, 65484689683, 68473065492, 68504580146],
  [57181995031, 57265881173, 65232961589, 65855881492, 65856820562, 66034073620, 68452093974],
  [57266160980, 59329495125, 64710836502, 64777883670, 64945853203, 65247711253, 68542267412],
  [57194578198, 57262019860, 59325354006, 59337887828, 59950235669, 64782074133, 65283502131, 65484620052, 65851621398, 68468879380, 68575822099],
  [57178083350, 57265901589, 57266754899, 57400098837, 59337867476, 59396591637, 65767804949, 66392686613, 66562560019, 68452298772],
  [56104390678, 57181995094, 57400099924, 57400974674, 57433653524, 59346255894, 64778208532, 65247641622, 66034073683],
  [57400448339, 59325284375, 59555991635, 64693997591, 64945651734, 65281196309, 65314762772, 65788706838, 65818071061, 68458381333],
  [59555971283, 59866349590, 64694980629, 65283362836, 65767735319, 65819071250, 65856016659, 68466774036, 68540231762, 68718428180],
  [56192139287, 57182015510, 57265901653, 57400098901, 59556040979, 64710971669, 66308800534, 68467118162],
  [59342967059, 68718428211, 68718777681],
  [56104914965, 57265882389, 57265950997, 59342114836, 64711102485, 64744325909, 65230876694, 65283293205, 68452159509, 68469911826, 68504530995],
  [56120906007, 59330383955, 59555971348, 64744657172, 64777949205, 65231859732, 66023591762, 68456345683, 68718428243],
  [57182015574, 57194643734, 57261690902, 59339964437, 59555972435, 64960331796, 65231196181, 65247850772, 65283293236, 68457328722, 68466978866, 68473061397],
  [57178148885, 57265881365, 59325304853, 65249742869, 68452089879, 68540182547],
  [56120836375, 56188278037, 57265882453, 59555974610, 64777879574, 65767755798, 65818268435],
  [56326357014, 57198776342, 57249387604, 57400102227, 57400119380, 59558068244, 64694063126, 64811434261, 65318944789, 65768738836, 65784844564, 68550656020, 68719476720],
  [57177804823, 59396587542, 59591622931, 64778867987, 65851691284, 66023588627, 66562555924, 68466839571],
  [56188208405, 56188277013, 57400100116, 57400168724, 57408487445, 64744329238, 68456296468, 68508712980],
  [57178673172, 59354644501, 64693993496, 65247711509, 65784860692, 65818066966, 68454535187, 68504728370, 68718448722],
  [56188802324, 59862503444, 64945653012, 64945721620, 65230942229, 65818415379, 65851621653, 66024595281, 66305617939, 68466769941, 68550656083],
  [56323022099, 57265897557, 57400099093, 59342065686, 59396587605, 59414271314, 64710967573, 65283490611, 65315747090, 65484632115, 66304954388, 68452110357, 68718498066],
  [56322495764, 57400100180, 57408487508, 65247641878, 65315083539, 65784516629, 68454191125, 68466769972, 68541216081, 68718428402],
  [57262036244, 57265946901, 59325370389, 59862159382, 64945651989, 65767936021],
  [56120901911, 56187949078, 65283363092, 65767821333, 66023591956, 66304610326, 68466770004, 68718428435],
  [56192139542, 57182011478, 57249453140, 57261686807, 59413418067, 68718429522],
  [57177870358, 57262035220, 64744526612, 65249738774, 65284289330, 65818087444],
  [56188273941, 57249107990, 59329761364, 64711102741, 64744394773, 64947748885, 65283293461, 66304815124, 68454395955],
  [56104063000, 56355717142, 57198772247, 57249452116, 57262560531, 59396608084, 64777880853, 64777949461, 65488814100, 68468871189, 68504519475],
  [56334745621, 57177800728, 59329531988, 59876839444, 65484623666, 65484829490, 65889370133],
  [57249977427, 64744325142],
  [56322166805, 57194860565, 59413368853, 64777879829, 65247707413, 65314754581, 65784582165, 68454256660, 68466790483, 68517101588],
  [56121167894, 56326357269, 57261707285, 59329826836, 59862224917, 60094943251, 65818136852, 65855819797, 66023789330],
  [56188014614, 59338772690, 59342061590, 64710774806, 65232973877, 65233293332, 65856163923, 66304675861, 68504522772, 68517101619],
  [59342410004, 64694194198, 65233956915, 65484952850, 65784512534, 68454187030, 68466770163],
  [57182326805, 59326189588, 59329482773, 59862155287, 64946642706, 65230868502, 65784860948, 65818067221, 68452151316],
  [56187944983, 57177821206, 57249173525, 59329826900, 65283358996, 65771933718, 66023587861, 66304606231, 68453134355, 68454187061],
  [56104128535, 57194909973, 65247653909, 65247842580, 65772277844],
  [57261688085, 57261756693, 64744522516, 65231073301, 65484620595, 66023937362, 68540174356],
  [57249103895, 59863068691, 64711098645, 65820164117, 65856144723],
  [57194926101, 57249104981, 59342082069, 64777945365, 66023587924, 68468867094],
  [57261687062, 59876835349, 65497202708, 65768067093, 65784533013, 65855885332, 68454207508, 68469215507, 68718440498],
  [57266164820, 59862175765, 64710840342, 68456288277],
  [56322162710, 57194582038, 57249103958, 59413364757, 59556879825, 59864256533, 64744395029, 64947749140, 65314750486, 65484623892, 65497202739, 66304626709, 68456632403, 68718489841],
  [56355717397, 57266214164, 59329548309, 59413713171, 60094939156, 65230934038, 65283305524, 65855815701, 66306707477],
  [57177886742, 57266163796, 59413714259, 64710770711, 65771999253, 65889370388, 68452102165, 68456493075, 68504518677],
  [59342131477, 64744325397, 64778080532, 64945655571, 65281200149, 65856165203, 68483547156, 68504867090],
  [57266213140, 59329478678, 59413364821, 64949846037, 65230864407, 65784582421, 66023608403, 68468887572, 68469076243, 68504518708],
  [56121168150, 59337871381, 59413644627, 65350402069, 65771929622, 65855815764, 68470968340],
  [56187946262, 56188014870, 57182277717, 57400382547, 59338215507, 59342061845, 59878936597, 66023657747, 68718637873],
  [56322166036, 57249124437, 59325566997, 59337920723, 59413385236, 64711758100, 64746422294, 65314959635, 65784512790, 66321387541, 68505563953, 68540170261]]

/-- The lists that are not sorted. -/
def bad : Nat := 788463614

/-- The number kept with the set `T` in a row, or 99 if the row does not hold it. -/
def find (T : Nat) : List Nat → Nat
  | [] => 99
  | e :: l => if e / 16 == T then e % 16 else find T l

/-- The number kept with the set `T` in the table, or 99. -/
def dep (T : Nat) : Nat := find T (table.getD (T % 67) [])

/-- A comparator takes a set kept with `k < 8` to a set kept with at most `k + 1`. -/
def closed : Bool := table.all fun row => row.all fun e =>
  decide (8 ≤ e % 16) || comps.all fun c => decide (dep (stepSet c (e / 16)) ≤ e % 16 + 1)

/-- Every set in the table holds a list that is not sorted. -/
def noneSorted : Bool := table.all fun row => row.all fun e => (e / 16) &&& bad != 0

theorem find_mem (T : Nat) : ∀ l : List Nat, find T l < 16 → ∃ e ∈ l, e / 16 = T ∧ e % 16 = find T l
  | [], h => by simp [find] at h
  | e :: l, h => by
    by_cases he : (e / 16 == T) = true
    · have e1 : find T (e :: l) = e % 16 := by simp only [find, he, ↓reduceIte]
      exact ⟨e, List.mem_cons_self .., by simpa using he, e1.symm⟩
    · have e1 : find T (e :: l) = find T l := by simp only [find, he]; rfl
      rw [e1] at h ⊢
      obtain ⟨x, hx, h1, h2⟩ := find_mem T l h
      exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2⟩

theorem dep_mem (T : Nat) (h : dep T < 16) : ∃ row ∈ table, ∃ e ∈ row, e / 16 = T ∧ e % 16 = dep T := by
  unfold dep at h ⊢
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases hr : table[T % 67]? with
  | none =>
    rw [hr] at h
    simp [find] at h
  | some row =>
    rw [hr] at h
    exact ⟨row, List.mem_of_getElem? hr, find_mem T row h⟩

theorem closed_step (hc : closed = true) (T : Nat) (hT : dep T ≤ 7) (c : Comparator)
    (hv : c.1 < c.2 ∧ c.2 < 5) : dep (stepSet c T) ≤ dep T + 1 := by
  obtain ⟨row, hrow, e, he, h1, h2⟩ := dep_mem T (by omega)
  have hmem : c ∈ comps := mem_comps hv
  unfold closed at hc
  rw [List.all_eq_true] at hc
  have hr := hc row hrow
  rw [List.all_eq_true] at hr
  have hx := hr e he
  have h8 : decide (8 ≤ e % 16) = false := by
    apply decide_eq_false
    omega
  rw [h8, Bool.false_or, List.all_eq_true] at hx
  have hy := of_decide_eq_true (hx c hmem)
  rw [h1, h2] at hy
  exact hy

/-- After `k` comparators the set is kept with at most `k` more than before. -/
theorem inv (hc : closed = true) : ∀ (net : Network), (∀ c ∈ net, c.1 < c.2 ∧ c.2 < 5) → ∀ S,
    dep S + net.length ≤ 8 → dep (img net S) ≤ dep S + net.length
  | [], _, _, _ => Nat.le_refl _
  | c :: rest, hv, S, hl => by
    have hl' : dep S + (rest.length + 1) ≤ 8 := hl
    have h1 := closed_step hc S (by omega) c (hv c (List.mem_cons_self ..))
    have ih := inv hc rest (fun d hd => hv d (List.mem_cons_of_mem _ hd)) (stepSet c S) (by omega)
    show dep (img rest (stepSet c S)) ≤ dep S + (rest.length + 1)
    omega

theorem bnd_all : Bnd 4294967295 := by
  intro v hv
  apply Nat.lt_of_not_le
  intro hle
  have h1 : (4294967295 : Nat) < 2 ^ v :=
    Nat.lt_of_lt_of_le (by decide : (4294967295 : Nat) < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hle)
  rw [Nat.testBit_lt_two_pow h1] at hv
  exact Bool.noConfusion hv

theorem unsorted : ∀ w, w < 32 → bad.testBit w = true → sortedB (vec w) = false := by decide +kernel

theorem bad_lt (w : Nat) (h : bad.testBit w = true) : w < 32 := by
  apply Nat.lt_of_not_le
  intro hle
  have h1 : bad < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : bad < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hle)
  rw [Nat.testBit_lt_two_pow h1] at h
  exact Bool.noConfusion h

/-- With the three checks, no network of at most 8 comparators sorts 5 values. -/
theorem low (hc : closed = true) (h0 : dep 4294967295 = 0) (hn : noneSorted = true) : ¬ HasSorter 5 8 := by
  rintro ⟨net, hl, hvalid, hs⟩
  have hd : dep (img net 4294967295) ≤ 8 := by
    have h := inv hc net hvalid 4294967295 (by omega)
    omega
  obtain ⟨row, hrow, e, he, h1, _⟩ := dep_mem (img net 4294967295) (by omega)
  unfold noneSorted at hn
  rw [List.all_eq_true] at hn
  have hr := hn row hrow
  rw [List.all_eq_true] at hr
  have hx := hr e he
  rw [h1] at hx
  have hne : img net 4294967295 &&& bad ≠ 0 := by simpa using hx
  obtain ⟨w, hw⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hw
  obtain ⟨v, _, hrun⟩ := img_sound net hvalid 4294967295 bnd_all w hw.1
  have hsorted := sortedB_of_pairwise _ (hs (vec v) rfl)
  rw [hrun, unsorted w (bad_lt w hw.2) hw.2] at hsorted
  exact Bool.noConfusion hsorted

end Sorting.Five

theorem Sorting.low_5 : Sorting.low_5.Statement :=
  Sorting.Five.low (by decide +kernel) (by decide +kernel) (by decide +kernel)
