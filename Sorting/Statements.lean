import Sorting.Defs
import Sorting.NineTable
import Sorting.NineCompute

/-!
# One named statement per problem

Written by the maintainer's generator. `HasSorter n s` says that some network of at most `s` comparators, each
in standard form, sorts every list of `n` natural numbers.
-/

open Sorting

/-- The zero-one principle: a network that sorts every list of zeros and ones sorts every list. -/
abbrev Sorting.zero_one.Statement : Prop :=
  ∀ (n : Nat) (net : Network),
    (∀ v : List Nat, v.length = n → (∀ x ∈ v, x ≤ 1) → (run net v).Pairwise (· ≤ ·)) → Sorts n net

/-- The fast test is sound: a network that passes it sorts every list. -/
abbrev Sorting.bits_sound.Statement : Prop :=
  ∀ (n : Nat) (net : Network), fastSorts n net = true → Sorts n net

/-- Van Voorhis's one-value bound: sorting `n + 1` values takes at least `clog2 (n + 1)` more comparators than sorting `n`. -/
abbrev Sorting.vv.Statement : Prop :=
  ∀ n s : Nat, HasSorter (n + 1) (s + clog2 (n + 1)) → HasSorter n s

/-- 2 values can be sorted with 1 comparators. -/
abbrev Sorting.up_2.Statement : Prop :=
  HasSorter 2 1

/-- 3 values can be sorted with 3 comparators. -/
abbrev Sorting.up_3.Statement : Prop :=
  HasSorter 3 3

/-- 4 values can be sorted with 5 comparators. -/
abbrev Sorting.up_4.Statement : Prop :=
  HasSorter 4 5

/-- 5 values can be sorted with 9 comparators. -/
abbrev Sorting.up_5.Statement : Prop :=
  HasSorter 5 9

/-- 6 values can be sorted with 12 comparators. -/
abbrev Sorting.up_6.Statement : Prop :=
  HasSorter 6 12

/-- 7 values can be sorted with 16 comparators. -/
abbrev Sorting.up_7.Statement : Prop :=
  HasSorter 7 16

/-- 8 values can be sorted with 19 comparators. -/
abbrev Sorting.up_8.Statement : Prop :=
  HasSorter 8 19

/-- 9 values can be sorted with 25 comparators. -/
abbrev Sorting.up_9.Statement : Prop :=
  HasSorter 9 25

/-- 10 values can be sorted with 29 comparators. -/
abbrev Sorting.up_10.Statement : Prop :=
  HasSorter 10 29

/-- 11 values can be sorted with 35 comparators. -/
abbrev Sorting.up_11.Statement : Prop :=
  HasSorter 11 35

/-- 12 values can be sorted with 39 comparators. -/
abbrev Sorting.up_12.Statement : Prop :=
  HasSorter 12 39

/-- 13 values can be sorted with 45 comparators. -/
abbrev Sorting.up_13.Statement : Prop :=
  HasSorter 13 45

/-- 14 values can be sorted with 51 comparators. -/
abbrev Sorting.up_14.Statement : Prop :=
  HasSorter 14 51

/-- 15 values can be sorted with 56 comparators. -/
abbrev Sorting.up_15.Statement : Prop :=
  HasSorter 15 56

/-- 16 values can be sorted with 60 comparators. -/
abbrev Sorting.up_16.Statement : Prop :=
  HasSorter 16 60

/-- 2 values cannot be sorted with 0 comparators. -/
abbrev Sorting.low_2.Statement : Prop :=
  ¬ HasSorter 2 0

/-- 3 values cannot be sorted with 2 comparators. -/
abbrev Sorting.low_3.Statement : Prop :=
  ¬ HasSorter 3 2

/-- 4 values cannot be sorted with 4 comparators. -/
abbrev Sorting.low_4.Statement : Prop :=
  ¬ HasSorter 4 4

/-- 5 values cannot be sorted with 8 comparators. -/
abbrev Sorting.low_5.Statement : Prop :=
  ¬ HasSorter 5 8

/-- 6 values cannot be sorted with 11 comparators. -/
abbrev Sorting.low_6.Statement : Prop :=
  ¬ HasSorter 6 11

/-- 7 values cannot be sorted with 15 comparators. -/
abbrev Sorting.low_7.Statement : Prop :=
  ¬ HasSorter 7 15

/-- 8 values cannot be sorted with 18 comparators. -/
abbrev Sorting.low_8.Statement : Prop :=
  ¬ HasSorter 8 18

/-- 9 values cannot be sorted with 24 comparators. -/
abbrev Sorting.low_9.Statement : Prop :=
  ¬ HasSorter 9 24

/-- 10 values cannot be sorted with 28 comparators. -/
abbrev Sorting.low_10.Statement : Prop :=
  ¬ HasSorter 10 28

/-- 11 values cannot be sorted with 34 comparators. -/
abbrev Sorting.low_11.Statement : Prop :=
  ¬ HasSorter 11 34

/-- 12 values cannot be sorted with 38 comparators. -/
abbrev Sorting.low_12.Statement : Prop :=
  ¬ HasSorter 12 38

/-- 13 values cannot be sorted with 42 comparators: S(13) ≥ 43. -/
abbrev Sorting.s13_ge_43.Statement : Prop :=
  ¬ HasSorter 13 42

/-- 13 values cannot be sorted with 43 comparators: S(13) ≥ 44. -/
abbrev Sorting.s13_ge_44.Statement : Prop :=
  ¬ HasSorter 13 43

/-- 13 values cannot be sorted with 44 comparators: S(13) ≥ 45. -/
abbrev Sorting.s13_ge_45.Statement : Prop :=
  ¬ HasSorter 13 44

/-- The least number of comparators that sorts 2 values is 1. -/
abbrev Sorting.exact_2.Statement : Prop :=
  HasSorter 2 1 ∧ ¬ HasSorter 2 0

/-- The least number of comparators that sorts 3 values is 3. -/
abbrev Sorting.exact_3.Statement : Prop :=
  HasSorter 3 3 ∧ ¬ HasSorter 3 2

/-- The least number of comparators that sorts 4 values is 5. -/
abbrev Sorting.exact_4.Statement : Prop :=
  HasSorter 4 5 ∧ ¬ HasSorter 4 4

/-- The least number of comparators that sorts 5 values is 9. -/
abbrev Sorting.exact_5.Statement : Prop :=
  HasSorter 5 9 ∧ ¬ HasSorter 5 8

/-- The least number of comparators that sorts 6 values is 12. -/
abbrev Sorting.exact_6.Statement : Prop :=
  HasSorter 6 12 ∧ ¬ HasSorter 6 11

/-- The least number of comparators that sorts 7 values is 16. -/
abbrev Sorting.exact_7.Statement : Prop :=
  HasSorter 7 16 ∧ ¬ HasSorter 7 15

/-- The least number of comparators that sorts 8 values is 19. -/
abbrev Sorting.exact_8.Statement : Prop :=
  HasSorter 8 19 ∧ ¬ HasSorter 8 18

/-- The least number of comparators that sorts 9 values is 25. -/
abbrev Sorting.exact_9.Statement : Prop :=
  HasSorter 9 25 ∧ ¬ HasSorter 9 24

/-- The least number of comparators that sorts 10 values is 29. -/
abbrev Sorting.exact_10.Statement : Prop :=
  HasSorter 10 29 ∧ ¬ HasSorter 10 28

/-- The least number of comparators that sorts 11 values is 35. -/
abbrev Sorting.exact_11.Statement : Prop :=
  HasSorter 11 35 ∧ ¬ HasSorter 11 34

/-- The least number of comparators that sorts 12 values is 39. -/
abbrev Sorting.exact_12.Statement : Prop :=
  HasSorter 12 39 ∧ ¬ HasSorter 12 38

/-- The least number of comparators that sorts 13 values is 45. -/
abbrev Sorting.exact_13.Statement : Prop :=
  HasSorter 13 45 ∧ ¬ HasSorter 13 44

/-- 14 values can be sorted with 50 comparators, one fewer than the best network published. -/
abbrev Sorting.beat_14.Statement : Prop :=
  HasSorter 14 50

/-- 15 values can be sorted with 55 comparators, one fewer than the best network published. -/
abbrev Sorting.beat_15.Statement : Prop :=
  HasSorter 15 55

/-- 16 values can be sorted with 59 comparators, one fewer than the best network published. -/
abbrev Sorting.beat_16.Statement : Prop :=
  HasSorter 16 59

/-! ## A cut proposed by kardashev on 2026-12-01 (proposal b0e7fd66-f5c2-4857-8eb2-50a4735c5aaa)

The library and the statements of the proposal, as proposed, each without its one import line.
The certificate checker in this cut's library is by Tejasvi Singh Tomar, from the record "A kernel-checked Lean proof that sorting networks on 13 inputs need 45 comparators" (Zenodo, 2026, DOI 10.5281/zenodo.23603571), whose code is under the Apache License 2.0. It is the record's file S11Kernel/Check.lean with two lines added at the top by the proposer, kardashev: an import and a line of credit.
-/

-- Certificate checker and packed fields by Tejasvi Singh Tomar, Apache-2.0, Zenodo 23603571.
/-!
# A kernel-friendly checker for Harder's certificate of `S(11) ≥ 35` (core Lean only)

This module is the computational half of the kernel-only proof of `S(11) ≥ 35`. It is evaluated by
the Lean kernel (`decide +kernel`); the meaning of every function is proved in `S11Kernel.Sound`
against the proof system of `S13.ZO` (`LB`, the successor rule, the Huffman rule, deletion of a
constant channel, relabeling and inversion).

**Sets of vectors as bitsets.** A set of 0-1 vectors of width `w` is a natural number `S`: the vector
with code `x` (bit `k` of `x` = channel `k`, as `Sortnet.S11.toCode`) is in the set iff bit `x` of `S`
is set. Only the bits `x < 2^w` matter.

**The claim table.** Step `i` of the certificate claims the bound `bE (tab i)` for the set
`setE (tab i)` of width `wE (tab i)`, where `tab : Nat → Nat` returns the entry of step `i`:
`entry = set * 2^64 + salt * 2^16 + w * 2^8 + b` (the salt only spreads the low 64 bits, which the
kernel uses to hash numerals). Every function here takes `tab` as a parameter; the soundness theorem
holds for every `tab`.

**Witnesses.** A witness `(tag, j, swaps)` names an earlier step `j < i` whose set, inverted if
`tag = 1`, and relabeled by the transpositions `swaps` (each `16 a + b` with `a < b < w`), must be a
subset of the target set; it then gives the bound of step `j`. `tag = 2` gives bound `0`; `tag = 3`
gives bound `1` if `j = x * 4096 + y` names two different codes of equal weight in the target set.

All loops are explicit recursors, tests are bare `Bool.rec` on `Nat.beq`/`Nat.ble`, and arithmetic
calls `Nat.*` directly. Everything is `noncomputable`: only the kernel evaluates it.
-/

namespace S11K

/-! ## Combinators -/

/-- `if c then x else y`, as a bare recursor. -/
@[reducible] noncomputable def selN (c : Bool) (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) y x c

/-- `if c then x else y` on `Bool`, as a bare recursor. -/
@[reducible] noncomputable def selB (c x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x c

/-- `c && d`, as a bare recursor. -/
@[reducible] noncomputable def andB (c d : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false d c

/-- `c || d`, as a bare recursor. -/
@[reducible] noncomputable def orB (c d : Bool) : Bool := Bool.rec (motive := fun _ => Bool) d true c

/-- `!c`, as a bare recursor. -/
@[reducible] noncomputable def notB (c : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false c

/-! ## Table entries -/

/-- The set (bitset) of an entry. -/
noncomputable def setE (E : Nat) : Nat := Nat.shiftRight E 64

/-- The width of an entry. -/
noncomputable def wE (E : Nat) : Nat := Nat.mod (Nat.shiftRight E 8) 256

/-- The bound of an entry. -/
noncomputable def bE (E : Nat) : Nat := Nat.mod E 256

/-! ## Bitsets -/

/-- Bit `x` of `S`. -/
noncomputable def bitK (S x : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight S x) 2) 1

/-- All codes below `2^w`. -/
noncomputable def fullB (w : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.pow 2 w)) 1

/-- The codes below `2^w` with bit `k` set. -/
noncomputable def mBit (w k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun n acc => selN (Nat.beq n k) (Nat.shiftLeft (fullB n) (Nat.pow 2 n))
      (Nat.lor acc (Nat.shiftLeft acc (Nat.pow 2 n)))) w

/-- The codes below `2^w` with bit `a` set and bit `b` clear. -/
noncomputable def mPat (w a b : Nat) : Nat := Nat.land (mBit w a) (Nat.xor (fullB w) (mBit w b))

/-- The image of the set `S` under the comparator `(lo, hi)`, `lo < hi` (minimum to `lo`): the codes
with bit `lo` set and bit `hi` clear move up by `2^hi - 2^lo`. -/
noncomputable def cmpB (w lo hi S : Nat) : Nat :=
  (fun T => Nat.lor (Nat.xor S T) (Nat.shiftLeft T (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))))
    (Nat.land S (mPat w lo hi))

/-- Exchange channels `a < b`: a delta swap of the bits `x` and `x + 2^b - 2^a` for the codes `x` with
bit `a` set and bit `b` clear. -/
noncomputable def swapB (w a b S : Nat) : Nat :=
  (fun d => (fun t => Nat.xor S (Nat.xor t (Nat.shiftLeft t d)))
      (Nat.land (Nat.xor (Nat.shiftRight S d) S) (mPat w a b)))
    (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a))

/-- Invert every vector: stage `k` exchanges the codes that differ in bit `k`. -/
noncomputable def invB (w S : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun k ih x => ih ((fun e s => Nat.lor (Nat.shiftLeft (Nat.land x e) s) (Nat.land (Nat.shiftRight x s) e))
      (Nat.xor (fullB w) (mBit w k)) (Nat.pow 2 k))) w S

/-- Restrict the top channel `w - 1` to `true` (`pol = 0`) or `false` (`pol = 1`) and delete it. -/
noncomputable def pruneTop (w pol S : Nat) : Nat :=
  Nat.land (selN (Nat.beq pol 1) S (Nat.shiftRight S (Nat.pow 2 (Nat.sub w 1)))) (fullB (Nat.sub w 1))

/-- Restrict channel `c` to `true` (`pol = 0`) or `false` (`pol = 1`) and delete it, after moving it to
the top channel (the remaining channels are relabeled). -/
noncomputable def pruneB (w c pol S : Nat) : Nat :=
  pruneTop w pol (selN (Nat.beq c (Nat.sub w 1)) S (swapB w c (Nat.sub w 1) S))

/-- The number of set bits among the `w` low bits of `x`. -/
noncomputable def popcK (w x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k acc => Nat.add acc (Nat.mod (Nat.shiftRight x k) 2)) w

/-- `x ≠ y` are codes below `2^w` of equal weight, both in `S`. -/
noncomputable def colOK (w S x y : Nat) : Bool :=
  andB (andB (notB (Nat.beq x y)) (andB (Nat.blt x (Nat.pow 2 w)) (Nat.blt y (Nat.pow 2 w))))
    (andB (andB (bitK S x) (bitK S y)) (Nat.beq (popcK w x) (popcK w y)))

/-! ## Witnesses -/

/-- A witness `(tag, j, swaps)`. -/
abbrev Wit := Nat × Nat × List Nat

/-- Apply the transpositions `swaps` (from the head). -/
noncomputable def applySwaps (w : Nat) (swaps : List Nat) (S : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun c _ ih x => ih (swapB w (Nat.div c 16) (Nat.mod c 16) x)) swaps S

/-- Every transposition `16 a + b` has `a < b < w`. -/
noncomputable def swapsOK (w : Nat) (swaps : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ ih => andB (andB (Nat.blt (Nat.div c 16) (Nat.mod c 16)) (Nat.blt (Nat.mod c 16) w)) ih) swaps

/-- `bound + 1` if the witness `wt` is valid at step `i` for the target set `C` of width `w`, else `0`. -/
noncomputable def wbound (tab : Nat → Nat) (i w C : Nat) (wt : Wit) : Nat :=
  selN (Nat.ble wt.1 1)
    ((fun E => selN
        (andB (andB (Nat.blt wt.2.1 i) (Nat.beq (wE E) w))
          (andB (swapsOK w wt.2.2)
            ((fun B => Nat.beq (Nat.land B C) B)
              (applySwaps w wt.2.2 (selN (Nat.beq wt.1 1) (invB w (setE E)) (setE E))))))
        (Nat.succ (bE E)) 0)
      (tab wt.2.1))
    (selN (Nat.beq wt.1 2) 1
      (selN (andB (Nat.beq wt.1 3) (colOK w C (Nat.div wt.2.1 4096) (Nat.mod wt.2.1 4096))) 2 0))

/-! ## Steps -/

/-- The comparators `(lo, hi)`, `lo < hi < n`, in the order `hi = 1, …, n - 1`, `lo = 0, …, hi - 1`
(the order of the witnesses in Harder's certificate). -/
noncomputable def cmpPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun hi => (List.range hi).map fun lo => (lo, hi)

/-- The successor rule at the comparator `(lo, hi)`: a redundant comparator (no vector of `S` has
`lo` set and `hi` clear, or none has `hi` set and `lo` clear) consumes no witness; otherwise the next
witness must give the image of `S` a bound `≥ b - 1`. Returns the unused witnesses, `none` on failure. -/
noncomputable def succOne (tab : Nat → Nat) (i w b S lo hi : Nat) (ws : List Wit) : Option (List Wit) :=
  Bool.rec (motive := fun _ => Option (List Wit))
    (List.rec (motive := fun _ => Option (List Wit)) none
      (fun wt rest _ => (fun wb => Bool.rec (motive := fun _ => Option (List Wit)) none (some rest)
          (andB (Nat.ble 1 wb) (Nat.ble b wb)))
        (wbound tab i w (cmpB w lo hi S) wt)) ws)
    (some ws)
    (orB (Nat.beq (Nat.land S (mPat w lo hi)) 0) (Nat.beq (Nat.land S (mPat w hi lo)) 0))

/-- The successor rule at all comparators of `ps`, consuming the witnesses in order. -/
noncomputable def succLoop (tab : Nat → Nat) (i w b S : Nat) (ps : List (Nat × Nat)) (ws : List Wit) :
    Option (List Wit) :=
  List.rec (motive := fun _ => List Wit → Option (List Wit)) (fun ws => some ws)
    (fun p _ ih ws => Option.casesOn (motive := fun _ => Option (List Wit))
      (succOne tab i w b S p.1 p.2 ws) none ih) ps ws

/-- The code of the unit vector `e_c` (`pol = 0`) or of its inverse (`pol = 1`). -/
noncomputable def unitCode (w pol c : Nat) : Nat :=
  selN (Nat.beq pol 1) (Nat.sub (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 c)) (Nat.pow 2 c)

/-- The Huffman rule at channel `c`: if `c` is extremal (the code `unitCode w pol c` is in `S`), the
next witness must bound the pruned set; its `2 ^ bound` is added to the sum. `none` on failure. -/
noncomputable def huffOne (tab : Nat → Nat) (i w pol S c : Nat) (st : Nat × List Wit) :
    Option (Nat × List Wit) :=
  Bool.rec (motive := fun _ => Option (Nat × List Wit))
    (some st)
    (List.rec (motive := fun _ => Option (Nat × List Wit)) none
      (fun wt rest _ => (fun wb => Bool.rec (motive := fun _ => Option (Nat × List Wit)) none
          (some (Nat.add st.1 (Nat.pow 2 (Nat.sub wb 1)), rest)) (Nat.ble 1 wb))
        (wbound tab i (Nat.sub w 1) (pruneB w c pol S) wt)) st.2)
    (bitK S (unitCode w pol c))

/-- The Huffman rule at all channels of `cs`, consuming the witnesses in order. -/
noncomputable def hloop (tab : Nat → Nat) (i w pol S : Nat) (cs : List Nat) (st : Nat × List Wit) :
    Option (Nat × List Wit) :=
  List.rec (motive := fun _ => Nat × List Wit → Option (Nat × List Wit)) (fun st => some st)
    (fun c _ ih st => Option.casesOn (motive := fun _ => Option (Nat × List Wit))
      (huffOne tab i w pol S c st) none ih) cs st

/-- The data of a step: `(kind, x, y, witnesses)`; kind `0`/`1` = Huffman with polarity `0`/`1`,
kind `2` = successor step, whose set contains the two codes `x ≠ y` of equal weight. -/
abbrev StepData := Nat × Nat × Nat × List Wit

/-- Call `k` with the width `w` as a literal, so that the masks of width `w` are shared by the
kernel's cache across steps. -/
noncomputable def wsel (w : Nat) (k : Nat → Bool) : Bool :=
  selB (Nat.beq w 9) (k 9) (selB (Nat.beq w 8) (k 8) (selB (Nat.beq w 10) (k 10) (selB (Nat.beq w 7) (k 7)
  (selB (Nat.beq w 11) (k 11) (selB (Nat.beq w 6) (k 6) (selB (Nat.beq w 5) (k 5) (selB (Nat.beq w 4) (k 4)
  (selB (Nat.beq w 3) (k 3) false))))))))

/-- The check of step `i` of width `w` with entry `E` and data `d`. -/
noncomputable def chkW (tab : Nat → Nat) (i w E : Nat) (d : StepData) : Bool :=
  andB (Nat.beq (wE E) w)
    (selB (Nat.beq d.1 2)
      (andB (colOK w (setE E) d.2.1 d.2.2.1)
        (Option.casesOn (motive := fun _ => Bool) (succLoop tab i w (bE E) (setE E) (cmpPairs w) d.2.2.2)
          false (fun _ => true)))
      (andB (Nat.ble d.1 1)
        (Option.casesOn (motive := fun _ => Bool) (hloop tab i w d.1 (setE E) (List.range w) (0, d.2.2.2))
          false (fun r => Nat.blt (Nat.pow 2 (bE E)) (Nat.mul 2 r.1)))))

/-- The check of step `i` with data `d`. -/
noncomputable def chkStep (tab : Nat → Nat) (i : Nat) (d : StepData) : Bool :=
  (fun E => wsel (wE E) (fun w => chkW tab i w E d)) (tab i)

/-! ## Ranges of steps -/

/-- `chkStep` at the steps `base, base + 1, …`, one data record each. -/
noncomputable def chkRange (tab : Nat → Nat) (ds : List StepData) (base : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun d _ ih i => andB (chkStep tab i d) (ih (Nat.succ i))) ds) base

/-- The check of one chunk of steps. -/
noncomputable def chkChunk (tab : Nat → Nat) (base len : Nat) (ds : List StepData) : Bool :=
  andB (Nat.beq ds.length len) (chkRange tab ds base)

/-- Every step in `[lo, hi)` passes `chkStep` with some data. -/
def RangeOK (tab : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ d, chkStep tab i d = true

theorem andB_eq (c d : Bool) : andB c d = (c && d) := by cases c <;> rfl

theorem chkRange_cons (tab : Nat → Nat) (d : StepData) (ds : List StepData) (i : Nat) :
    chkRange tab (d :: ds) i = (chkStep tab i d && chkRange tab ds (i + 1)) := andB_eq _ _

theorem chkRange_sound (tab : Nat → Nat) (ds : List StepData) (base : Nat)
    (h : chkRange tab ds base = true) :
    ∀ t, t < ds.length → ∃ d, chkStep tab (base + t) d = true := by
  induction ds generalizing base with
  | nil => intro t ht; simp at ht
  | cons d ds ih =>
    rw [chkRange_cons, Bool.and_eq_true] at h
    intro t ht
    cases t with
    | zero => exact ⟨d, by simpa using h.1⟩
    | succ t =>
      obtain ⟨d', hd'⟩ := ih (base + 1) h.2 t (by simpa using ht)
      exact ⟨d', by rw [show base + (t + 1) = base + 1 + t by omega]; exact hd'⟩

theorem rangeOK_of_chkChunk {tab : Nat → Nat} {base len : Nat} {ds : List StepData}
    (h : chkChunk tab base len ds = true) : RangeOK tab base (base + len) := by
  unfold chkChunk at h
  rw [andB_eq, Bool.and_eq_true, Nat.beq_eq] at h
  intro i hlo hhi
  obtain ⟨d, hd⟩ := chkRange_sound tab ds base h.2 (i - base) (by omega)
  exact ⟨d, by rw [show base + (i - base) = i by omega] at hd; exact hd⟩

theorem RangeOK.append {tab : Nat → Nat} {lo mid hi : Nat} (h1 : RangeOK tab lo mid)
    (h2 : RangeOK tab mid hi) : RangeOK tab lo hi := by
  intro i hlo hhi
  by_cases hi' : i < mid
  · exact h1 i hlo hi'
  · exact h2 i (by omega) hhi

end S11K

namespace Sorting
abbrev low9_trace_exists.Statement : Prop := ∃ t : Nat → Nat,
  S11K.RangeOK t 0 12349 ∧ S11K.wE (t 12348) = 9 ∧ S11K.bE (t 12348) = 25
abbrev low9_trace_sound.Statement : Prop := ∀ t : Nat → Nat,
  S11K.RangeOK t 0 12349 → S11K.wE (t 12348) = 9 → S11K.bE (t 12348) = 25 → Sorting.low_9.Statement
end Sorting

/-! ## The tree `nine` for `low_9`, designed by dexagon and registered on 2026-12-02

Its statements, as dexagon wrote them, from here to the next such heading or the end of the file. Their definitions are in the modules
`Sorting.NineSemantics`, `Sorting.NineTable`, `Sorting.NineCompute`, which this file imports.
sha256 of the text: a6a6c48b05b28e961191509901a5c021d96e43f8b14938dd330c0e7563038ca9 -/

namespace Sorting.Nine
def Prefix (k : Nat) := ∀ i, i < k → rowClaim (table i)
end Sorting.Nine
abbrev Sorting.nine_head.Statement := Sorting.Nine.Prefix 12354
abbrev Sorting.nine_tail5.Statement := Sorting.Nine.Prefix 12354 → Sorting.low_9.Statement

abbrev Sorting.nine_witness_sound.Statement := ∀ i, i<12359 → ∀ p, Sorting.Nine.Compute.one i p=true → Sorting.Nine.Prefix i → Sorting.Nine.rowClaim (Sorting.Nine.table i)
abbrev Sorting.nine_root_bridge.Statement := Sorting.Nine.rowClaim (Sorting.Nine.table 12358) → Sorting.low_9.Statement
abbrev Sorting.nine_w0_12354.Statement := Sorting.Nine.Compute.HasRows 0 12354
abbrev Sorting.nine_w0_2950.Statement := Sorting.Nine.Compute.HasRows 0 2950
abbrev Sorting.nine_w0_1166.Statement := Sorting.Nine.Compute.HasRows 0 1166
abbrev Sorting.nine_w1166_2081.Statement := Sorting.Nine.Compute.HasRows 1166 2081
abbrev Sorting.nine_w2081_2950.Statement := Sorting.Nine.Compute.HasRows 2081 2950
abbrev Sorting.nine_w2950_5240.Statement := Sorting.Nine.Compute.HasRows 2950 5240
abbrev Sorting.nine_w2950_3771.Statement := Sorting.Nine.Compute.HasRows 2950 3771
abbrev Sorting.nine_w3771_4495.Statement := Sorting.Nine.Compute.HasRows 3771 4495
abbrev Sorting.nine_w4495_5240.Statement := Sorting.Nine.Compute.HasRows 4495 5240
abbrev Sorting.nine_w5240_7528.Statement := Sorting.Nine.Compute.HasRows 5240 7528
abbrev Sorting.nine_w5240_6000.Statement := Sorting.Nine.Compute.HasRows 5240 6000
abbrev Sorting.nine_w6000_6564.Statement := Sorting.Nine.Compute.HasRows 6000 6564
abbrev Sorting.nine_w6564_7057.Statement := Sorting.Nine.Compute.HasRows 6564 7057
abbrev Sorting.nine_w7057_7528.Statement := Sorting.Nine.Compute.HasRows 7057 7528
abbrev Sorting.nine_w7528_8803.Statement := Sorting.Nine.Compute.HasRows 7528 8803
abbrev Sorting.nine_w7528_7911.Statement := Sorting.Nine.Compute.HasRows 7528 7911
abbrev Sorting.nine_w7911_8334.Statement := Sorting.Nine.Compute.HasRows 7911 8334
abbrev Sorting.nine_w8334_8803.Statement := Sorting.Nine.Compute.HasRows 8334 8803
abbrev Sorting.nine_w8803_10000.Statement := Sorting.Nine.Compute.HasRows 8803 10000
abbrev Sorting.nine_w8803_9215.Statement := Sorting.Nine.Compute.HasRows 8803 9215
abbrev Sorting.nine_w9215_9627.Statement := Sorting.Nine.Compute.HasRows 9215 9627
abbrev Sorting.nine_w9627_10000.Statement := Sorting.Nine.Compute.HasRows 9627 10000
abbrev Sorting.nine_w10000_11026.Statement := Sorting.Nine.Compute.HasRows 10000 11026
abbrev Sorting.nine_w10000_10267.Statement := Sorting.Nine.Compute.HasRows 10000 10267
abbrev Sorting.nine_w10267_10533.Statement := Sorting.Nine.Compute.HasRows 10267 10533
abbrev Sorting.nine_w10533_10790.Statement := Sorting.Nine.Compute.HasRows 10533 10790
abbrev Sorting.nine_w10790_11026.Statement := Sorting.Nine.Compute.HasRows 10790 11026
abbrev Sorting.nine_w11026_11747.Statement := Sorting.Nine.Compute.HasRows 11026 11747
abbrev Sorting.nine_w11026_11264.Statement := Sorting.Nine.Compute.HasRows 11026 11264
abbrev Sorting.nine_w11264_11499.Statement := Sorting.Nine.Compute.HasRows 11264 11499
abbrev Sorting.nine_w11499_11747.Statement := Sorting.Nine.Compute.HasRows 11499 11747
abbrev Sorting.nine_w11747_12354.Statement := Sorting.Nine.Compute.HasRows 11747 12354
abbrev Sorting.nine_w11747_12000.Statement := Sorting.Nine.Compute.HasRows 11747 12000
abbrev Sorting.nine_w12000_12174.Statement := Sorting.Nine.Compute.HasRows 12000 12174
abbrev Sorting.nine_w12174_12287.Statement := Sorting.Nine.Compute.HasRows 12174 12287
abbrev Sorting.nine_w12287_12354.Statement := Sorting.Nine.Compute.HasRows 12287 12354
abbrev Sorting.nine_w12354_12359.Statement := Sorting.Nine.Compute.HasRows 12354 12359
