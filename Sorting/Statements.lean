import Sorting.Defs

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
