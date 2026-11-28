import Sorting.Statements
open Sorting

theorem Sorting.exact_2_split (h1 : Sorting.up_2.Statement) (h2 : Sorting.low_2.Statement) :
    Sorting.exact_2.Statement :=
  ⟨h1, h2⟩
