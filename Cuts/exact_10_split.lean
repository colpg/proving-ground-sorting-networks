import Sorting.Statements
open Sorting

theorem Sorting.exact_10_split (h1 : Sorting.up_10.Statement) (h2 : Sorting.low_10.Statement) :
    Sorting.exact_10.Statement :=
  ⟨h1, h2⟩
