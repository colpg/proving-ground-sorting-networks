import Sorting.Statements
open Sorting

theorem Sorting.exact_7_split (h1 : Sorting.up_7.Statement) (h2 : Sorting.low_7.Statement) :
    Sorting.exact_7.Statement :=
  ⟨h1, h2⟩
