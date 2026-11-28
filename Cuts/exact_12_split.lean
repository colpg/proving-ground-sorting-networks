import Sorting.Statements
open Sorting

theorem Sorting.exact_12_split (h1 : Sorting.up_12.Statement) (h2 : Sorting.low_12.Statement) :
    Sorting.exact_12.Statement :=
  ⟨h1, h2⟩
