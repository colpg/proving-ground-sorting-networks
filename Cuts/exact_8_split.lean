import Sorting.Statements
open Sorting

theorem Sorting.exact_8_split (h1 : Sorting.up_8.Statement) (h2 : Sorting.low_8.Statement) :
    Sorting.exact_8.Statement :=
  ⟨h1, h2⟩
