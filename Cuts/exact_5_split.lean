import Sorting.Statements
open Sorting

theorem Sorting.exact_5_split (h1 : Sorting.up_5.Statement) (h2 : Sorting.low_5.Statement) :
    Sorting.exact_5.Statement :=
  ⟨h1, h2⟩
