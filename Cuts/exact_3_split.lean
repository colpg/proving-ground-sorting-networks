import Sorting.Statements
open Sorting

theorem Sorting.exact_3_split (h1 : Sorting.up_3.Statement) (h2 : Sorting.low_3.Statement) :
    Sorting.exact_3.Statement :=
  ⟨h1, h2⟩
