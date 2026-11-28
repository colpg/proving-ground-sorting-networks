import Sorting.Statements
open Sorting

theorem Sorting.exact_6_split (h1 : Sorting.up_6.Statement) (h2 : Sorting.low_6.Statement) :
    Sorting.exact_6.Statement :=
  ⟨h1, h2⟩
