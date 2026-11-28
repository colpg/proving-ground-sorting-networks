import Sorting.Statements
open Sorting

theorem Sorting.exact_11_split (h1 : Sorting.up_11.Statement) (h2 : Sorting.low_11.Statement) :
    Sorting.exact_11.Statement :=
  ⟨h1, h2⟩
