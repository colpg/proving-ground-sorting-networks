import Sorting.Statements
open Sorting

theorem Sorting.exact_4_split (h1 : Sorting.up_4.Statement) (h2 : Sorting.low_4.Statement) :
    Sorting.exact_4.Statement :=
  ⟨h1, h2⟩
