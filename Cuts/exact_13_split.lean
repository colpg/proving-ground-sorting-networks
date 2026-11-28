import Sorting.Statements
open Sorting

theorem Sorting.exact_13_split (h1 : Sorting.up_13.Statement) (h2 : Sorting.s13_ge_45.Statement) :
    Sorting.exact_13.Statement :=
  ⟨h1, h2⟩
