import Sorting.Statements
open Sorting

theorem Sorting.exact_9_split (h1 : Sorting.up_9.Statement) (h2 : Sorting.low_9.Statement) :
    Sorting.exact_9.Statement :=
  ⟨h1, h2⟩
