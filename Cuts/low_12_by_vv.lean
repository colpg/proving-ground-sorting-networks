import Sorting.Statements
open Sorting

theorem Sorting.low_12_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_11.Statement) :
    Sorting.low_12.Statement :=
  fun h => h2 (h1 11 34 h)
