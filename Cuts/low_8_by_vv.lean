import Sorting.Statements
open Sorting

theorem Sorting.low_8_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_7.Statement) :
    Sorting.low_8.Statement :=
  fun h => h2 (h1 7 15 h)
