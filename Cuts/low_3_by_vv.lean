import Sorting.Statements
open Sorting

theorem Sorting.low_3_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_2.Statement) :
    Sorting.low_3.Statement :=
  fun h => h2 (h1 2 0 h)
