import Sorting.Statements
open Sorting

theorem Sorting.low_10_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_9.Statement) :
    Sorting.low_10.Statement :=
  fun h => h2 (h1 9 24 h)
