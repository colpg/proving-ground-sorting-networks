import Sorting.Statements
open Sorting

theorem Sorting.low_6_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_5.Statement) :
    Sorting.low_6.Statement :=
  fun h => h2 (h1 5 8 h)
