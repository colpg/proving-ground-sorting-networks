import Sorting.Statements
open Sorting

theorem Sorting.low_4_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_3.Statement) :
    Sorting.low_4.Statement :=
  fun h => h2 (h1 3 2 h)
