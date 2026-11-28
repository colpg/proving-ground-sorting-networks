import Sorting.Statements
open Sorting

theorem Sorting.s13_ge_43_by_vv (h1 : Sorting.vv.Statement) (h2 : Sorting.low_12.Statement) :
    Sorting.s13_ge_43.Statement :=
  fun h => h2 (h1 12 38 h)
