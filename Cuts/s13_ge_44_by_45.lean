import Sorting.Statements
open Sorting

theorem Sorting.s13_ge_44_by_45 (h1 : Sorting.s13_ge_45.Statement) :
    Sorting.s13_ge_44.Statement :=
  fun ⟨net, hl, hr, hs⟩ => h1 ⟨net, Nat.le_trans hl (by decide), hr, hs⟩
