import Sorting.Statements
open Sorting

-- The network is the one for 3 values in B. Dobbelaere's SorterHunter collection
-- (https://github.com/bertdobbelaere/SorterHunter, commit 3d8b3454bad1, MIT licence).
theorem Sorting.up_3 : Sorting.up_3.Statement := by
  refine ⟨[(0, 2), (0, 1), (1, 2)], by decide, by decide, ?_⟩
  intro v hv
  match v, hv with
  | [a, b, c], _ =>
    simp only [run, step, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil]
    simp
    omega
