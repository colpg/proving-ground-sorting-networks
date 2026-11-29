import Cuts.exact_5_split
import Proofs.up_5
import Proofs.low_5
-- The closing proof of cut exact_5_split: written from names, and judged like any other answer.

theorem Sorting.exact_5 : Sorting.exact_5.Statement := Sorting.exact_5_split Sorting.up_5 Sorting.low_5
