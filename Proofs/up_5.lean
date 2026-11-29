import Sorting.Statements
import Proofs.bits_sound

open Sorting

-- Batcher's odd-even mergesort wiring, with comparators on padded high wires omitted.
-- The witness below is verified on its own: the proof does not assume the generator is correct.
theorem Sorting.up_5 : Sorting.up_5.Statement := by
  let cs : Network := [(0,1), (2,3), (0,2), (1,3), (1,2), (0,4), (2,4), (1,2), (3,4)]
  refine ⟨cs, by decide, ?_, bits_sound 5 cs (by decide)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 5)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)
