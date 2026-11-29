import Sorting.Statements
import Proofs.bits_sound

/- Wiring from Bert Dobbelaere's SorterHunter collection (a known network, not a new record).
   Source: https://github.com/bertdobbelaere/SorterHunter/blob/3d8b3454bad15062f4b0030052f12d6550f8d89d/Networks/Sorters/Sort_6_12_5.json
   The following notice applies to the wiring data:

MIT License

Copyright (c) 2017 bertdobbelaere

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
open Sorting

theorem Sorting.up_6 : Sorting.up_6.Statement := by
  let cs : Network := [(0, 5), (1, 3), (2, 4), (1, 2), (3, 4), (0, 3), (2, 5), (0, 1), (2, 3), (4, 5), (1, 2), (3, 4)]
  refine ⟨cs, by decide, ?_, bits_sound 6 cs (by decide +kernel)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 6)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)
