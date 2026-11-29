import Sorting.Statements
import Proofs.bits_sound

/- Wiring from Bert Dobbelaere's SorterHunter collection (a known network, not a new record).
   Source: https://github.com/bertdobbelaere/SorterHunter/blob/3d8b3454bad15062f4b0030052f12d6550f8d89d/Networks/Sorters/Sort_14_51_10.json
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

theorem Sorting.up_14 : Sorting.up_14.Statement := by
  let cs : Network := [(0,1), (2,3), (4,5), (6,7), (8,9), (10,11), (12,13), (0,2), (1,3), (4,8), (5,9), (10,12), (11,13), (0,4), (1,2), (3,7), (5,8), (6,10), (9,13), (11,12), (0,6), (1,5), (3,9), (4,10), (7,13), (8,12), (2,10), (3,11), (4,6), (7,9), (1,3), (2,8), (5,11), (6,7), (10,12), (1,4), (2,6), (3,5), (7,11), (8,10), (9,12), (2,4), (3,6), (5,8), (7,10), (9,11), (3,4), (5,6), (7,8), (9,10), (6,7)]
  refine ⟨cs, by decide, ?_, bits_sound 14 cs (by decide +kernel)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 14)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)
