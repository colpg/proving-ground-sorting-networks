import Sorting.Statements
import Proofs.bits_sound

/- Wiring from Bert Dobbelaere's SorterHunter collection (a known network, not a new record).
   Source: https://github.com/bertdobbelaere/SorterHunter/blob/3d8b3454bad15062f4b0030052f12d6550f8d89d/Networks/Sorters/Sort_16_60_10.json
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

theorem Sorting.up_16 : Sorting.up_16.Statement := by
  let cs : Network := [(0,13), (1,12), (2,15), (3,14), (4,8), (5,6), (7,11), (9,10), (0,5), (1,7), (2,9), (3,4), (6,13), (8,14), (10,15), (11,12), (0,1), (2,3), (4,5), (6,8), (7,9), (10,11), (12,13), (14,15), (0,2), (1,3), (4,10), (5,11), (6,7), (8,9), (12,14), (13,15), (1,2), (3,12), (4,6), (5,7), (8,10), (9,11), (13,14), (1,4), (2,6), (5,8), (7,10), (9,13), (11,14), (2,4), (3,6), (9,12), (11,13), (3,5), (6,8), (7,9), (10,12), (3,4), (5,6), (7,8), (9,10), (11,12), (6,7), (8,9)]
  refine ⟨cs, by decide, ?_, bits_sound 16 cs (by decide +kernel)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 16)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)
