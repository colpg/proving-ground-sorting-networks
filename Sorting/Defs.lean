/-!
# Sorting networks: the definitions every statement of this goal rests on

Plain Lean 4, no dependency.
-/

namespace Sorting

/-- One comparator, `(i, j)`: it looks at the values on wires `i` and `j`, puts the smaller on wire
`i` and the larger on wire `j`. Wires are counted from 0. -/
abbrev Comparator := Nat × Nat

/-- A network is a list of comparators, applied in the order written. -/
abbrev Network := List Comparator

/-- Apply one comparator to the values on the wires. A comparator that names a wire which does not
exist does nothing. -/
def step (c : Comparator) (v : List Nat) : List Nat :=
  if c.1 < v.length ∧ c.2 < v.length then
    (v.set c.1 (min (v.getD c.1 0) (v.getD c.2 0))).set c.2 (max (v.getD c.1 0) (v.getD c.2 0))
  else v

/-- Run a network on the values `v`: wire `i` starts with the `i`-th entry of `v`. -/
def run (net : Network) (v : List Nat) : List Nat := net.foldl (fun v c => step c v) v

/-- `net` sorts every list of `n` natural numbers: afterwards the values never decrease from wire 0
upward. -/
def Sorts (n : Nat) (net : Network) : Prop :=
  ∀ v : List Nat, v.length = n → (run net v).Pairwise (· ≤ ·)

/-- Some network of at most `s` comparators sorts `n` values. Every comparator is in standard form:
it names two wires of the network, the lower-numbered first, so the smaller value always goes to the
lower-numbered wire. -/
def HasSorter (n s : Nat) : Prop :=
  ∃ net : Network, net.length ≤ s ∧ (∀ c ∈ net, c.1 < c.2 ∧ c.2 < n) ∧ Sorts n net

/-- The least `k` with `m ≤ 2 ^ k`: the base-two logarithm of `m`, rounded up. -/
def clog2 (m : Nat) : Nat := ((List.range m).find? fun k => decide (m ≤ 2 ^ k)).getD 0

/-! ## A test the kernel can run quickly

`fastSorts n net` runs the network once on all `2 ^ n` inputs of zeros and ones together. Wire `i`
holds one natural number whose bit `k` is the value on wire `i` when the input is the binary
expansion of `k`. "Smaller" is then bitwise "and", and "larger" is bitwise "or". This is a
definition only: that it implies `Sorts` is a problem of this goal, not a fact assumed here. -/

/-- The inputs: bit `k` of entry `i` is bit `i` of `k`, for `k` below `2 ^ n`. -/
def tables : Nat → List Nat
  | 0 => []
  | n + 1 => (tables n).map (fun w => w ||| (w <<< 2 ^ n)) ++ [(2 ^ 2 ^ n - 1) <<< 2 ^ n]

/-- One comparator on all inputs at once. -/
def stepBits (c : Comparator) (w : List Nat) : List Nat :=
  if c.1 < w.length ∧ c.2 < w.length then
    (w.set c.1 (w.getD c.1 0 &&& w.getD c.2 0)).set c.2 (w.getD c.1 0 ||| w.getD c.2 0)
  else w

/-- On every input, each wire is at most the next: wherever a wire holds a one, so does the next. -/
def sortedBits : List Nat → Bool
  | a :: b :: rest => (a &&& b == a) && sortedBits (b :: rest)
  | _ => true

/-- The whole test. -/
def fastSorts (n : Nat) (net : Network) : Bool :=
  sortedBits (net.foldl (fun w c => stepBits c w) (tables n))

-- The conventions above, each checked.
example : run [(0, 1)] [5, 3] = [3, 5] := by decide
example : run [(0, 1)] [3, 5] = [3, 5] := by decide
-- A comparator written the other way round puts the larger value on the lower wire.
example : run [(1, 0)] [3, 5] = [5, 3] := by decide
-- A comparator that names a missing wire does nothing.
example : run [(0, 2)] [5, 3] = [5, 3] := by decide
example : run [(0, 1), (1, 2), (0, 1)] [3, 2, 1] = [1, 2, 3] := by decide
example : clog2 1 = 0 ∧ clog2 2 = 1 ∧ clog2 3 = 2 ∧ clog2 4 = 2 ∧ clog2 5 = 3 ∧ clog2 8 = 3 ∧ clog2 9 = 4 ∧ clog2 13 = 4 := by decide
example : tables 2 = [0b1010, 0b1100] := by decide
example : fastSorts 3 [(0, 1), (1, 2), (0, 1)] = true := by decide
example : fastSorts 3 [(0, 1), (1, 2)] = false := by decide

end Sorting
