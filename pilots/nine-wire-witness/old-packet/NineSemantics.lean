import Sorting.Defs

/-! Proof-free vocabulary for splitting one nine-wire lower-bound certificate.
    A row is a lower bound on a domain of binary inputs, not an assertion that
    the row is true. The fixed table lives in separate data-only modules. -/
namespace Sorting.Nine
structure Row where
  wires : Nat
  bound : Nat
  bitmap : Nat
def applyGate (c : Comparator) (f : Nat → Nat) : Nat → Nat :=
  fun w => if w = c.1 then min (f c.1) (f c.2) else if w = c.2 then max (f c.1) (f c.2) else f w
def runWires (net : Network) (f : Nat → Nat) : Nat → Nat :=
  net.foldl (fun f c => applyGate c f) f
def input (n x : Nat) := (List.range n).map (fun i => x / 2^i % 2)
def domain (r : Row) (f : Nat → Nat) : Prop :=
  ∃ x, x < 2^r.wires ∧ r.bitmap.testBit x = true ∧ f = (fun i => (input r.wires x).getD i 0)
def rowClaim (r : Row) : Prop :=
  ∀ net : Network, (∀ g ∈ net, g.1 < g.2 ∧ g.2 < r.wires) →
    (∀ f, domain r f → ∀ g, domain r g →
      (∀ i, runWires net f i ≤ runWires net g i) ∨ (∀ i, runWires net g i ≤ runWires net f i)) →
    r.bound ≤ net.length
end Sorting.Nine
