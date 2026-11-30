import Sorting.Statements

/- A portable ingredient for the nine-wire Huffman rule. This is not low_9.
   A possible origin of the largest selected input carries one unit initially.
   After d gates an origin carries 2^(d - number of gates on its path).
   A gate touching its path preserves that weight and sends the origin to the
   high output; every untouched path doubles its weight. The mass at each wire
   can at most double in one step, including when two groups coalesce. -/
namespace SortingCapacityPilot
abbrev Origin := Nat × Nat
def advance (g : Sorting.Comparator) (o : Origin) : Origin :=
  if o.1=g.1 ∨ o.1=g.2 then (g.2,o.2) else (o.1,2*o.2)
def mass : List Origin → Nat → Nat
  | [],_ => 0
  | (w,v)::os,j => (if w=j then v else 0) + mass os j
def after (net : Sorting.Network) (os : List Origin) :=
  net.foldl (fun acc g => acc.map (advance g)) os
theorem gate_mass (a b j : Nat) (ne : a≠b) (os : List Origin) :
    mass (os.map (advance (a,b))) j =
      if j=b then mass os a + mass os b else if j=a then 0 else 2*mass os j := by
  induction os with
  | nil => simp [mass]
  | cons o os ih =>
    rcases o with ⟨w,v⟩
    simp only [List.map_cons]
    by_cases ja : j=a <;> by_cases jb : j=b <;> by_cases wa : w=a <;> by_cases wb : w=b <;>
      by_cases wj : w=j <;> simp_all [advance,mass,Nat.mul_add] <;> omega
theorem congestion (net : Sorting.Network) (hg : ∀ g∈net,g.1≠g.2) (os : List Origin)
    (C : Nat) (initial : ∀ j,mass os j≤C) : ∀ j,mass (after net os) j ≤ (2^net.length)*C := by
  induction net generalizing os C with
  | nil => simpa [after] using initial
  | cons g gs ih =>
    have one : ∀ j,mass (os.map (advance g)) j≤2*C := by
      intro j
      rw [gate_mass g.1 g.2 j (hg g (List.mem_cons_self ..))]
      split
      · have := initial g.1;have := initial g.2;omega
      · split
        · omega
        · exact Nat.mul_le_mul_left 2 (initial j)
    have tail := ih (fun q hq => hg q (List.mem_cons_of_mem g hq)) _ _ one
    intro j
    simpa only [after,List.foldl_cons,List.length_cons,Nat.pow_succ,Nat.mul_assoc] using tail j

-- A three-origin example: the front and middle origins each pass through two
-- gates; the last passes through one. The final mass 1+1+2 reaches the bound.
example : mass (after [(0,1),(1,2)] [(0,1),(1,1),(2,1)]) 2 = 4 := by decide +kernel
example : mass (after [(0,1),(1,2)] [(0,1),(1,1),(2,1)]) 2 ≠ 5 := by decide +kernel

-- The second field counts precisely the gates that do NOT touch this origin
-- of an extremal value. Such gates remain after pruning that path.
def path : Sorting.Network → Nat → Nat × Nat
  | [],w => (w,0)
  | g::gs,w =>
    if w=g.1 ∨ w=g.2 then path gs g.2
    else let z:=path gs w; (z.1,z.2+1)
def route (net : Sorting.Network) (o : Origin) : Origin :=
  let z:=path net o.1; (z.1,2^z.2*o.2)
theorem routed (net : Sorting.Network) (os : List Origin) : after net os = os.map (route net) := by
  induction net generalizing os with
  | nil =>
    have e : route [] = id := by funext o;rcases o with ⟨w,v⟩;simp [route,path]
    simp [after,e]
  | cons g gs ih =>
    change after gs (os.map (advance g)) = _
    rw [ih,List.map_map]
    apply List.map_congr_left
    intro o _;rcases o with ⟨w,v⟩
    by_cases hit : w=g.1 ∨ w=g.2 <;> simp [Function.comp_def,advance,route,path,hit,Nat.pow_succ,Nat.mul_assoc]
private theorem unitMass (s : List Nat) (h : s.Nodup) (w : Nat) :
    mass (s.map (fun i => (i,1))) w = if w∈s then 1 else 0 := by
  induction s with
  | nil => simp [mass]
  | cons i s ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp h
    by_cases e : i=w
    · subst w;simp [mass,ih tail,notmem]
    · simp [mass,ih tail,e,Ne.symm e]
private theorem ending (net : Sorting.Network) (s : List Nat) (w : Nat)
    (fin : ∀ i∈s,(path net i).1=w) :
    mass (after net (s.map (fun i => (i,1)))) w = (s.map (fun i => 2^(path net i).2)).sum := by
  rw [routed,List.map_map]
  induction s with
  | nil => rfl
  | cons i s ih =>
    have eq:=fin i (List.mem_cons_self ..)
    have rest:=ih (fun j hj => fin j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons,Function.comp_apply,route,mass,eq,ite_true,Nat.mul_one,List.sum_cons] using
      congrArg (fun t => 2^(path net i).2+t) rest
theorem extremal_capacity (net : Sorting.Network) (hg : ∀ g∈net,g.1≠g.2) (s : List Nat) (hs : s.Nodup)
    (w : Nat) (fin : ∀ i∈s,(path net i).1=w) :
    (s.map (fun i => 2^(path net i).2)).sum ≤ 2^net.length := by
  have h:=congestion net hg (s.map (fun i => (i,1))) 1
    (fun j => by rw [unitMass s hs];split <;> decide) w
  simpa only [ending net s w fin,Nat.mul_one] using h
end SortingCapacityPilot
