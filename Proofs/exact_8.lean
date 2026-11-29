import Sorting.Statements
-- The Colony Proving Ground, copyright 2026 The Colony, Apache-2.0.
-- Source proofs by Reticuli (zero-one, bit checker and Van Voorhis) and Dexagon (seven wires).
-- The seven-wire certificate uses length-prefixed hexadecimal blocks. Its verifier is unchanged.

/-!
The zero-one principle, by the threshold argument.

A monotone map applied to every wire commutes with each comparator, and so with the whole network.
If two outputs come out in the wrong order, the map that sends every value at least the larger of
them to 1 and every other value to 0 sends the input to a list of zeros and ones whose output is
also in the wrong order at the same two wires.
-/

namespace Sorting.ZeroOneProof
open Sorting

theorem getD_map_of_lt (f : Nat → Nat) (v : List Nat) (i : Nat) (h : i < v.length) :
    (v.map f).getD i 0 = f (v.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem min_of_mono (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) :
    min (f a) (f b) = f (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h, Nat.min_eq_left (hf a b h)]
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.min_eq_right h', Nat.min_eq_right (hf b a h')]

theorem max_of_mono (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) :
    max (f a) (f b) = f (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (hf a b h)]
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.max_eq_left h', Nat.max_eq_left (hf b a h')]

theorem step_map (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (c : Comparator) (v : List Nat) :
    step c (v.map f) = (step c v).map f := by
  unfold step
  simp only [List.length_map]
  split
  · rename_i h
    rw [getD_map_of_lt f v c.1 h.1, getD_map_of_lt f v c.2 h.2, min_of_mono f hf, max_of_mono f hf,
      ← List.map_set, ← List.map_set]
  · rfl

theorem run_map (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (net : Network) :
    ∀ v : List Nat, run net (v.map f) = (run net v).map f := by
  induction net with
  | nil => intro v; rfl
  | cons c net ih =>
    intro v
    show run net (step c (v.map f)) = (run net (step c v)).map f
    rw [step_map f hf, ih]

end Sorting.ZeroOneProof

open Sorting Sorting.ZeroOneProof in
theorem Sorting.zero_one : Sorting.zero_one.Statement := by
  intro n net h v hv
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  refine Nat.not_lt.mp ?_
  intro hlt
  let a := (run net v)[i]
  let f : Nat → Nat := fun x => if a ≤ x then 1 else 0
  have hf : ∀ x y, x ≤ y → f x ≤ f y := by
    intro x y hxy
    simp only [f]
    split <;> split <;> omega
  have h01 := h (v.map f) (by simp [hv]) (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    simp only [f]
    split <;> omega)
  rw [run_map f hf, List.pairwise_iff_getElem] at h01
  have hi' : i < ((run net v).map f).length := by simp [hi]
  have hj' : j < ((run net v).map f).length := by simp [hj]
  have hle := h01 i j hi' hj' hij
  simp only [List.getElem_map] at hle
  have h1 : f (run net v)[i] = 1 := by simp [f, a]
  have h0 : f (run net v)[j] = 0 := by
    simp only [f]
    split
    · rename_i hge; exact absurd hge (Nat.not_le.mpr hlt)
    · rfl
  omega

open Sorting

private def digit (k w : Nat) := (w.testBit k).toNat

private theorem noHigh (n : Nat) : ∀ w ∈ tables n, ∀ k, 2^n ≤ k → w.testBit k = false := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    intro w hw k hk
    rw [Nat.pow_succ] at hk
    simp only [tables, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨a, ha, rfl⟩ | rfl
    · simp [Nat.testBit_or, Nat.testBit_shiftLeft, ih a ha k (by omega),
        ih a ha (k-2^n) (by omega)]
    · simp [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show ¬k-2^n < 2^n by omega]

private theorem columns (xs : List Nat) (binary : ∀ x ∈ xs, x ≤ 1) :
    ∃ k < 2^xs.length, (tables xs.length).map (digit k) = xs.reverse := by
  induction xs with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons x xs ih =>
    obtain ⟨k,hk,hr⟩ := ih (fun x h => binary x (List.mem_cons_of_mem _ h))
    let m := 2^xs.length
    have hk' : k < m := hk
    have hx := binary x (List.mem_cons_self ..)
    rcases (show x=0 ∨ x=1 by omega) with rfl | rfl
    · refine ⟨k, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      simp only [List.length_cons, tables, List.map_append, List.map_map, List.map_cons, List.map_nil, List.reverse_cons]
      rw [← hr]
      congr 1
      · apply List.map_congr_left
        intro a _
        simp [digit, Nat.testBit_shiftLeft, Nat.not_le.mpr hk]
      · simp [digit, Nat.testBit_shiftLeft, Nat.not_le.mpr hk]
    · refine ⟨m+k, by simp only [List.length_cons,Nat.pow_succ]; dsimp [m]; omega, ?_⟩
      simp only [List.length_cons, tables, List.map_append, List.map_map, List.map_cons, List.map_nil, List.reverse_cons]
      rw [← hr]
      congr 1
      · apply List.map_congr_left
        intro a ha
        have hz := noHigh xs.length a ha (m+k) (by dsimp [m]; omega)
        simp [digit, m, hz, Nat.testBit_shiftLeft]
      · simp [digit, m, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hk]

private theorem stepColumn (k : Nat) (c : Comparator) (ws : List Nat) :
    (stepBits c ws).map (digit k) = step c (ws.map (digit k)) := by
  have read (i : Nat) (hi : i < ws.length) :
      (ws.map (digit k)).getD i 0 = digit k (ws.getD i 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have lo (x y : Nat) : digit k (x &&& y) = min (digit k x) (digit k y) := by
    simp only [digit, Nat.testBit_and]; cases x.testBit k <;> cases y.testBit k <;> rfl
  have hi (x y : Nat) : digit k (x ||| y) = max (digit k x) (digit k y) := by
    simp only [digit, Nat.testBit_or]; cases x.testBit k <;> cases y.testBit k <;> rfl
  by_cases h : c.1 < ws.length ∧ c.2 < ws.length
  · simp only [stepBits, step, List.length_map, ite_eq_left h, List.map_set, read _ h.1, read _ h.2, lo, hi]
  · simp [stepBits, step, h]

private theorem runColumn (k : Nat) (net : Network) (ws : List Nat) :
    (net.foldl (fun w c => stepBits c w) ws).map (digit k) = run net (ws.map (digit k)) := by
  induction net generalizing ws with
  | nil => rfl
  | cons c net ih => exact (ih (stepBits c ws)).trans (congrArg (run net) (stepColumn k c ws))

private theorem sortedColumn (k : Nat) (ws : List Nat) :
    sortedBits ws = true → (ws.map (digit k)).Pairwise (· ≤ ·) := by
  match ws with
  | [] => simp
  | [a] => simp
  | a :: b :: bs =>
    intro h
    obtain ⟨hab, ht⟩ := Bool.and_eq_true_iff.mp h
    have heq : a &&& b = a := eq_of_beq hab
    have hb := congrArg (fun w : Nat => w.testBit k) heq
    have hle : digit k a ≤ digit k b := by
      simp only [Nat.testBit_and] at hb
      cases ha : a.testBit k <;> cases hbb : b.testBit k <;> simp_all [digit]
    have tail := sortedColumn k (b::bs) ht
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hle
    · exact Nat.le_trans hle ((List.pairwise_cons.mp tail).1 y hy)

theorem Sorting.bits_sound : Sorting.bits_sound.Statement := by
  intro n net h
  apply zero_one n net
  intro v hv hbin
  obtain ⟨k, _, heq⟩ := columns v.reverse (by simpa using hbin)
  simp only [List.length_reverse, List.reverse_reverse, hv] at heq
  have hs := sortedColumn k _ h
  rw [runColumn, heq] at hs
  exact hs

-- Dexagon: independent generate-and-prune certificate for the classical Floyd-Knuth lower bound.
-- An output set is a 128-bit mask. Every gate carries a checked inclusion witness modulo
-- permutation of channels and complementation of all bits. There is no trust in search, packing,
-- or minimum-set selection. At depth fifteen each remaining mask contains incomparable rows.
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Seven-wire certificate semantics. These are local lemmas, not the requested
-- theorem until the reflected frontier and its end-to-end bridge are joined.
namespace SevenLocal
abbrev W := Fin 7
abbrev Row := W → Bool
abbrev Region := Row → Prop
abbrev Gate := W × W
def cmp (x y : Row) := (∀ i, x i = true → y i = true) ∨ (∀ i, y i = true → x i = true)
def chain (s : Region) := ∀ x, s x → ∀ y, s y → cmp x y
def im (f : Row → Row) (s : Region) : Region := fun y => ∃ x, s x ∧ f x = y
def op (g : Gate) (x : Row) : Row := fun i =>
  if i = g.1 then x g.1 && x g.2 else if i = g.2 then x g.1 || x g.2 else x i

inductive Possible : Nat → Region → Prop where
  | done {s} : chain s → Possible 0 s
  | step {k s} (g : Gate) : Possible k (im (op g) s) → Possible (k+1) s

theorem smaller {k s} (h : Possible k s) : ∀ t, (∀ x, t x → s x) → Possible k t := by
  induction h with
  | done h => exact fun _ sub => .done (fun x hx y hy => h x (sub x hx) y (sub y hy))
  | step g _ ih =>
    intro t sub
    apply Possible.step g
    apply ih
    rintro z ⟨x,hx,rfl⟩
    exact ⟨x,sub x hx,rfl⟩

theorem map_possible (f : Row → Row) (ord : ∀ x y, cmp x y → cmp (f x) (f y))
    (comm : ∀ g, ∃ d, ∀ x, op d (f x) = f (op g x)) {k s} (h : Possible k s) :
    Possible k (im f s) := by
  induction h with
  | done h =>
    apply Possible.done
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ord x y (h x hx y hy)
  | step g _ ih =>
    obtain ⟨d,hd⟩ := comm g
    apply Possible.step d
    apply smaller ih
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨op g x,⟨x,hx,rfl⟩,(hd x).symm⟩

def tr (a b i : W) : W := if i=a then b else if i=b then a else i
theorem tr_invol (a b i : W) : tr a b (tr a b i) = i := by
  by_cases h : i=a
  · subst i; by_cases h : a=b <;> simp_all [tr]
  · by_cases h' : i=b <;> simp_all [tr]
theorem tr_iff (a b i j : W) : (i=tr a b j) ↔ (tr a b i=j) :=
  ⟨fun eq => by rw [eq,tr_invol],fun eq => by rw [← eq,tr_invol]⟩
def rel (a b : W) (x : Row) : Row := fun i => x (tr a b i)
theorem rel_possible (a b : W) {k s} (h : Possible k s) : Possible k (im (rel a b) s) := by
  apply map_possible _ _ _ h
  · intro x y hx
    rcases hx with h|h
    · exact Or.inl (fun i => h (tr a b i))
    · exact Or.inr (fun i => h (tr a b i))
  · intro g
    refine ⟨(tr a b g.1,tr a b g.2),fun x => ?_⟩
    funext i
    simp only [op,rel,tr_iff,tr_invol]

def inv (x : Row) : Row := fun i => !(x i)
theorem inv_possible {k s} (h : Possible k s) : Possible k (im inv s) := by
  apply map_possible _ _ _ h
  · intro x y h
    have flip : ∀ (a b : Bool), (a=true → b=true) → ((!b)=true → (!a)=true) := by decide
    rcases h with h|h
    · exact Or.inr (fun i => flip _ _ (h i))
    · exact Or.inl (fun i => flip _ _ (h i))
  · intro g
    rcases g with ⟨a,b⟩
    refine ⟨(b,a),fun x => ?_⟩
    funext i
    by_cases p : i=a <;> by_cases q : i=b <;>
      simp_all [op,inv,Bool.and_comm,Bool.or_comm]
end SevenLocal

-- Fast arithmetic replay. Its relationship to Sorting.run is a separate obligation.
private def all7 : Nat := 0xffffffffffffffffffffffffffffffff
private def wm7 : Array Nat := #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000]
private def inverted7 (i j : Nat) := wm7[i]! &&& (all7 ^^^ wm7[j]!)
private def swap7 (i j m : Nat) : Nat := Id.run do
  if i == j then return m
  let a := inverted7 i j
  let d := 2^j-2^i
  let b := a <<< d
  return (m &&& (all7 ^^^ (a ||| b))) ||| ((m &&& a) <<< d) ||| ((m &&& b) >>> d)
private def image7 (i j m : Nat) : Nat := Id.run do
  let a := inverted7 i j
  return (m &&& (all7 ^^^ a)) ||| ((m &&& a) <<< (2^j-2^i))
private def flipStage7 (m i : Nat) :=
  ((m &&& wm7[i]!) >>> (2^i)) ||| ((m &&& (all7 ^^^ wm7[i]!)) <<< (2^i))
private def invert7 (m : Nat) := (List.range 7).foldl flipStage7 m
private def perm7 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => m
  | k+1, i, p, m => if p == 0 then m else
    perm7 k (i+1) (p/(7-i)) (swap7 i (i+p%(7-i)) m)
private def ops7 : Array (Nat × Nat) := #[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,0)]
private structure T7 where
  size : Nat
  stride : Nat
  words : Array Nat
private def T7.atN (t : T7) (i : Nat) := (t.words[i/8]! >>> ((i%8)*t.stride)) &&& ((1 <<< t.stride)-1)
private def hint7 (_nx : T7) (w data gi : Nat) := (data >>> (w*gi)) &&& ((1 <<< w)-1)
private def edge7 (nx : T7) (w m data gi : Nat) : Bool := Id.run do
    let p := hint7 nx w data gi
    let q := nx.atN (p%nx.size)
    let pp := p/nx.size
    let transformed := perm7 6 0 (pp/2) (if pp%2==1 then invert7 q else q)
    let g := ops7[gi]!
    return transformed &&& image7 g.1 g.2 m == transformed
private def quick7 (nx : T7) (w m data gi : Nat) : Bool :=
  (gi != 21 && image7 ops7[gi]!.1 ops7[gi]!.2 m == image7 0 0 m) || edge7 nx w m data gi
private def hop7 (ms nx es : T7) (w s count : Nat) : Bool :=
  (List.range count).all fun t => (List.range 22).all fun gi => quick7 nx w (ms.atN (s+t)) (es.atN (s+t)) gi

namespace SevenLocal
def row (v : Nat) : Row := fun i => v.testBit i.val
def den (m : Nat) : Region := fun r => ∃ v, v<128 ∧ m.testBit v=true ∧ row v=r
def incl (a b : Nat) := ∀ i, a.testBit i=true → b.testBit i=true
private theorem singles {m v : Nat} (h : m.testBit v=true) : incl (2^v) m := by
  intro k hk; rw [Nat.testBit_two_pow] at hk
  exact (of_decide_eq_true hk) ▸ h
private theorem cap {a b} (h : incl a b) (c : Nat) : incl (a &&& c) (b &&& c) := by
  intro i hi
  simp only [Nat.testBit_and,Bool.and_eq_true] at *
  exact ⟨h i hi.1,hi.2⟩
private theorem cup {a b c d} (h : incl a b) (k : incl c d) : incl (a ||| c) (b ||| d) := by
  intro i hi
  simp only [Nat.testBit_or,Bool.or_eq_true] at *
  exact hi.elim (fun e => Or.inl (h i e)) (fun e => Or.inr (k i e))
private theorem leftS {a b} (h : incl a b) (c : Nat) : incl (a <<< c) (b <<< c) := by
  intro i hi
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true] at *
  exact ⟨hi.1,h _ hi.2⟩
private theorem rightS {a b} (h : incl a b) (c : Nat) : incl (a >>> c) (b >>> c) := by
  intro i hi
  simp only [Nat.testBit_shiftRight] at *
  exact h _ hi
private theorem swap_mon (i j : Nat) {a b} (h : incl a b) : incl (swap7 i j a) (swap7 i j b) := by
  by_cases e : i=j
  · simp [swap7,e,h]
  · simpa [swap7,e] using (cup (cup (cap h _) (leftS (cap h _) _)) (rightS (cap h _) _))
private theorem invert_mon {a b} (h : incl a b) : incl (invert7 a) (invert7 b) := by
  have gen : ∀ (is : List Nat) (a b : Nat), incl a b →
      incl (is.foldl flipStage7 a) (is.foldl flipStage7 b) := by
    intro is;induction is with
    | nil => exact fun _ _ h => h
    | cons i is ih => exact fun _ _ h => ih _ _ (cup (rightS (cap h _) _) (leftS (cap h _) _))
  exact gen _ _ _ h
private theorem pull {k} (f : Row→Row) (invol : ∀ r, f (f r)=r)
    (push : ∀ {s : Region}, Possible k s → Possible k (im f s))
    {a b} (cover : ∀ r, den a r → den b (f r)) (h : Possible k (den b)) : Possible k (den a) :=
  smaller (push h) _ (fun r hr => ⟨f r,cover r hr,invol r⟩)
private def swrow (i j v : Nat) := if v.testBit i == v.testBit j then v else v ^^^ ((2^i) ||| (2^j))
private theorem pull_swap {i j : W} (le : i≤j) {k m} (h : Possible k (den (swap7 i j m))) :
    Possible k (den m) := by
  apply pull (rel i j) (fun r => by funext a;simp [rel,tr_invol]) (fun h => rel_possible i j h) _ h
  rintro _ ⟨v,hv,hm,rfl⟩
  have t : ∀ (i j : W) (x : Fin 128), i≤j →
      swrow i j x < 128 ∧ (swap7 i j (2^x.val)).testBit (swrow i j x)=true ∧
      ∀ a : W, (row (swrow i j x)) a = rel i j (row x) a := by decide +kernel
  obtain ⟨lt,mem,eq⟩ := t i j ⟨v,hv⟩ le
  exact ⟨_,lt,swap_mon i j (singles hm) _ mem,funext eq⟩
private theorem pull_inv {k m} (h : Possible k (den (invert7 m))) : Possible k (den m) := by
  apply pull inv (fun r => by funext i;simp [inv]) (fun h => inv_possible h) _ h
  rintro _ ⟨v,hv,hm,rfl⟩
  have t : ∀ x : Fin 128, (invert7 (2^x.val)).testBit (127-x.val)=true ∧
      ∀ a : W, (row (127-x.val)) a = inv (row x.val) a := by decide +kernel
  obtain ⟨b,eq⟩ := t ⟨v,hv⟩
  exact ⟨_,by omega,invert_mon (singles hm) _ b,funext eq⟩
private theorem pull_perm (fuel i p m k : Nat) (hi : i+fuel≤7)
    (h : Possible k (den (perm7 fuel i p m))) : Possible k (den m) := by
  induction fuel generalizing i p m with
  | zero => exact h
  | succ fuel ih =>
    by_cases z : p=0
    · simpa [perm7,z] using h
    · simp [perm7,z] at h
      have ip : i<7 := by omega
      have hp : p%(7-i)<7-i := Nat.mod_lt _ (by omega)
      exact pull_swap (i:=⟨i,ip⟩) (j:=⟨i+p%(7-i),by omega⟩) (by change i≤i+_;omega)
        (ih (i+1) _ _ (by omega) h)
private theorem gate_coverage (a b : W) (ab : a≤b) (m : Nat) (r : Row) (h : den (image7 a b m) r) :
    im (op (a,b)) (den m) r := by
  have t : ∀ (a b : W) (x : Fin 128), a≤b →
      (((all7 ^^^ inverted7 a b).testBit x=true) → ∀ i, op (a,b) (row x) i=row x i) ∧
      ((2^b.val-2^a.val)≤x.val → (inverted7 a b).testBit (x.val-(2^b.val-2^a.val))=true →
        ∀ i, op (a,b) (row (x.val-(2^b.val-2^a.val))) i=row x i) := by decide +kernel
  obtain ⟨v,hv,bit,rfl⟩ := h
  obtain ⟨fixed,moved⟩ := t a b ⟨v,hv⟩ ab
  simp only [image7,Id.run,bind,pure, Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bit
  rcases bit with ⟨old,stay⟩|⟨range,old,shift⟩
  · exact ⟨_,⟨v,hv,old,rfl⟩,funext (fixed stay)⟩
  · exact ⟨_,⟨_,by omega,old,rfl⟩,funext (moved range shift)⟩
private theorem turn (a b : W) (x : Row) : rel a b (op (b,a) x) = op (a,b) x := by
  funext i;by_cases p : i=a <;> by_cases q : i=b <;> by_cases e : a=b <;>
    simp_all [rel,op,tr,Bool.and_comm,Bool.or_comm]
private theorem ordered_index (a b : W) (lt : a<b) :
    ∃ i : Fin 22, ops7[i.val]! = (a.val,b.val) := by
  have t : ∀ a b : W, a<b → ∃ i : Fin 22, ops7[i.val]! = (a.val,b.val) := by decide +kernel
  exact t _ _ lt
private theorem normalize {m k} (g : Gate) (h : Possible k (im (op g) (den m))) :
    ∃ i : Fin 22, Possible k (den (image7 ops7[i.val]!.1 ops7[i.val]!.2 m)) := by
  rcases g with ⟨a,b⟩
  by_cases eq : a=b
  · subst b
    refine ⟨21,smaller h _ ?_⟩
    intro x hx
    have id7 : image7 0 0 m = m &&& all7 := by simp [image7,inverted7,all7,wm7]
    change den (image7 0 0 m) x at hx
    rw [id7] at hx
    obtain ⟨v,hv,hm,rfl⟩ := hx
    refine ⟨row v,⟨v,hv,(Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using hm)).1,rfl⟩,?_⟩
    funext i;by_cases e : i=a <;> simp_all [op]
  · by_cases lt : a<b
    · obtain ⟨i,hi⟩ := ordered_index a b lt
      exact ⟨i,by rw [hi];exact smaller h _ (gate_coverage a b (Nat.le_of_lt lt) _)⟩
    · have ne : a.val≠b.val := fun e => eq (Fin.ext e)
      have rev : b.val<a.val := by change ¬a.val<b.val at lt;omega
      obtain ⟨i,hi⟩ := ordered_index b a rev
      refine ⟨i,?_⟩
      rw [hi]
      apply smaller (rel_possible b a h)
      intro y hy
      obtain ⟨x,hx,rfl⟩ := gate_coverage b a (Nat.le_of_lt rev) m y hy
      exact ⟨_,⟨x,hx,rfl⟩,turn b a x⟩
end SevenLocal

namespace SevenLocal
def toList (r : Row) := List.ofFn fun i => (r i).toNat
theorem stepList (a b : W) (lt : a<b) (r : Row) :
    Sorting.step (a.val,b.val) (toList r) = toList (op (a,b) r) := by
  have len : ∀ r, (toList r).length=7 := fun _ => List.length_ofFn
  have ga (i : W) : (toList r).getD i.val 0 = (r i).toNat := by
    have hi : i.val < (toList r).length := by rw [len];exact i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_ofFn _
  have land : ∀ x y : Bool, (x && y).toNat = min x.toNat y.toNat := by decide
  have lor : ∀ x y : Bool, (x || y).toNat = max x.toNat y.toNat := by decide
  have ne : a.val≠b.val := Nat.ne_of_lt lt
  unfold Sorting.step
  simp only [len,a.isLt,b.isLt,and_self,ite_true,ga]
  apply List.ext_getElem
  · simp [len]
  · intro i _ hi
    have ii : i<7 := by simpa only [len] using hi
    simp only [List.getElem_set,toList,List.getElem_ofFn,op,Fin.ext_iff,land,lor]
    by_cases x : a.val=i <;> by_cases y : b.val=i <;>
      simp_all only [eq_comm (a:=i),ite_true,ite_false,not_false_eq_true] <;> contradiction
private theorem sorted_cmp (x y : Row) (hx : (toList x).Pairwise (·≤·)) (hy : (toList y).Pairwise (·≤·)) :
    cmp x y := by
  classical
  have mono (v : Row) (h : (toList v).Pairwise (·≤·)) (i j : W) (hij : i<j) :
      (v i).toNat≤(v j).toNat := by
    have t := List.pairwise_iff_getElem.mp h i.val j.val (by simp [toList]) (by simp [toList]) hij
    simpa only [toList,List.getElem_ofFn] using t
  by_cases xy : ∀ i, x i=true → y i=true
  · exact Or.inl xy
  · apply Or.inr
    intro j yj
    apply Classical.byContradiction
    intro xj
    obtain ⟨i,hi⟩ := Classical.not_forall.mp xy
    have xi : x i=true := by cases q : x i <;> simp_all
    have yi : y i=false := by cases q : y i <;> simp_all
    have nx : x j=false := by cases q : x j <;> simp_all
    by_cases lt : i.val<j.val
    · have bad := mono x hx i j lt;simp [xi,nx] at bad
    · by_cases eq : i.val=j.val
      · have same := Fin.ext eq;subst j;simp_all
      · have bad := mono y hy j i (show j.val<i.val by omega);simp [yi,yj] at bad
private theorem same (s : Region) : im (op (0,0)) s = s := by
  have e : ∀ r, op (0,0) r = r := by
    intro r;funext i;by_cases h : i=0 <;> simp [op,h]
  funext r;apply propext;constructor
  · rintro ⟨z,hz,h⟩;simpa [e] using h ▸ (show s (op (0,0) z) by simpa [e] using hz)
  · intro hr;exact ⟨r,hr,e r⟩
theorem from_sorter (cs : Sorting.Network) (k : Nat) (hk : cs.length≤k)
    (hg : ∀ c∈cs,c.1<c.2 ∧ c.2<7) (s : Region)
    (ok : ∀ r,s r → (Sorting.run cs (toList r)).Pairwise (·≤·)) : Possible k s := by
  induction k generalizing cs s with
  | zero =>
    have e : cs=[] := by simpa using hk
    subst cs
    exact .done (fun x hx y hy => sorted_cmp x y (ok x hx) (ok y hy))
  | succ k ih =>
    cases cs with
    | nil =>
      apply Possible.step (0,0)
      rw [same]
      exact ih [] (by simp) hg s ok
    | cons c cs =>
      obtain ⟨a,b⟩ := hg c (List.mem_cons_self ..)
      let i : W := ⟨c.1,by omega⟩
      let j : W := ⟨c.2,b⟩
      apply Possible.step (i,j)
      apply ih cs (by simpa using hk) (fun d hd => hg d (List.mem_cons_of_mem c hd))
      rintro _ ⟨r,hr,rfl⟩
      have h := ok r hr
      change (Sorting.run cs (Sorting.step (i.val,j.val) (toList r))).Pairwise (·≤·) at h
      rwa [stepList i j a] at h
end SevenLocal

namespace SevenLocal
private def impossible (k : Nat) (ms : T7) := ∀ i, i<ms.size → ¬Possible k (den (ms.atN i))
private theorem nth_hop {ms nx es w s count} (h : hop7 ms nx es w s count=true)
    (i : Nat) (lo : s≤i) (hi : i<s+count) (g : Fin 22) : quick7 nx w (ms.atN i) (es.atN i) g=true := by
  have a := List.all_eq_true.mp h (i-s) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a g.val (List.mem_range.mpr g.isLt)
  simpa only [show s+(i-s)=i by omega] using b
private theorem propagate {ms nx es : T7} {k w : Nat} (nz : 0<nx.size) (ih : impossible k nx)
    (check : ∀ i, i<ms.size → ∀ g : Fin 22,quick7 nx w (ms.atN i) (es.atN i) g=true) :
    impossible (k+1) ms := by
  intro i hi pos
  cases pos with
  | step g sol =>
    obtain ⟨j0,hj0⟩ := normalize g sol
    have both : ∃ j : Fin 22, Possible k (den (image7 ops7[j.val]!.1 ops7[j.val]!.2 (ms.atN i))) ∧
        edge7 nx w (ms.atN i) (es.atN i) j=true := by
      rcases Bool.or_eq_true_iff.mp (check i hi j0) with short|normal
      · refine ⟨21,?_,?_⟩
        · exact eq_of_beq (Bool.and_eq_true_iff.mp short).2 ▸ hj0
        · exact check i hi (21 : Fin 22)
      · exact ⟨j0,hj0,normal⟩
    obtain ⟨j,hj,checked⟩ := both
    let p := hint7 nx w (es.atN i) j
    let b := p/nx.size
    let q := nx.atN (p%nx.size)
    let v := if b%2==1 then invert7 q else q
    have sub : (perm7 6 0 (b/2) v) &&& image7 ops7[j.val]!.1 ops7[j.val]!.2 (ms.atN i) = perm7 6 0 (b/2) v :=
      eq_of_beq checked
    have small : Possible k (den (perm7 6 0 (b/2) v)) := by
      apply smaller hj
      rintro _ ⟨r,hr,hm,rfl⟩
      have z := congrArg (fun t : Nat => t.testBit r) sub
      simp only [Nat.testBit_and,hm,Bool.true_and] at z
      exact ⟨r,hr,z,rfl⟩
    have hv := pull_perm 6 0 (b/2) v k (by decide) small
    apply ih (p%nx.size) (Nat.mod_lt _ nz)
    change Possible k (den q)
    by_cases f : b%2==1
    · exact pull_inv (by simpa [v,f] using hv)
    · simpa [v,f] using hv
private theorem terminal (m x y : Nat) (i j : W) (hx : x<128 ∧ m.testBit x=true)
    (hy : y<128 ∧ m.testBit y=true) (h1 : row x i=true ∧ row y i=false)
    (h2 : row y j=true ∧ row x j=false) : ¬Possible 0 (den m) := by
  intro h;cases h with
  | done ord =>
    rcases ord _ ⟨_,hx.1,hx.2,rfl⟩ _ ⟨_,hy.1,hy.2,rfl⟩ with bad|bad
    · have t := bad i h1.1;simp [h1.2] at t
    · have t := bad j h2.1;simp [h2.2] at t
private def after7 (ms nx es : T7) (w s : Nat) :=
  ∀ i, s≤i → i<ms.size → ∀ g : Fin 22, quick7 nx w (ms.atN i) (es.atN i) g=true
private theorem glue {ms nx es w s count} (h : hop7 ms nx es w s count=true)
    (rest : after7 ms nx es w (s+count)) : after7 ms nx es w s := by
  intro i lo hi g
  by_cases before : i<s+count
  · exact nth_hop h i lo before g
  · exact rest i (by omega) hi g
private theorem noMore {ms nx es w s} (h : ms.size≤s) : after7 ms nx es w s :=
  fun _ lo hi => False.elim (by omega)
end SevenLocal


-- The low nibble records the number of payload nibbles in the next block.
-- Zero extension restores each block to its original fixed width.
private def expand (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, data =>
    let used := (data &&& 15) * 4
    let part := (data >>> 4) &&& ((1 <<< used) - 1)
    part ||| ((expand width n (data >>> (4 + used))) <<< (4 * width))

private def c7m0 : T7 := ⟨1,128,#[0xffffffffffffffffffffffffffffffff]⟩
private def c7e0 : T7 := ⟨1,308,#[0x8980820064004000200015b850513c04ec93b03610d303488d2013f04ee13b01520540046]⟩
private def c7m1 : T7 := ⟨1,128,#[0xffffffffffffffff5555555555555555]⟩
private def c7e1 : T7 := ⟨1,330,#[0x2777836ec53d50ba80300001030062001c000000046f20d3c1a40348435606900d2207e00fc8071]⟩
private def c7m2 : T7 := ⟨2,128,#[0xffffffff555555555555555555555555ffffffff333333335555555511111111]⟩
private def c7e2 : T7 := ⟨2,352,#[0x22af10a2201ee004a000400006c92645e62ba62740000438b41e741a10a205a835a3d01ec4831004800020000640784cc953489b8000e0000845494bc89400000627401a40000000b62710834083f6aa5035365b90002]⟩
private def c7m3 : T7 := ⟨5,128,#[0xffffffff555555551111111111111111dddddddddddddddd1111111111111111dddddddd555555555555555511111111ffff5555555555553333111111111111ffff0f0f333303035555050511110101]⟩
private def c7e3 : T7 := ⟨5,374,#[0xe666128ae8b26c1a36000000004f672c9f9496c0005800005bd00e68000400024443013b801fb81fa0000e66610000999842f4203f10000800000000184b024d802ac0016666129ad93dac9d9617a1140589dac07e20bdb000080000001466610c278127c015e666100004123de1beecefa9508000144349e2a4ec480029b274d89909dd2b5240fd4000000011a68c35c603f6000300000001303e3781a3b11276100000c6da627113b10000013b04ec1407e53ef50001000293b094dcea5435859000684f9c0000525984a88afc000003eaa2acd800002d382761001804ed89d8000069d8849e2a]⟩
private def c7m4 : T7 := ⟨12,128,#[0xf5f5f5f5555555551111111101010101ffff5555555555550303010101010101ff333333551111115511111155111111ffff5555333311110505050501010101f5f5f5f5313131310505050501010101f5f55555555505053131111111110101d5d5d5d5d5d5d5d50101010101010101ff5555550f0505053311111103010101,0xffffffff111111111111111111111111dddd5555555555555555111111111111ffff5555555511111111111111111111ffff3333555511111111111111111111]⟩
private def c7e4 : T7 := ⟨12,418,#[0x1001f981c9380993000100000000002ff8b6bd668ebe0000400000192dc2ffe400070001723e420be8817d58247300000000500003022e01c2600002400000000000018384743b6f801a800024000009a97822d917cc400000306405f32045a000018000c801af0000e3dea01c94009940008832070000027418489088ecd0e43a0000030c5476f4800001978429a2c000004c271dc090000e5f2ec00020d94005f28103b400000be60000009575da507a3c98000000004c804b8259017d38000011e440be94000080012017ca001ad00000091c417ca00000000000002000002ff816bd528f2700000000080130a09640002002f940aa480bf50000026a4300000006a800068f5c406ee81bbc000d1000000002e9aa11223c26a845f29c00001e08c3e7242f95c000003060af9470001ad5b000000000180000a006385fef060b60000000000000003aae0163400678000400015192d42ffb85f2c0be650c18c17cc02f9e8000500000000011d798eded280863846c00d00000000334a15852ae680000475f400665dbc88ef7c651ac00000306029a1a00000001040006a3c93,0x103ddb41c900098c000100000000000424d02572024d400000000030c6a5f2c41cad03920416da0271804c600042000103ddb4000c0f77d0725a02ccc00d78001c000009d6c92310a3c9d4761800001e160bb93d2f9780000165a7ac9c600036bbf58000c00000000183ddc01c900099000018000000000274104890e8ec0c1c90000007824eede8c7bb8000005935e06b90000d040f40133c0007000070f770072b4026500008000000000010934212b81c47072b400001e0933b7a2000003ddc223270c81c013242fa6000070001c]⟩
private def c7m5 : T7 := ⟨29,128,#[0xf5313131551111115511111105010101f3f35151515151510303010101010101d1d1d1d1d1d1d1d10101010101010101ff555555331111110505000501010001ff555511111111110f05050101010101ff335511111111110f03050101010101ff550f05331103010055000500110001f555f555311131110005000500010001,0xf755f755515551550101010100010001f5f53131555511111111111101010101f5555555550505053111111111010101dfdf5555555511110101010101010101bfffbfff001500150101010100010001ff555555331111110301010103010101ff3f5515551555150003000100010001f5f5f5f5111111110101010101010101,0xf5f55555555505051111111101010101dfdfdfdf111111110101010101010101d5d5d5d5555555550101010101010101d5d5d5d5454545451111111101010101ffff5555111111110505010101010101ffff5555111111110303010101010101ffff1111111111110f0f010101010101f7f73333555511110101010101010101,0xdddd5555555511111111111111111111dd555511551155115555111111111111ff555555551111111111111111111111f5f55555555555551111010101010101d5d55555555505055151111111110101]⟩
private def c7e5 : T7 := ⟨29,440,#[0x192673d093b9018ad2673d018aa00000658495dd3d82bcd00019000003f1003d870000002676254994000000f63e061be00000000450000427ffd093cd0009700000000000a7e207b115dd325c4bb0a7e2000009b59299d1b29412000000f6360009700004000000d955000380001f008081f4380fe20000000000000000093a80189c051e0000230001f204cc23e101ec531ec4f147f80f63b0f63700000000000000000008231c60457800009000001ec41000006851c5cccf80ac6000000002e3dc7c0041c1ec4700000327be13b93000001ec3e0000800031000212675733c4f24637000000457c0002d63f9e5c49282ff6000000000099cf2457995c492000001755163f9e00000000af000340002107b232675607bb70001500000000ad0457b63f9e5c5285c4a400000000006258b3d99e5c528000006bed40000063f9e000bc07b32000211ec32150110c083000000041c1ec3200000900cd7b8fb44a5d000001ec323f51d00000235290041c91c5a982e40000001936018a420d08000010144101440000000000001446000001fc4e5e1495c8ad000000000f01cb80041c00001000090041a7660e0000063ebe000000000a,0x1105e150145e0147a00000000000000002ce40041d0041d0002a00000294250043000011018c30043c122ee00000122ee0147a01cc0018aa27b820d91a018ad1ec590000000000653fd5dd430ab66093cc00000a44e499d1c000001ec592e25b018aa1ec650d91a00000000480043b2677207b33000270044d000000044b63fa55c4990043b5c4c5000009b5941f06b7b0e6000000fa538a6fe00000076d70000000049000322677b07b4b0003200000000000000007b0f018a70044607b0f00000204d71f07607b2e000000042a0f635000330a7e20003900039000991ec76018cc01d8c0000000000000005c4bf00000004b3000990000001d59004bc000a22463d004b300099000035ddc55dd2f5e5630001d267d30c0a90459d00000000000001d6852260a160001e000000457c1eccca180e267e900000735c60f6c500000267d3000350003a0001505a33246630000000000000000001b2462501cc30042f0001500000208f31f05f1ec4500000004b1000970d52f00097000360045000020014570146008f6c0000000000000006583b5dd2f0145a0000000000204ce0001866ff60002907b245f4ea07b35000230000000020,0x272677f07f300002700453000000000063fab5dd5a004555c4b9000004f74b1f0855c4d4000002e68f63fc20044b0d957000000045300003051dc07b4a0003e00000000000000007b0f00003069e60000000000204d3004db000ae07b0f07fe707bba000030002300020000200001f267830980501cf9000000000000000097d101cc50043a0002000000208ef1f0731ec59000392e68b2e27101cc00001f0000000000004242678307f3000424004390000000000837f46c6d05c4b05c4b000000208ee1f0725c4d4004522e68a63fe0004240001f000000000000018045ab045980a7fc00000000180000007b0f5c49b5c8d60000000000a44e3000180459a000000042d0457b0002d0a7e2000280003b0000d045aa045980000d00000000000001807b0f0ab765c4bb00000000009e5f50001806111000005c8bc000ad0457c0a7e2000290003b061118267f44e1f6701100000061110459a63f9c5c49224d4100000000006258b0611100000000007b58e5c5285c492000da0004463f9c00011267f707b3167021000000000000000092eb6700a000c1000bf00000294261ec5b000001ec592e25c1ecd700011000bf1ec5900039,0x3927ff7093c7018d5000390000000000658585dd675c4cb093c8000009b5c799d2b093c700000735d513bc7018d50d9570003900000018d428011093e1018d40f65205a3700000658705dd657b0fa5dd74000003f1353d89a4329700000735ee1cb5b000008137a7b1050000000033045ac093d1018c5000330000000000658615dd555c4c7018c5000009b5b499d1d231df00000b0e4113bc700000014670004a05a37000292677f07b4f0003600029000000000008f6801ce4004550002900000209141f0851ec59000000fa690f64d000420d95500000000390004926b6007f3001cf800453004530000063fa65dd5d63fa67b108000009b5bda18063d8a8000000fa6682c0d00049168eb0000000000]⟩
private def c7m6 : T7 := ⟨75,128,#[0xddff11110d0f01010011001100010001ff335511003300110501050100010001f351f351005100510301030100010001f3515151515100510301010101010001df55df55001100110101010100010001ff5511110f0501010011001100010001f5553111311131110005000100010001dd11dd110d010d010011001100010001,0xf555f555111111110005000500010001f3513311515111111111010100110001dfff5555011101110003000100010001dfff5555001300110101010100010001ddff5555050501010011001100010001d555d555511151110005000500010001f5555555311111110005000500010001f5555055311110110505000501010001,0xff553311111111110505010100010001ff551311555501110101010100010001ff3f5515111111110003000100010001ff335511070305010101010101010101ff335511050105011111010101010101ff335511030301010501050101010101f7553311515511110101010100010001f7335511551105010101010101010101,0xd1d1d1d1515151510101010101010101ff555555030101010301010103010101ff555511131111110101010101010101ff335511551111010101010101010101ff1f5515551511110001000100010001ff1f3313551511110001000100010001f5313111111111115511110101010101ffff0505111101010101010101010101,0xf5755555551505050011001100010001f5553111111111115505110101010101f533f533551155110001000100010001f351f351111111111111111100010001f1f1f1f1111111110101010101010101df11df11551155110101010100010001dd555511111111110d05050101010101d5d5d5d5111111110101010101010101,0xbfbfbfff010101010000001500000001ff555555111111110505000500010001ff555511111111110505010101010101f7f75555111101010101010101010101f7f75555030301010101010101010101f755f755111111110101010100010001f5f55555111111110101010101010101f5f55151111111110505010101010101,0xff555555111111110501010101010101f5755515551555150011000100010001f5555555311111111101010111010101f5555511111111115505050101010101df555555551111110101010101010101dddf5555555511110001000100010001dd555555551111110505000501010001bfbfbfff010101050000001100000001,0xdf55df55551155110001000100010001dddfdddf111111110001000100010001dddddddd111511150001000100010001dddd5555151511110101010101010101dddd5555111111110505010101010101dd555555551111110501010105010101d5d55555555511110101010101010101d5d55151515151510505010101010101,0xd555d555d555d5550001000100010001bfff0115bfff01150000000100000001d5515151551111115511111105010101f5f51111111111115555010101010101f555f555551555150001000100010001f5555555555500551101010101010001f5511111551111115511111105010101dfdfdfdf011101110001000100010001,0xf5515151551111111111111111111111d5555555550505055111111111010101d5d55151555511111111111101010101]⟩
private def c7e6 : T7 := ⟨75,462,#[0x21155ac3ad680000022ff180000000000d36e36a0af800000071f40001e69ff411795400000000000055c000558000096f44e01bd880001006ee809cac01bba00dedc00000cff38000003ac43800000d00840000002918c9195e52faa05231800000e94dc000000d8fe00e3ac06ee80003700008b4d37c0718c039080000000000000022cff300000033fdc8000220000001c6eb3fd1c0718ccff3014bd3b5b17c00000000006967f8000d80000a5a1eb0a66d80de60000000000000002b3fcc19fe611546822a8a800002b52a08aa48000028000021b7142c718000000000003d30a00054000058bb0a806f000377d0000000000000000e1495000003fada800000000000205cb421c0138fa00020004aa00003800000000110000580002c000080cabd065578000001958600000000005125e1a6d560000004e3b800061a6d5445e500000000000227fa159ccb0000000e32c0002400004000099687602999000000000000000500000014cb801bbb0000080000000013246431154480000045523871af41d204000011525100000000074000060c177060b8000000182f400000000003851d5a7fd60000067f9f000035a7fd0f1542ace6580000dbed9a00000000004549380001400000,0x980b81805baa0000000000000240000004797369ff6b421e40000000000020650025580002600015004a580011400000037b9000003421e40000a4c55908aa992376c0000a000000000039303a31a16d00a9000d8800002bc1d68aa250000000001459e0798d9e00000000000c7cbc455a70000d8ad3f4001100000000000000000000780001b02103002a48000000000002105802a5c8acf600000005490005500007c038c801bd9000168000382b4fd0000e0103d800000000000000033fd4400000d09c20000000008008172d0875000c3000001a1384cff380001000ddf1a6d88000590000f0ad3fc000b800000004bf80000000000d36c56a0020000000128a000006a0070025140003c00000004b280002000070142f301bc98000e00003a455850a68680000000000000790000016ceada7fdad08796843c800000081880095022a9280007401290000350000000dea400000000000000a85ea6800092000000000000012000000d2ccc6a00134223800000000150205b0025088aa4600000004a09c70b8000001e94e000000001e00816a48ccb000248102d40000048c9600000359151a800315dbb00000123259166c48b362ad4ba800000012822c7190000007a5b00000000074,0x10272b43644400002000000000a4000001b9a704e3e80000800000000002465825d3e8000000006d0dce806e69c00000001b10000980020c0000a4f19a278ed93c6680000000000000003ac448138fa0096f04e3e800000919a000028000000000145ea74606d00000000001406f0c00081000178273e4e94aa0000000000000000000a051fc001c668000c00000000000246ee8000bc0719a00000005490005503643e0016501bed8001580005ceb90f08b620000b80000000000000003851d9a010800000000d28272a6b6820984aa22b498000003bfec000000d8e0115b08cfff0009a30000406c7d0363a20000804e5480000000000e147667fc00000000001000000b22fb368ef014922000000effb000000cffd4001b408ad28002081491aeb90f08aa3368ea400000001a5000003ac405a010800000000000291a2b681e0da8a06d450000003c034000009bf8d0006cdc29aad08fb0000291548022aa6455200000000000000000d645767f9933fcc80005200000246570000a000000000051638de63678000000000501bc30001dc0004856aa308ac98000900000000000000003851d99feb41b1d700013800002b52f4606e722a9b80000058e2c00000115768006d4455d022afe,0x389688ec29a6a037f1000000000000000014cc501bc08001ec000e40000024643917b7cb2fd400071344b389607806efc00000000000000008aa7051fbc3a5581480a0000000000022a9c51278243eb000000000004551a11546e51fc204e3e000000e94941b1c0000000271d800142009df0003782733c22b660006f00000000000000001b1e604e510271f0000000008e278c691558c138f80000033ff586c7000000056c04000470002600004e607370d9138001ac0000000000000003857399fe7009ca900013800002b52b04f1b922a9b8000003c010000001158d8006d422b5000099000400bd514e94aa00000000000000000000051fc00207700263806f6a0000024aff117a781956000000004b10b1d5c58f0400166000478002008bcf82c735a2cae80000000000000000000048bb20072149b2f101c8380000091990e001500000032ac08bcf90e3b61639a8006688aab000080000ee15a9a0299c20379d6d1d600077000000e4bed69b54c9a79c0000000000af064a2a9b8000009bfc65f51d0000006805c113de00000000288000940caf504e5f832bf4000000000000000487cd9a10ea11e9800000000002b52ae000002b535000002d544964db8000290006740009445e98,0x905eb7c0132600000004df00000000000142e00206900265006fba0000002077917a900002400000004cd80dde4000241e96d000000026d80002656a9c0a68f80004c0002609c9600000392fb59fe85154a000000000002b52c48aa880000033fd09e5432e4bed00000374eb400000000a400011b5b0a0002c400000000000000000000006526016e9000651ad850000001435c1154f8002c400023855fb00000051f84e1286000230001e400022d34b40a66f00dee400022000000000001b45c000220358400000000000baee2946c5000d880df4c52f50001970000000000006f72000a30003934d491a6a74e4a7e0000000000000000e4bf669b59000224000000000060a6d95a9a9c93ec142da1154f34d2c805b2c00000000000001c80001c0c1a2060e50001f4000000000000000053358000160098b0000700000092b926351d30368000174182f6000000000000065c0006a000350004195ab5022b34000560000015aac400106e147767f99b423380000000000ad4aa22cefd9fe68000005f9c5b3fccc00000dd3ae000528000000001656ac70a67880deb400000000000000004553c000160007b000000000009191045e98000258001e8d124000045000058001c80000000000,0xaf00029c00000000000054e00057800000e570c6a0e400000000000000006a0a7802ac4002e65201e08ffa845adce954c0015e000060025280002a09d1004e5e800054000000003e000003facd5a23c8d088e00000000001a803800956000368000028936c1b2230000000df4c0002ad11e40000a8273e822b68000150000000023800001449c467fa43423580000000000ad4b422a9c8000da00000344a106c7f4000000008a0000a80020c0004e17ac40bd4500019800000000000000039e6e99fea40009100000000002b52f80004a0002580000023daa0002700034000674000940007a00021ba05b822b0c000430000000000000000e79ba680420000000000000091ad4bda7289822ab4000003a5253402101391c17a53000250026e000016d34b4032b40002400000000000000000194a80001600016000000000002f4ec000310001480019c0009a0001600000000044000160000b0002505e9f822ba8037e400000000000000001154f69b6200024400000000002464e000128000960000008acb06c768000ca142da000000001e80002a17a7e08aea000054000000004b0000039e6eda6d871548a00000000002e47868aa6a00025800000d128409c910000a850b680000056a89,0x1002744822b6800070000000000800000011564000103424000000000000278d9800148139720000008acb06c7f40000002d99000328002100011e6e4ee147ef0000000011e0000000000050bd0081e00099401bed80000092c0045ea42467580000058f062fe7d000478bf9f4000000095b00024034fd422b18000480002400000000000e4c5169b86b3ff080000000065246549155c49e34c0000033ffc88ab9c000000d3f5000000002a00002a56ae308aac8000540002a0008e000003852199fe84d08e400000000002b52c49c92467fa100000069318e148600000374ebc00000000a50001014815c22bc60009f00000000000000001156400010002740000400000022a97917ad822b42000003449f0001740000002d990003b0001d800100455b60005300000000000000000000005331008230009a40a66200000092c5045eb400043000000012c42c7570004d87a61c0701e000800002a95abb8000aa000550000011561c00000feb35688f2467909a23c800000459b80025408ab26000000f0250001f0000001e9b40003a000000002bc000a7000000000000162e000000000001e830028c600000000af0000000844000ad0000b982736424028116b70d90e800578000180b8bb,0x1c830688183d600000000000000000000014d1401bbe8bb0e8000720000024b018026348aafe0009f060f60001f4000000d4220003c8000e400072245a30002c0000000000000000000000533100817600947000000000000848e00ad3740f9853310015a4eb91f0001cb928dc06f5a000390001c89168c000ae0000000000000000000005b4270095a80251c0007200000233ee927d44b9fce0009d004c23ae59800072e4a7e01bd6800000000b256ad108abe80021400000000000000004553c000b2009880003d0000009197e00989004c4000000d126c71c490004c050b68000f4000000002b15ab4422afa00056000000001e8000001154f67fb400273c000000000022aa5117a61a11700000008f7186c7f400106142da0003d000000000ec56a7108aef80026c0000000076000003852b19fed0009df000420000008aa8f5b31b08ae0000000468a60007c0000003521c000ec000000003895ab3422b7a0380f00000000000000001154f01bd60026e0000f4000002465e117b2022af20000011a1588ac58000ec00071000000000000003a56acd08ade8000740000000071000000455e9a6db6d08e82b544800002bc1f75b30808abc800000468ce22b130000e8001c40000000000,0x39802438000ea0000000000000000000001563f020a1002738001200007924b29117b788ab4000075004d88001cc00000037e70000000000080dfa455b700000000000000000000000000055f7880dfb0285dc3b089c28a909294327d05bac2000001138f18ad3e17ad2601b8849e902abb40004b95a9c429a5e037eb2b53880025c00000e4c5f69b8dc9a6840014400000470f42b5478ad5f0000003caa908acb00000010c04000000000000009656ae408aea00df84000960004b000003851f99fe84cff7b000000000013da648aa6a000000000024d3e0d36a967fa14cf5d800000e147e0003c80b818520480000000000000000000004b11b020758025dc00120000001435d917af88aab00008f004dd8a3f08000000d422000000001e401324496170208381053406f0c000000000034b335a599a009c22464b000002badda45ed201bc3000000013742c7850000007a61400000009922b53495a9a422aac000122b534981d4000000e148667fa149a66660d00000005b8ba2b543400000000003caa0a6fdd80000097e9f0000015abe0000722ec2a0004380000000000000000000000025006efa00947000000000000849000afa6d21200010226da1459960001c80056c06f5a00039,0x12e0a6fc35bd61234900014000000000003931d9a6e64cffbb0170a000002bc29f5a9de2419980000207f14258ab000000351c00000000097004da15cebc23df4009b6004da0026c800000e14ec67fd400278d9ffb000000af09c117bce2a9c80000011a35cdfdb00000010c0400000000000000e256acd08aa700dfac000e2000000000004553da6e4f269b908af3800002bc2915a9ca08aa7000000d00342c7840004b8001c40000000000]⟩
private def c7m7 : T7 := ⟨169,128,#[0xf5ff1111010101010005000100010001f5f501010101010100f5000100010001f3511111515100110101010100010001dd5511110d0501010011001100010001dd1155110d0105010011001100010001f7553311010101010005000100010001dddd111100001111000d000100000001f3515151030101010000005100000001,0xf3335111511151110001000100000001df11df11001100110101010100010001dd11dd11050105010011001100010001d5d5d5f5010101010000001100000001d555d555001100110101010100010001d511d511450145010011001100010001c5f5c5f5010101010001000100010001ff335511010101010011000100010001,0xff550301030103010055000100010001f711f711010101010101010100010001f5555111111111110005000100010001f5553111311111110001000100010001f5553111111111110005000100010001f5551111550501010011001100010001f351f351001100110101010100010001f3515155331111110000000100000001,0xdf555511005500110101010100010001ddff1111050501010011001100000001d5555111511151110005000100010001cfff5555000300110000010100000001cfff5555000001110003000100000001bfff1115001100110101010100000001bfff0111111101110005000100000001ff551111050501010011001100010001,0xf7335511111101010101010100010001f7335511101111110101010100000001f5553111050501011011101100010001f5335511551105010001000100010001f5335511501155110001000100000001f3f75155010101010011000100010001dfdf5555010101010000001100000001df555555001100110101010100010001,0xff3f0505111101010003000100010001ff335511050305010001000100010001ff335511011101110101000100010001f7f71111010101010055000100010001f7f70303010101010055000100010001f7775515010101010011000100010001f7553111111111110101000100010001f7550301515501010101010100010001,0xdd555511005500110501050100010001d551d551005100510501050100010001d511d511511151110101010100010001bfff1111001500110101010100010001bf15bf15010101010101010100010001bf01bf01050105011101110100010001ff550705111101010101010100010001ff3f1515010101010003000100010001,0xdfdf11df010101010000001100000001df555555011101110101000100010001df551111455500110101010100010001ddff4555011101010001000100010001dddd1155050501010011001100010001dddd1111005500110505010100010001dd55dd55011101110001000100010001dd555555050501010011001100010001,0xf5553155550511050000001100000001f531f531051105110001000100010001f511f511111111110101010100010001f3ff5155010301010001000100010001f3f75155030301010001000100010001f355f355030103010001000100010001f1ff5155111101010001000100010001dfdf5555010101110001000100000001,0xf7553311550511010001000100010001f7315511111101010101010101010101f705f705110111010101010100010001f5f75555010101010011000100010001f5f51111111101010101010101010101f5f50505111101010101010101010101f5555555311111110000000500000001f5555515311111110001000100010001,0xdddd0ddd111101150000000100000001dd5d5515111111110005000100010001dd555555551111110000000500000001d5515151515100510501010101010001ff551311050101010101010101010101ff550505111101010101010101010101ff550155331101110001000100010001ff375515111101010001000100010001,0xf5315511111111111111010100010001f5153111311111110101010101010101df115511551111110101010100010001ddff5555050501010000001100000001ddff0d1f111101110000000100000001dddd5555011101110005000100010001dddd5555001500110101010100010001dddd0ddf111101110000000100000001,0xf7555155111111110101000100010001f5f75555111101010001000100010001f5555505111111010101010101010101f5553111511111010101010101010101f5553111311111010101010101010101f5553111110111011111010101010101f5553111050501011101110101010101f5551505311111010101010101010101,0xff555511131111110001000100010001ff551555010501050011001100010001ff551111111111110505000100010001ff550505110101011101010111010101ff335511551111010001000100010001f7f75555010301010001000100010001f7555555111100110101010100010001f7555505111101010101010101010101,0xd5555511515511110101010100010001d5555505551111010101010101010101d5555115d55551150000000100000001d5555055511110110505000501010001d511d511d511d5110001000100010001d1d1d1d1111111110101010101010101d1d15151515111110101010101010101ff555515111111110001000100010001,0xdd15dd15111111110101010100010001dd155511551511110101010100010001dd11dd11551155110001000100010001dd115511551111110501010101010001d5d5d5d5010101010101010101010101d5d55555111101010101010101010101d555d555511151110001000100010001d5555555511111110005000500010001,0xdfdf55df010101110000000100000001dddf1111555511110001000100000001dddd5555051501110001000100010001dd555555111100110501010101010001dd555511111111110505010100010001dd555511050105011111010101010101dd551511555501110101010100010001dd1d5515551511110001000100010001,0xf5555515551511110001000100010001f5555511111111110101010101010101f5555505110111011111010101010101f5515151311111110101010101010101f5515151111111110501010101010101f3515111111111111111010101010101f1f1f1f1010101010101010101010101dfff5557011101110000000100000001,0xd5515151551111111111001101010001cfdfdfdf000101110000000100000001cfdfdfdf000101010000001100000001cfdfdfdf000001110001000100000001ff555511111101010101010101010101f7555555110101010101010101010101f5f55555010101010101010101010101f555f555111111110001000100010001,0xdf555555551111110001000100010001ddddddff010101110000000100000001dddd5555111511110001000100010001dddd1115555511150001000100000001dd555555551511110001000100010001dd555515551155150001000100000001dd555511551111010101010101010101dd555511151111110101010101010101,0xbfbfbfff010101150000000000000001dddf5555555511110000000100000001d5555511111111114505050101010101d5555111111111115505110101010101d551d551111111111111111100010001d5515111111111115511110101010101f5555555110101011101010111010101f5515151551111110101010101010101,0xd5555555511111111101010111010101]⟩
private def c7e7 : T7 := ⟨169,484,#[0x38bc4602f11cc000000000000002e000002211a98847880000000000000000966acc0101d000000000001e0504002740000380026600003800018000058455542f11d000000004076045a2000155aa27f78ae3c00000000000000003d353c00000000000000001d3125ff42b00014800020000000000160001287ce6f2664a47ce970000000000000000164d62017cad64d90000128000001f39b8999330000000000013109ca57aa00000000000017dd80006e00006476f5c00006c000001dfc9c000000000016ac9f5ab280000005935fc0001a5ab27877f0a00000000000003ffc00019000002763720001c000000000064337c5076f8c000000cdf38000000000018292e5ab2f4000005936880003b5ab27877f08000064000000cdf5000000000001db94e0001b00000000003810c940ba1ac0000000000000031000001759dd5935ac000000000000000076f23c10c7b0000000000e003f91943680000000026a00003800ff10000184a46408ec000000000000023b01000018000006bc6fa0e43e000000000008983699751a000000000005974f02f5e500001423795017cb40000000000804e2e000000000000000280000200000169b8d61dd540000000000000002017ca000fdd00091c0000007ae941de0f000000000000138d000004,0x778cdc3ceb0778cc000000000000000000000023d36017d5c0002f0778cc0000027e16487bb99f0b840000030ccc00000010174400000148d24000cb00004c503e4017ce405f91000000000000000018296e00000164dea00000000000017da564d68650e180004200422c000000000000025700004c000130000ec503e5077020000000041e0000000000018292e5ab3c0000005935cc000005af2e400fe80432140003b0531d00000000000005fba5935cc0000000004497a1e00000000000003fb000000000000979ed0f9a5400000000000000002f10a40100a0a25000003807af480ad78077000000110000000001700004c7addd0a694005f9b000000000000000018296000000164dd30000000000001bc4965d4a0000a000072003fc0000130000016ac9b000000000000001b094b55076ffc0000000411c00000000001888555ab3ed64d735935cc000005af2d877f090001380006c00411800000000000a47eb000000000000000d076f85003fb00000000000000000000000000340f9a50000000000000000001bc3c010230000b001011004910000240001cc000690000000104400009810cb7650d88000000000bc00000000001759ff5ab35000000000000000001f39e877165000a9000000320a8c000000ba1b80026e0000980003f,0x415c6c232e3000000003f7400001000001096ea5ea77c0000000000076f219a207c00000000000000010015040151d00000011a12000298010820000517085e076fd800024000000000000000018295602ebf800000000000000000000c82f60c0bd8202e8700002bc0000000000000258000050000140000342899800029c00000000000289aa00000028923017cd80000e000000000001f395876f2e000038000000000340009d00000005fc5000000000c800014c94b0f076fbc000000000000000000000023af2017d6400031000000000531f39e476f5100000076f7373eb45cfb4e000001a020e000000000ca00003028997076fbc000000000000005300000023af2017cd80000e000000000001f395876f2e0000000000e000030002d7000000061ff000000000c800013876fc921ef58000001dbf200000000000175a015ab25964d88017d44000005ab36876f35000000000000040580004e0000009995b00000000070017d316a93501394004e4e000000000000000000bb100000000bb0e000000000001f4235dbc810009a405f4e0002bc00257000000000000139380001300002416ba600000000000000000000000000000ad7b0a250c0000a00000005f4f9f095c87bb4a086c80000030cd11cfb020000000000905b07c000c6,0x7c8cbbd017e8005ff80000000000000000164def00000165d5100007c000001f78f165d9500007c000000042300004200000005f2b5975440003d000068c143700010000000000074000000000016acce5ab2900000000007400000aea5f8c13f90000000000060193c000030000698e4c30000e40001a0000489aad608eed800000000000000ca00000023af401bc6400ff1000320000001f78e477f111dbfa000000000048000c400000005fec0000000000001bd34000f400000006f4d0000000000000000023b2400000143c7d00000006f4d01c67d43c7d000aa0000009b9135767750771598e463017edc00067004090000f408ef8800000000000000000040900000001bd3001024000000000003927f6a89dd000a9c00000425bb411a15000234296b5017ed40006600098c000c30186c805f8a0000000000000000164fea00000164dc20000000000001c59565f9d00098c000000048f80026300007d6aeeb0a252c0008100098476fe3a7e630000000000000026100000000063018624002610000000000001c52401221000000000000048840028821f098061b027e3180007f00006887c42043294000001dbf780000000000175a295ab25800000000180000005ab37477f0a000000000000040e010c85000000061b65936200001a,0xbc10cb80778ec0002f0000000000000000182b9b5936180002f000000000001dbdec771940009d000000000160000000002780029700013c000cd017ca9943ac017ca80be770000000000000000023d36017ca964d8f000000000009f09c2645f70009b40000030cdbc00000076fc40026d017ca8000cc0000a828997076f2c0002a0000ac0000000000170c465ab250000000000a80000078700476fd300000164d885935b01dbcb0000016afae000000000fe00013c770080003a000000000000000000000002e845017f782e84500013c000001f3bf8a57651dbdbc000001312240000013139c347d000013c0010102f9dc5233602f9dc00000000000000000000002e845017f682e84502f9dc0000027e1f8a579b27e31c0000030ccc0000001194783477002f9dc00100000088289ee00026c000000001300000000000164dfa5ab4e400000000000000006391bc0002d0000880000000407c0026e00025c0004c000088000740000e0a97cc000000000000041dc00000000001888845af2b000000000000000002a5bd40100a0001180000007b85c2e86c00023c000020000e00003800007c8cbbe017d8006f390000000000000000164def00000165df00000000000001bc7165d4a00007c00000320a900004200000005f4e0001c80003d,0x1226645c09b91600000000000000000601af66f28295004c0122e0000000000005dd480000000122400000001224771720002ec002520002a877fa60000bd7678c5d9e0000000000000000000000002e84500093c000000000bc0002f21efd90558f5d9e00000000cde98000000ba2600026f000290010840000bc10cb7650d880002f000000000000000002f625017dd00002f00000000000017d54771c30009d000000320a8c000000002200619600028c000da0000389f9210a26e000000000038000220000018d71945d6b00000000000000000459ed80002d000000000000040e40027400003800266000038000360000b67c3366393dc000000431ec0002d000000296be2f803c0000000000000000459ed8000000000000002d004b68002f70431ec0147c0000380101200005410d5304328c000000000bc0000000000175a7c5ab4f800000000000000005935bc010210001680000000407c000260000540026e000054000150000c010cf6076fbc000310000000000000000023af2017d4800030000000000001f3a8876f5000000000030af6498002d7000000002e100014c000c900099c76f2a21ee8076f2a00000000000000001829da5d676d759db1dbd400000094b1580000000000076f5000418c00267000000002675936c8000c7,0xf477028017cb006fd20000000003d00000164ddd00000165d510000f4000001f796965de25935e8000005978841dbcd000001877eb017cb00000000004c7701b017cb005f9b0000000001300000164d6400000164dd300004c0000001bea965de200014164d6437be6c000130000016ac9b0000000000000004c94b5708ef2094b570000000000000000023b0a00004c0001400004c000001f3a1c0003a1dbef4000c40001a8000000000009899b00000000000000191b1b4c00019005fe90000000000000000164fea00000164fc100098c000000186b476f5300000000000773a840026300007d6aeeb0000a005fa800096076f810770a8002ce000000000000000018298a5940b800000000000000000000cc01263000a1c000bc0014dc0025800000000258000050000140014dc94b49077834002ce0014dc00000000000cecf3598028000000014dc0000094b180cecf3077836c1b7e00000000000000000a03ef00415414c7400017087ba8043490000be00000000000000001f18f159752800ffa0000000000021efe000000000a800005c5d9e040005c000000002e50003ad65d4a0009490a5584295ac00000000000000009b91ea6f2829bc8f800000000000000005947dc0122e000948000000048b8002520002f0002520002b001088,0x5c4a568000000000002a5edc000000000000ce605afbc000000000000000002a5bd68b0e60001180004607ba699438d00023c0002100005c000170001ec8cbbe0002400007b000000000000000000008d017cf40100c0000000000001bc700100c1dbd9000000320a900008800000005f4e017cf40007b00007c76fff017d7c7cf160000000000000000164def00007d65def00007c000001f78f0a871700000000000144eb4000de0000000004a017e6005f5f0000744a48c00409400000000000000000000000102401bd400001d0000000000001beec0100a000074000000049440002f0001ec22a140040440007b000068a97d6000100000001dfd48000000000016ad0b5ab28000000000208000005af1c877f0a000068000000041f410c8500006822a3e017d94000005935e076ffd017da005f4000000005f4200000164da000000164d78017d000000001bd6565d91000000000000041f1759e5017d7828925017d08000000001cc7addd017e7800000000000000000000001dc4d017e40000730000000000001bd68010070002fc0007b0040000007a00000004e4e0001cc00000000054770270001f400000004210000000000016acc05af1e400000000054000005af26800fea000068000000041e80003b00000022a8d00005400000,0x406010d9100000000000004060000000000000ceba007f3c0101808aa2000000007fbc01067131084010e41311044c42100000016c30000000001170000917085d00093400000000000000000000000ada30138f400024000090000001f3c166460b000934000a411956c0000000009006190000000000fd00004c0adc502b81800024000000000000000000ad8300004c00014000000000001f3aa00005c000b5c0009d1195b00000000000000092000000000130000d58e44d0001240000000000000000000000000480185dc0000000000000035546af800ff900011c0000000402c0026f0002d00004c08ab4c0003500002810c7f00002800000000000000000000018e4f40185dc000000000000004c4d3cbc774690009c800000320a100026f0000280004c000384010aa0000280ad6500002800000000000000000000019433d01715000000000000002684d3cbc8cb3f650cf40000a0041980026800000000268000434000730000d4bc52900012400000000000000000000000004801bed4000350000000000071f29000ff900011c0000000402c002970003b422a14000384000350001d4a97cc00021800000000000000000000000008401bd300100a0000000000001bd6c0100a0002440000000402c2e896000238000980001d400075,0x2c10c940772c000000000000000000000002e8e400002c0000b0000c4000001f3bf877f8800000076fc81310904c48c000000002930000ac7701f00013c2e8c4076fe40004f00000000000000001829595936181dbf80000000000094afe83b7b3000c9c0000030cd1c000000002780035600013c000fc000271c9bb60771d80009c000000000000000016fb0a02ebf8000af0000000000000003d76781000a7001065000000000af0000000025800027000ff000005428a1f0a26dc000000000b800000000000289ad5ab4f800000000000000002f12100002d0000880000000407c0002600005400266000054000150002b494b0c076fb0000ad000000000000000018294c5936081dbdc0000000000094af0894afc000000000000002e0003270edf740010e0000001dbdc07719094b0c07719076f76000000000000000018294c5975501ebb80000000000094aeb800000252bf0000001dfd603b7b31dc0280010e00000094afc00029c04f4200000000000000000000a700000024b5b01be4c0106b000000000a701bc7c00ff727e3240000007aefc4657100000016c310000000011800029c94b0f00029c000000000000000000000023af2017f70000b5000000000a71f39cc76f4b1dbdcc0000030cda84c48f000000ab70f000000000ca,0xf04a4be000000000000000000000000000026acd09ab340ee2d0000f00000001c54401229305110000dd0048a56382c0000f14bb8c017d9000000000018c82ad07701000000000000000db00000000006017d0000ff1000000000001f398077fa6000018000000040080008800032005fbb000320000000001f88cc05000000000000000000007e00000024b0401bcf0a96f901bcf00000001bcec15c02000360000000cdf281dca000000016c32000318000000001b89ab1008efc0060290000000006e00000164d64593591dbd471dbe380000094ae90edf070001b80000092b1844c4fe00000005f940000000000000007810cfa04327010cda00000000000000001759fc5d68e8000000000780000040e99415be30000000003007b1701dc260000001def20003a8b26ea00017087bf0232cf0000be00000000000000001f18f35975280100c0000000000094aeb8000001dbd40000001dfd600005c000000000e31dc028010c60002f47d09504321c000000000000000000000010d0e01bf90000bd0000000601604321c76f2b1dbd440000050346e822690000007d0951dbd2c001060000bc10cb704328c000000000000000000000010cc4017dd00002f000000000001f3bfd768255d9e8800000320a600002f320b300029700013c000db,0x942e87a00009c00026000094000000000018887900009400026000000000001f39e0000a00180e400000af2f500000000027405fbb0000000011e0003983ba692ca625cfad1000000000000000001dbed5ab34c000f0000000000e6962c4c770100000001dbeb076fac002d70000003bae00000000011c0000e8aa78307714c00102000000000000000001dbe700007c00089000108000001f3afc0003a000378000002a9b2c00000000000000930003e80003a0000e04a56f00000000000004094000000000000be8401be78000000000e0000001293c40100a0001000000007b85c2e86d0001f422a890000e0000380000f04a517000000000000000000000000000023be9925e2001269000000000001294d80122a3051104a49f0048a8002800000f1885d701801c0003c00001c4a554000218000000000000003500000000007017d00000180000000000001bc9800ffe00001c00000004008000880001ec05fb00001d4000000000f44a55400019c05f5d0000000000000000164d9800000164d780000f40000001bc4965d4a017ea000000597588000420000f422a1e0001c8000000000f04a4be000000000000000000000000000024bbe2a5c804a4a00000000000001c5480122a305110000dd0048a96382c0000f14bb8c017d900003c,0xc022a2a00029c000950000000000000000022a19017cf40003000000000000017f4876f500000c0000000ba3c00009300000000093000274000c90000b828a1f0a26dc0000000000000000000000289ad017f780002e00000000000115704000ae0000b800000320a600004f0002a022a1400013c000ce0002a010d570771c0000a8000000000000000018293d5935d495b960000000000094aeb87700a0edf74000001dfcd83b82e0000000010c00000094bad00014c10cfd07705c00053000000000000000018294e59362810cc000014c0000094afd076f500000001dc66252c2c1deef0000001dcd300000016c9500014c10cfd07705c00053000000000000000018294e593628000300000000005394af2876f500000001dbeb076fac1deef0000001dcd300000016c950000a810cfd07705c0002a000398000000000018294e5936cc0002a000000000003b7bac87bb70000001dc66252c2c1deef00000182a420000001dcc40000ac10cba076fb80002b0000ac00000000001829775935b0000000433000000094b1292a5e6000000000ea5935b076f430000001dce200000182a2400008c94b3721ef6876f4b000000000000000018294e59383010c97000000000eb94aeb800023076fac00000076fac0002300000094bf300000094be4,0x23010cf504322000000000000000000000002e8e5017d580008c000000000951f39d087bfa0002fc0000030cea82e850000000000950a26a876ff80001808cbff0080ec0000000426c000000000016bce701bd0400000000180000000080e000fea00018000000320b09935ee00000005f4d01bd0400fea00001487c420434880000e0000000003000000000005017cd80000e00000000000017df476f2e000000000000002e5935ad000000001110000380000500403087bc6232cf0000be00403000000000001f189c5938780100c000000000003faddc0000021eedc000003b7be01dc80000000edf50252f30010c60000bc10cb721ef5c00000000000000000000019435f017dd00002f0000bc000001f3a5076f4f131088000000ce034000000ba2600029700013c001190000b97678c0002640000000000000000000000289ad00093c000000000000002e0a25d8012e10000b800000320a600002f0002d00004c00033c010ab0000a010d8300025805f770000000000000000164d620000a164d9000000000000017f4964e130000a0000000041942e8dd0000000004a0000a0000720002a010d560435a0000a800000000000000001829dd5935d410c970000000000094aeb810d2804325c00000004194000b0000000000e30002a03b855,0x1b876fe607724c000ca000000000000000001dc3a59754565d51000324000001f3974000c70001b800000004284000fa000000000f6000000000000003fc94be907731c000ff000000000000000018293d5935d48cba9252eb40000094ee44b375121f174000001dff043b85d00000016c95000000000000001b403f6d00000000000000000000000000007ae1501beb40108500029c0011f0967d40dd550001b40000003b4bc1dc370000000bebf00000000000017cf47cf5f00046006f7000000005f3d00000166d1c017cf5e3bd0017cf4000003bba30eee8c94b278000000041204c4fe0000007cf5e000000000000003d408e050770d4000000000000000000000023b0b017e6c01078000090010471f3aec77f981dbd101dc3501facc00000000000000f5000000000000003dc94bdd08eda805fa200000000000000001888635ab26c000f8000000000001f39841dc41000438000f70001e4000920772fc00000000000000000003d84764f11d93c0602a0000000000000000188863017d8c1dbdc0003dc000001f3a0c1dc320fd90c000000003483b89c0003d8000000000000000000025410cf500029c00000000000000000000002e86901805c000b5000000000001f3a78000be0002fc00000320b302e9310000000009500029c000db,0x4c14c550772900007a000000000000000001dc0600004c00014000000000001f3b200107b017d28000d40001e4000130000000009200004c000000000e8aa7b507727c00102000000000000000001dc060000f4010c3000350000001f3af00003a00040c000000040a40003a0000004068b0003e8000000001e8503e52172d4000000000000000000000023b30017e40010780001e8000001f39f4aa6ee1310fc000d3053190000000000004062200411c000000000e894bc0077280001020000000003a000001829420000f476f5a59366c000001dbd740003a3b79e800000000348000000000004068b0003e8000000000509c99b0770c000068000000000000000018299059372000000000000000003b79581ebb8076f701dbdc003fc000014000050000f80000000000000033495b2f0770ec000ce000000000000000018299b5935d41dbdc0000000000094af5894afc076f700000007b2380009e000334000f7000000000000001ac76f8d08edb8000000000000000000000023b6d017e6c000730001cc000001f7b3077fa427e328000ca0001ac94b5700000082ddf000000000000003207703f00046000000000000000ca000001888c101bc6400ff10003200000001bdd00104c1dbfa000000004120000fa0000000602200000000000,0x1d84a56800000000000000000000000000000bf4901bd34010770000000000001c6468b0d4000c1800086b1df2d944260002400c0dd0001d800076000354c14360fd85400000000000000000000000008401bec80108a08ec0400000304fe83283a00000000000144e3c4c42200035499927017ff4000d50000d44a5540001f8000000000000000000000000084017d74000350000d40000001bd68010321dbff0000000040ac2e8980001ec22ae10001d4000000000f47ce7f017d8005ff60000000003d00000164ddd0000f4eee6e0000000000094aee965d4a5935e8000007732a564d9b0000007ce960001c8000000000148cbed077344000c80000000003d000000000050000f400ff1000000000001f39f9dcc6a0000140000000430164d9b00000005fc5000320000000000fc3b89407b1300003f07b13000000000001839195938ec000000000fc0000094ee29839e81dbfd800000256c4400fe90000000011b256e24000000000e876f9e017d7c000d500000000000000001829a40000f4010c70000f4000001f39740003a0001b8000000040a40003a00000005f760001b80000000040894b24077010000000000000000000000023b07017d740102b017d74000001f39f477f4b144e34000000040ac00102000408347ee00032800000,0x29c2899800029c00000000000000000000002e86901bdfc010b700029c000001f7a7c77fd71dbf1c000000042bc4c490000000347f0000000000ca0000a010d0002b788289aa000000000000000001dbf00000a000115000000000001dbd207700a0000a0000002c9e680009d0000000010c000000000c900005410d570771c0000150771c0000000000018293d59382000015000000000003b7938b36c660a834000001dfcd8000e50000000011b0000000001500027404ea005af68347a20000000000000000169c2261dfa804e3b0000000009d1f3a6487be004330c0000030cdc00009d0000000010c00000016c9500027404ea002b788289aa0000000009d000001829cd59381564e74000000000001dbdc252c8a04330c00000aaff880009d0000000010c00000010d6e00012810cfe0771740009500012800000000001829bc5abc5964e4300000000000963558edf2300012800000aaffa40009300000000000000430001200001a56aa1a0770c400069000000000000000018299159372400000000000000003b79801dc7708dfcc22a5b0002bc05c2b013a4c00000000000000f800021800307000000000000000000000000000023bc101bd340102500000000000925e1d43ca7000c1800086b1df2d9436200024188512017ee000086,0x45894bb302fc6c05f961dbe38000000000018891c5ab555dbcee018118000003cf75a52c6d017e580000073b7d40011600000006022000000000000003cc000f3000000000000000000000000000024b1501bd34012f10000000000001c6468b0d35da21406f4d76288d9444d092c540031502fb58000f3004bc4000f300000000000004bc4000000000009c9b110d96400000000000000005afbc28b0c95da2116bcac7628659444c5ab2f00031502fb5013d1a017d70000f3092c54000000000000000000000000000017d70012540000000000001c6428b0c97cd16406f4c1cf2e4c9e89017d70002780a6a749c9b20000c087bf00ba40410d39000000000000000019366159367c000300000000000094b0000005c0000c0000000002e00005c000000000e3000278000cd0000c010d840771f0000b400000000000000001829dc593850000300000000000094afe41ec2d0000c0000000041941dbf800000004e3b00045410d3d0003bc28994076fb0000ef000000000000000018294c59393c00000000000000003b7a541ebb8076f700000007af502e88800045422a5b0000001dbdc00009004e9d00029c000000000000000000000004e7d0139380002400000000000017f98000be00014c000a70002700002400000004e4e00000000073,0x1ec8cbbb0001f8000000000000000000000023b2801bce4010900001ec000001f3c6077fa400022c000000ce1a800102000000000950003180007b000040000f3000000000000000000000000000024b9d01bf54000100000000000001c784012bb000c180008607ba0c1dece077138003530001d8000100000d44a525000218000000000000000000000000084017d74000350000d40000001bd68010321dc0a8000000042002e9310001ec22ae10001d400000000354495400fd85400000000000000000000000008401bfc8010ca0004280000000810c07f6b00035400000144f384c43f000354ab6bf017ff4000000001ec770270001f8000000000000000000000023b2801bf4c010840001ec000001f7bc877fa4000360000000ce1ac00102000000347f00003180000000032c338ad0573340000000000000000000000c829d01bde41ec4d0004240000000823415ca50003600000005309823b27000000523a800032c000000000e894c0107738400119000000000000000018296759367c76f5a0003340000094af7c0003a077008000000003480003a0000000010c000334000000000f494bea2c9e2076ff8000000000000000001dc050000f476f5a0000f4000001dbd743b7ca1dbd7400000252c883b8640000000010c00032400000,0xcdc00000000000000000000000000000000024e0301c8ec01313000cdc0000001c8f127f008437d024bbf1d6141b7a9c01bfddff04600433c000f30001f84a516000000000000000000000000000024adc1293bca976f000218000003051dc328b70fd854000000043102e8570001f822a070003180007e00032094bb2077240000c8000320000c90000018299459373000ff10000000000094b041fa9205937400000068572164dcc0000017b9f50000000000000032094bb2076f74000c8000320000c900000182994593740ede55000000000003b7955296955937400000051ca5164e760000017b9f50000000000000004c76f8f08eef005f3c00004c000000000018891c00004c0001400000000000017ff8000d60004840011e36813c0001300000005f3b0000000000000048094bb208eee405ff10435b800120000001888be5ab3d97b9f500000000000962cd8edf3c5ab3d80000051ca5164e760000017b9f50000000000000045404e3a0771c0000a800045400000000001829d059382000115000000000003b7b9894bcc252f34000000ee1d03b87500000004e3a00000010d3d00013404ea021f0804c490000000000000000001dbf00000a000114000274000001f3bb477035000134000000ee2940004d0000000010c00000016c95,0x1c895ad6077248000ca0001c8000000000001dc3a0001c975a9d0001c8000001f3d1a70864077308000006f86d0000fa00000016c9500000000000]⟩
private def c7m8 : T7 := ⟨290,128,#[0xdddd1111000001110005000100000001dd5d1111000011110005000100000001dd551111000011110405000100000001d5515151050101010000005100000001f5311111050101010010001100000001f3515151010101010000001100000001df550101030101010011000100000001f5310501003100010000050100000001,0xf7770005001100010101000100010001f5551111010101010005000100010001f5055101110111010005000100010001f5053101110111010005000100010001f3553311000500010001000100010001f3515155030101010000000100000001f3515151030101110000000100000001df110f01010101010011000100010001,0xd5d511d5010101010000001100000001d5d501010101010100d5000100010001d5555505010101010011000100010001d511d511010101010101010100010001d511d511001100110101010100010001d5055101510151010005000100010001d1d1d1f1010101010000001100000001d1d1d1dd010101010000000100000001,0xdf551111001100110101010100000001df550311010101010101010100000001ddff0111010101010001000100000001dddf1111000101010005000100000001dd5511110d0501010000001100000001dd551111050101010011001100000001dd1111110d0101010011001100010001d5dd1111010101010005000100010001,0xf5315511111101110000000100000001f5315511010101010011000100010001f5311511001100110101010100010001f511f511010101010001000100010001f5110501311101010101010100010001f1f51111010101010011000100010001f1f111f1010101010000001100000001f1f101010101010100f1000100010001,0xf7335511010101010001000100000001f5f71111010101010001000100000001f5f70101010101010011000100010001f5f50131010101010001000100010001f5553111010501010001000100010001f5553111010101010011000100010001f5551111101100110101010100000001f5551111001100110101010100010001,0xd5d51111454501010000001100000001d5d51111010101010055000100010001d1dd5155010101010001000100010001c5f5c5f5000001010001000100000001bfbf0015010100010101000100010001f7f70011010100010101000100010001f7553111010101010001000100010001f7551111010101010101000100010001,0xdd555511010101010011000100010001dd551515001100110101010100000001dd551511001100110101010100010001dd550d15111101110000000100000001dd115511050101010011001100010001dd110501551101010101010100010001d5f51111050501010010001100000001d5d55555010101010000001100000001,0xf1ff1111010101010001000100010001dfdf1111010101010000001100000001df5f1111010101010005000100000001df550111111101110101000100000001df135511010101010101000100010001df115511001100110101010100010001ddff0101010101010011000100010001dddd1111050501010000001100000001,0xf5315511111101010001000100010001f5111111550101010011001100010001f5111101551101010101010100010001f3f35151010100010001000100010001f3553111001100110101010100010001f3511111111100110101010100010001f1ff5155000101010000000100000001f1ff5155000001010001000100000001,0xf5ff1111000501010001000100000001f5f51111010501010001000100010001f5f50101010101010055000100010001f5755111010101010011000100010001f5553111111101010001000100010001f5550101010101015055000100010001f5513111050101010011001100010001f5511111005100110501010100010001,0xff550111030101010101000100010001ff131111050101010101000100010001ff130501010101011111000100010001ff110501111101010101010100010001f7771111001100010101000100010001f7751111010101010011000100010001f7551101010101010055000100010001f7035501110101010101010100010001,0xcddd5555000500110000010100000001cddd5555000001110005000100000001c5f50101c5f501010000000100000001bfff1111000500110000010100000001bfff1111000001110005000100000001bfbf1115010101010001000100000001bf150101bf1501010000000100000001ff551111010101010011000100010001,0xd5511111d55111110000000100000001d5511111515100110101010100010001d5451111d54511110000000100000001d5115511450105010011001100010001d505d505510151010001000100010001d501d501510151010101010100010001d1f1d1f1010101010001000100010001d1d5d1d5010101010001000100010001,0xd5f55151010101010011000100010001d5d555d5010101110000000100000001d5d55555010101110001000100000001d5d55155010101010011000100010001d555d555010101010001000100010001d5555555001100110101010100000001d5555555000000550101010100000001d5551111450501010011001100010001,0xdddd0111111101110005000100000001dd555555050101110000000100000001dd555555050101010000001100000001dd555555010101010001001100000001dd554555011101010001000100010001dd11dd11011101110001000100010001dd01dd01110111010101010100010001d5f55151050501010000001100000001,0xdf110301551101010101010100010001dddd5555000101110000000100000001dddd5555000100110000010100000001dddd5555000001110001000100000001dddd1555010101010000001100000001dddd1155010101010001001100000001dddd1115001100110101010100000001dddd1111010501010011000100010001,0xdf555555010101010000001100000001df555555010001110001000100000001df555555000001110101000100000001df555511030101010001000100010001df550111551101110001000100000001df11df11010101010001000100010001df115511050101010101010100010001df115511011101110101000100010001,0xf3555155010101010011000100010001f3515555111100110000010100000001f3515111111111110001000100010001f3515111110111010011001100010001f3115111111111110101000100010001f111f111101110110101010100010001dfdf1111010101110001000100000001df555555010101110000000100000001,0xf5153111050501010101010100010001f5115511111101010101010100010001f5115111111111110101000100010001f505f505110111010001000100010001f3f75155010101010000000100000001f3f75155001100010000010100000001f3f35555000301010000000100000001f3f35151010101110001000100000001,0xf5555115111111110000000100000001f5551101110111010055000100010001f5515151050101010011001100010001f5315511051105010001000100010001f5315511011101110101000100010001f5311511111101110101010100000001f5311511111101010101010100010001f5310501111101011111010100010001,0xf701f701010101010101010100010001f5f70505111101010001000100000001f5f51111111101010001000100010001f5751515010101010011000100010001f5751111111101010011000100010001f5750505111101010011000100010001f5555515111101110000000100000001f5555505111101010001000100010001,0xf7f71111010500010001000100010001f7575155010100010001000100010001f7555515010101010001000100010001f7555155010101010001000100010001f7550505010101011111000100010001f7535555010101010001000100000001f7375515010100010001000100010001f7115501111101010101010100010001,0xff551111011101110001000100010001ff550505111101010001000100010001ff550155030101010001000100010001ff151515010101010101000100010001ff150505111101010101000100010001ff150505010101011111000100010001ff051101110111010505000100010001ff051101110101010101010101010101,0xd5550501515501010101010100010001d5515155551111110000000100000001d5115501551105010101010100010001d5115111511151110101000100010001bfff1115011101110000000000000001bfff1115010101110000000100000001bfbf1111010501010001000100010001bfbf0505111100010001000100010001,0xd5d55555011101010001000100010001d5d54555111101010001000100010001d5555511111101010101010100010001d5555511101111110101010100000001d5555111511151110001000100000001d5555111511111110001000100010001d5555111111111110101000100010001d5555111111111110005000100010001,0xdd550511551105110001000100000001dd550501111101011111010100010001dd550111555501110001000100000001dd155511111100110101010100010001dd115511551105010001000100010001dd015501550111010101010101010001d5f5d5f5000101010000000100000001d5f55151050501010001000100010001,0xdf554555111101110000000100000001df111111551100110101010100010001dddd0555111101110000000100000001dddd0515111101110001000100000001dd555515111101010001000100010001dd555511011101110101000100010001dd551511111101110101010100000001dd551111551111110001000100000001,0xf5155505111101010101010100010001f5153111110101010101010101010101f5115501110111011111010100010001f5115501050105011111010100010001f3511111111101010101010101010101f3115111110111011111001100010001f1f55151111101010001000100010001dfdf1115010101010001000100010001,0xf5f55155010101010001000100010001f5f50515111101110001000100000001f5555155111101010001000100010001f5555111111101010101010100010001f5551505111101010101010100010001f5551111050101010101010101010101f5551101111101011111010100010001f5335511551105010000000100000001,0xd1d15151111101010101010101010101d1515111515111110101010100010001d111d111d111d1110001000100010001cfff5555000301110000000000000001cddddddd000101110000000000000001c5f5f5f7000101010000000100000001f7511111110101010101010101010101f7153111010101010101010101010101,0xd5555505551111010001000100010001d5555111050501011011101100010001d551d551051105110001000100010001d5515511111101010101010101010101d5510551d55105510000000100000001d5115511511111110101010100010001d1ddf1ff000101010000000100000001d1d1d1d1010101010101010101010101,0xdd550515555501110000000100000001dd550155551101110001000100010001dd155511111111110101000100010001dd155505551111010001000100010001dd151111551500110101010100010001dd115511551111110001000100010001d5555511551105010001000100010001d5555511501155110001000100000001,0xf1f1f1f5010101110000000100000001f1f11111111101010101010101010101f155f155110111010001000100010001f1515111111111010101010101010101f1315111111111010101010101010101dddd1115111111110001000100000001dd555515111111110001000100000001dd550555551105110000000100000001,0xd5555155550511050000001100000001d5115111550111011111001101010001f5555511010101010101010101010101f5515151050101010101010101010101f5515111111101010101010101010101f5513111111101010101010101010101f3511111111111111111000100010001f3511101110111011111010101010101,0xd5555115555511150000000100000001d5515511111111111111010100010001d5155111551511110101010100010001d5155111511111110101010101010101f1515111110111011111010101010101f1315111110111011111010101010101dd555511551111010001000100010001d5555555511111110000000500000001,0xf5511111111111111111111100010001d5515111111111111111010101010101]⟩
private def c7e8 : T7 := ⟨290,484,#[0x274582110a96b8000000000000009d000000000006b95bda748f0000000000002102c0132b000000000006a1d403833d69d23c2a17d6b95bc0000000007cc90120a96b4000000000002a55a000000000006b962da748f00000000000020f740132a000000000006a1d402349500007dd160a00007c0000000007ca6e850a96c00001f0000002a55b000000000006b961da748f00000000000020f51c113b00000000000a52d3823491000001d05de00007c000000000780007f000000000000002000001e000001b69327676480000000007800000020ec8012da00007400000091ce82347d0000000e1df00000000000000054a101a0000540000000005400000000001b56526b95d000000000b0c00000283ff0a10080000000000039e324000000a9514073de0000000001d00004c05cd6000000000000173c40000000000005ccb0a44ac000000000000000001c3800001700004c0000008d1dc23473000000000000000e40001e00003419c9206725400000004b9c00000000001a749069d244000000000000000d4cfe24000000000000000071fd24002b1000002d66280000280000d000000a0ffa000000070e600000000000000001bb2fd000001cbbb400000000000bc65e400000bca67000000092784000000dcb78002b5000000012d2,0xcbd3c30c0900083e600000000000000001bb340000001a878600000000000000000000009961d4000000056208d48f00000e3b9ef00000c0000300008413eaa04fb440000000000000058000001bb30d69d35800000000000000008d180c012dd00000000000004b700004d00000000038000000000210001dce78e008d2d000000000000e78e4000001de75f779e4c012dc00000000000b05f588e45c004b7000000000000e795a000000000b200000000077000128e78df39e31c000000000000004a00000023460779e48012dc00000000000b222908e45c000000012dc000003403d90000000036200000000077000111bc3490a44740000000000000000000001a74c6000000000000001140000025559813e7900000000044004c11df7b6000001df8310a45480135700001813e9700000000000000000000000000000cde60c09180000000000005cf1000018a1005000b140000039e31423725000000002c50002dc00080000b1405cd6000000000000000000000000000005cce0a44b8002c500000005cce01ce5ca1005000b140000039e31423725000000000000002d80007e0000334bf7c08d24c00000d2fe1400000000001a748469d2d00000000000000000468cd8000002350c40000cd3009800000000000002cc0000700000c,(expand 15 65 0x68df45f3000000000000f2340000000000de232a1a66c000d372d474012fe0000a4f29091e0c2372c30000780001a000f6483d20d00023400000f4bf40002d0000d91a74a37f8e0800f4189c180000000000f22a2566c99b50003b80001900f7028e4d20002240000f4d5800000000c1a74a269d41c0d069d20c012f12346f2800000004d3000f1c000000000180e1a28d18908d2288d1e890000000000000f1ca90a8d1824c02c01317000a1340007c0001d80f682119c8d1890c58ec07f149000000000000f1ca90900000b234609000000000f1c3b5a748c00c1300007b0001d8e61700000000000000f1dcb065d08d3740f792247326be29dc012ec0001dc00fb26edc8e46c2c347dc0000000000f4c657000000000edc0000000000000f68000df000000d37800007e2610c57b04000000000000f1c3900139eada40001b091fcf8237c908d1ec00f1a031b4b3dd400000d0b3daa127822800000000000f3610b4c8fba4000bb80007017cfa502374e08d3400fde0001b400000d),0xd4a6e8901c4240710a00000000000000001a752c000001a748e0000000000001c435a748d00000000000091e3400035000001a749300020c00083000038a6e1229b8480000e000000000000000024e29269d23800000000000000000000dc012e70000000000e0928f4237740000000037a0002140000e0000385820d0002940000000000000000000000000a401c644000000000000000001c3c40138c0000000000000565c002be000038002ec0000b80000e000098c9010000288000000000000009f000000000a169d47000000000000000007fd9d00132b000000000006a1d4014f6a69d23da776d000098000260000c819d78000000000000000c800000000001d1a3201c42c000000002b00003201c40c19d34000000000001815ccca28b000002eb92a0003c000000000034a6e8a0000c80000000003800000000001ae5896b962800000000034000006b96100000d00000000000091de1a74b10000000712c000074000000000c08d214328a2c000000000c000000000001ae57a6b97440000069d2d48d18c6b95e48d18c00000000000328c2c00000000002c85680003a4000000000848d211000248000000000000002a000001a74ab6a6a0000000000000000008d180c012fd0000000000029b8600004d0000840007400008400000,(expand 15 65 0x3180c5db6000000000000f0cdae033744372dee000000000002ff4e18a100701c684f39e3180000a3180719f000bed0000703973010dcbb800000f13c000000000c1a748077a04400e2150afc13e88000bafdce98000870002e800918000000813f120000000712f100000000000000f1a7743000001ad777200000000000f1c48c000000001e300000000033c00f131a776809ec000137c8d18903379c000f01b425803392cc02f4f6801332000ebc00004f00030c0fb328d18908d29a0b05f531120c8df470000000000000f1ca93300000b13e89000000234ea8be2a540000023f473400000169f6cf3c21000000000e8000fe03028f0000f80ef00000071a74bd6b98ae00000000000000f2509a0000ba0c1722e80000e0000c380000000006f00f6989862000000d6260b40000ae27d6267e0000000000000e1c390000bcada4000b90927cdc002e90000e400f1a0366a3b2d6260bc4000000002f2658f4c9920b0fc6118efdc5000000000000f4850500000a22e32d0003650002d40f192),(expand 15 65 0x141df57fb6f0cb8000000f01bc32b000148000f6f2dd4002c7000b10edccc80000914000301000b140000880000a83f2740000bc00000e0302380c091400d01c3c4000ce00000f6f0ddc0029c4000160002ec00fa80002a0000b4dbd43f0c0afc0000f33800000000b1d76c175db500d0484fc4000000000f578c0062f30001540036a0fb63460b0000bc8302040c0850000f0302370c0b3cb0c0810000ce000d2e001708092f100016000368e8b000164413eaa04fa3800f013e8b00015a800000000144000f250b000001700d5623920082f00000000036d400000000086000fe013f1104fa380e14400000813e8b74179540000000000000f250afc000170c380001274002ef000000000f380000000001800f1303028101c3d8e71380000000000e1a74960009131a74d80000000f1c3a8a102ba11200004c00000030f23e000000000830f803029301c3dc807138000000000f1a74960081a74d8000000c1c4d5a74d9500000000000000f11c0004c000001af74b800000000020f),(expand 14 69 0xa0524ba00000ca0004e2b841c3bc00029000da400000394eb0d13c3000000000d1815d0c44e50c3c04b38a0000c8483d27500023c0000e840002a0091a74a78f281b80000000000000e489c1800024b41e500004d000084e6a000000000b1c08d262091c0000000000c0720213280000c09790012fe0001ce400000004c7c00e40000218000e3d1c000000004bd08001240ae480e061be1d8000000000e21ac806138d0c08dc0134e2225521ae19072ea760000e500000e13b10000208dc1e600036c000dae01a755b69d568c012d80520000000058b98003560000200e2bb00002c0000db00002ef29df76e1d740006100000e3122dd52d57c00000e0be467000000b578c0037f00017c002bb0d2c0000b0000b5013e8604fa380e013e8b0071140000000000d1840051700000000014d77df4c002f0000e4200014488600005013eb8604fb40000140e01bb34b69d5540d017c0001700a1724d00000000a4200013400084d),0x30a6f0a00026c0000000003800000000001a751a6b995800000000000000002509ac0000c00003400000004e5c0000c000000000180000600000000020ca6ef901c4240710a00000000000000001a7519000001a748e0000000000001c414a6e1d00020c00000091fe000095000001ae5ac00020c000000000808d28201c4240710a00000000000000001a7519000001a748e000000000008edbada748c00008000000004e5400095000001a74b80000800000000025019d0a00000000000000000000000000002a5b301c5b4a6e1e0000000000001c5c424745067424071d5091d14000940000000744f0004dc00000000030ed7bc08d2480000008d24800000000001ae57b6b990000000000030000002509ac0000c234630000000f47dc00000000000071f2000070000000003a0b0612181764b061200000000000000001ca8ee69d23001317004c5c00000b0605c000002347f000000004d1400000000000001110003a000000000074df5890000a4000000000bc00000000001b572401c3bc000000000a400000394c700002d0000000000006749000015000074071150000000001d00006cdf63c000000000000001c0000000000000e2b812825c000000000000000037d474012fa0000a400000091e20234760000780001b00000000000,(expand 14 69 0xf1909550000fc80000000000000ebd26425e000000000e250a586bc000000000b1880030809160002ec0000cf0000710000a4ce90c70000000000ecc000000091d1aa56b980b40000000000000e1c60c012e7ab883a48073cd0002b0e130000a4000b29000038a6ef70ecc000000000be000001a8748f573e940000e32241a0012e700000e565c00631500003800303e840000e000a3819d09067424de000000000aa8031c4340000e0000e1c3a80612e70000000000e672640010900ca110601c3aa80000e0001f0ede6d23b5b480010be01ca98e69d630c0dc0132c08ae0000000057c24000000001f00e400001f00007cc0000d4ed7bb01ec3ec071c300000e1ca398c000001a758be1c2435a748c0000d4e4e7c00072fc041ec0007b0000c348d2250002940e4e30000081a75236b896580000000000e484fc40080565c002bd000c340036a0000b4dd0000a4582a11000000000000eb0000000000b1d1aa101c3bc0da400006ef9203bf2300c4b43711a0000c9d8c7b20000a400000e),0x13c3730108d2e40000000000000000000001de76b0dce440004f00000000000250cd48d195000bc80000039e3180000000013c000b4000000001350003a48d2463113940000000046000000000001ae5996b96e02a54504faf8000006b98548d19c000000000000001d40000000000092f48000000000e900012cb06393113a88d1cf00000000000000001ca93869d3540004b23473400000be2a588d1cd000000000000001d400000000000001110000000007501c4c83028d0a45400000000000000000000001d05d001c4c80000000000000000761a91d8767bca7e8000003b5e09df7b50a4744000000a4740000f6000115d879c01ce8c0004500000000000000001a7493000000000450000000000001c6c5a74c3000000000c200011c002fc000000073a801c4c400020000bf88d24101ce8c073d200000000000000001a749369d24da74c200000000000251521a754000000000000d00fa4002fc000000000000c08f8001330001cc291300000000000000000000000000000235703611800000000000000000cdb414013750002f800000b88939bc32e0c0af8291300a48ac000730001c82913008d5c000000000000000000000000000063e214000000000000000063e214013740002f400000b8892dbc32b0c0addd05d00a473000072,0xb0df5f00000b00000000000000000000000000bd01c5f0000000002f400000020f04013d800000000000b88c2c002c400015c0036b00015c0002c0000a813eaa0000bc000000000000000000000030238000158000000000a800000148fa88e45e00000000000000188002f2000158001140000000002a000090524a037d88000000004b740002d000001f983875db680000000000000000489bd00000000000000000004fc0003700001566482c00000000024000060302f90c09200000000013c00000000001d76c96b98d40000000000000000250afc000550000e0000000001700004f000060000180000000001800012813f11000164000000000000000000000013e8b0a45540005100000000000250cd40001700000000058000128002f0000000003640000000008600015492eee0175b800055004b74000550000026488c8edd9c000000000000000048519c0000000000000000004f366b996000000000b5000000000ee00005813f7d00005800000000bc000000000001ae5766b96c40000000005800000283ff08d2530000000001639e5a0002ef00000000038000000000180001308d29b01c3d8071380000000004c000001a7496000001a74d800013000000250cb2346cc0000000000065fbf80004c0000000e1c5000001a749d,0x2019cdd0672540000e00000000000000001bb3c32bb2ec00000000000000080000200001700000000000235cf08ea0c000000003790004700000e0001369c99b04fb380038800000000000000000383ba053a800000000013400000000ae00031300000000000000c3000000000134002fd000134000ff000030a104e77de600000c000c4c00000000002485104bc9c00000000000000000086cec000000004800000000577000000000030003c90003100000c004c5ca104e0dcce00133200000000000000001de82d69d2300131700000000000b0616000000234734000000f43e4000000000008d47d08d2a001317000081d8798761d80071b20000000000000000014f6000000014efc0000000000069d3848d1df00000000000000178002d0000080002d00000800002000005013e8604fb400000000005000000000001d76c96b98c800000000000000000001840001700000000000000170002e8000050000380000e08d18a00005c13e8604fb400000000005c000170000024850b8d19800000000000000000468d8000017000000000000001700011e000002647fc0001548d18a00033c372fd08d1dc002fa00000000000000001ca8f7779e14000cf00000000000b06158000d0000bdc000000000000000000033c002f7000314000e7,(expand 14 69 0x4980012800000de415b00000000d2b8f1512e20ae73c4000000211ace130d00003c000d4b88234740a4980e1fd01c8c1c000000004940e1280ae1f80000d2b87e0073903f53abfc00000000d6be1b5a878db274000006a1bd8823509000494e2916701c814000e4ec82ca640a021b9208727a59c57e52f4e10013b2cde1dfc0000000000e56240069000024d7281cdd0940008d380014a000000e7432000000000d2a8d5061590000d838000000219c40e16230000000000e56400035b00b3c0743c04fa3c40000f000d3400e14a0a998400000e34d00061d0c45351000000000c6bebc5a8a110c6a284400035804fae00e74380c08e00009ed0003653bde200e36c0000000000d035100036400000e036800577000af8e15dc0027be04fd34002da0ea80000e0004b8abfe020000000e02358300719abfe025f224d819d8b00048800e05624002b9000c2b90000249900003413ea8604fb40000000e38000000000b13eba9213680c04fb680000d00c172d700000000a380000e00000dd),(expand 14 69 0x242efaa00000c02a5db51c4480003208dd498001340127c4e9000000000a8d1a4000090b49f1000084cc94434d01c72c9439e50000000000000e1a749e01c3fb5a75040004cc00e2509e1a756ab01d494278000000e71c9000000000d4c80bbfa090918ca137d5700132e40001640013201ec3a4012d900000e8d1a4237469000000049f1e070b071208d540d4d2400071ca8ff679d41c0001c0000e70000006b99388ee4c70003a40000e4ffc0000000b6193c00000a1e4b055e908d37400000e0247570004e8b8e4592c17a4000e2556dc013e81c69d90000790000eb05e90000000c12c0000000000d1d8b05e908ad54cb05e900000e1ca390469d3a400076e1d800000b06b1d801345169f68e12f000000000c1290411a44a1010003780e0e5014c8880000000000e1c45001738c000da0000e3e4e4c000b3000c1a400000000000e690001a44a1b40001b4000000d0e112822c090361188012fe00df000070004c7cc000b30001a400e6900000000000d),(expand 14 69 0x608d27a0000bcc000000000a800e1a757b66b97dc00000000e1c61c52d0000a8000b4e5c0004f0a60000180000b180001b0d9f5f30000000000e0e23312827980006d00000000e37d478012ffbbc0007017cab200cde8000224e6c000000000ba8df63c081c0000000000c0f81282780002ca0000000000002e101c012fa0000ae800000004c8000e500002200006bd0608d2bb0001c0da800051a757767b97dc000000000e2101806250000a80000c4c740004f00b600001800000c1a48d518900022400000e01ca9d80004e8c021018013280b160000862391c648d1890000000e690000000000c8830330009880716800000c1a7349e000001a7508e202f45a877100020ce91ed400087b000001ae5db0e69d24781783d03d2c81e77e0000000000d01a750969d27b800000020f3c01e35300020c00000e91ecc234e3000d1b565f000000c748d25b70003c0000002e39358000000000e1a74a26b96040d1d2346280000c6b99388e47100d4ee3e90000008da19800000000000e),0x38e5449000244000000000000000e0000000009d01c3b80000e0000000000001c5c0000900000000000006726000109000038071e9004bd4000000000c8a6f3e00000000000000000000000000002a63901c7640003200022400000020f60013290000c800000091e2423492000000000b60001f800000000078a6f3e000000000000000c800000000001d1ab86b99600000000007800000020f5c013280000c800000091e20234920000000003900007800000000038a6f3e0000780000000003800000000000a6ec96b996000000000000000006be1580132800003800000004c80000960000000003900007800000000038a6e3a05de780000000000000000000000c9057004c980000e000000000000210f80132600003800000004c7c000fe00000029156004d58000000003f88d18901c5300000000000000000000000234fe01c52401393000000000002509b88d1b001c7d0000fe004e4c00000000000000b301c524000000001d8b05e908d3c00139300000000000000001ca8ed6a204c0007600000000000b062183d198d00fa4000fc000000000000000021f09a0001d80000000006cdf657000000000000000bc000000000000e2b801c3bc0000000006c0000014906c013600000a400000091d1c000150000780001b0000000001b,0x92000ca2751817608d28b00000000000000001ca8ee000040248008d22c400000b0623000000000000605d818181000000000000237580001d4000e80001cc0012800000000000000000000000000002a5ae01c54c000730000000000016079cc8fe7000280000003b5b783732701c764291670003e4000000002780012800000007153000000000000000002a621000000ed6db0000000000016076270458000278000003b5b6c3731801c765d05d8128278000000001c8001280a96b800000000000000000000000000001c5480007200000000000160760c8fd800027400000a52d6c3732701c760291670003e0000000000a4582c80000000000000023c00000000001d1aa17fd960000000000000000037d474012fa0000a400000091e042a57d000264000b90000a400000000038582c80000a400000000038000000000000e2a16b97fc000000000000000037d474012fe00003800000091e05bc35d000038000b90000a40000000020c582c9000278070ee00000000000000001a74a9000001a748e0000000000001c3b5a748d00020c00000004e680003500020c3126a00020c000000000348d2110000b00000000003800000000001a758700980000000000034000001607e80000d00000000000239464000d7000034000380000a800000,0x78a6f3e0000000000000022400000000001d1ab86b99600000000000000000020f6c012e40002b000000091d102350c000000000130000780001e0002a8a6f3e0a98e400000000000000000000000010d01c760012e400000000000020f70012e40002a8000003b5c6c2350b00000005cce0004e4001390002a0a6f3e0a98e40010d000000000000000000000001c760a6ec900000000000020f5a4e2db0002a00000072ef102350900000005cce6b9608001040000383d10d00026c0000000000000000000001ca9ee29bc44000000000000000e067224012e7000038000000f43d40010b000000000400002180000e00003819d0900040800000000000000000000000010d01c4380000e0000380000001c74c00081000000000001815d86063b000000a11050002040000e00042c8d18908d24c0000000000000000000001ca98100050800000000000000000000db4bf850062480010b004e4c0000000000000040234624013930001f0ed75208d1b80010b00000000000000001ca8ee69d45c000000001f00000023489c013172392b000000004e7c00000000000000400001f00007c0001f0ed7bb08d434000fe000000000000000002350901c3e00007c0000000000001c4340132c01c550000003b5e5800000000000000400001f00007c,0x50291330173c40000000005000000000001a759701c7e8000000000000000002112000017000050000000001700003f000000000180000600001801ce8c05cd60000002912e00000000000000001ad14b01ce8c23474000000000002f4e1c012df01ce8c0000008d1dc23474000000073a303d27c070fe000100292110002fc00000000000000000000000e1d601c4bc00040000000000002515488d1c20001080000039e55c000400000000000000044c0015400004c2921100004c0000000010000000000001ae8236b96bc00013000000000006ba3408d25400004c0000039e55c0003f0000000000000006000018000100373d00002fc00040000000000000000002a80301cf2000040000000000002515208d1cd000bf40000039e564000000000000000001c648070f800019dae2926b89c807193000000000000000000de0a00019da753300000000000250cdda75a0000f080011287c268000000000000000000000000067000038c90c70000cc00000000000000000000000009d0002c40000e0000000000001c7a0012e70000000000000565c0744b000038002da0000a80000e000224a6f3e00000000000000000000000000002a63901c7640008900000000000020f70a6e600002b4000003b5c802350d00000005cce00022400089,0x11c372ff08d1d40005100000000000000001ca9330dcc480000000011c000002393a0a10090000000004700011c0004b000000003f30000000141c0001343736708d2e00004f00000000000000001ca93869d2700004d00000000000234680234a80001340000039e71c00000000000001430000000007c000134373d10003180004f000000000000000002a55601c3e00004d00000000000250a608d1cd0001340000039e5680000000000007192000000070f8000128b05e908d2d000000000000000000000000cde203392c000c3000000000002347588d1e2000128234b4000000000c3000000000b3000000b05e90000f82913000000000000000000000000000003030a0c09100000000000000000761d70013df0000f8000000dcb89bc32e0173c4002df0000f8000700000f4291300000003024400000000000000001d778a00000014eab00000000000a22b9c302400000f400000091d1014eab00045c002ed0000f4000f708d298291300000000000000000000000000000234a60a454000000000000234a6a22a3001372761b9c000003b5e55bc32e0173c4291300a4970000f90001ac05cd6000b7c000000000000000000000005cce01c4c8002da00000000000761dac00017000b68000003b5c7400301017338000000001ac0002a,0x164302810000000000000000000000000000302ae0c094413ed1000000000002f4ea8a102a0001640000008d2d0000c6000000071a60000002354d0000288d1d900016400000004b700000a000001a748269d3580005500000000000b05f580000a00000000000004b7000146000001a74850000000000a00005813fb80000580000000013c00000000001ae5766b96bc00000000058000006b98b00005500005800000004f300004f000000000180000000001800005413e870000540000000000000000000000372ed0004680001500013c00000250b008e4e30000540000039e5200000000013c000b4000000001560001340cdb60336b80004f000000000000000000cdae01c3e00004d0000000000001c3dc8d249000134000000dce9800000000134000b40000000007c00000013e9a000000071a100000000000000001a7743000000000ca000000000002f5098000000001300000039e59c00000000131ae85c000000001520000008d195000000002f200000000000000001ca9310000000004d00000000000b22488000000001340000000033c00000000135a7768000000001510000008d19500000013e8800000000000000001a7480000000000c4000000000004853d800000000dc00000065fdc8000000003108d4680000000014e,0x1d9b52ae08d1dc000c3000000000000000000de870378b800000000000000002f919c0164f000dfc000cf00000000000000000003260001d80007600015030270000150000000000000000000000001371004db0000ce0000000000037d59000000000338000000674bca1007000150002ec0001500008a0000a83028f0000bc00000000000000000000003023801c6d40002a00000000000250cd43025a00000000000000188002f2000160001140000000002a0000e03033704fb440000000014c00000000001a74806b97000000000000000000250afc000550000e000000000170002e80000e000038000000012f10000288d1d90001640000000014c00000000001d76c901c4fc0003800000000000250afc0000a00000000000000170002e8000028000380000000000a0000288d1950001500000000015000000000001a748001c4fc0005500000000000234758000000000280000023477013e88000028000380000000000a00015013f6500000000000000000000000000003739e03393800089000000000002f4ea80005400016400000091d88000c6000000071a600000000089000150373cd000150000000000000000000000013f3900021c012de000000000002347580005423476000000091d888d2980000000011300000000087,(expand 12 81 0x110bd53c00c090c000c031265511000000091840000000a184012e1000b6f0c4800038500011c7465000158a8e000180193fb50c091800c01d76c5601c4c800000c01808e46100a35400000004bf71df7b50001c800713201c59cc07167000050c13e860002240c013f3390005200000c0180000170950000000094f6c00040000c40000163c0008600005c13e860173c4b03022b701c7e8000c01800001785000000084f6c0004000b40000513c000860000c5ca104f04fb4c1700005c81a2875f8d191000c0468f540000a5c0000074f68000c40a38004154012f1000b140372e20173cc40000000000c11b42d701c4c80c021130000817000c0c0000cdcb8800050a14000301091400008800a14813fb604fbb10000000000c01bb344000148c0180015306000348000c4f70000582004d9ddf7b5c468000f2093143736408ad1dc37306000c01ca8f469d27bc50000008b06154173e8923473400c33c00068d474d000315a749cc),0x3813e860002b4000000000000000000000013eb801c4280000e0000000000004fb680001700000000000000188071f4000000000420001600000e00005c19cdc0001500000000000000000000000a6e4a004c5000017000000000002347100000000005c0000023478801332000000000420001500132600001819cdd0000180000000000000000000000a6f1d0213c4000000000000000e0000180001700003800000235d088ea1200000000041004b780000e000020a6f0b29bc94000620000000000000000294c5e69d560000000000000000000002000063000020000000001700004d000000002fd0001340131d00018ca104e29b9788d1e20000000000000000294c5e2346200006300000000000004b600000000018c00000004c740132c000000002fd004f3c0131d000030a104e29bc940000c00018c0000000000294b8c8d1b600000000000000000004b600000000018c00000004c740000c000000002fd0003100000c00017019cde29b978000620000000005c000001ca8e169d5600005c00000000000b06160012d100000000000000001ca8e1000000003f6004b700139400011cb1912091e480006200000000000000001cbc1269d3880004700000000000b05f8819c99000000000000000005b809000000003f500011c19cee,0x3a08d20008d3688d20000000000000000001a75098d636a358da0003bc00000b2239c0000023481000000004d14000e80000000012d000000000000001f80015500000000000000000000000000002a5c901c5a40008001c7340000001c574000820004d00000008d388235940000000e2f6000000000000001d4b1932091ec40134900000000000000001ca90100000c0134869d27000000b061c8000e80001d4000000001d4000000000000012b0000000000001c3e0b77f40a99d02a62b000000000000000002a55d01c3e00007c01c3e0000002509e08d1fc2509e00000013195c00000000000071bc000000000000a99840000000000000000000000000000000002a661440e353bde200000000000440e372860d809bb4000004ef78a5034904fbfa88a490c09f8582c900036c2a66100000000000000000000000000002a66101d0c8000db00000000000021c1401625000b7c000004ef7880035d0002b4002df0000bc00092000af88e80f000b8c000000000000000000000000351000d8400000000af800000000b9800577000000000000015dc002be000188002da0000a80000e0005248e5990005240000000000000000000001a75a3000b04015b6000000000000056d800000000b0400000958366502c923496007493004f5801326,(expand 14 69 0xa88d2bb0001cc0f8221c0002a000b21018512fa0000a8000d4c7c0004f0a218000dd0000c22884d1a80003d40000e0f8009897c0008b00000000e210180008aa2346a800000004ec7c0004f004d40edd000000000b808d271088d3a0000860000e1c2a9680000800007ec0000000000023e4680000ef00008e39c0057c000001a7498d01ec0013801c3f8ee2ad000000000d234db061eda75080000c1c3a806ef00020c0000c8d53c0007b00c12e0000081e8465a150004d800000e02a55e01c5a0b8808d534000b1c584000810b4d8000000001ce82a62b0000000ee2ab0000000000e1e48d2b600a4d80000000000d2a255e01c59800086e21800000250bb988d2060004d8e1e45a86600000003e4e00e0808d2b608d5340e860000000000c2a55e007800008400000c1c3a88d720400008000000e1e0070f8000b14b00000097c8d25b608d534000000e86000061f01c40409210000000000c250a048d1a100d7c000000001dcc070f800000000e1800000000000d),0x3819d0a00040800000000000000000000002346f01c5b00000e0000380000001c74c0008100003800000328be8605c5000000b6391000204000000000288d1b208d67c0000a0003bc00000000001caa1f01c3ac0000c0000000000046900c0000000002800000004c6c0000c0000008d1b80000280000000003819d790004080000000000000000000000071d80210e80000e0000380000001c58400081000000000001815dc60642000000b62c7000204000000001eced80301c3ec0009700000000000000001ca9790001ec000970000000000001c3a9a748c0004f80000000039c0007b000000001120001ec000000003f83d11008d24800000000000000000000002346f00021c2346f0003f80000023481c6059c2349f8000000f4620000000000004c5e6004d24000000001d4b066108d3840013c00000000000000001ca8ed69d2383d18d0003f000000468e04013450001d400000000000000000000004c65e0001d4000000001b80012400000000000000000000000000002b920020fd80000000000000000cdb4100138e0c091c000f98c27540cde708d564000e60000000006e0000a88d1fd0000bc0000000000000000000000000f80210dc000000000a800000255640013600000a8000000f43d800015000218000dd0000000002a,(expand 14 69 0x4dc19d0900000d02a63952108017721000d20f705a6e5f067424000e3b5c7c2350d0cb600046dc001370000d4be68d1818a89433dd0000000000000e1ca98c00008b1a758a0000d400e2509e060604b01d400000000000e2fc2509e0606c2a0002445240a0e021a5ae020f7c012fef0000000000001ec5c40009139515e4b94136eff01c7543027fe3d400000000b3819d0a000244d09d031c3b80000e0000e1c5a8068a0000380000c4b9413eff00b39d87e000022c80000000003819ecdc00022400000e0a6ec900021cbe000000000a250bb8013260c3800000004cb7c000fe0000000e1130002180000d388d28200926c0000e00000d01040000800000ee8ed3bac8d18e000038e4e5c00077c0000000712f0e80000000000b3819d0a01c4240ee0000000000b1a751900820c0000e00000d1c3a8007ef00003800000d4c6c00095000c3023e00020cb388d25b80000c8000000e0234fa01c4280ce0000380000b1c74c0008100c328be5460642000000b6e39100020400000e),0x11c373cd091cf80136700000000000000001ca93869d270000470000000000000000c013cf00011c0000000011c000c500000000143000000000e700011c373df08dd480004a00000000000000001cabd269d3440004700000000000b0612c2352f0000000004700011c0004d0000008d5410000000014d000070e794708d2e00001c00031400000000001ca8ea69d33c0001c00000000000469074000c40005180000039e3ac00000000000000b20000000001c000070e79ad08d2dc0001c00012c00000000001cbbbd6a1f9c0000000007000000468d58000c400012c00000004f3000000000000000b20000000001c000108b062008d2800004200000000000000001ca92069d2e00004200000000000b05ee08d1c20000000000016e024002fd0000000000011a744001500000fc373d008d1cc0003f00010000000000001b568e6b98500003f000000000006ba3408d29e000bf40000039e56400000000000000000002c9ae5780000f0291880000f80000000000000000000000291cc01c5dc0003c00000000000250ce03025a0000f000000000188000b400044c000b4000000000dd000038c90940000cc0000000000000000000000000a10002c400000000000000000000d8012e70000380000000565c00312000038000420000a80000e,0xa8291830000bc0000000000000000000000291cc01c8a00000000000000000020fd0012de0000a8000000001880004f00013c000b80000000002a0000b813e9a00015000000000000000000000003023801c3b80002e0000000000001c3dc000540000b80000029b93013e9a000151d87e00000000008a00013c291880001640000000000000000000000302b701c7480004f00000000000234758012de00016000000091d880004f00000000113000000000860000808d1d90001640004f00000000000000001ca93000008000047000000000002346808d1cd0000800000000011c0004d000000001130000000002000000c8d1d90001500005400000000000000001bb35100000c000470000000000000000c0000300011c0000000011c000c5000001a74b80000000000300011c13ea404fa9c0005800000000000000001bb32769d3600000000011c00000468d542482c0000000000000011c0004b000000d3b51000000000840000288d1d90001640000a00011c00000000001a74d9468c8000047000000000004690740000a0000000000000011c8d1cd0000008d1b80000000000a000054372f5000000000000000000000000000005cbd04fb180001508d2e4000002f52d4a1007000054000003111f40000008d2e43e4dd000054000f1,(expand 14 69 0x374b070c08d32d4000dd00000000e1ca949669d260234c8000eb05fa86234d608d320000e3f0001430917764000000000e4ac94b4760c5c2c0721e01d1a3b69d26b840004b800a2509f1a756ab4b400000000b1d40012b000000e04a8b4fd1099f944000000000eb14feb0211cc0139e30002cc0012c01e27c4000092348cec27e510004a800e004a000000000000e02a66436901803ab600000e128ada1818a1e0000fe80000db88955bc33029dbcf9d86b036157e8001280004a000e002b931021344b13f1000000000dcee041e8e107c61fac001287166ec1b538b08d621aee2ab038ba00000e4900012400a02b2856020fd800000ecdb34180060504fa38ef908e9940cdbe708d564000e60e4900133e0001c813f1708d2800d420000000000c1ca920698d3080004200000eb06150a189c00000000000d16e0240004d000e42000134815000011ddf8c1708dd48000510e01cabd20e0d4c0d0468f442352f00d47000117c0004d00000000e2fd00011c0014de),(expand 14 69 0x1e48e4d200020d80000000000000e23482521c01356000b21c0000023935ce81000204000b1e400131093e4e0000096083d2b601c3880001e80002180000000e1a74a26b960b40000000006000e6b95a88e471b740000069da3dc2347d000000e18000000000b1a48d189091f8000000000c21a64500021c0006e90001a40000025e9b88d18e234b1dc0007e27a98407e14900000000069e01f0b071008d398e135000000000c1ca966679d2600007c0000e2346802734d80005400000e2347d40007c00d5dd9000009248d41ff00000000000e091c83021024b132900046c8d1dff01c3a4000090e24000000463b84000090000000e70e90000000000e1ecb071408ad6582359600000e2324e30001ec0007ce1ec0000001cb3a8000e82509e0e4bc000612b0411b8013f40000000e025b1000797980000000000e88a0598081450002f800073e5a41b528708dc564000e60001b8e6e0001a0b07ba08d324000690d01ca94969d3a40d0468c64234d608dd320234c80001de8000680001a000e0),0x1f419d0a00000000000000000000000000002a6390212940132901c7540000001c5880007d0004080000018175c6063c000000b63080001f4000000000388d21b0002080000000000000000000000071d8020f680000e0000380000001c5740008100003800000004fa060642000000942af000204000000001e03d16a0f45a800097000000000000000002a56901c3e00007c0000000000001c3a88d27f0004f4000000001e00007c000000071920001e0000000001e4b061208d3880000000000000000000000ed6dd00021c0131f004c7c0000023935c013e823485c000000001e4001310000004c5e60001e4000000004f8605a11818a86058300000000000000001ca97900003da88140004f80000018160c60586000000000000001d46062a0000009a0282509e0000000003f83d22308d24800000000000000000000002a56901c428234920003f80000001c74cb0612181908000000004f0000000000004c5e60004c0000000002048d2710003c400000000000000000000002475200021c000860002180000023481c0008100020400000005004013490000003e4e00000000000001c5685bbdf038ab400000000000000000000002475201c5a024752038ab4000000210c4000810004d8000000001e82a6300000000e2ab00000000000,(expand 14 69 0x1b0000df00000d05e084a49a00006d000dcbf2946137574581c291d67091f55ae1a70e1741c0006c0000e6c000450b969308d44c0011d40000000000000e1ca99369d2eb234c800000000db05ee0b0648b16e32446c8111a744d2343c80001a405d210e2dc000000000c2134720175ac0006e90000000000025ece00001708d1cd8000b700012800eb300000000069d69000544c05d2608d5cce113000000000c1ca8f8679d26005d9e0000eb05ee087d1cd08d68c0000e11a4340014300d05dd90002d1aec23908df10000b4e01ca91869dda0c6dbd000000000db05ee08d1cd0c8e14c0000011a4e50c045dd39000038582c900e2440000000000d09d01c3b80000ed1c25a80008a000038e24dbc4660000039d16d20ea8000000000b38001380002240e023482017c4280000e00000e1c5a801732700003800000e4c800714b000c71a6000220a20819d6a000000000000d02a6390210fc0c132901c7540000e1c5740008200c40800000328bddc605c5000000b6e39100020800000e),0x784a05700000000000000200000000000000f5c90096f80001e00007800000009a40013510003c00000008d3842354b0000000e2f6000000000000003a4b071608d52c000e90004c000000000001ca8ea6b97988d2686b95e000000468c748d19c0003a4000000001d4000000000006193c0000000000000011c13f1804fa9c0004f00000000000000001bb32769d33c0000000000000000468d54234a700011c0000000011c0004d00000005d9e0000000007c00012c05d2408d2bc0004f00000000000000001ca92f69d33c0000000013400000b061302482c00012c00000004f300004b00000005d250000000015300013405d2608d2bc0004f00000000000000001ca92f69d2600004d00000000000b05ee08d1cd0001340000039e5740004d00000000113000000001500001343737608d2bc002f000000000000000001ca92f69d2e00004d00000000000b05ee08d1c20000000004d3a25f00004d00000000364000000001500000e08d24100030400038000108000000000003833e01c4b4000380000000000001d140000c00000000000016e0c4002fd000000000000000e000157000300b062008d28000115000fd400000000001ca91f69d308000c000000000000468d08000c00000000000011a434003f50000000000072a64a34750,0x2082ca0700000000000000000000000000002a5c902139c0140708d5340000001c588000820003c4000000921882359400000031754000000000000000608d2b40003b4000180001ec00000000000234e30001ec000180000000000001c3a80014e0004cc0000072a3a80001c00000000018000000000000001d4b071608d6500007900000000000000000234e30000800141c0001e00000001c3a88d1fc0001d4000000001d4000750000000012b000000000000001e046a1434ee5000079000000000000000002354c0000800014d0001e0000002346808d2cd08d520000000001e00012b0000000012b0000000000000006005d2608d5cc0001801749800000000001ca8f869d64c0001800000000000468ce0a109d0000e00000011a434000b200000000000000000000180002c9ae23908df10000b201b6f400000000001ca91869d4d0002e800000000000468ce000370000ba00000011a400000000002c800000000000000180000388d1b20000c80000000000000000000000234fa01c7580000e00003800000250d5800081000038000000001e4000fe000000001130001e40000000022400138000000000000000000008900000025a220097080008900022400000021280013c00004d800000092080235960000000e2f600000000000,0x58b06a60000580001600013000000000000234ac0001300001600000000000250a608d1b80000000000065feec0004c000000000380000000013300006013fa008d6d0000180004b800000000001ca8f869d2600001800000000000b2264d1a4500004cc00000cad7c0070f80000000001800000000000]⟩
private def c7m9 : T7 := ⟨344,128,#[0xf3510301005101010000000100000001f3510055030100010000000100000001f1511101005100010000110100000001dd110f01001100010000010100000001d5550005001100010101000100010001d5451101004500010000110100000001bf110101050001010011000100000001f5310501001100010000010100000001,0xdd551111000500010000010100000001dd550111010101010001000100000001dd550101010101010011000100000001dd110501010101010011000100010001d5d50011010100010101000100010001d5550101110101010011000100000001d5110101d51101010000000100000001bf150011010100010101000100010001,0xf7550101010101010001000100000001f5511111010101010000001100000001f5311111050101010000000100000001f3551111010001010001000100000001f3511111010101010000001100000001f1315511001100010000010100000001df570101001100010001000100000001df550301001100010000010100000001,0xd5551111000011110005000100000001d5515151010101010000001100000001d5511111050101010010001100000001d5115501010101010011000100010001d1d15151010101010000001100000001d1d111d1010101010000001100000001d1d101010101010100d1000100010001d1515111010101010011000100010001,0xd5d51111004500010000010100000001d5d51111000101010005000100000001d5d50105010101010011000100000001d5d50101010101010051000100000001d5d5010100d500010000010100000001d5555505001100010000010100000001d5551111010101010005000100000001d5551111001100010101000100010001,0xd5f51111010101010000000100000001d5f50111010101010001000100000001d5f50101010101010011000100000001d5dd1111000501010000000100000001d5dd1111000500010000010100000001d5d51111010101010001000100000001d5d51111010101010000001100000001d5d51111004501010000000100000001,0xdf570011010100010101000100000001df1f0011010100010001000100010001df111111001100110100010100000001df110f01001100010001000100010001df0f1111010101010000000100000001dd551111050101010000000100000001dd111111001100110500010100000001dd1101110d0101010001000100010001,0xf3115101010101010011000100010001f1f51111010101010000000100000001f1f51111001100010000010100000001f1f50111010101010001000100000001f1f11111005101010000000100000001f1f11111005100010000010100000001f1515151010101010000001100000001f1511111010101010011000100010001,0xf5051101010101010101010100010001f3553315000100010000000100000001f3553111000100010001000100010001f3551111000500010001000100010001f3550101010101010011000100010001f3511111010101010001000100010001f3510151010101010001000100010001f3115111010101010001000100010001,0xf5115111010101010001000100010001f5111111101100110100010100000001f5111111010101010101000100010001f5111111001100110101010100000001f5111101050101010101010100000001f5053101110101010001000100010001f5053101010101010101000100010001f5051101110101010101010100000001,0xf5551111000501010001000100000001f5551111000500010001000100010001f5550101010101010011000100010001f5510505111101010000000100000001f5351111010101010001000100000001f5335511000100010001000100000001f5153111010101010001000100000001f5115511010101010001000100000001,0xf7550011010100010101000100010001f7071101010100010101000100010001f7051101010101010101010100000001f7051101010101010101000100010001f5f50101000101010011000100000001f5750101010101010011000100000001f5551111110101010000000100000001f5551111010101010001000100000001,0xd111d111001100110101010100010001bfbf0101001500010000000100000001bf151111010101010101000100000001bf051111010101010101010100000001ff150101010100010101000100010001ff051101010101010001000100010001f7750011010100010001000100010001f7550015010100010001000100010001,0xd1d51111010101010011000100010001d1d1d1d5000101010000000100000001d1d151d5010101010000000100000001d1d151d1010101110000000100000001d1d15151010101110001000100000001d1d11111010101010051000100010001d151d151010101010001000100010001d111d111010101010101010100010001,0xd5055101110111010005000100010001d501d501010101010101010100010001d5011101550101010101010100010001d1f11111010101010011000100010001d1dd5155000101010000000100000001d1dd5155000001010001000100000001d1dd1111010101010001000100010001d1d55155010101010000000100000001,0xd5515151050101510000000000000001d5515151050101110000000100000001d5510505515101010000000100000001d5115511010101010101000100010001d5115511001100110101010100000001d5055101510151010001000100000001d5055101510111010001000100010001d5055101110111010101000100010001,0xd5555505001100010001000100010001d5555111010101010001000100010001d5551111010101010101010100000001d5551111010101010101000100010001d5551111001100110101010100000001d5550105551101010000000100000001d5550101551101010001000100000001d5515155050101010000000100000001,0xd5d51155010101010000000100000001d5d51111010500010001000100010001d5d501d5010101010000000100000001d5d50155010101010001000100000001d5d50151010101010001000100010001d5d50105111101010001000100000001d5555515010101010000000100000001d5555511010101010001000100000001,0xdd155511010100010001000100010001dd115511010101010001001100000001dd111511001100110101010100000001dd110d11111101110000000100000001dd0d1105110111010001000100000001d5dd1115010101010000000100000001d5dd0105111101010000000100000001d5dd0101111101010001000100000001,0xdddd1111000101010001000100000001dddd1111000100110000010100000001dddd1111000001110001000100000001dd5f1111000500010001000100000001dd555511010101010000000100000001dd555511001100010000010100000001dd551511010101010000001100000001dd1d1111000500010101000100010001,0xdf550501001100010101000100010001df550111010100010101000100010001ddff0111000101010000000100000001ddff0111000001010001000100000001ddff0101001100010000010100000001dddf1111000101010000000100000001dddf1111000001010001000100000001dddd1111000101110000000100000001,0xdf5f0111010100010001000100000001df551311010001010001000100000001df551111010101110000000100000001df551111010101010000001100000001df551111010100110000010100000001df551111010001110001000100000001df551111000100110100010100000001df551111000001110101000100000001,0xf1515155110101010000000100000001f1515151110101110000000100000001f1510101010101015051000100010001f1315111011101010001000100010001f111f111010101010001000100010001f1115101110111010011000100010001dfdf0111000100010001000100000001dfdf0101001100010000010100000001,0xf3115111111101110000000100000001f1ff1111000101010000000100000001f1ff1111000001010001000100000001f1ff0101010101010001000100000001f1f51111001101010001000100000001f1f50101010101010011000100010001f1f11151010101010000001100000001f1f10151010101010001000100010001,0xf5115501010101010101000100010001f5115111111101110000000100000001f5111501010101010101010100010001f5110501010101011111000100010001f501f501010101010001000100010001f3551111001100010101000100010001f3511111111101110000000100000001f3510101010101011111000100010001,0xf7011501010101010101010100010001f5f70101010101010001000100000001f5511101010101010051000100010001f5510501010101010051000100010001f5351101010101010011000100010001f5310511010101010101010100000001f5310111050101010101000100010001f5151111010101010101010100000001,0xff111101010101010011000100010001f7571101010100010001000100010001f7551111010100010001000100010001f7511101010101010011000100010001f7510501010101010011000100010001f7351111010100010001000100010001f7350101010101010011000100010001f7030501110101010101010100000001,0xd1d1d1f1010101110000000000000001d1d1d1f1010101010000000100000001d1d15151011101010001000100010001d1115101510151010011000100010001bfbf0115010100010000000100000001bfbf0015010100010001000100000001bbbf1115000100010001000100000001ff151111010100010001000100010001,0xd5055501110101010101010100010001d1f1d1f1000101010000000100000001d1f1d1f1000001010001000100000001d1f15555001100010000010100000001d1f15151010101010001000100010001d1dd0101515501010000000100000001d1d5d1d5000001010001000100000001d1d55151010101010001000100010001,0xd5550501111101010101010100000001d5550101010101014055000100010001d5515511111101110000000100000001d5511511001100110101010100010001d5511111551101010000001100000001d5510101010101015151000100010001d5111111450101010011001100010001d5110501511101010101010100010001,0xd5d55155001100010000010100000001d5d55151010100010001000100010001d5d50155111101010000000100000001d5d50105515101010000000100000001d5d50101515101010001000100000001d5555515010100010001000100010001d5551111551101010000000100000001d5551111450501010000001100000001,0xdd151111050101010101000100010001dd115511011101010001000100010001dd110101010101015511000100010001dd015501110101010101010100010001d5f55151001100010000010100000001d5f50101515101010000000100000001d5d55555000101010000000100000001d5d55555000001010001000100000001,0xdddd1115001100010000010100000001dddd1111010100010001000100010001dd555511000501010000001100000001dd555511000001110101000100000001dd551111111100010001000100010001dd550111151101110000000100000001dd155511010101110001000100000001dd151511010101010101010100000001,0xdfdf0111010101010000000100000001df575511000001010001000100000001df555511000001110001000100000001df135511010100010001000100010001df115511010101010001000100010001df111111010101010501000100010001df110111111101110101000100000001ddff0101001101010001000100000001,0xf3555155001100010000010100000001f3551111111100010001000100010001f3511101110111010011000100010001f1f11111011101010001000100010001f1515111111101010001000100010001f1115111101100110101010100010001f1111101511101010101010100010001f051ff55000100010000000100000001,0xf7150101010101011111000100010001f7111101010101011111000100010001f5551111111100010001000100010001f5550111110101010101000100010001f5510551111101110000000100000001f5355515000100010001000100010001f5151101010101011111000100010001f5111111550101010001000100010001,0xcd555555000501010000001100000001cd555555000500110000010100000001cd555555000001110005000100000001c5f5c5f5000101010000000000000001bfbf1515000100010000000100000001bf150001bf1500010000000100000001b1f1f1f5000101010000000000000001ff110101010101011111000100010001,0xd5015501510111010101010100010001d1515111101111110101010100000001d1511101515101010101010100010001d111d111510151010001000100010001d1115101511111010101010100010001d101d101d101d1010001000100010001d101d101510151010101010100010001cddd5555000101110000000000000001,0xd5554515111101110000000100000001d5551111511111110000000100000001d5515511111101010001000100010001d5511111551111110000000100000001d5511111111100110101010100010001d5451111550511110000000100000001d5115501550111010001000100010001d5115111550111010001000100010001,0xdd155511110111010001000100000001dd151111111100110101010100000001dd151111110111110101000100000001dd015501550111010001000100010001d5d50111515501010000000100000001d555d555000100010001000100010001d5555555010001110001000100000001d5555511111111110000000000000001,0xf5510511111101110001000100010001f5111101110111011111000100010001f5111101110101010101010101010101f1555111110111010001000100010001f1115111111101010101010100010001df11df11000100010001000100010001dddf1115000100010001000100010001dd555511000511110000000100000001,0xd5510511551105110001000100000001d5510501111101011111010100010001d5155111010101010101010101010101d5154505111101010101010100010001d1515111111111110101000100010001bfff1111000501110000000000000001bfbf0505111100010000000100000001f7555515000100010001000100010001,0xd5511111111111111111000100010001d5515511051105010001000100010001d5515151551111110000000000000001d5515111111111110001000100010001d5515111010101010101010101010101d5511511111101110101010100000001d5511511111101010101010100010001d5511111110101010101010101010101]⟩
private def c7e9 : T7 := ⟨344,484,#[0x86d524fa0000000000000000000000000001525012407580021b00086c0000024075400000000000901d606f9240025f0000000000000011c000290929f23eb9800000000000000000000000000000f2ce0191f80000000000024a7c000002293bd8a4ef8000000041c00026200000024a7c015930072c000002c24a920000000564e00002c0000000000161ad80000015d43900002c000008f7d3890204000000000002c16d81ae18000000000000000000001b000020b4d6a00000000036000000000000000015d42a000000b4d4e0000000000001918c000000008800000806fa18000000000000024d000098000088653946d40e0157f80645100000000000000001426260000014347900000000000000000000008653940000000395c6b763000001b337b000000000000039606b7870000000646c003960000000000015e27000000000e585750780000045631000e7c00000000000509888b059f0000000001b000000000000008588654a06b7a0000000008580000000000142634509880000000008580000000004c000000000000000086061400000000002293b71ea819426270000380f2920000000f29c00000000000000001518b9000001518ba00000000000240760000000008600000006f0d8000000000380021700000000004,(expand 14 69 0xf87f21b00000c3e00000000a15d48e60f8000000072b4d7f1a1000000000e39881ae0f0ab0039560000000000147ef1bd0000240000e03b0000f70140002a73198400033000000e46000014000ba813a5d0824000000000ba8000000000014e265a51f0740000e8b23c8c0000000000e398542662700000000045ea800000000a947f19b06b824d3a940007142628579950000000000d35bbe00750989c0000a3bfc0000000b9b00009740000000000c70ed610000c000005e0142650509894c0d6eef063a2980000300000c0e1e0000000000c686b78e009ac000000000ac80000000000142e64c51f0740002ae8f73d8000000000000e887a95ef0000000001a0e064865660000000e02040e017580413a3b1ea8be8656602396c00d08400000000a1900000081706b76600000586b7600e01426366b76000d0d6ed50074273c0020f00000000e20f00000c00003e),(expand 14 69 0x340f2b803ca6cc0000000000000e1518bb63ca6c00000000d1ea7e06039780000d0a21900007340002a0001200ef31d0000000000e1200000000a24ab259c36a80000000000000e929f40000da6b279400055000000e48000000203bec0001547a9f20e00f2990159200000e154000001eaa7d87aa2800000e11390c0081540025488a000512c0f31b06b868e04b5399c0000000000d1ea7e0074e0000000000c39795254600b4b06b86780008d0001200fe31c00000000000e12000000000b162a33095c04c016040002190b6b7394002610000000e120203e7c000104046ba00e46df0000091463cc900000142663e15294c0000e00085ce6b898000810400217091c000863013a540008300e01c17bf0087f19f00000a1583c007042ec0020c015c7f63eba00157f4e55fd0000607f2d1a000000000180e01c17cc0000007df19f0000000000e1583c0000000c3a06c7e780022000000000ec0000b000004c),(expand 15 65 0x8243b47080fb4000000f1adfe00000a510b394349780000000000001f58880002a000000f81ae55900000025a49000f7403d800000000000d74000000000bac7e09695800c0157f00002a080fbf6b8080568140000000001d00f22836b8360002280000f22800000000b14d22c51f2940d159e400000a15880000880000e6f1382073eb000000056790f9146b7df06b814000f2140000000a142646509a90c035bb140002503cea3c000000001e80f5e2074000c500000000f74000000816802609680bc00000000000000f158000002a00c1a80000006b808e1ae200000740000f0198000c40000000f198000008ac63292d8980000000000000f1580000eb10b1a80006a06f0ed41b02c000074000f018c6b7c6000198e3ac400078500018d4263f6ccfeb0000000000000f3713b000000b1a62459b87420002f800f0746b7c000007c400000000074000f14263c518f26c00000000000f1c356dadd8a300018400000000f1e80005e0000000f0),(expand 14 69 0x3960aa1d200000e1cae00000000c15d4c96e5801568d8000000072b4e72a9000000000d39882a0b60a3960000680000d158d0a6a1d20158d80000e56340061434780158db0510b35498c5b50d32096c6d650d1e0e67000000000ba8ae9720818000000000ba8000000000014e7c1e01cb700000e03964000000000ae80000000398400ed0000a800064c0a83ea710000c0da800052a00000147c215e1f074000000000e45630c07039840000d00ba80006300000c7cae49c600000005601e015d4c7000000c72a9015804056d1108ee4000000d6af84e6442010003700e1f0000000000c100f364009ee400000815d348800000000ee4e192144000040000b0e6f2e40008260000000001c0e0140002e0000180e050000014347851eb340000000000d140042a00000000000d39e400082000c61000000892a006b78eb015894056250e014264d0000014d26250000000000e5098946b76300d81c6b763000001b3e37b00000000000e),(expand 15 65 0xb40042e000000000000e01ae5f0158d8000e2a2857c00093000000f2d351c0005a50000b400079000f2d000014a9a1d00000c000000f01ec77f0158d000e0140002a00000c39840007d0000140007600e50000a873ea700000c00000fa800000000a147c2151f0740d045630c000000000f3984006d0000a8000750d2a0001d7aa1d2000000000e01aeaa0072b8b1d00000710c79c072a9000e398c05550072b800078d72b8000000039d60aa1d200000001fcae000000000000f15d4ca00000b158d8000872b4072a900b398946d31e0039600007f700396000000000f140002e0000b40e0147c560158ad00000000000000f140002a08398340000d000014000f6b0000000000000fb40002e000000db400006ac5d01578d8000000000000f158c80002aa6f13f4000550000b400f6a000000000000e39f4aa1d200000e01aea900772b801cae0158d8ffa88c072a9900000000000003fa9c000550039f40f6900000000000d),(expand 14 69 0x147f1b400002c40000500000000e142629615a3000000000d013a3c000000000e42ec002680a14002630000b14000050000e06eb96c0002680000e0efceb1c6f0ac0000000000000e6c66a51115c6b96c0000e0e211000014000c3800001c7f26c0e15988056710000e1622a670000014262ea0000000000001e59b40000700000e6b78800728d320400007000bd282ce90000d8d01406ab071406ab0000a1918c061fc6940003a4a0b4ac0000000e290000218340000c400a21e00000000000e02323430000c8c02695b468093928c0021e0000c40e2390000b40003d10000240002e00e01a2e6f0000f800000e2400000000a2400e7f000000dba04013a83b000000000480eb4000000000b1c7f26d0000200e566a0000000000e700000162a5800e14265700000b1596c007700000000000c5c3b1000000000e14d250000204ccc87359b04e8ec000000e01f736e0002600d280003631ade5013a3b00e1b21a502f21b18c400000e),(expand 15 65 0x1782a5f7000984000000e2a00000000000d1426695b1c9c000f352bc280000d00026cf2a00000701780005e0001202f4af100000000000f024b0a092c7400d0157e0000a500000f2d351c0029540001200004800f7200002c824af10000000560fe00000000000000f16712a0000002d4b1d00000000000f15834000a40000e6b78800721700002c0000b0f71000117824af3000294000f0a6092c8c80157e0000a5000d39780525200011800046e70000161c24b4100000000f01f51201582aa30001e0000bfa8a89020200c6f0f452aa00011c0000d6900052c24b410000000e560800000000000f161b320000a24b1d00002c00dfa8a8902020b6b78480021700002c000f6800474046bb000000d740000646e607d72f8000000000000f158180000da1200000006b7c941ae2000000000f1d0311424b0500012d118000614262b518f31c00000000000f1c356c0004a500000000000000f2ac0009b0000000f612),(expand 14 69 0x8c0f29706b79c40005100000000e15d40565099c400000000e35bc606ee9000000000cab03e7000062300014009e550000000000d046de000009059f38c00e55b140000505b4bc4d6d316000001e6d31607d204000e900001400f2c50e140000000000c14226700000000000e115ab80f29800000e500ab5342aad51000000000a9e7d204000de000d1400f2c5000140e0142670071140000001c6f900ef2980000000000e3a20002bb00ba90192071cae0001146bc80a0002a800000e13800000000b14262c03ca60c01ea7e0000000c39278002190000000e450001140002ca0001180f2c900e1200000000000d04b0002a400000d012800219000000e5b4e04002919000000000000e118000d70001c1824a760929f00e024ab70175aa00000000000e1280054e00011800000d3bb400219000c1183d5000271525b34000984000000e015d4430a84200d01280000d00a864000000002ad0270000838),(expand 15 65 0x340f42cc000154000000f016c6d20a8424000f01640000d000034e2b0000079c00058300020409f31e01590005640f01629fb00020551e8fe000000000000f158487aa2000000f6b7940008204100078100000c8f2cc0001540000ed00000000000000f16c6d6509b3c0d0c0000d0000a2ac005ea03300020640f31e015900056f3e0000000000000f142675000001c4262d0000000000f158f54262d000d6b79406e92810000634957cc06b79400fd000000000000d15d4055098bb400000000034000f8a1db80000d00d6b7945e1800000000e76000f1440f29403ca500f016c6920a84a180005100000000f1ae04400e5e0c510000072b4000000002cf90000000007d00f8c0f29706b79cd510000000000c16c6925b19ca8000000000000f35bc6000e5eb2300006ab00000000a2f8000000000230f880f29403ca5c51000000000b15d40550898b400051000000f8a1e100002a200000000000000f1ade50000000ce800000000022d),(expand 15 65 0x1680f5318000168000000f0e8f0072b4000c1680000000a72b4072a5000000f3a2400008d0000000009d000f1cad003a206bc5bd0072b800000f01670e300000000e92b0c000001bc6ec46c5b900000f3a200007af000000056a700f1cae000034a6b8120002c80000f3400000000a1518bd6b76140d035bb14000000000f3ba4006d000000000450d2a000147c0f2ae000000000f0f32c03cb84ae850000000000d3974000001eac8ac000002c169c0f5300000000048d8900006340f2bb00015400f02570159280159140000d00c1443d0000340025b200000000005000f96c0f30f0009700f0200c9000090929ec0025b0b970000000a82adc000000a82b8200fc90a82b80009000f340f2bb000154d02acf90a881c4000000000000f159140000dad00015440000d0000001bf2c000000000d40e341ae0600010c800000000000000f9ceb0a682b800000000000f1400006d00003400000000f2b4000000000001fae2000000000086f),(expand 15 65 0xc7a39fb03ca6c000050f01518bb509894000f07a9f8000000b3a4c0000830000000004a000fc0000300008d5d252f54953400e93f0ff2d03fc3c00c11ed92c00e9300000f212f00008c0022f00f8c00023000144df29303ca4c0005e100000000000000f1518b35099c40d039858c00e5e0000f1a2de5000000002190f1440007b00008dc0f29303ca4c000f510000000000000f16c6d350d2ccc035bc6000e5e000e0ab00000000219d8c000230002b4824aeb00029c00f248000000924b160002cac00000000000000f6040700000000d3bf65164283851f0740009ff00000147c1d000f34902540002c80e3400000714283851f0a740000000000000f749fe0000000c397380000d000034000f450000000002a00fac0002e000000d0f2d60927b0c0002d0000000f2407fc0002bb3ca3500005500000000f480000000002b0e140002e0000bc400000000000000ff2d60962b0c00000000000f1400006d00000000000000f1440000d0000000f4600000000005d),(expand 14 69 0x2f06b7790968cd870d7100000000e15d46261add99000951f07c670003a4000abc0002ec000000e01c278080000000000e0f6000007e5400000000b19c4000000a3c234cdc304f000000e580d015804056d1000048000120d48000120000b14226365098d40000e01700001500000d5758380082160000000028ee3400031000a4800012000048d12000000000b1426325798c8000000000d17004106a0000000000e6bfb81afee00c28e00014840003100005413ea8a1fc7a800015e01c180a5098d4c04e9c4000000b3a24c0003f0000000e25e00014800ead60001440f2972de351c0000000000e1f733ac0002dc00000e4e29c400e5e000000e099000000002190e14400e610000c147a9fb03cb7c0e016709b0185ab80000000000e6b281600000000000e3a4c00265000c140004a000014d50000147a9afb000018000000e01518bb0192200d0e590051400000003a4cc000b400000000e4a00001400005d),(expand 15 65 0x1846b58260001c8000000f1ac0000000000d14269151f140000f1c2356c0006f000000f8c00096b00018400061000f1b884902700000000000f020466015a3800d2192d9400efb00028fc0006e06f34c1aef7b06b9180006e00f742386a00000000000f0204a2015a380c0292d9400e840001fe40001d06f3781afe200000740001d0f714000c4000000000f0ac64096814a1d0000000000c9a0ac00ee7000d1e40001d1220ec1fae2000007400000f074000c500007400f06d09681740001d000000000f158b40002a00c1ac00000003c04e1ae200000740000f01846b8230001b00f1ac0006181426886cceab00000000000000f1c356c000630c5c3b85c0009b000184000f0746b779000074d015d4651bb9f0c000000000000f158b00002aa1180001d1adec46b77900000000e02ec6b77906b90dc6b779000000000f15d4636b8766400000000000f7800096500039c000bd000f2ec000000000000f0),(expand 15 65 0x88635b806b984000000f7d0000072509bcc000a7d0000000000035ff4646c5d9000008f71a0000000005e000f1e864b78106b8086b781f015d4226b768400e315bbbc00eff0002afc0007a000000000fbb0042e838656306b9588656f300000000000000f15d4225099281dbc4e00033000000f8655946b7da0000f0ba0318246b82a0001e4000f1ac0000000a14269751f15cc01c356c00075000e264049b00018400000d6100016b8a4bba00000000f02049f0073ea073e0431a300b1d00000000398ce1ae2400023c0006fe0001b800000000f1b4a4bba08127c0f0510c4600000000000000f73e1857c30a1cc00000003a5dd5d443000238000f6d0001b40000000f1ac6b8280001c8e0730155a40000000000000f1c364000eb1b392840021900001400f6b0001ac000000e74a4bba00000c0204a10175a3800000000000f2a86a000e8a40001c800000003fa581ae200000740f1d00000000000d),(expand 14 69 0x3600000000000d06f08052930c0000d9000e360000000fa864e13a601ae0d8000eba0e0a13e60b4777000087403d80000000000c02045f015a1ac0001d00007400e1588400e7fa2280000006fb15c1ae62000000e1d000000000ba4496090802146000732000e8d10002240000001e5b4c0000022b26ec0000006f2ac00e8000000000060d0c1ae0606b814c83000000000b15d485579a8c000000000dc02e7700000c0000d1e80000000abd000007981a4e0600009805615e0147c34000001c426a6000000000e15889426450b2040000006b8c8000000000000dbc0000000000c6b77035c8906cb8040000000000e1a2ddc015a2000edae6b77000000015db4800ed206b960e3a3312000000000fa0e11f4865b806b9600e01addc0073780007d0001fd4000001ae0f86be7dd06b96000000ece0005f90000008888655b806b9840007d0e01addc509a8c0c230000000000c8653940002200d880000000000c7a00000000af800000000000d),(expand 14 69 0x2106c68f003b9d01426b06ee4000619144555fe092a00000d3b5c000840a567b0000814032e0000740000c08e00037780000000000000e140002a71400000000a1f400083000000e1d000000000b140002e08b4000050000b142264d5098940000e0140002a00000c1ec00582000000000c0d0c0002e0000b4c5000000000a14264d579894000000000dc022a0000000000c8c00003009bf000007b00042e0000b0055fdd014264d000001c42625000000000e15888055fd0b11ec000810000014e26810000000000eac13b0800901a2e680157f800e7feac00000000a36c000000000ace3b4c865766000000000600e0a86b78e0000ac0e08e01457f40002a0000ae80000000036800e03b480007e000c5f0000008740005d9000000000000e020460015a200c74000061cb0000e7f00c2280000006f15dc1ae6200000000e1d00000000000d),(expand 14 69 0x180002e00000c01aea95158d800000000d182e840000b4000c3aa4000550a180006c0000b1463c5e40000b40000e0147c560072bb80000000001400e140002f71fc3648000af000014e56d7000000000d184321508011aea710c7ac0000e01800e840000cc6003aa40095500001800066d01443215000018d09103158d0000000000e14032a0000140000c39840000d00b140006500000c14704d610000c000000e0910158d080140002a0814000000039b840000d0000140e650000000000ca83ea72009ac0000000000c1473c560157f40002ae31964000000000a8e39840007d0000a8000c20d0180002e0000000e01ae680072400000000000d18004e810000b400000e6f1641ae05000d1d00000081400052e000074000000e08e000240090140002a0091400000003b6c80008600000000e1d00000000000d),(expand 14 69 0xe0b4e0800025cc0000000000000e1426b7625c00000000b142eac0000e0000c3b64000830a9c00026c000000000cc1dae060158500000ecc000000091ae1651f21a40000000000000e1400ea57cc00000003ac0400000000000e1ae20000218000e1cb4e1f08200565d0000b152d4290000014265e30000000000001e599c0000700001ec0000006f0e400ee9220400000015b97813b0d000000e02044406159781ae090000e15b0016bc3b015b08056beb0ba1100000000e1b02c0003fa3984136a3600398c00000e01ade0000384be61000000000c1cbb400e610b3984000000000d2e8ed0039840c2520003f40000d180002e00901a2eaa0158d800000e01800e840000b4d398c000755000018000790e18000000000bac3ea720000000e01aeaa01757f800e8400000efa7e8007ac0000074e8da293f2000dac000ca0000acda86b758e0000ac000000e0730157f4092a0000000000c15b6c0000000c398340000d0000a800ec90000a800000d),(expand 14 69 0xec991e40000fc40000000000000e3b2f000000000a193fc5ee6000000000c398d5259f0aec000a20158bd0000000000f84e32640000000003ee0000000000000e2043d00000a3e00000000a19379db7dea3198c0569b0000f9e426c20158d4000eec4326408810f8000000000e0158cc00039b0000000000001e937800ee600000e1fc67805869a0000ec000a2e158cc00000000dc8991380000c8d0142652070c8000000072b40e10ad0000000000e42b40022100bf00585f0072bc40003c00002400e2e00000000000d01ae160000f8b0247f2440824000002d37bd01ade10000000e1d0000740000c107f2910093e00000715d34360000000003ee15289c000040000b0e2d37b0000980000000000b0d10000000000b240002e0000000e24000061ae6f007f80000000000c240042a00002400000d6f0e41ae09000d480000b482607f169a1fc680000980e01427020000000d26000007b6700072ea00c1cba48000031b16dc05e8b30072b800000e),(expand 15 65 0xd0134a3f1fc67c000340f01426290000007f1fc5000000000003afa40c0000004e90cf3a980003840000006b7aa1adfd8c0003400000c1f3a3f00002400005f01426290000f000e0c0003f00000b3a98000730000000004a00ec000030000f4c432500000000000f04325010c9880c06810b400f460000f8c8c2c0082490000f4002b32fa857c0003d0000efc4325010c940000f0177834601938000f44000d3bf3ac072470000ec002b2e7b1dfc0003b0000fe89919000000005f601000000000000f18587000000b991c1000000000e1918c0000000c8c8c2c620c0000e8002bd158040003a000dc8991900000000e01aedb00009c80000000000000f10c904991900c3983d525a50000f4000fa30158d80003d00fec9919006bb6cd05093948000000000000f19380991bea1fc64780ff850000ec00fa251f1580003b0ef44326400000c02043e007f80003d000000d10c908991ca200000000000003f98c0569b0000f40fa30158d400000d),(expand 15 65 0x147f41b4000024000000f0efceb0000f0000e01400221000000d42ec00228100001400211000f14000050000280e106bfe800000c03b50988400a0140000a00000ca8c8d2c000aa0000000004b00e23400037000024e2e0000000000c02043e0000f80c900000000000c2413a5c0000b2d351c058670000000000480fb40000900002c40002e000000000f2400000009162a5d0000f8c0240000a000a6b78806566f00000000048fb4000090000b240002e00000000f9000000000000d2043d0000fa800009000000000f147f19f0096b788556700000000585eb400009000a280002e0810f80e03b096963c0000a00000000f140000a081fc775c0000a000000000f4b0002340003700ff80002e0000f8d3e0000000000c2043d00083e0000000915a287f19fa705f4fd4262a00000005f850509ab40003e0fec0002e0810fc80003b000000000f91693c0003b000000f15a287f199f00000000000575f947c8f0000000d4b5099340003bd),(expand 15 65 0x740446bb000000000000f046e607d2f8000d1d0000000000001f59300002b000120f6b80c1ae291d00051d0000740946bb00000000000f046e6011bcc00c1d000000000000e1592c0002b00012f6b80c1ae8200000000000000f1d00011486b77d0000740004f500003400045000f1cd25c6ccff00d03714f0000000000f32db75afa000000000000fbe000107c1f4e3000110000f043015a508430000000000c1c38300000d000e948000000002a00f2700000081d00026706b77906b88000f015d49a0003bb800000000000000f8fb1340000a00daa00009c000394e06b77900081003f91706b8800f3b40000081ade351f29d00005e00000000f87ae1c0000d0c100000000fe52d400000000000000f5e004f0991e2264788d0efceb0008015a3000ee8a3bf34ac0ff8b0000f000f2bf0158d00003c0fe813a5400000c20c000000000c15d4fc008109d0a000000c1583c000098c83c2c0020c0000e80fc0158040003ac),(expand 15 65 0x9842a5f4000000000000e0206280158f0002e610000000000024f832293f2000984e2c17640000a6b2880056150001d16f7cd900000000000f01aebc0158a800d41c434c000f200000f398c002766000168000a300f28c000740001cde67cd906baf00000f095ae40604c434c000f00000f3fb6425770b03cb58000a20f2880007300029d608051000294000f0f00003c48039ac00000000c397805219000034002b1e29400eb10001ce024af10001e000f0a20158374000a2000000000f158343ea3100c14432a90002740007d8000000000c7000f1146b8050002940f2940000081426c4095dab40000000000000f243b34000000c3973800251000114000f450000000006f00f1201f4d8000000e12000007ac925867d14000000000000f15800000a5a1200000006b7c880025400012000f6a0311824aa2092bcd800000000000000fa1014940c00000000000f158b0000a9500011800000003fbb4002520001180f652),(expand 15 65 0x342a4960a84600000d0e016c730509a94000f352bc600000d000034f1e800007ec00057a00015409f31e00000000000f09cf001585400c55000000000002e4082c7aa2c00015f4000002c176c000f1ae200075615000034a2a09606b7940000fd00000000000000f15d4055098b40d035bc600000d0000f34000000002ac00fe703cd00003742a06c000154000fd0000340000000e14262e5462b8c035bc6000000000e34000007cb1dc0e9b22500026b06b78102750800f014c35e0275ebc00000000000000f1ae04c00eed00dad0000ac000000ee150000006b781000f1340f2c50001400f4d00000000000d1426700000a5000000000a159400004d0b81c6b96f000000000fa901594024a8000f12152586000000e0204140158934000480000000f2408307aa29b9e754e80026100000000f12000100091146b7a800012d45000864000b14262c6b8772800000000000f35bc280000a7623c7c002190000000f115add838),(expand 14 69 0x2ac2a09506b79d400eed00000000e15d4056ab58400000000d35bc606eed0002ac000c02b700027ac000cd0000342e4ae800024c0000e024b1600025a05c000007319780000d000034e2b1000034000c2a0000340f2cb0e120000000000c340000d0000014e262b6b77640000e352bc640000d00000e2ac005d00000000045cf28f0007346b8530003d0d340005d000001426246db7764000000000e35bb140734000067cb1d80000d00d45000007250000340fa29700015400000e3400000000a1428370002c4c03714140000d0c08c0000d0000340e9b0000000002ca0000340f2ba00e3c0000d00000cf12995098b400000e015c0000d000034e6f0d8000834000eb081ae5300009c6b76f1ea7c80dd0000000000bf29909629e00000000000ec0000000000c00ed00000000000c1b193400000000ec00252000000c30000340f2abb0001540000d0e01426755098b40d015c0000d00a14240000d00000000eeb0000000007bd),(expand 15 65 0x29524532000154000000f280000000000cff8639b934000d6f274340000a000000f264000079b0005340f28f0001600ef2c103ca6c00000f01518bb000af400e11ae8880005800000f3a4c0007b50001600026400f1600008c000014ef2bf0000b40000e01426700001400d014000580000b3a4c006af0000000004a0e140000500003c40f2c9000120000f340000000914262b6b7728c035bc280000d000e2ac04d00000000045c340f28f0000b340f2c30a81ac00f34000000814262454638bc00000000000000f1ea7e00000000d3400000003bb4dd0000000004b500003400025000f16024aa50159200f0147c680002ac40000000000000f99400058093a43c000af000160002f650001600000500f36294ab5497acd3400006fee500072d8000000000000f1ae05800000b392780000d00003400f2190000340002a0f6b7ea293bb06f0df801276000000000ffedb036fcc41bc36000000f1eda480000a8b800000000b6b7e80622e00003400022e),(expand 14 69 0x3100000000000d088fa85e188089033000d292e0862da30589d00000ec504b161479680e6ba74000000000ec40000748990330000000000e0204d3015beac0000000000000e158b800ee7a1200001d04bb1601ae20000074e01d0000746b7c00e74000000000b06d0159ec0001cd0000000000001e58b00002a0001aec00000003c0000e9c00007400000d01788659806b8e0e3e400061adf3561f26c000250001e780000087ad6c0e7e1adef80000c4140000000a058f0494800000000000e0f60003d88085400e6a0958000000041ba4002150000580e23c0000180000d6000844f094800e8540000000000d0f601626000000d042f000844911cc00271104e9c4002110e14000050008bf8010610008f80e045719007086c40163000008f800000e119c0024803cccf405840092c74e3c0000540f2bc6000058000000e015195d0002dc0d0e0000150092d2c0003f00000000e2bb00016000038e),(expand 14 69 0x886b7dc06b80c80007d00000000e15d4226509a7400023000e8655b0622000088000b7a03f7000061b83486600000000000e020457015beac0000000000000e9b53ac00f46b28c0006e6abbfb00004406b918e06e0001b4386600e8115c000000000e04abb2c0000a4a2bb2c00f4400028e80006d1a27e800e4357519400000d6d000570a4bb9000000d568e000000000d162a7707568e000081929c0640001dc0000b6b7880004100c700001c00000c1c000074a4abb900007400000e06d29308c80158b00002a0b1ac000000002c64000430000740e11d0003203945a00e020249f2ba4b400ee7e320000000e5b19000000000000e4e97a2938f40000ac394590ee5168000000001eb4890270811980e0512f2b80000000000e292d94008efa0002880006de882d95d49a081d1980006d000000e74a4b5ba000074000000e06d015a3c090158b00002a00c1ac000000001fd40009c00007400e1d00000000000d),(expand 14 69 0x106b78e00001c2a00000000a14264d6100002a000a8a1e006880005881adfa08fb00006a863b7660000180002ea0000a80002a00e1426fc6b761b40000000000000e35bb1400000b6ba3f5dadd83000000ebe000000000b74000d60802145f0158540001dd0000000000001e588c0008900040e6b80c007fc0000000001dd0106b85f000010d56cd000000000d162a0c071426f70000a158880640002040000b3340008100a24a6f00000a1806b583600000000000e18000000000b162a7e015894c8a080fb0000b2562280005f0c6b93580007f0000000e600000000000c2f86b77d00a75426480000ac9add83000001cde2ba6b778800000e35b3c8800000000000e32dadd683000000000be0e31406b85c0003400e1b18c40000a142646518f1080f28f03ca3ec0000051f3586be78500000000000e6f13800000000d6b7be000000b2008656c2000200000800e015d3fd0000100de770039dc0000d86558c000001addd8c0000006b7ee80000000000000eba00000000000d),(expand 14 69 0x70a4bba00000c55fe00000000c15d4c965636000719144555fe0000b0000d3a582a0b20a700001c0000b1463b83d0000b40000e0147c5600037b80000000000000e140002f71400000003ab6400083000014e62000000000b183ea7208011aea90157f80000e60000000000000e180002b0000acc00000003aa400e55000018000c3d0ac3945a000000d01aea906157f800e840000eac00000015b4c0eac000063b4c7aa2c00bac0006000000ca839445a0000ac00000e06d0157f482a0000a8000b15b48000000b392840000d0000a80e5f0000000000c146b862009180000000000c14236b000024000000e01400e59000014d3b5c000783000000000620e0ac0002e0000000e01ae6801758940002d0000aec00000015b5400e2b00000000000d1f00007f000b600000008b400052e000000000000eb4000000000b1ae680072b80c2d0000b40000c15b500002a00c3b53d000000000a6000000000000d),(expand 10 97 0xc2e38100000c40a310000008015d42f5099a6000000000ac00000008c000950708c000063000000000aea00000c00acc13ae0606b784a001ae160008d000033009014000347cc000063c00000709c00020c0925434960d06b78a40002a0002a5400095000a18bcca628f29c000000a035bd0c0000a032c0051a2de1c00032ca1e2899f7306b8a800f000009015d422579a940007a9035f5b000e9ff00033000a003f94a0001ea8000000000a70a4bb9000a5601006015d47f656336000000000a1929c0576010000b00a6b78852170000781c000061c0005ac39459009001ae54f015804000a930000ac00ae52f0060125795c7aa2c0000aac39459000a2b0041b87f29309001ae36800024000a010c7ac672de0158d980000006f2a1809ceb000a23c0006e00a01b47f29386b9a00000900509ac007010c7a5d498fe51f1a5800000121af8c09ceb00a2380006d090),(expand 14 69 0xb0991e400000c3e00000000a15d48e63e000572a043a0000b0000b705ef40ff7f0cb00000b0000bb0000000000147ed610000240000d014265e0000fb0140002f71fc36480003f000016e3ec4d000014000ef47f1f2080f4000000000001e1e280000f80000ef40000000972c4072a50000fe40000000398805e614000000046eae23c00000000bec0002e06b858d3b000000000b0159940003b0000e50989407f490000ec0000d7dd0300566500d46f80002398000000000146be76900002400000e014265e0000f0c5000000000a1400eac084e83c8000df0000000e56a70000140000e2413a5d00901a2e6f0158a000009e2400000000a240002b000000d12584813a93b0000009020c0eac000000000bc41ae060000c40e0566500625c0003100000d14004e610000c400000e398400033000c1ae20000218bc47f251d0000c4000310e01426515099440d0e400e61009c4000000001ecc0003300000000eeb0001ec00000d),(expand 15 65 0x247f41b4000000000000f01aedc264788000e02400ee7000000d56d1a00022a20000240023c000fc0000090000ec1eadd906b76400000f0509978008015a307f1d80000efc000002d353c1adfd90000ec0004b00f2380003b0000ece7f1f102b1dc0000f015994063b00000000000d15a287f19f0000eec000002d353c05f6650000000004b0f2380003b0000fdc6b96c000888000f01f737c2d3570c0140003f000afc0000000115c0efc0009c720c000380000c281ae0606b78400f01ae162d382ac00000000000000f140000a0092800000000264d91c00020c00033000fc13a3706b8240da00000000003c15d4025099a7c0000000000000fc0000a07262400000000000000fea00000c0000300f2813b0c015b08da0000000000b147c8f01599700000a0000000f158480000aa12574e40000000000000f219015848000330f24899190003d1d800000000000000f3b00425000092000000e1918c0000911880020c0157f51e718100024800ee6f),(expand 12 81 0x2c0446bb000000000c500000000000c146d06650031194b00000c000c2c0000006b8b980004900000cb00002c71c00012809f2c500014000c01426751340004a801280004d00a02b8002bb0000c4a01594750000687f2c90001200b8640051ae3210002a40004c500000000000c1ae0240001a0c02ac00040000b0680001a00011c86b82a000120c00a20158dc000b460000000000c158dc6b7a6a02640025200a11800000000b6b000067409d6700007c400000000000c1426d020159ec00c1d000000000b1c381c0000ad00011800000c2b00009c0901d00052f00476f0968c400472500000c115d4400002f14c26bc00000000c158146b78630003a40000cfe52800000a0bc0042e8865801d5b3206b7fc0000c015d43e00002ccd00039c088655f06b87fc000000000c2e8000070ba03390046fc00a0077f3200000a019a5806e555b4c581fb4be1d1970000ce4000000046fcc011e2c056c7c),(expand 15 65 0x346b47b50001540000d0f340000000000c1bd0ee5099e0000f352bc6000000000000f397800008d00000000219000f35add830000346eb7b50001540000df34000000000be6e77509b5400d315bdbc0000d00000f2ac00069b004340f28f000014d24a9f0000b40000f01670e30158940d500000000000c14000580000b2b8005af000000056a70e5000006c7aaa00000ac000f50000000000000ef2d6509894a30000000000bc0000d00098803300000000046c3000154c000d600000000f024b5d015bbaf4000000000b1588c0002b24c82c000002c169ce530000000004c800000000089000f2c024aa5003ba80f014350a0000a01922000eec0b2c4000000a84bdc000b0003ba81f5f180000000009000f340f294000154dd0000340000b1bd0f050999e0000000000000f35bc600000db08c0000d00000000f9b000000000230e340f2cc00015c400000000000000f9ceb0962b0c0000d000034f1adf900000ad00000000000113f91c000000000000fe60000000007ed),0x74f811da7000000000000074f80000000000011dd20074f8000000074f8000000192f400ef10000f400000003a5405614000000046bb0191a00000000397c11da700000001d3e000000000000000000c96900000000e5f0074f80000001944c00e5f0000f800000003a54056660000000000b0039c0000000192e411da70325a400000000000064b9000000000000192e411dd2000000000000192cd4347f0000ec0000050d2d405665000000046e650d240000000157e40000000000000000000000000000000008d7300157e400000000000000009cac7e4c2850157e4adb026abfd4046ba1dfd48386600000008d7cb0003d80020d0000000000000000000000000000000f6000000000000000000000099ed04010920008f8000000041840020d1fc904058420158d80003e3567f61818800000000000000000000000000001aece019c421818848753013b1100000000000000000000003567f4d59fd000000e15ab0a0f5c283d736c580000000000000000000000000000000000db1602fcf2000000000000000004aeba10b56c7a29a4046bb1a8971b2eb9011aedb2eb9000000890270000286b7b50001540000a00002800000000000e6e2e39b934000000000000000035bbfc0000000000000000197184000000000000021900003400095,(expand 15 65 0x1e8a1533e06b808000ce0f0203d506b998000e7a0001e8000001afe0f81adfa0002e8f0ba00057003acf10000700acf0f01adf400007142d63d000000000002f4073c000fe06ba5f6bb580008bc0000000000000f17c36b77d06bb480005ff00000000000000f14263d6b76680d230003ec00000d8655080005f0000f2e8005ba000000000000e3e246b77906b8e0000f01ae401bbf0cb831adde40000ce527c0007e000d398000f92195440f021e88659806b8dc00ff9000000000000e15d45900007b7a0003dc000b8655086b76300d2e8000000002e8e06b27c48655106b7c40f01adf70e1a92c00f0000039486f55100e18c000210f6b7c41adf100000f002e88655106b8dce865510000000000f15d45b06b99140007a0002ec0f86550849687b2e8000ba0000c00f35980000000000f03cdaa0b72f0411da6000000f10c8649919a910c99000000047f69809cb304769c0f46bb0f359c00000f),(expand 14 69 0x18000d600000c01ae685157f800006000d182200000ac000b6f2d8000fc0b1d00006ac032e0000000000c0203ed01589a40002d0000ac00e1588c0002ba6b296005658000000e60000000000b741ae060874000000000b152d4860002100001ed0000000000000e140008900035cc0000006b80c00e830000000001dd018000101000000e09cc405158940008a0004e25622c8765660000000000ed6f780007f00c60000007c6b386002b030056cfe0162a0c000204c3000000000ac6b763073130000030000002e4a6f0000000000e1f035bde00a02023d60072b800edde6bb5000000003dcbc49610000000e1f01ae657000000000600e11f835bde06b80c0e01ae040072400008500021d40000000036800e7e0001f800000d33800000000bf900000081f835b6de0001fc000000e01ae040003780c8300020c0000c1adf900007e00d1f80000000033d80000000000000ef900000000000d),(expand 14 69 0xc41ae060000cc40000000000000e1addc525c00031000b142e610000c4000c3984000330a1ade300029180000000001c1e3b340159880566e30000000000000e14265100001bc0003900000000ee400007708800007000000de9000204000b882e8e508c4000310000b11addf01597c0003e10000000000000ee40002200000c880043300000005638d8800000000a3382e83506b80ce01ae1206f000f000003b38000000003684e96750ba04c0000e03a2bc00033a8000000000ac39e45a00000000000e01aea90072b8b300000ac000b15be80002b0b4e93c07aa2c0000ac0e600000000000c2408d6eb00a2400000000000d14236b000000000000e10c37ac9916b092b0ce9024ecdc745bbb0000006efc30e21340002e0275b00e08e0145a180008d00000e140042a00023400000d6f1641ae05000dc10000008b80005009cc40158980b2e0000000000c1c36186b78e00db800000284cfc809cc40000000aecf100000000000e),(expand 15 65 0x34004d600014c000000e024aba015814000ed0000000000000e140000d000034d2c169c0000ad00000000046000f89000034494e7c0001540000df34000000000b15d438509b3c00ed000000000003d5bdbc0000d00000f2ac000640004f28f000034a8654506b7940000fd00000000000000f15d4055098b40dd00000000000c35bb340000d0000f2ac005e703cc00007741f4e4000074000f01ade307d3b8b1d0000000000c159400000d000d118000000001440f9c0000000001dd1d000267009d6706b87800f9c000000000000e15d43e5099fb80009c000000000f1c381c0000d00d39c000000fe528e0bd000540c745bb00040c0f01406ab0000a015a31406ab0b4c8cb4e0b1a283e400000000000000fee1d16ec4887300fc84322b0000c8d0ce90000080739000ee89c800000003cb10002c30000f005f8bb0158d00003c0ff409cc400000c09cc4006f80003d0000f4d72c47f24840000f4000002d3f8d4056660000000fef00023c00000d),(expand 14 69 0x17c000d600018d01bc305157f400f51000d22400000000014e5f00017c000bda8c80007e0b5f000061063b7ea0000100001ea0000100000000e14262400001b2500000000a35bb1400000b680000006ba7e800025000000e1a000000000bc35c7e076babc0007d0000e152d4cf509a740000e0c1aea500000bc0000000008c00e3000000000bdc0886c63406bb54ded1000000000c15d3fd073c9c00e570000d395c05220000880000c8800e77009bd000007740a4cf10000740001de01adf4015958b1d000000000b24073c6b7630c2fc000000001ce8000bd0000000e017d9b00000000d0cf25b017d9b0f09aee17d9b00000017de9b10b56c000000e3c26b800293a03cbc0058320e92a2c432130000ef09480000000c0f6004e6a000008b100050399000224000c2390000809200001400f2bc1000140000000e01426700000000d01922000e9000c140000000a84bdc2a0ac00000000ea900024000090d),(expand 14 69 0xc0010100040b1a00000c00a1ae5951596400003000dc11a000000000b7caefc000030c1a000067413ae060000740000e01bc3000021a1d00007400a146c6b1722800000003bc8800083000000e1d000000000b36000000090046cc015898000de9000360000001ce38c46b78e00040e4000000d6f781aeed9000000046cce07400101000074d01adf406158540001d0000e1c38bc67b83700035c0000e3380008300a1d000007c8636060000740001de014263d5098f4c0c1ae5207c000000001ae8000030000000e1d0000000000c10000d6009100008900000c15d34cc00001000082e01400004000204d6b7e8000881000000000c00e0c6b7ea0000100d890000000000c15d4cc008100000300000cc003400000c00000c33000003000bbf0000008c8664606b96c000d70d015d47b509bdc0d30000000000bc1ae520083323000000009bf00000000000d)]⟩
private def c7m10 : T7 := ⟨262,128,#[0xdd110101001100010100010100000001d5550015010100010000000100000001d5550011010100010001000100000001d5510501001100010000010100000001d5110011010100010101000100010001d5051101000011010005000100000001cf550311000100010000000000000001bf150101001100010000000100000001,0xf5310501000101010000000100000001f5110501001100010000010100000001f5110101010101010001000100000001f3510101001100010000010100000001f1511101001100010000010100000001df110101010001010001000100000001dd550011010100010000000100000001dd110501001100010000010100000001,0xc5f70001010100010001000100000001bf150111010100010000000100000001bf150101010100010001000100000001bf110501001100010000010100000001bf110001050100010011000100000001bf051111010101010000000000000001bf050101110101010000000100000001bf011111050100010000000100000001,0xd1d1010100d100010000010100000001d1d10011010100010101000100010001d1515111010101010000000100000001d1515111001100010000010100000001d1511101005100010000110100000001d1510101110101010011000100000001d1110101d11101010000000100000001cf550301001100010000000100000001,0xd5450045110111010000000000000001d5115501001100010000010100000001d5110501010101010011000100000001d5055151000500010000000100000001d5051101010100010101000100010001d5050101110101010101000100000001d5010101d50101010000000100000001d4550505101100010000000100000001,0xd5d50101010100010001000100000001d5551111010101010000000000000001d5551111010100010000000100000001d5551101001100010000010100000001d5550101110101010000000100000001d5550101010101010001000100000001d5510501005101010000000100000001d5510101005100010100010100000001,0xdd111111010001010001000100000001dd110f01001100010000000100000001dd110501001101010001000100000001dd110501001100010001000100010001dd110111010101010001000100000001dd0f1111000100010000000100000001dd051111010101010000000100000001d5d50111010100010000000100000001,0xdf110101010100010001000100010001dd551111000100010000000100000001dd550111000101010000000100000001dd550111000100010001000100000001dd550111000001010001000100000001dd550101001100010000010100000001dd150011010100010101000100000001dd150011010100010001000100010001,0xf1511101005101010000000100000001f1510111010101010001000100000001f1510101010101010011000100000001f1315111000101010000000100000001f1315111000001010001000100000001f1115511010100010000000100000001f1115501001100010000010100000001f1111101100011010011000100000001,0xf3550301000100010001000100000001f3550101010001010001000100000001f3550101001100010001000100000001f3511111000101010000000100000001f3511111000001010001000100000001f3510011010100010001000100010001f3115101001100010000010100000001f1511111010101010000000100000001,0xf5150011010100010101000100000001f5111111050100010000000100000001f5111111010101010000000100000001f5110505101100010000000100000001f5110501101101010000000100000001f5110101010100010101000100010001f5051101010101010001000100000001f3551111000100010000000100000001,0xd1510101511101010001000100000001d1115101010101010011000100010001c5f50101010101010001000100000001bf150011010100010101000100000001f7150101010100010001000100000001f5511111000101010000000100000001f5510011010100010001000100010001f5150101010100010001000100010001,0xd1d11111000101010011000100000001d1d101d1010101010000000100000001d1d10151010101010001000100000001d1d10111010101010011000100000001d1d10101010101010051000100000001d1515111010100010001000100010001d1511111010101010011000100000001d1510111511101010000000100000001,0xd1d50101010101010011000100000001d1d15151000101010000000100000001d1d15151000001010001000100000001d1d11151010101010000000100000001d1d11111010101010001000100000001d1d11111010101010000001100000001d1d11111005101010000000100000001d1d11111005100010000010100000001,0xd1f11111001100010000010100000001d1f10111010101010001000100000001d1f10101010101010011000100000001d1dd1111000101010000000100000001d1dd1111000001010001000100000001d1d51111010101010000000100000001d1d51111001100010000010100000001d1d50111010101010001000100000001,0xd5110111550101010000000100000001d5110101550101010001000100000001d5055101010101010001000100010001d5051101550101010000000100000001d5051101010101010101010100000001d5015101010101010101000100010001d1f11111010101010000000100000001d1f11111001101010000000100000001,0xd511f511000100010000000100000001d5115501010101010001000100000001d5115501010100010001000100010001d5115501001100010001000100010001d5115111010100010001000100010001d5111111010101010101000100000001d5111111001100110100010100000001d5110501511101010000000100000001,0xd5555111000101010000000100000001d5555111000001010001000100000001d5551111010001010001000100000001d5551101010100010001000100010001d5550111111100010000000100000001d5511111050101010000000100000001d5510501111101010000000100000001d5510101050101010011000100000001,0xdd155511000100010000000100000001dd115515000100010000000100000001dd110101010101010101000100010001d5f70101000100010001000100000001d5f50101010101010000000100000001d5f50101000101010001000100000001d5d50151000001010001000100000001d5555511000100010000000100000001,0xf1f10101000101010011000100000001f1511111101101010000000100000001f1511111001101010001000100000001f1115111010100010001000100010001f1111101010101010011000100010001df1f0011010100010000000100000001df011101010101010001000100010001dd1d0111000100010001000100010001,0xf1f50111000101010000000100000001f1f50111000001010001000100000001f1f50101010101010000000100000001f1f50101001100010000010100000001f1f11111000101010000000100000001f1f11111000001010001000100000001f1f10151000001010001000100000001f1f10111001100010000010100000001,0xf5111111010100010001000100010001f5051101110100010001000100010001f5015501010101010001000100000001f5015101010101010001000100010001f5011101010101010101000100010001f3550111010101010000000100000001f3511111000100010001000100010001f3015101010101010001000100010001,0xff051101000100010001000100010001f7350101000100010001000100010001f7111101010100010001000100010001f7110111010100010001000100010001f5f50101000100010001000100000001f5550111010101010000000100000001f5351101000100010001000100010001f5310511000100010001000100010001,0xd1511111010101010101000100010001d1510101010101014051000100010001d1115111010101010101000100010001d1115111001100110101010100000001d101d101010101010101010100010001d1011101510101010101010100010001cfdf0011010100010000000100000001cfdf0001011100010000000100000001,0xd1d51111001101010001000100000001d1d50111111101010000000100000001d1d15151010101110000000000000001d1d111d1010101110000000000000001d1d10151111101010000000100000001d1d10111111101010001000100000001d1515151010001110001000100000001d1511111010101010101010100000001,0xd501d5d5000100010000000100000001d5015101110111010001000100010001d5011501010101010101010100010001d5011101110101010101010100010001d5010101010101015501000100010001d1f10111111101010000000100000001d1f10101111101010001000100000001d1dd0101111101010000000100000001,0xd5511111010101010001000100010001d5510511111101110000000000000001d5510151010101010001000100010001d5155111010101010001000100000001d5155111000500010001000100010001d511dd15000100010000000100000001d511d555000100010000000100000001d5111111450101010000001100000001,0xdd111111011100010001000100010001d5555111000100010001000100010001d5550101515100010000000100000001d5550101405500010000010100000001d5550005551100010000000100000001d5550001551100010001000100000001d5515151050101010000000000000001d5515151010101110000000000000001,0xf1111101010101010101010100010001f1110111510101010001000100010001f101f101010101010001000100010001f011ff11000100010000000100000001dd5d0001111100010001000100000001dd1d1115010100010000000100000001dd1d1115000100010001000100000001dd1d1111010100010001000100000001,0xf1515111001111010000000100000001f111f111000100010001000100010001f1115101110101010001000100010001f1115101010101010101000100010001f1111111010101010101010100000001f1111111010101010101000100010001f1111111001100110101010100000001f1111101110101010101010100000001,0xd1115101110101010101010100010001bfbf0115000000010000000100000001f5551101000101010101000100000001f5510551010101010000000100000001f5510151050101010000000100000001f1ff0101000101010000000100000001f1ff0101000100010001000100000001f1ff0101000001010001000100000001,0xd5510111151101110000000100000001d5510101111101010101010100000001d5451105110111010001000100000001d5114511111101110000000100000001d1511101111101010101010100000001d1115101510151010001000100000001d1115101510111010001000100010001d1115101110111010101000100010001,0xd1015101510151010101000100010001df01df11000100010000000100000001dd11df11000100010000000100000001d5550101551500010000000100000001d5511111111111110000000000000001d5511111111101110000000100000001]⟩
private def c7e10 : T7 := ⟨262,462,#[(expand 14 66 0x2b3a000080bff7c52c4c1400094076180707b85e000000000e48000000095e8019113900e805e9000000c0fc8017a000afce000078bd0000072133cd4c05e8000000e0b1308017a400c0dc00053f3005100000002f40c0360000000902ffdb80009b1b130000000c5eee0000091e834a000000000000e940000000000c20ec400000ae000040000000db1307558982000000000e1d288180000000000e14800000000b20000000091d8800002da7620000000000dec400000000b1635c0b1ae0b101d484007e50000000eec404840005e803001d00000009017ad1176d4000d45db59a7e800c4d800000b9f10da140000070002d403b1170000000e064000512a0000000a5ea200000912214001200000000e4800000000000d),(expand 15 62 0x782155400000000000000fe1c4d000958000000f17a6051e0000077a150000000001ee00172000000020f500000008550000f02ffd34078550000000a86d2600000a1e844a00000000000001f2c0000000000000f28215600001e00e0855b000070a021b2d0000000000f42ae000084a000514000164396830000000002c0f21e6284000000000bf9e6b4400000000000000f1916b800120000e284ba007128509f8091425d000000bbff8d52c4d440000a279ad05099740000000000076f2280012c0000000f9403a0ace7076418c02c4c296261a400000000000000f8800000000a269fb800849404a00005000049c176c40000000000f042017a40000b02b3b40000000c3f80000240a2f40017a00a636305045244c000000007ed000f5ed000611e84a00000000000f12c0000000000d),(expand 15 62 0x4040ec476806e5800000000fb1231a01b960000000f005f6ed0004b00006fe00131004040020f200002e00017000f064033200000000000d2e0001871213400127000000004f9c0000e00007000fc0000600003000e0b142a000950b0b20000000000c48300047980000000126000f30000180024000e56000000004800e21ffd54000000012af5ea3200000000900000f128600000000c4800000000ab20ec4580925200000000b20eb142055a128800000002cf800000000000000f75c3b08000000000043fd2621b2802b2e40f2800000000000d03b15800029a00000000000000f2efa5c7000a291546e7000000005400f600003000098c3b1480000000000f0ed6a000950024d280000000000000f98000000000000e27d3600714f00000894002b83b112b03b13640002a00000000fae0000000025326fa78000000000000f2c600000000005e717b0c1dd60003cf),(expand 15 62 0x17a487df85c0000002f49000fc22ed800000003f300f5e9202f491135c8f031b1e4b48a0000cfe00000000000000f403e049017aa000bd000000000f2d090167848000000000000f76227551200020000100000f0130000980000000f011bb1017b88b017a00000d40004ec000000763a83b1f980000000000000f440046c0000000bd1c0e31bac40000002f71e5e83c00000000128000f1d88a00022000d0128ec594092f47000128ac2ee252ffd880004aa000004c4638001f980000000000076f22ac4c840000000f0463b126000120d460000072c4c956848a800023000000000f276eca00000000ea455443766d000000000000ff12275980000000000f011bc1017a48000ef66029649d66000ff8000000000000ef0000000803645db57007400000007eb000ffd80056c0348400000000000e2c000000001bc),(expand 14 66 0x5673000000000d085b5412720150a28000ec89e826b39893b7400000e1d8968762c0000e65000000097a2031b1ec0000000032e5e2ee000000000000e1d88a00000a8800052833b10c0000e00000e2800000000ab13005898000c03f3b2000000000ea000006039280d5d205c636950000000e03f1d40008170045e90007e093f000000000fcc00002c0000000ebe880000000000e10ec404000a4000020000000db1302558981000000000e3b103007a40000000000ca400055c0000000923b103680000400092c24c096260c007e5e25f44ce000000000000e522aa51640006f013d6e80000000000e0ec480000415b27e0a45300002aeb0f7000000000d01e21f2805ff3d0000000e01d401f680000080000000e1f8000000902000000000006d83b00000000000e),(expand 14 66 0x30938e8000a10000000000000eb130854000000000a1400403f3000018000cc000270000000d600000602115d82850000000e9e63a6000390000000e60003069800051053a000000000000d03b00004009017a0000020000d10031c0000002f40c0142530000000c0ec00058000000085eee00000904000000000000d940000000000c8000e400090ec7244000020000a1c00408000bc00092400000009a0003964000000000a2c24c200001000000e06e000000000000efca0000588c00050d80000000000c0ec6e0000000b200000000000c1bac000000000d7a2780669204f3ca0000000c02ffdb00009800000008276f4c00000ba94314000000000000e1980000000000d),(expand 15 62 0x280005c01d88e00000000f03e589a08000000e202140000000000c22ede0000000000fec8c000028000d636960008018d9e0077ed00000097e180000091283a00000000002dc1f380000000000000f18d8c00000000d03e00000081fb40000000000e17b40000000000e7a17800088000053b2109000000000000f21c6bb400000007edf5ed30106600000000cec5180000000c21177a008e00000000000c3e21f8000000000c20000514000000000022efde0000000000000f4a000020000000e121645db0000000f01177e00000a06e740090b000c121600613522ed800c1b40f100090b000010dc0000000000b0f42d22ed80000d04801fbc0000000e10000f0084c0000108e226b160be280001000000000e5e800068000000000000dfe000007000038ebd000000000000e),(expand 15 62 0x30ec45280001400000000fb1230a000050000000f220304198000000000d49000030000b180001014280000f0ec0305e900000898bb64410000000beb500001000000000f41177500000000e0420000408017a40000200000e3f78001750000540000000001045eddf000040000000f01080000000000d5e938000000000afdc0003f000bbd380001000b1f117750098400000000000d0210000000000c17a411768ec000000000022efdd8000f80000000f4f589840000000eacb1000000a0108000078000000000a5ed000000000cfe00055097406212176c40000e00004f0b1307589820000e02b2e80000000c3f30000100a47000020880acc0648000000000b3dc347c0d000000000da1cba000000000000ffcc00004000000e1180000800000d),(expand 14 66 0x290509f8000b0ec8d4a12e800148000da400000279a805e9740000000000d7627800204000d01a40004614282d27000000000b013c05e9c00000d5e280000230000000e10ab80004aa02300011939ce080009c00000e11800000000bc555d5a12200c08032d000000000e42ae0061280000000000d8c00059ac5c410000000e01599000089a000000000000e18b83c0000fbb80000001d8b96000000002680e2f7148dea3171040acdc8000000000000e0a4b2000000000d17a7026156c002de00000e76258000000acdc800000000002de9c40008a05672d01159700009a00000e5e280000100002600e8a0000071300006620001101958f0000000568ee0565c0000003bb2440000000000e279ad000000000e96000000002280e222880005433edc508de600e1d91600000a85685518b134b0000000e9f452b1348a1d9310000000000000e212),(expand 14 66 0x5821554000a16000000000000e8c10406003b13f50004b8000cb00041808200024a08555c7642800000000d2c24c2d6261600000e018000000000000efca0012584941d96a000050000582d15540001600000e0b130b0000000c2c0000000000c6000000000a3f3005480000000000bd17a2000000000d16142810000000e02167c000816000000000000e60d60000b91d839e0012f0000000ea00ec71727850a0410bb3e000000000000e04632000000000d17a72c64c2c0000000000ebc2d823190000d27834b1c40008c3b10be17a0000000000d2c24c2c05e9c00000e03b10b0000000ca600046708c000040001105ec82c0000000120e0178a40000002c306c0000000000e279ad000000000e9600000076b280e011000000000b4c000260000000e03b23405f828000000000000e5e800004e91d839e0004c0000000e262),(expand 14 66 0x2021548000ae000040000000db1307558982000000000e102d9680000000000e3f3000010000c4700000009100000e43650c051c7700001a00000e380000010aaba000100000000ec1dd600000a1300006700003808c00000000000c0ec940002a00b042ae80003c000d76278064c21c000585500000000b05c770000885500000000b86d1800000a10238000000000000ebe300000000000e2154000080ec4d43c000521b4600707620800000000d8100000009c3b11068000018000a2c24c400001c00000e76231c000000000000e520000071240006600001008c0000400000b0171900000680c021b2d001f94000e211570000000004ae8000416085550000000e050a7000080180000b701a001740000000e2c05e9a00008c),(expand 14 66 0x118ec498000b48000000000000eb4271517a2000014000d46000002624200e015800168000b0ba3b15b77633000000000dc000000000002ce4c896853e00000ef22380000050002e80e11200000802b80415c000ae00000d0b4a2c01b9600c0404000000000c415005140000a00023c200c00072e000170000b80e5c0000000000c6405f52a000000000000e1643122c001240000000d4900000800004d3021558000a20000000000000e8c1e47000000000a41200503f3000018000c1260000300a180001e14281c0211680000a800000e2843be0000f0000000e1d89e0000fa1400006ec71000020ebc40005e8000000e0c555f017a700c0ec438000829804100000000046c100005c3b1100000800d02e618000091c000000000000e7621c00000a0a6000060000000e1240000000006d),(expand 14 66 0x17bf8001bc05fd200000017bf80db1325517bf800000000d5a1232d79100000000000d5ffa2ac4d2d626e4a000000000000edc0006e70416f6006e5a00000e5e280000700003900e1b81e85e0004cd17a0000000000d118041b8000dc00000d0b4a2d017bf80c017a000008c000d460000007a1780e1280004600000d0460006d017a000e460000072d091c05e9fe000000000000e5e800002398bb3780004a0001180e0118ec5b8000bdc000000001180e8c00000b4249c5a122000000000e4c461807022ede000128000e46000000000000ebe3b168717a0000000000d2d29c405ee200000d5e280000060003500eee0005f7011804980004c00000c11800000000bb13255a12200c017a000008c000d5ffa28071740000000000d0483b1260000000e046ec405e88e000070001200e5e800002490560005b0000000e0),(expand 14 66 0x11975ec4000be0000000001180eb424955a122000000000e1400403f2800128000c46000230000000e4dec026f69009bd805ee200000e6e25a00008017c080e1d8900004da137b000000000d137b0069bd804dec00000e02f5d80601b96ac4c21685d2000000762401d599004dec00000e04c000260000000e046f8c05f82000000000000d5e80000709130000001d8bfa0004c0001300e011800098000b4c000000000000eb4281517bf800000000d17a00068c0000000000c763e800128000d46000000000000e4c00026704c000000000031e780405f0200000e5e280000230000000e1d88a0004ca13000000000b348041bc0000000000d011be3017a380cbe04000de00000e1b9080bd24000d763e806204000d200000d04a0006f0000000ebd1c0000000000e30bb8c00092f810001280b5e8c02f4991d838a0004b0001280e0),(expand 14 66 0x128001bc000b2f470000000bbffa45bd28000717a3006bd240000000000e2180012c000b4a000000000000e940004600073c39000000000b2d292805e9400000d5e280000230000000e269fb80004ab11800000000b23000118e9c5cc000e400000e11800000000bb42495a12200c04c461800000000e9a7ee0071280004600000d8c01f5985d7b00000000e03b26001f898000000000000e1f9800fcc9f1de0012f0000400e1d005f0200000d764c175ec01d9d30000000000000e059166000000000e7e62c58b300000000000e7a16823190000d660eca40765180e4c000267031b28c05f0200000e5e280000700000000e40004c613000098000b128041bc0000002f42d0bffa30000000cbe040000000000e17a300bd24000d100312c0004a00025d046226b10003800e043ab0005e9fe000000000000e50000237f1ca0004a0001180e8c0000000000c),(expand 14 66 0x38ec5e8000a056404400001c000ae000002917f00da80000000000c15000000000b5b00000009a49d43615000000000b31b1200001000005e2800000a46a6000000000000d5400000716800061003c0000400000b0c07530003c80c01b801f94000b4000000000000d1d80000000060d02000030000000d03b120000810000020000080e50b3a00001a02a000000091780000000000d100000c000a4000020000000db1302558981000000000e407640071f940000000000e3b11400088a00000009523b12b7763a8001d8000d2f2fd15626ee00000eec43c000290001480d0224000613004980000000000c0eca4017a500b017a00001c8000d218041300004c00000d980005de0006f0000000e03b29005e88e000740000000e5e9402f49908600170017a380e6f2),(expand 14 66 0x1885c6d8000b0ec7b4017a400628000a800031c3c000000000b6400000009c40000a0ec43c19000000000b31b1200006400000e06e000050000280e1d89000000a184000630e3e3840006400000e0b13320001900c01b800018000bc000000003b80d6020171fe0000000c03b1ec000832000000095eee0000090ee000000000000ebe7c0000000000e20ec400000ae000000000000db1331518800000000b2003180000800000c3b800000000b5f0000000980003063800010000a2c24c1d6260800000e08000050000000d17fe8a00000b22c00060c00000000000c0bff47000002cc4c140000000000e17b1800000000d762280611ba150ec430000000b0159000008ec420000000ba45fe00000a056000000000000e1780000000000d),(expand 14 66 0x40215d8000a03b24000000000a17a4006200001000000c7a2a0000c4000d2f710000000b660857671d800000000b0760000075e290b13080001980e180ea6b1331b2d09c400092803c0007600000b0330001d80902000014000a3f280514000000006bc043b1010000100d02c4c20000910000000000000e6e00006704000060000000d1a80000000000d5094c000803b21c00051c004080000000092f400000000be000266031b1b80001000000e380000005ea80000350000000e1e84200007a9000050d80000000000c0ec6e0000000bd40000000000c1c000000000b76208062420a49d430000380da000006204c000710000000000280e25f54c00000b50a394000050000000e8c0000000000c),(expand 14 66 0x1705c6d8000b0ec7b4017a40061fb40008200000e4090000c4000c4d0001700962171b67031b1e80000000000e2024007ed0002080dc6cfc00031a13400066200000000028eec4f40007a00005e011493c5898300d03b103000000000e148044922800000000a100001a0000400e02c4c20000906e5800000941940000e0000400e5d40001000008d40000e4000a0ecb844000000000a1b9600603f780003c000c10000720000000e200001024e3bc4000000000a31b2e00001000000e6e258000000000000efdc0000e840001c4000a80003d808bd7005f0400000e017c1006017a42c4c2005fd40000022edd82d156c000f6b4a2de010142800000000e0ec000505e900000894000000010a24000310000000ebdc40000000000e),(expand 14 66 0x38b17224000ba0000000003880e84242800000000b4558d0070b0dae052475684e8800000000002de910000a01427ed031b23405e8e00050e5e2a01425d0000000e1d89e00081a02f470002785b9f8000a000000d04f017a200913c0000000000d17a300bd10000d42ae0062000000000000dbd1000078c056730002600e02c4d3400099a000000000000e8c00006723000000000bfa000000000000e5f224ae7d48000b98000000002480eb134b576223000000000e3b1230071240000000000d47000000000b01740001200137d004e406e7400000d03f0c0000000b494000098480c18005ea80000090002186e64600008600000e0ec4a0003e00b0220020cc000b017333b0001d8000b7e3f00c0048580e02c702c000907e18007ee9f1dc0000a0001f80ec1b80001000000e),(expand 15 62 0x28050a6c00000000000000f21f59017a50000000f17a5052180000000000d3f50005c0000ad5000000175fb9e142b0017aac8000000000000f05eb200000000000f5e940008491079b5c0016f000278001f3c000010eac0000f8850b1c0000000e0142cd2ec018b088000000000b3f500057b80009c0004e000f1c005e9202af570000000bd240f0bd64000005d803e5f03800000000000000ffd4c5c1d0a1b2900bd240000002ff49000280001d00f0ec8d417a50000000000e17a500028180000000000076f250005c0000a000fbe04059e00074076468d0234a4400000000000000f5e9400084000c1d89400716f000278000000fb4281000278bbd581d97e00000e0a48f00008172a50002100009e00f7a150005bc0b9e00000000002dd28b405e8ec5c89fbd1c000082ffe4fc0000002f4a000f5e8c026f49000000000016f10b803067017a38f2f474),(expand 14 66 0x2021644000ae000000000000db135457000000000a2003180000000000c29800000000b4600000009100000208559c80000000092c24c340001a00002e76231a000010000000e5321240006100022838b1e40008a00000e0ec480b8ef00b01b82157010abb8000000000000eec8e43b1200008a6171980762780e05c67c2e482c000000000000e7621c00053a29800000000b01f40000000076d1485c6601d8b9e000530000000ebff455589a9800000000e1d887007a40000000000c08e00000009a40001608555c02116840001600000e0180000b0000000efd40012782c00059c0000700005aee7d440001600000e08c640000000b017a700002c000dbc6a8064b80000000000d41000234000bfac8b580762580e03b12c2e4828000000000000e7621600053ab9800000000b0fa000767),(expand 14 66 0x6821550000a1a000000000000e636765056818061fa80000000000e1f0000612e0000680a1fb80001c08556e95800000000b2130780000000000e5e298000000000000efd40000e870004b8000a1c00008000030eec4400002000000e08c1e0000700b01d887000018000e298044923000018000a83b1000000380d02307800081c000000000000e80000660a6000000000000e1180000800004d4050b18000a10000000000000eb13085017a600603f5000038000c10000850000000e200000e00039c02116780001000000e5e280000080000000e103a0000791380006700006828155c0001a00000e0b130d0000000c017a6000038000d6803380001a001a2c2000051c08550017a580e02166c000805e960000e97000000010ab8000000000700e688000000008cd),(expand 15 62 0x1000006980004c00023000fb42240589b50000000f10038c0000000000c148000800000c0463e040017aa000008c0000a00f23000002c4d9d6e848800000000000ff228000000a512ec420000000000f01003b1981d8cc00f5f000000000000ebffab589af8b0100000140004c44800060440e4c660001100be840f21d098800000b1361f5e83a0000008dd08000f1d8c600000000d0440ec47819d8c63b11e000000fbff6357620f0000000000f3b11380009a40011000088000f0011049d640764d1e275900000000000f2ffd8d6264a600029000440000f24eac03b189000e003f604bd680000000000e0921be003f60000e01fb00000000b4840000240afd800131017a00e1fc400fd80acb5e024864f800fd8007ec000f0172dc1a03071003f60f4c444dbe007f1d),(expand 15 62 0x3780016bc000de00000000fe1ca3017a100bdfc0f17a305bd100000000000e100020005e8b40006f000000000f480006d000a03b28c065e8e00070000000f5e80000249033014b000120000f900000000000000f130000000000000f026f6013800a980000000000c2d4380000e40004fc000000763c809cf40004c00000000e4c0040116a1c0b50e000026fb50e4837000130000c98331f00ed86000f130000000000000f120001b409011be3517a38001b80000e17a000008900004800000076f208001300004800f0460006d000120d02d0a0405e8a800023000000000f5e8000023000c8bb780074a000118000000e35839804dec00000c026f6013800001dac0000000000017fa0000014000d600f7624046e000b0460002671300008c0000c2c4c4996264600000000f5e8000623000000000001ed88a0008a000000f0),(expand 14 66 0x17cc144cac000d0ec7a4017a400620d0000a80ec7ae42c0001e01d8cf402f980000000eec1d8b077620000000000d31b1000006200076e76331a3b1760003b00e03b1900008148e4c4a81d88a00076e0bff45589bb00c03b1030000a4000e52000000000000e88205249d6f0762280e1d80000000000d2ffd156269a000290000000dec40c00029a002200000000000d149275201d8b90000050001480ea40000105d47c7623b800000000e3b13b807008700000009480006d7031b29005e8e00072e5e280000240000000ea943000144a12000000000b24000118e9c4980004800000e0eca4017a200b8c0000000000c17c2000000000d2a50c0071280004600000d8c000548008370000000e03b26001f898000700000000e1f9800000902001200000000d900004800000c),(expand 14 66 0x2000098000ae000000000000dec71446800000000b2003140000000000c3b000010000b23000000096c00000702116f010b940ec43e5e2f2000361d89300eb13060ec43a9800052053b280000e00000d07b017e600902000014000a8000000042b00d100000000023c04000030000100d02c4cb800095c000000000000e80000561000000000a4000040000000d1840000000000d1705c7fc000b5c000000000000eb132e505c00000017a400e1f8000fc000000e3c800010000b2f9f0000000b62171b67031b1e80000000000e1f296007ed0002a00ec4010b000031c190000662000000001885ec6d80000000000e0ec7a0000000b017a4001fb4000da800031095c100ec40000002fa3c0e000300000000de00000615900000810000070000380e5f4e00005910216000000000000e16c0000000000d),(expand 15 62 0xec430b12341000000000100f20204198000000000d46000000000b101137f000a40000000000000eec0305e900000894000000000fb2000310000000bdfc40000000000000f5094c0000000c03b0000008200000000000c1c0000000000c80004680005542213000000000000f0e80000000008c5ee3e00000000000000ffc000000000b19c0000000a1c07df540903a27e00020600007d07000000142acf0000000000002ff40000000000000f6e4f3800001c0d0ec05ee6e000370001b8000f050b465272b6000001312100f13030026f60899b0000d4c00000279abe8000e40004c00f763c8000c00b2600000084c00000709b2d804e0000026000f5eec00639000130000001ed8f200030000000f980000000000c),(expand 14 66 0x24ae7d481d9b14000490000000ebff8a54614800000000d3b1248071240000000000d44000000000b01700008c49d8ed2d800000000b11599005e9c00004e23000000000b8c000490000000e762fa00000a05a0003e8e9c4781d91c00000e0bffc40004780c01d8c280014c003e3a0007d0000000e0ec4780008b0b6ff00000000e0173c0000806e540000a9a88000c4f6cbae000000000000ebefc05f7e00058e1b82b2c0000b70000000000000e3b217b40000dc000d005658000110000d6f3be1a0001b80e445db06011277ec0008200000e012007e70000100e40000761000130000a4000000001f91d76c00008200000e045dfb0000000c01f85801fb8000d7e00000003f700e280007e0306ec4000000000a445db00000100d02c4d0400097e000000000000e800006604000040000100d1300000400000d),(expand 15 62 0x2680016b00000000000000f21720000268001340f17a805a00000072b0e8001340000e11b00009a3b11f000f268000000000000fb7740505e940000a9b68001340011ce00000000000000f3b11f0008248ec5781d8c800f0bff9102b478b1240000000000d1d8c10000140009f2000000003e8000f018000092b9af52076470001240f21ffe440ad1e00000fec494200005000248000ffa00000000a05c00023ae7d2c0e980004a000000d8c4b446258000000000e2380016280000000000076f450000000000000f2280440b9f4b000260d1180000000000d2c4d301185a200000000000000f4000049000a11c0050200002438b42c0009602f8ae08c4b000000231d2c0000000000017fc50001200000000f76450000000b046e8400094b9f4af76450001280000e2ffe429626940004a000f87a520074a000000000001ed91400000000000f592),(expand 14 66 0x2c8ec5781d8bc6000600000000ebff635589b0000170000e93ab500714000b200000c44000000000b032843e97000142743c007f90000c80e1284001629c80c288000a740003a0000400ec0001000008b0330000400905899b800020000e6803380000000051c200005e085580000000d0216882848a0000000000000e5e8000008938000001e8aba000070000000e980000000007c3821560000a085a244000000000ae00000017a000d200000e00000c7a2780001c000d24000000091c0010c007fac0292ec5c00ff400000e1f298000000000000efd40012884000218001ac00fcc0002a80d1fe800ff400000e06c9b90000000c07e6000000000c3f50054a00001000085d2a803f30001b8007fa53d8b80d0d93372000000000000e1f98000009108743608c1f042ad80e21000108b22ccd),(expand 15 62 0xec43980000000000000f815bc0000000001c0f17a0050150000000000c24000000000b3b126000803b1c4065000000725f4ca00000ba4554400000000000000f8c0000000000000f80000c0000200d033000040880000000000b1b8000040000c2000000000083b1f230005e1c43000000000000f0158d80000000007f7101d88200000000d3b1900000000c118ec498094800023000000db132651280008c0000c9dbb3000098c0000000000076f228001640000000f0b41d8a60002f0d03b19405ee9200005000308000f9886c00005000d2d0000001d8c800f02d0376298000bc00000f0ec65017b88000d14000c0000001f0f38800014000b400f76320000000b0b23b15e776320001800000e3b1395626be0005c000ff228800750002c8000000d11200000000000e0),(expand 15 46 0x448762981d8c80efc64000000000000feca6017b88aa40011200000c1f0388000a43b14fc00000000000000f010b0636654000000000000f03b2080000000000ffd28b01da076bc83b2f8010b000000000e1fc2378400a8580001885c6d80f0ec7b407e6001f7b40001400031004f2c0000000000000f4d000188000c40e19140000000b0e8000068000000000a7000000000a20031a00413030011ba6017b30000e9800000000001f0f330ec4980000000fec580000c00b26000000826203b13c40000000007000f5e8000611d8de00000000000f900000000000c)]⟩
private def c7m11 : T7 := ⟨144,128,#[0xd5110111010100010000000100000001d5110101010100010001000100000001d5110101010001010001000100000001d5110011010100010001000100000001d5051101010101010000000000000001d5051101010100010000000100000001d5050101110100010000000100000001d5110101001100010000000100000001,(expand 8 32 0xf511010181010151111f5110101810001510001511f505110181000151111f355000181000151111f351010181000151111df11010181000151111dd1100118101000171111d555010181000151111),0xbf150011010100010000000000000001bf110511000100010000000000000001bf051111000100010000000000000001bf051101010100010000000000000001bf050001110100010000000100000001bf010501110100010000000000000001b1f50001010100010000000100000001f5110101010100010000000100000001,(expand 8 32 0xd11100018d111000181111d10101018d101010181111cf550311811011cd5505118100015011cd550101811000161111c5f701018100015011bf1501118111111bf150101810100017011),0xd1d10101010100010001000100000001d1511111010101010000000000000001d1511101001100010000010100000001d1510101110101010000000100000001d1510101010101010001000100000001d1115101001100010000010100000001d1111101000011010011000100000001d1110011010100010101000100010001,0xd5110101110101010000000100000001d5055111000100010000000100000001d5051101000511010000000000000001d5015111010100010000000100000001d5010101510101010000000100000001d5010101150101010000000100000001d5010101010100010101000100010001d1d50001010100010001000100000001,0xd5550001010100010001000100000001d5510501001101010000000000000001d5510101010101010000000100000001d5451101000101010000000100000001d5451101000001010001000100000001d5115501000100010000000100000001d5115111000100010000000100000001d5111111010101010000000000000001,(expand 8 32 0xdd110111810001510001511dd1101118101310001511dd1101018101010171111dd0111118101000171111d55511118111111d55501158111111d5550101810101017011d555000181101000181111),0xf1110011010100010101000100000001f1110011010100010001000100010001f1015501010100010000000100000001df110001010100010001000100000001df011101010100010000000100000001dd550111000000010000000100000001dd111111000100010000000100000001dd110111000101010000000100000001,0xf1510111000001010001000100000001f1510101010101010000000100000001f1115111000100010000000100000001f1111111010100010000000100000001f1111101001100010000010100000001f1110101010101010001000100000001f1110101010100010001000100010001f1110101001100010100010100000001,0xc5f50101010101010000000000000001bf110501001101010000000000000001b1f50101000100010001000100000001f5111111000100010000000100000001f5010101010100010001000100010001f1511101000101010000000100000001f1511101000001010001000100000001f1510111000101010000000100000001,0xd1115011010100010001000100010001d1111101510101010000000100000001d1111101010101010011000100000001d1111101010100010101000100010001d1110111510101010000000100000001d1110101510101010001000100000001d1110101110101010101000100000001d011dd11000100010000000100000001,0xd1510101405100010000010100000001d1510101005100010100010100000001d1510051110111010000000000000001d111f111000100010000000100000001d111d511000100010000000100000001d1115511010100010000000100000001d1115101010101010001000100000001d1115101010100010001000100010001,0xd1d11111001101010000000000000001d1d10151010101010000000000000001d1d10111011101010000000000000001d1515111001101010000000000000001d1511111010001010001000100000001d1511101010100010001000100010001d1511101005101010000000100000001d1510101511100010000000100000001,0xd5015101010100010001000100010001d5011101010101010001000100010001d4551515000000010000000100000001d1f11111000101010000000000000001d1f10111010101010000000000000001d1f10101010101010000000100000001d1f10101000101010001000100000001d1d50101010101010000000100000001,0xf101f111000100010000000100000001f1015151010100010000000100000001f1015101010100010001000100010001df011101000100010001000100010001d5510151000001010001000100000001d5115501001101010000000000000001d5055101000100010001000100010001d501f501000100010000000100000001,0xd1010101010101015101000100010001f1f10101000101010000000100000001f1f10101000100010001000100000001f1f10101000001010001000100000001f1551101000100010001000100000001f1511101000100010001000100010001f1111101101101010000000100000001f1111101001101010001000100000001,0xf101f101000100010001000100010001f1011101010101010101000100010001d5511111000100010001000100010001d5510511000100010001000100010001d1111111010101010101000100000001d1111101010101010101010100000001d1015101010101010101000100010001d1011101010101010101010100010001]⟩
private def c7e11 : T7 := ⟨144,440,#[(expand 15 59 0x7108160000000000b313103170000300000b044e860000600000f1c2030000000000b120000000000c110000705be3c044e8644e86a01c0000000000c5be30000091100000733dd408112620000000000e1c231051005ef50000500000e432f43170000000000d5be7000009150000000000c30000500000b040000460432f0000300000e3114000007300317604160000300000b16f8500000a030000000013b611a35d0000000000f080000000006b12614030000000000b12600000000000e),(expand 15 59 0x6033da6033da460000000000b33e2000009a191600006633de0000600000e033e10000000000e33e240a0000000000b90000000006b40000500000b04000006033db0000a00000ea190000064033fc07d5bb033fc4003323485020000048502f7d5b0001f00002e484fe0000000000f036810000000000e4850250a0000900000b200002661b2c400000b0230000070220000000000c31a0000089000066600000033ddb08112620000000000e212310211b2af0000000000f0200000000000c1f203160000600000d20000000000b),(expand 15 59 0x12890000090c112890000000000e16f8c538733278400000484fdf33db033dd05bebe005beb0000000000e128945beb6068400000e44a590000000000f8e0031500315cb0000000000b0b00000601289336d400000eb6be2968e00005750000b00000b0b1b0000000000b16f8c00387a06be290000000077f500005003a1b16f8b0000000000f0b00092003a1b003df2900000a8d003310432ec44a590000000000f05bec05beb944a590000000000f16f8b000003df29f0598a508fb9afae90007116fa9e028212f20000000000e03a13710000100071c100003670000000000b033e10000600000e33e24030000000000b90000000003b),(expand 15 59 0xe16f90606e4841281000217ad80e16f970000000000fe10e11cb780000000000f05be20000200003ef0000f0000eb0001b2b90000000000f000128b1b2b900000e1b2b98963805c5bf4e0d807d6da2c0000d00000c02c209bfb09bfb9d00000782a0b315000000127edd0000000312b9bfb0000000000e020b9d0000000312f1571403190000600000d20031200000b2b0000000000c02b00000705801b0000000000f336bf033dea1b2af000990e57bfe57b0000c0000ce00012880000c93a33780000000078c8000080000cb00c0000c00000b16f8c503870007700000d770000700007c),(expand 15 59 0x10001a610000000000b44e82520000000000b10000063190000100000b152005bf70127e00000e1ecdd5180000000000c5be70001500000e0207d5d00000b20000000000b126800000920000000000b127c0000200000e30126060100018605bf6420000100000b100000631f0000000000b11180000100000c044e820000200000f11030001100000b0160003200000c160000000000c6e48000009160000000000c127c0000601260e5bf10000090460e000031a6e400000006e40e0460e0460e000000f35c6400011a6e40400181e00000000000f044e8044e8000000f02df120000000000f2d0000000000c0),(expand 15 59 0x300007605be6460000300000b1d00000731f14150000000000b040000000000b1f23160000400000d40001b00000b160000000000c50000000000b05ef500005950000500000b184fd0031700000f5be7431000007308feb605be841b0000000000c3130000000003b6e484311cb670000000000f05be20000200003e3000001ff51b00f0000000000b31cb6700000b05be600006930000300000bfb020000000000e0f000006316f83630000300000b44e83544e830000000000f2df0300000a02d211d62b0000100000e044e820d62b00000f0032c7641b00001d10000000000b),(expand 15 59 0x10432f610000000000b2021f0000000000c032c31c0000000001c5be54005be50031505be5ed62f47d5d0000095ef705be500000e7d5d0000000000e10000700000b05bfb000029010000000000b30000361000006400005604140000000000b1f003127415be60000000002e4150000400000b040000061f25f0b0000000000e405be600000b5bf60000000000e60031500000b05be400000901f0000600006c1b000007160000076000176081012620000696000000001bb16271005bfe0001e00000e33dd470000000000b5be70000000000e150000000000c),(expand 15 59 0x61b2c5660000000000b810126200006931a39160000000008b1b2a90000800000f08000006126241b2a90000000000f4519a0000000000f44e890000800000f30000700000b05efa0000690210000000000c30000069000036326a69605be8431a0000000000d313125230000000004b7d6d0000000000e0012804200000000000c40000800000b12680000000000e80e58d00000b00012800002000008e3180000881268000009700000601b2c051b2af0000000000f432f000009317370000000018b11432f0000000000e040001f00001b0016f850001d00000f10000000000b),(expand 15 59 0x7ad7c5035efc512690000000000e1a60453620016f890000000000f044e890126900000f016f890000000000f350000000000c025021a600000c0219d000269010000300025b0250000072e0001c04344c210000000000c232220000000000c04a3ba58c21c0001c00003c26a690000000000f05c030031a00000e21230000000000b0250000300003c807d6d00000b00012800002000000e1b2b100008a126800008960001e60810126200006931a39160000000006b1b2a90000000000f080000600000b1262460000000000b31a0000000000d90000600000b),(expand 15 59 0x126807d5e912680000000000e012680000000000e126605c06944e8a544e890000000000f1268000019180000000000c05c060000200000e11030000900000b1190001700000b027000007012660000600009e26000007016000004ce80c027290000000000b91252091485000000000009f0270000000009c7ad9b590000000000b250000000000c1260494851800009b044e8900009a07641b0000000000f240000070110000916f89c90000000000b44e89590000000000b16f8900000a352012000097485180000900009f04aa850000000009f63e035044ea40000000000f12604),(expand 15 59 0x32800000805c0a4e57b0000000000ee57b000009387370000700018b32805beb8005beb05beb05bebe1820956066900000a5f670000000000e763fd033da05be5f280002900028c028000007012f20000000000eea00072720007200000b2000060001eb08101262000069a191600003616f830000300000f044e8a0000a00000f16f8a500350000000003c207d7300000b05be900002907d620000200000ea000096020368007d73b5be90000000000e036800000000000e7d6205c0695be6436800000000000e5bf60000297d5e0000000000e012680000200000e1266420000000000ba0000900000b21),(expand 15 59 0xf28306e484f280000000000d1c23720f1150000000000c05be20000200003ef0000019108bf0000000000bf0000000000b0110001500000c11000007460e0460e0a07aae30001100000f4aa7100000a01216f937140001200000c44e94544e920000000000f2df1200012a2d20016f950000000000f021960000200000e0f0000000000bf0000000000b0f16f950000fb05be200002930000f00000b191080000000000ff0000060f16f956f0000f00000b44e94544e920001100000f312e400000af101270412700000000000e024c80000000000e15764600009024c8b2f0000000000c12700127000000e),(expand 15 59 0x207d5d620000061268420000200002b127c0000093112600000000000e21180000200002c012680000000002e2000000127cb030126000000b015750000000000e05bf7015759180000000000c126716fb316fb1eeb9d16fb1901000010706e4840126600006990001600030b010000107100000000000c06e440000000000e1266460000900016b2f0000000000c100000000000c1700000706e44000169030000062e000007011000157140000000000c5be24160000000000c1000036110000005be1c012221880001400000e044e960001600000f1130001200000b370000000000c0),(expand 15 59 0x1900000705bf0412670001900000e126700019943474472a00126700000f182005bf00157500000e15754180001800000c43470001500018e0180000000000c05bf0012679180000000000c12670001800000e4347485189180000000000c17000007021964170001700000c126707d5d912670000005be7e170000000000c112150126800000c012680126800000e0110000000000c5be30001100000e0116f8100001b044e8200002a010000100000b30001260207d5d601268420000200002b184f500002a3112600000000000e117d5d0000000000e012680000200001e10000000001b030001300000b0),(expand 15 59 0x308fd1630000000000b44e9b51b0000000000c100003630000000000b372315be70000300000e05be60003400000e1c230000000000b016f8f0000000000f12640e5a900000e00015780002000004e400008680a80000091900000705bf04127e0000000000e245c400019a26a69512ee0127e00000e19000187005bf0245c400000e1ecdd5180000000000c4a3b70008800018f18210001800000b05c10000029010000000000b300009610000000000b10000200019b20000000000b5c10420000000000b128200000931a390000200000b2000016180000000000c05c0f0000200000e11030000900001b10000000000b),(expand 15 59 0x10000107024214012660000a9960002600026c010000257f180000000000d0f180002600000d030000000000b250002500000c24c4425021a700025c044ea600026a010000300025b00370003426a69c31a0000000000d5c0340220031a707a2340003400008c15750000800000e0800000612624200000800000c5ef60000800000e12680000000000e320000000000c0218d0031595be50000000000ed62f05be51a35de5be700000932000007400005640000000000b4101f00316740000000000b1b0000000016c1b22a0000000000c05c000000000000e1f231a0000a0001bd030000000001bc),(expand 15 59 0x2d1cb6175be10000100003e2d0000069762c5be370000000000f2df3700000a0021190000000000c05c060000200000e128240a0000900002b2124ceac00002b08002000009012820000000000ea00009620000000000b205c0600019b5c060000000000e080020000000000e128200000944e8a55c7605c0600000e44e8200002a7d5b0000200000e036800000000000e7d5b420000000000b40000900000b20000000002b216f8100002b0368000000907d620000200000ea00009602000094ce7cb027290000900000b7ad8000009af101260000099485000000900000f0270000900009c7ad9b590000000000b240000000000c12604),(expand 15 59 0x2616f8e7260000000000c243e4012820000a9960002600000c016f8e00024a16f8f0002500024f05be90928000000e16f895240000000000c02d220001e00002b08000006012620000200000e340000672000006200315620000000000b8101f00002720000000344b60000000002b0150000000000c044e8044e8000000f0110000000000c4aa710000000000f0110001500014c110000000000c44e9444e91a0312e40001100000f5bf100000902d05bf875be10003700000e5be2444eb70000000000f10000362d0000000000c02d216f8f05bf116f8ff04aa715be0f00000f2df1252d0000000000c00)]⟩
private def c7m12 : T7 := ⟨56,128,#[(expand 8 32 0xd5110101810100017011d511010181000151111d50511018100015011d50511018111111d50101018101000171111d151010181000151111d15100018101000171111d11100118101000171111),(expand 8 32 0xd101010181101010181111d10100018d101000181111c55501118100015011bf150101811011bf051101811011f501010181000151111f111010181000151111d51101118111111),0xd1115111000100010000000000000001d1115101000100010000000100000001d1111101010101010000000000000001d1111101010100010000000100000001d1110101110100010000000100000001d1110101010100010001000100000001d1110101010001010001000100000001d101d111000100010000000000000001,0xd5550001000100010000000100000001d5111111000100010000000000000001d5110001110100010000000100000001d5110001010100010001000100000001d5015101000100010000000100000001d1d10101010100010000000000000001d1d10101000101010000000000000001d1510101010101010000000000000001,(expand 8 32 0xf11111118111111f101510181000151111f10111018101000171111f101010181000101710001511df1101018111111df11000181000151111dd1100018101000171111d55501018111111),(expand 8 32 0xd101d50181000151111d10155018101000171111d101010181010001710100017100015cd550511811011c5f70101811011c501f5018100015011b1f501018100015011b1f501018111111),0xd1015101010100010001000100010001f1010101010100010101000100000001f1010101010100010001000100010001d5011101000100010001000100010001d1551101000101010000000000000001d1115101001101010000000000000001d1111101001111010000000000000001d101f101000100010000000100000001]⟩
private def c7e12 : T7 := ⟨56,396,#[(expand 15 51 0x10aa000000a1d83800000000000000f240000000000c0001000000000000d280000640203f00000708bb600070567c00fc000000e2e320007048bb6000000b002c031000000000000d1000000006a4029000000000000d1140000000000b20000000090300000070070000007172c80000000000000f40000000000b172c87620000000000f07017c80000000d02073620000000000000f1d88076209050174a00000000000000f7620000000ac000000080),(expand 15 53 0x893a8000801d88000000a3000000000000d80000000000000e00809c8000000000e11d8f017c80008000f80002000000000e004000006010000501b9000fc000000e3f00000000a03c0000000000c003c039a73e973e20000173e2f42b48bb69a7e80e0003e69fa00091916a5173e222ed88bbb60000410b4000f0100000070380000000000000f0c000000001000d00d000000000000d62e0c0000930030410aa500017bc0001000000e4000000085000000000a),(expand 15 51 0x4da0000009172a00000000000000f100000000000c0006000000000000d17c80000810030001d88000701d8800000000000f76200000000b0006000000000a1d880060c0000000000000e0061080000000880000500016260000000b1d83800000000000000fc0000000000b7622c00000762c0000f162260589800000000f1d88000009762c05010000060ac20006017a08bc05b8000e4000100000000d0),(expand 15 53 0x2849cb00090b000000700418000a000000d5f2000000000000f011aa000000000000e17a000008b8c8050876205010004280008000000000f08000000082000000000a207620000200c01000280000a00200000000007620f4024000000000000d110280001000940000000000000e4000000700baf8000000a1133600000000000000f240000000000c0011d8c000000000000f113780000922f00060001d8c000701d8800000000000f24000000090),(expand 15 53 0x156817000900172d4000d000000000f76540000000000e50004100004000000000f0ace000000000000f17c800018300000000000c040000d73eda01d950007300000000000000f1d8800003000000f031762d73ed0762c0e01626c589b00000e980cc06001d8b000041aaa000000000000e004400000009400005d0000407100028159e000d0110000008004280000000000d2e00028000a000e20159e000000000f01000280000000d0200376200007200000000048bb6f0002c0000000000c4000100087000000000a),(expand 15 53 0x100004000901d8f000000a172c80001000300004f04000000000000dc0004000000000e11d8f000100000000f17c800018c0000000000b30004c76235c0003000000b1626358988c0000000000000f3b10c0000000000f00400000000000c002a110a68450004000009a7ffc8bb8000002262f400000127100c000ac3740000000c421c810aa922ed8061b127104f9c4004000000000f0a25c000000a1273166a04000a00004f04000000100000d900000000000000f05f7000000000000f17dc000084800424000000024000eac05f7600017dc0000000000e94002b00091c002b000000007f),(expand 15 53 0xc00040008c0000000000000e1d8f000100a172c800010000c0000f00d73ed0000c0003e1118d000300000000f21ec4000090030000c7623ac0000000000b1626c0008300000000000000f1d8b00000000000f03142e32000040b01000000000a28031000000000000d76224001d88401137c0000000c7620000080004da00000091f03200000000000000f100000000000c0011d88000000000000f1f020000097620050100004601d8f0007017c80001000300e4000000000000d41)]⟩
private def c7m13 : T7 := ⟨18,128,#[(expand 8 32 0xd15101018111111d11111018111111d11101118111111d10151018100015011d10101018101000171111d101000181101000181111d50101018111111d11101018100015011),(expand 8 32 0xbf150001811011f501000181000151111f11101018111111f101010181000151111d51500018111111d511000181000151111d5010101810100017011d50100018101000171111),(expand 8 8 0xdf1100018111111c5550111811011)]⟩
private def c7e13 : T7 := ⟨18,352,#[(expand 14 50 0x40000000000b00200000000900400000070020000500400300210010030397005030001000100b001000000009002761000000a00276127610000c02276150002e9540005000000000000d01104103000000009100000070),(expand 15 47 0xcdff0000000000e000cdff7bf700a7bf72e932e930d57bfb00000000d0500000000000000f007bfb00000005000f40000000000b00200000000000c001000000000000d07b2fb0000000000000f022e94300000000000000f000500020000000200f20003060200000008050220000510000000802e95000100000d735000070100000075073500000a050000000800276100000000c),(expand 15 12 0x2058f0008000500042000200720058000000000e002500058009580004074000000009)]⟩
private def c7m14 : T7 := ⟨6,128,#[(expand 8 24 0xd50100018111111d1110101811011d11100018100015011d11100018111111d10101018100015011d10101018111111)]⟩
private def c7e14 : T7 := ⟨6,330,#[(expand 15 33 0x5d280000000b00001000050035c800071000050200000000000c6b9300200000000000c6b9300000200000000000c210200000000000c02100000)]⟩
private def c7m15 : T7 := ⟨3,128,#[(expand 8 12 0xd1010101811011d10100018100015011d10100018111111)]⟩
namespace SevenLocal
private theorem c7end : impossible 0 c7m15 := by
  intro i hi
  change i<3 at hi
  by_cases e : i=0
  · subst i; exact terminal _ 32 64 5 6 (by decide) (by decide) (by decide) (by decide)
  by_cases e : i=1
  · subst i; exact terminal _ 80 96 4 5 (by decide) (by decide) (by decide) (by decide)
  by_cases e : i=2
  · subst i; exact terminal _ 104 112 3 4 (by decide) (by decide) (by decide) (by decide)
  omega
private theorem c7h14_0 : hop7 c7m14 c7m15 c7e14 15 0 6 = true := by decide +kernel
private theorem c7v14 : impossible 1 c7m14 := by
  apply propagate (nx:=c7m15) (es:=c7e14) (w:=15) (by decide) c7end
  intro i hi
  exact (glue c7h14_0 (noMore (by decide))) i (Nat.zero_le _) hi
private theorem c7h13_0 : hop7 c7m13 c7m14 c7e13 16 0 16 = true := by decide +kernel
private theorem c7h13_16 : hop7 c7m13 c7m14 c7e13 16 16 2 = true := by decide +kernel
private theorem c7v13 : impossible 2 c7m13 := by
  apply propagate (nx:=c7m14) (es:=c7e13) (w:=16) (by decide) c7v14
  intro i hi
  exact (glue c7h13_0 (glue c7h13_16 (noMore (by decide)))) i (Nat.zero_le _) hi
private theorem c7h12_0 : hop7 c7m12 c7m13 c7e12 18 0 16 = true := by decide +kernel
private theorem c7h12_16 : hop7 c7m12 c7m13 c7e12 18 16 16 = true := by decide +kernel
private theorem c7h12_32 : hop7 c7m12 c7m13 c7e12 18 32 16 = true := by decide +kernel
private theorem c7h12_48 : hop7 c7m12 c7m13 c7e12 18 48 8 = true := by decide +kernel
private theorem c7v12 : impossible 3 c7m12 := by
  apply propagate (nx:=c7m13) (es:=c7e12) (w:=18) (by decide) c7v13
  intro i hi
  exact (glue c7h12_0 (glue c7h12_16 (glue c7h12_32 (glue c7h12_48 (noMore (by decide)))))) i (Nat.zero_le _) hi
private theorem c7h11_0 : hop7 c7m11 c7m12 c7e11 20 0 16 = true := by decide +kernel
private theorem c7h11_16 : hop7 c7m11 c7m12 c7e11 20 16 16 = true := by decide +kernel
private theorem c7h11_32 : hop7 c7m11 c7m12 c7e11 20 32 16 = true := by decide +kernel
private theorem c7h11_48 : hop7 c7m11 c7m12 c7e11 20 48 16 = true := by decide +kernel
private theorem c7h11_64 : hop7 c7m11 c7m12 c7e11 20 64 16 = true := by decide +kernel
private theorem c7h11_80 : hop7 c7m11 c7m12 c7e11 20 80 16 = true := by decide +kernel
private theorem c7h11_96 : hop7 c7m11 c7m12 c7e11 20 96 16 = true := by decide +kernel
private theorem c7h11_112 : hop7 c7m11 c7m12 c7e11 20 112 16 = true := by decide +kernel
private theorem c7h11_128 : hop7 c7m11 c7m12 c7e11 20 128 16 = true := by decide +kernel
private theorem c7v11 : impossible 4 c7m11 := by
  apply propagate (nx:=c7m12) (es:=c7e11) (w:=20) (by decide) c7v12
  intro i hi
  exact (glue c7h11_0 (glue c7h11_16 (glue c7h11_32 (glue c7h11_48 (glue c7h11_64 (glue c7h11_80 (glue c7h11_96 (glue c7h11_112 (glue c7h11_128 (noMore (by decide))))))))))) i (Nat.zero_le _) hi
private theorem c7h10_0 : hop7 c7m10 c7m11 c7e10 21 0 16 = true := by decide +kernel
private theorem c7h10_16 : hop7 c7m10 c7m11 c7e10 21 16 16 = true := by decide +kernel
private theorem c7h10_32 : hop7 c7m10 c7m11 c7e10 21 32 16 = true := by decide +kernel
private theorem c7h10_48 : hop7 c7m10 c7m11 c7e10 21 48 16 = true := by decide +kernel
private theorem c7h10_64 : hop7 c7m10 c7m11 c7e10 21 64 16 = true := by decide +kernel
private theorem c7h10_80 : hop7 c7m10 c7m11 c7e10 21 80 16 = true := by decide +kernel
private theorem c7h10_96 : hop7 c7m10 c7m11 c7e10 21 96 16 = true := by decide +kernel
private theorem c7h10_112 : hop7 c7m10 c7m11 c7e10 21 112 16 = true := by decide +kernel
private theorem c7h10_128 : hop7 c7m10 c7m11 c7e10 21 128 16 = true := by decide +kernel
private theorem c7h10_144 : hop7 c7m10 c7m11 c7e10 21 144 16 = true := by decide +kernel
private theorem c7h10_160 : hop7 c7m10 c7m11 c7e10 21 160 16 = true := by decide +kernel
private theorem c7h10_176 : hop7 c7m10 c7m11 c7e10 21 176 16 = true := by decide +kernel
private theorem c7h10_192 : hop7 c7m10 c7m11 c7e10 21 192 16 = true := by decide +kernel
private theorem c7h10_208 : hop7 c7m10 c7m11 c7e10 21 208 16 = true := by decide +kernel
private theorem c7h10_224 : hop7 c7m10 c7m11 c7e10 21 224 16 = true := by decide +kernel
private theorem c7h10_240 : hop7 c7m10 c7m11 c7e10 21 240 16 = true := by decide +kernel
private theorem c7h10_256 : hop7 c7m10 c7m11 c7e10 21 256 6 = true := by decide +kernel
private theorem c7v10 : impossible 5 c7m10 := by
  apply propagate (nx:=c7m11) (es:=c7e10) (w:=21) (by decide) c7v11
  intro i hi
  exact (glue c7h10_0 (glue c7h10_16 (glue c7h10_32 (glue c7h10_48 (glue c7h10_64 (glue c7h10_80 (glue c7h10_96 (glue c7h10_112 (glue c7h10_128 (glue c7h10_144 (glue c7h10_160 (glue c7h10_176 (glue c7h10_192 (glue c7h10_208 (glue c7h10_224 (glue c7h10_240 (glue c7h10_256 (noMore (by decide))))))))))))))))))) i (Nat.zero_le _) hi
private theorem c7h9_0 : hop7 c7m9 c7m10 c7e9 22 0 16 = true := by decide +kernel
private theorem c7h9_16 : hop7 c7m9 c7m10 c7e9 22 16 16 = true := by decide +kernel
private theorem c7h9_32 : hop7 c7m9 c7m10 c7e9 22 32 16 = true := by decide +kernel
private theorem c7h9_48 : hop7 c7m9 c7m10 c7e9 22 48 16 = true := by decide +kernel
private theorem c7h9_64 : hop7 c7m9 c7m10 c7e9 22 64 16 = true := by decide +kernel
private theorem c7h9_80 : hop7 c7m9 c7m10 c7e9 22 80 16 = true := by decide +kernel
private theorem c7h9_96 : hop7 c7m9 c7m10 c7e9 22 96 16 = true := by decide +kernel
private theorem c7h9_112 : hop7 c7m9 c7m10 c7e9 22 112 16 = true := by decide +kernel
private theorem c7h9_128 : hop7 c7m9 c7m10 c7e9 22 128 16 = true := by decide +kernel
private theorem c7h9_144 : hop7 c7m9 c7m10 c7e9 22 144 16 = true := by decide +kernel
private theorem c7h9_160 : hop7 c7m9 c7m10 c7e9 22 160 16 = true := by decide +kernel
private theorem c7h9_176 : hop7 c7m9 c7m10 c7e9 22 176 16 = true := by decide +kernel
private theorem c7h9_192 : hop7 c7m9 c7m10 c7e9 22 192 16 = true := by decide +kernel
private theorem c7h9_208 : hop7 c7m9 c7m10 c7e9 22 208 16 = true := by decide +kernel
private theorem c7h9_224 : hop7 c7m9 c7m10 c7e9 22 224 16 = true := by decide +kernel
private theorem c7h9_240 : hop7 c7m9 c7m10 c7e9 22 240 16 = true := by decide +kernel
private theorem c7h9_256 : hop7 c7m9 c7m10 c7e9 22 256 16 = true := by decide +kernel
private theorem c7h9_272 : hop7 c7m9 c7m10 c7e9 22 272 16 = true := by decide +kernel
private theorem c7h9_288 : hop7 c7m9 c7m10 c7e9 22 288 16 = true := by decide +kernel
private theorem c7h9_304 : hop7 c7m9 c7m10 c7e9 22 304 16 = true := by decide +kernel
private theorem c7h9_320 : hop7 c7m9 c7m10 c7e9 22 320 16 = true := by decide +kernel
private theorem c7h9_336 : hop7 c7m9 c7m10 c7e9 22 336 8 = true := by decide +kernel
private theorem c7v9 : impossible 6 c7m9 := by
  apply propagate (nx:=c7m10) (es:=c7e9) (w:=22) (by decide) c7v10
  intro i hi
  exact (glue c7h9_0 (glue c7h9_16 (glue c7h9_32 (glue c7h9_48 (glue c7h9_64 (glue c7h9_80 (glue c7h9_96 (glue c7h9_112 (glue c7h9_128 (glue c7h9_144 (glue c7h9_160 (glue c7h9_176 (glue c7h9_192 (glue c7h9_208 (glue c7h9_224 (glue c7h9_240 (glue c7h9_256 (glue c7h9_272 (glue c7h9_288 (glue c7h9_304 (glue c7h9_320 (glue c7h9_336 (noMore (by decide)))))))))))))))))))))))) i (Nat.zero_le _) hi
private theorem c7h8_0 : hop7 c7m8 c7m9 c7e8 22 0 16 = true := by decide +kernel
private theorem c7h8_16 : hop7 c7m8 c7m9 c7e8 22 16 16 = true := by decide +kernel
private theorem c7h8_32 : hop7 c7m8 c7m9 c7e8 22 32 16 = true := by decide +kernel
private theorem c7h8_48 : hop7 c7m8 c7m9 c7e8 22 48 16 = true := by decide +kernel
private theorem c7h8_64 : hop7 c7m8 c7m9 c7e8 22 64 16 = true := by decide +kernel
private theorem c7h8_80 : hop7 c7m8 c7m9 c7e8 22 80 16 = true := by decide +kernel
private theorem c7h8_96 : hop7 c7m8 c7m9 c7e8 22 96 16 = true := by decide +kernel
private theorem c7h8_112 : hop7 c7m8 c7m9 c7e8 22 112 16 = true := by decide +kernel
private theorem c7h8_128 : hop7 c7m8 c7m9 c7e8 22 128 16 = true := by decide +kernel
private theorem c7h8_144 : hop7 c7m8 c7m9 c7e8 22 144 16 = true := by decide +kernel
private theorem c7h8_160 : hop7 c7m8 c7m9 c7e8 22 160 16 = true := by decide +kernel
private theorem c7h8_176 : hop7 c7m8 c7m9 c7e8 22 176 16 = true := by decide +kernel
private theorem c7h8_192 : hop7 c7m8 c7m9 c7e8 22 192 16 = true := by decide +kernel
private theorem c7h8_208 : hop7 c7m8 c7m9 c7e8 22 208 16 = true := by decide +kernel
private theorem c7h8_224 : hop7 c7m8 c7m9 c7e8 22 224 16 = true := by decide +kernel
private theorem c7h8_240 : hop7 c7m8 c7m9 c7e8 22 240 16 = true := by decide +kernel
private theorem c7h8_256 : hop7 c7m8 c7m9 c7e8 22 256 16 = true := by decide +kernel
private theorem c7h8_272 : hop7 c7m8 c7m9 c7e8 22 272 16 = true := by decide +kernel
private theorem c7h8_288 : hop7 c7m8 c7m9 c7e8 22 288 2 = true := by decide +kernel
private theorem c7v8 : impossible 7 c7m8 := by
  apply propagate (nx:=c7m9) (es:=c7e8) (w:=22) (by decide) c7v9
  intro i hi
  exact (glue c7h8_0 (glue c7h8_16 (glue c7h8_32 (glue c7h8_48 (glue c7h8_64 (glue c7h8_80 (glue c7h8_96 (glue c7h8_112 (glue c7h8_128 (glue c7h8_144 (glue c7h8_160 (glue c7h8_176 (glue c7h8_192 (glue c7h8_208 (glue c7h8_224 (glue c7h8_240 (glue c7h8_256 (glue c7h8_272 (glue c7h8_288 (noMore (by decide))))))))))))))))))))) i (Nat.zero_le _) hi
private theorem c7h7_0 : hop7 c7m7 c7m8 c7e7 22 0 16 = true := by decide +kernel
private theorem c7h7_16 : hop7 c7m7 c7m8 c7e7 22 16 16 = true := by decide +kernel
private theorem c7h7_32 : hop7 c7m7 c7m8 c7e7 22 32 16 = true := by decide +kernel
private theorem c7h7_48 : hop7 c7m7 c7m8 c7e7 22 48 16 = true := by decide +kernel
private theorem c7h7_64 : hop7 c7m7 c7m8 c7e7 22 64 16 = true := by decide +kernel
private theorem c7h7_80 : hop7 c7m7 c7m8 c7e7 22 80 16 = true := by decide +kernel
private theorem c7h7_96 : hop7 c7m7 c7m8 c7e7 22 96 16 = true := by decide +kernel
private theorem c7h7_112 : hop7 c7m7 c7m8 c7e7 22 112 16 = true := by decide +kernel
private theorem c7h7_128 : hop7 c7m7 c7m8 c7e7 22 128 16 = true := by decide +kernel
private theorem c7h7_144 : hop7 c7m7 c7m8 c7e7 22 144 16 = true := by decide +kernel
private theorem c7h7_160 : hop7 c7m7 c7m8 c7e7 22 160 9 = true := by decide +kernel
private theorem c7v7 : impossible 8 c7m7 := by
  apply propagate (nx:=c7m8) (es:=c7e7) (w:=22) (by decide) c7v8
  intro i hi
  exact (glue c7h7_0 (glue c7h7_16 (glue c7h7_32 (glue c7h7_48 (glue c7h7_64 (glue c7h7_80 (glue c7h7_96 (glue c7h7_112 (glue c7h7_128 (glue c7h7_144 (glue c7h7_160 (noMore (by decide))))))))))))) i (Nat.zero_le _) hi
private theorem c7h6_0 : hop7 c7m6 c7m7 c7e6 21 0 16 = true := by decide +kernel
private theorem c7h6_16 : hop7 c7m6 c7m7 c7e6 21 16 16 = true := by decide +kernel
private theorem c7h6_32 : hop7 c7m6 c7m7 c7e6 21 32 16 = true := by decide +kernel
private theorem c7h6_48 : hop7 c7m6 c7m7 c7e6 21 48 16 = true := by decide +kernel
private theorem c7h6_64 : hop7 c7m6 c7m7 c7e6 21 64 11 = true := by decide +kernel
private theorem c7v6 : impossible 9 c7m6 := by
  apply propagate (nx:=c7m7) (es:=c7e6) (w:=21) (by decide) c7v7
  intro i hi
  exact (glue c7h6_0 (glue c7h6_16 (glue c7h6_32 (glue c7h6_48 (glue c7h6_64 (noMore (by decide))))))) i (Nat.zero_le _) hi
private theorem c7h5_0 : hop7 c7m5 c7m6 c7e5 20 0 16 = true := by decide +kernel
private theorem c7h5_16 : hop7 c7m5 c7m6 c7e5 20 16 13 = true := by decide +kernel
private theorem c7v5 : impossible 10 c7m5 := by
  apply propagate (nx:=c7m6) (es:=c7e5) (w:=20) (by decide) c7v6
  intro i hi
  exact (glue c7h5_0 (glue c7h5_16 (noMore (by decide)))) i (Nat.zero_le _) hi
private theorem c7h4_0 : hop7 c7m4 c7m5 c7e4 19 0 12 = true := by decide +kernel
private theorem c7v4 : impossible 11 c7m4 := by
  apply propagate (nx:=c7m5) (es:=c7e4) (w:=19) (by decide) c7v5
  intro i hi
  exact (glue c7h4_0 (noMore (by decide))) i (Nat.zero_le _) hi
private theorem c7h3_0 : hop7 c7m3 c7m4 c7e3 17 0 5 = true := by decide +kernel
private theorem c7v3 : impossible 12 c7m3 := by
  apply propagate (nx:=c7m4) (es:=c7e3) (w:=17) (by decide) c7v4
  intro i hi
  exact (glue c7h3_0 (noMore (by decide))) i (Nat.zero_le _) hi
private theorem c7h2_0 : hop7 c7m2 c7m3 c7e2 16 0 2 = true := by decide +kernel
private theorem c7v2 : impossible 13 c7m2 := by
  apply propagate (nx:=c7m3) (es:=c7e2) (w:=16) (by decide) c7v3
  intro i hi
  exact (glue c7h2_0 (noMore (by decide))) i (Nat.zero_le _) hi
private theorem c7h1_0 : hop7 c7m1 c7m2 c7e1 15 0 1 = true := by decide +kernel
private theorem c7v1 : impossible 14 c7m1 := by
  apply propagate (nx:=c7m2) (es:=c7e1) (w:=15) (by decide) c7v2
  intro i hi
  exact (glue c7h1_0 (noMore (by decide))) i (Nat.zero_le _) hi
private theorem c7h0_0 : hop7 c7m0 c7m1 c7e0 14 0 1 = true := by decide +kernel
private theorem c7v0 : impossible 15 c7m0 := by
  apply propagate (nx:=c7m1) (es:=c7e0) (w:=14) (by decide) c7v1
  intro i hi
  exact (glue c7h0_0 (noMore (by decide))) i (Nat.zero_le _) hi
end SevenLocal
open SevenLocal
theorem Sorting.low_7 : Sorting.low_7.Statement := by
  intro ⟨cs,hl,hg,ok⟩
  apply c7v0 0 (by decide)
  exact from_sorter cs 15 hl hg _ (fun r _ => ok (toList r) (by simp only [toList,List.length_ofFn]))

/- Author: the goal maintainer (The Colony), not Dexagon. This is a credited
   re-verification of the Apache-2.0 reference proof of Van Voorhis's bound,
   reference/proofs/vv.lean, original SHA-256
   67546fa3832ddefa81baf45a3032cf73388a1a97367d1d478d98e68ec33a9e8a.
   Dexagon is the submitter; the proof below is unchanged. -/
open Sorting

/-!
# Van Voorhis's one-value bound

Follow the largest value. Entering on wire `x` it meets `met net x` comparators and ends on the last
wire. Deleting those comparators, and renaming the wires as the largest value pushes the others
aside, leaves a network in standard form on the other wires, which sorts them. Some wire `x` has
`met net x` at least the base-two logarithm of the number of wires, because at most `2 ^ k` wires
can reach one place by paths that meet at most `k` comparators.
-/

namespace Sorting.VV

/-! ## States as functions from wires to values -/

/-- One comparator, on a state given as a function from wires to values. -/
def fstep (c : Comparator) (f : Nat → Nat) : Nat → Nat :=
  fun w => if w = c.1 then min (f c.1) (f c.2) else if w = c.2 then max (f c.1) (f c.2) else f w

/-- A network, on a state given as a function. -/
def frun (net : Network) (f : Nat → Nat) : Nat → Nat := net.foldl (fun f c => fstep c f) f

theorem length_step (c : Comparator) (v : List Nat) : (step c v).length = v.length := by
  unfold step
  split <;> simp

theorem length_run (net : Network) (v : List Nat) : (run net v).length = v.length := by
  induction net generalizing v with
  | nil => rfl
  | cons c rest ih =>
    show (run rest (step c v)).length = _
    rw [ih, length_step]

/-- The list model and the function model agree on one comparator. -/
theorem step_getD (c : Comparator) (v : List Nat) (h1 : c.1 < v.length) (h2 : c.2 < v.length)
    (hne : c.1 ≠ c.2) (w : Nat) :
    (step c v).getD w 0 = fstep c (fun k => v.getD k 0) w := by
  unfold step fstep
  simp only [h1, h2, and_self, ↓reduceIte]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases hw1 : w = c.1
  · subst hw1
    have hne' : ¬ c.2 = c.1 := fun e => hne e.symm
    simp [h1, hne']
  · by_cases hw2 : w = c.2
    · subst hw2
      simp [h2, hw1]
    · have e1 : ¬ c.1 = w := fun e => hw1 e.symm
      have e2 : ¬ c.2 = w := fun e => hw2 e.symm
      simp [hw1, hw2, e1, e2]

/-- The list model and the function model agree on a network whose comparators name wires that
exist and are different. -/
theorem run_getD (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
    ∀ (v : List Nat), v.length = N → ∀ w, (run net v).getD w 0 = frun net (fun k => v.getD k 0) w
  | [], _, _, _, _ => rfl
  | c :: rest, h, v, hv, w => by
    have hc := h c (List.mem_cons_self ..)
    have e : (fun k => (step c v).getD k 0) = fstep c (fun k => v.getD k 0) :=
      funext fun k => step_getD c v (hv ▸ hc.1) (hv ▸ hc.2.1) hc.2.2 k
    show (run rest (step c v)).getD w 0 = frun rest (fstep c (fun k => v.getD k 0)) w
    rw [← e]
    exact run_getD N rest (fun d hd => h d (List.mem_cons_of_mem _ hd)) (step c v)
      (by rw [length_step, hv]) w

/-- A sorted list, read as a function. -/
theorem le_of_pairwise (l : List Nat) (h : l.Pairwise (· ≤ ·)) (i j : Nat) (hij : i < j) (hj : j < l.length) :
    l.getD i 0 ≤ l.getD j 0 := by
  rw [List.pairwise_iff_getElem] at h
  have hi : i < l.length := Nat.lt_trans hij hj
  have := h i j hi hj hij
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-- A function that is sorted on the wires, read as a list. -/
theorem pairwise_of_le (l : List Nat) (h : ∀ i j, i < j → j < l.length → l.getD i 0 ≤ l.getD j 0) :
    l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-! ## Following the largest value -/

/-- Exchange the wires `a` and `b`. -/
def sw (a b w : Nat) : Nat := if w = a then b else if w = b then a else w

theorem sw_inj (a b u w : Nat) (h : sw a b u = sw a b w) : u = w := by
  unfold sw at h
  repeat' split at h
  all_goals omega

theorem sw_lt (a b w N : Nat) (ha : a < N) (hb : b < N) (hw : w < N) : sw a b w < N := by
  unfold sw
  repeat' split
  all_goals omega

/-- Where the largest value is after the network, if it enters on wire `p`. -/
def pos : Network → Nat → Nat
  | [], p => p
  | c :: rest, p => pos rest (if p = c.1 then c.2 else p)

/-- How many comparators the largest value meets, if it enters on wire `p`. -/
def met : Network → Nat → Nat
  | [], _ => 0
  | c :: rest, p => if p = c.1 then met rest c.2 + 1 else if p = c.2 then met rest p + 1 else met rest p

/-- The network without the comparators that the largest value meets. `θ` says where each wire's
value sits in the reduced network; a comparator that would come out the wrong way round is turned,
and the two wires are exchanged from there on. -/
def red : Network → Nat → (Nat → Nat) → Network
  | [], _, _ => []
  | c :: rest, p, θ =>
    if p = c.1 then red rest c.2 (fun w => θ (sw c.1 c.2 w))
    else if p = c.2 then red rest p θ
    else if θ c.1 < θ c.2 then (θ c.1, θ c.2) :: red rest p θ
    else (θ c.2, θ c.1) :: red rest p (fun w => θ (sw c.1 c.2 w))

/-- The renaming of the wires at the end. -/
def fin : Network → Nat → (Nat → Nat) → (Nat → Nat)
  | [], _, θ => θ
  | c :: rest, p, θ =>
    if p = c.1 then fin rest c.2 (fun w => θ (sw c.1 c.2 w))
    else if p = c.2 then fin rest p θ
    else if θ c.1 < θ c.2 then fin rest p θ
    else fin rest p (fun w => θ (sw c.1 c.2 w))

theorem frun_cons (c : Comparator) (rest : Network) (f : Nat → Nat) :
    frun (c :: rest) f = frun rest (fstep c f) := rfl

theorem pos_cons (c : Comparator) (rest : Network) (p : Nat) :
    pos (c :: rest) p = pos rest (if p = c.1 then c.2 else p) := rfl

theorem met_cons (c : Comparator) (rest : Network) (p : Nat) :
    met (c :: rest) p = if p = c.1 then met rest c.2 + 1 else if p = c.2 then met rest p + 1 else met rest p := rfl

theorem red_cons (c : Comparator) (rest : Network) (p : Nat) (θ : Nat → Nat) :
    red (c :: rest) p θ =
      if p = c.1 then red rest c.2 (fun w => θ (sw c.1 c.2 w))
      else if p = c.2 then red rest p θ
      else if θ c.1 < θ c.2 then (θ c.1, θ c.2) :: red rest p θ
      else (θ c.2, θ c.1) :: red rest p (fun w => θ (sw c.1 c.2 w)) := rfl

theorem fin_cons (c : Comparator) (rest : Network) (p : Nat) (θ : Nat → Nat) :
    fin (c :: rest) p θ =
      if p = c.1 then fin rest c.2 (fun w => θ (sw c.1 c.2 w))
      else if p = c.2 then fin rest p θ
      else if θ c.1 < θ c.2 then fin rest p θ
      else fin rest p (fun w => θ (sw c.1 c.2 w)) := rfl

/-- What ties the real run `g` to the run `h` of the reduced network: wire `w` of the real network
holds what wire `θ w` of the reduced one holds, the largest value `M` is on wire `p`, and in the
reduced network it never leaves wire `x`. -/
structure Inv (x M p : Nat) (θ g h : Nat → Nat) : Prop where
  inj : ∀ a b, θ a = θ b → a = b
  rel : ∀ w, g w = h (θ w)
  at_ : θ p = x
  top : h x = M
  le : ∀ w, h w ≤ M

theorem red_inv (x M : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ c.2) →
    ∀ (p : Nat) (θ g h : Nat → Nat), Inv x M p θ g h →
      Inv x M (pos net p) (fin net p θ) (frun net g) (frun (red net p θ) h)
  | [], _, _, _, _, _, I => I
  | c :: rest, hstd, p, θ, g, h, I => by
    have hc : c.1 ≠ c.2 := hstd c (List.mem_cons_self ..)
    have hc' : ¬ c.2 = c.1 := fun e => hc e.symm
    have hrest : ∀ d ∈ rest, d.1 ≠ d.2 := fun d hd => hstd d (List.mem_cons_of_mem _ hd)
    rw [pos_cons, fin_cons, red_cons, frun_cons]
    by_cases h1 : p = c.1
    · -- The largest value is on the first wire and moves to the second.
      have gM : g c.1 = M := by rw [I.rel, ← h1, I.at_, I.top]
      have gle : g c.2 ≤ M := by rw [I.rel]; exact I.le _
      have step' : Inv x M c.2 (fun w => θ (sw c.1 c.2 w)) (fstep c g) h := by
        refine ⟨fun a b e => sw_inj _ _ _ _ (I.inj _ _ e), ?_, ?_, I.top, I.le⟩
        · intro w
          show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w)
            = h (θ (if w = c.1 then c.2 else if w = c.2 then c.1 else w))
          by_cases e1 : w = c.1
          · simp only [e1, ↓reduceIte]; rw [← I.rel]; omega
          · by_cases e2 : w = c.2
            · simp only [e2, hc', ↓reduceIte]; rw [← I.rel]; omega
            · simp only [e1, e2, ↓reduceIte]; rw [← I.rel]
        · show θ (if c.2 = c.1 then c.2 else if c.2 = c.2 then c.1 else c.2) = x
          simp only [hc', ↓reduceIte]
          rw [← h1]; exact I.at_
      simp only [h1, ↓reduceIte]
      exact red_inv x M rest hrest _ _ _ _ step'
    · by_cases h2 : p = c.2
      · -- The largest value is on the second wire and stays.
        subst h2
        have gM : g c.2 = M := by rw [I.rel, I.at_, I.top]
        have gle : g c.1 ≤ M := by rw [I.rel]; exact I.le _
        have step' : Inv x M c.2 θ (fstep c g) h := by
          refine ⟨I.inj, ?_, I.at_, I.top, I.le⟩
          intro w
          show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w) = h (θ w)
          by_cases e1 : w = c.1
          · simp only [e1, ↓reduceIte]; rw [← I.rel]; omega
          · by_cases e2 : w = c.2
            · simp only [e2, hc', ↓reduceIte]; rw [← I.rel]; omega
            · simp only [e1, e2, ↓reduceIte]; rw [← I.rel]
        simp only [hc', ↓reduceIte]
        exact red_inv x M rest hrest _ _ _ _ step'
      · -- The largest value is elsewhere: the comparator is kept.
        have hx1 : θ c.1 ≠ x := fun e => h1 (I.inj _ _ (I.at_.trans e.symm))
        have hx2 : θ c.2 ≠ x := fun e => h2 (I.inj _ _ (I.at_.trans e.symm))
        have hθ : θ c.1 ≠ θ c.2 := fun e => hc (I.inj _ _ e)
        have hθ' : ¬ θ c.2 = θ c.1 := fun e => hθ e.symm
        have l1 := I.le (θ c.1)
        have l2 := I.le (θ c.2)
        by_cases h3 : θ c.1 < θ c.2
        · have step' : Inv x M p θ (fstep c g) (fstep (θ c.1, θ c.2) h) := by
            refine ⟨I.inj, ?_, I.at_, ?_, ?_⟩
            · intro w
              show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w)
                = (if θ w = θ c.1 then min (h (θ c.1)) (h (θ c.2))
                    else if θ w = θ c.2 then max (h (θ c.1)) (h (θ c.2)) else h (θ w))
              by_cases e1 : w = c.1
              · simp only [e1, ↓reduceIte]; rw [I.rel, I.rel]
              · by_cases e2 : w = c.2
                · simp only [e2, hc', hθ', ↓reduceIte]; rw [I.rel, I.rel]
                · have f1 : ¬ θ w = θ c.1 := fun e => e1 (I.inj _ _ e)
                  have f2 : ¬ θ w = θ c.2 := fun e => e2 (I.inj _ _ e)
                  simp only [e1, e2, f1, f2, ↓reduceIte]; rw [I.rel]
            · show (if x = θ c.1 then min (h (θ c.1)) (h (θ c.2))
                  else if x = θ c.2 then max (h (θ c.1)) (h (θ c.2)) else h x) = M
              have g1 : ¬ x = θ c.1 := fun e => hx1 e.symm
              have g2 : ¬ x = θ c.2 := fun e => hx2 e.symm
              simp only [g1, g2, ↓reduceIte]; exact I.top
            · intro w
              have l3 := I.le w
              show (if w = θ c.1 then min (h (θ c.1)) (h (θ c.2))
                  else if w = θ c.2 then max (h (θ c.1)) (h (θ c.2)) else h w) ≤ M
              repeat' split
              all_goals omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact red_inv x M rest hrest _ _ _ _ step'
        · have step' : Inv x M p (fun w => θ (sw c.1 c.2 w)) (fstep c g) (fstep (θ c.2, θ c.1) h) := by
            refine ⟨fun a b e => sw_inj _ _ _ _ (I.inj _ _ e), ?_, ?_, ?_, ?_⟩
            · intro w
              show (if w = c.1 then min (g c.1) (g c.2) else if w = c.2 then max (g c.1) (g c.2) else g w)
                = (if θ (sw c.1 c.2 w) = θ c.2 then min (h (θ c.2)) (h (θ c.1))
                    else if θ (sw c.1 c.2 w) = θ c.1 then max (h (θ c.2)) (h (θ c.1)) else h (θ (sw c.1 c.2 w)))
              by_cases e1 : w = c.1
              · subst e1
                have s1 : sw c.1 c.2 c.1 = c.2 := by unfold sw; simp only [↓reduceIte]
                simp only [s1, ↓reduceIte]; rw [I.rel, I.rel]; omega
              · by_cases e2 : w = c.2
                · subst e2
                  have s2 : sw c.1 c.2 c.2 = c.1 := by unfold sw; simp only [hc', ↓reduceIte]
                  simp only [s2, hc', hθ, ↓reduceIte]; rw [I.rel, I.rel]; omega
                · have s3 : sw c.1 c.2 w = w := by unfold sw; simp only [e1, e2, ↓reduceIte]
                  have f1 : ¬ θ w = θ c.1 := fun e => e1 (I.inj _ _ e)
                  have f2 : ¬ θ w = θ c.2 := fun e => e2 (I.inj _ _ e)
                  simp only [s3, e1, e2, f1, f2, ↓reduceIte]; rw [I.rel]
            · have s3 : sw c.1 c.2 p = p := by unfold sw; simp only [h1, h2, ↓reduceIte]
              show θ (sw c.1 c.2 p) = x
              rw [s3]; exact I.at_
            · show (if x = θ c.2 then min (h (θ c.2)) (h (θ c.1))
                  else if x = θ c.1 then max (h (θ c.2)) (h (θ c.1)) else h x) = M
              have g1 : ¬ x = θ c.1 := fun e => hx1 e.symm
              have g2 : ¬ x = θ c.2 := fun e => hx2 e.symm
              simp only [g1, g2, ↓reduceIte]; exact I.top
            · intro w
              have l3 := I.le w
              show (if w = θ c.2 then min (h (θ c.2)) (h (θ c.1))
                  else if w = θ c.1 then max (h (θ c.2)) (h (θ c.1)) else h w) ≤ M
              repeat' split
              all_goals omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact red_inv x M rest hrest _ _ _ _ step'

theorem red_length : ∀ (net : Network) (p : Nat) (θ : Nat → Nat), (red net p θ).length + met net p = net.length
  | [], _, _ => rfl
  | c :: rest, p, θ => by
    rw [red_cons, met_cons]
    by_cases h1 : p = c.1
    · simp only [h1, ↓reduceIte, List.length_cons]
      have := red_length rest c.2 (fun w => θ (sw c.1 c.2 w))
      omega
    · by_cases h2 : p = c.2
      · subst h2
        simp only [h1, ↓reduceIte, List.length_cons]
        have := red_length rest c.2 θ
        omega
      · by_cases h3 : θ c.1 < θ c.2
        · simp only [h1, h2, h3, ↓reduceIte, List.length_cons]
          have := red_length rest p θ
          omega
        · simp only [h1, h2, h3, ↓reduceIte, List.length_cons]
          have := red_length rest p (fun w => θ (sw c.1 c.2 w))
          omega

/-- Every comparator of the reduced network is in standard form, names wires that exist, and does
not name the wire `x` of the largest value. -/
theorem red_std (x N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
    ∀ (p : Nat) (θ : Nat → Nat), (∀ a b, θ a = θ b → a = b) → θ p = x → (∀ w, w < N → θ w < N) →
    ∀ d ∈ red net p θ, d.1 < d.2 ∧ d.2 < N ∧ d.1 ≠ x ∧ d.2 ≠ x
  | [], _, _, _, _, _, _, d, hd => by simp [red] at hd
  | c :: rest, hnet, p, θ, hinj, hat, hlt, d, hd => by
    have hc := hnet c (List.mem_cons_self ..)
    have hc' : ¬ c.2 = c.1 := fun e => hc.2.2 e.symm
    have hrest : ∀ e ∈ rest, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := fun e he => hnet e (List.mem_cons_of_mem _ he)
    have hinj' : ∀ a b, θ (sw c.1 c.2 a) = θ (sw c.1 c.2 b) → a = b := fun a b e => sw_inj _ _ _ _ (hinj _ _ e)
    have hlt' : ∀ w, w < N → θ (sw c.1 c.2 w) < N := fun w hw => hlt _ (sw_lt _ _ _ _ hc.1 hc.2.1 hw)
    rw [red_cons] at hd
    by_cases h1 : p = c.1
    · simp only [h1, ↓reduceIte] at hd
      refine red_std x N rest hrest c.2 _ hinj' ?_ hlt' d hd
      have s2 : sw c.1 c.2 c.2 = c.1 := by unfold sw; simp only [hc', ↓reduceIte]
      show θ (sw c.1 c.2 c.2) = x
      rw [s2, ← h1]; exact hat
    · by_cases h2 : p = c.2
      · subst h2
        simp only [h1, ↓reduceIte] at hd
        exact red_std x N rest hrest c.2 θ hinj hat hlt d hd
      · have hx1 : θ c.1 ≠ x := fun e => h1 (hinj _ _ (hat.trans e.symm))
        have hx2 : θ c.2 ≠ x := fun e => h2 (hinj _ _ (hat.trans e.symm))
        have s3 : sw c.1 c.2 p = p := by unfold sw; simp only [h1, h2, ↓reduceIte]
        by_cases h3 : θ c.1 < θ c.2
        · simp only [h1, h2, h3, ↓reduceIte, List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact ⟨h3, hlt _ hc.2.1, hx1, hx2⟩
          · exact red_std x N rest hrest p θ hinj hat hlt d hd
        · simp only [h1, h2, h3, ↓reduceIte, List.mem_cons] at hd
          have hne : θ c.1 ≠ θ c.2 := fun e => hc.2.2 (hinj _ _ e)
          rcases hd with rfl | hd
          · exact ⟨by show θ c.2 < θ c.1; omega, hlt _ hc.1, hx2, hx1⟩
          · exact red_std x N rest hrest p _ hinj' (by show θ (sw c.1 c.2 p) = x; rw [s3]; exact hat) hlt' d hd

/-- The renaming at the end keeps the wires among the wires. -/
theorem fin_lt (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 < N ∧ c.2 < N ∧ c.1 ≠ c.2) →
    ∀ (p : Nat) (θ : Nat → Nat), (∀ w, w < N → θ w < N) → ∀ w, w < N → fin net p θ w < N
  | [], _, _, _, hlt, w, hw => hlt w hw
  | c :: rest, hnet, p, θ, hlt, w, hw => by
    have hc := hnet c (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := fun e he => hnet e (List.mem_cons_of_mem _ he)
    have hlt' : ∀ w, w < N → θ (sw c.1 c.2 w) < N := fun w hw => hlt _ (sw_lt _ _ _ _ hc.1 hc.2.1 hw)
    rw [fin_cons]
    by_cases h1 : p = c.1
    · simp only [h1, ↓reduceIte]
      exact fin_lt N rest hrest _ _ hlt' w hw
    · by_cases h2 : p = c.2
      · subst h2
        simp only [h1, ↓reduceIte]
        exact fin_lt N rest hrest _ _ hlt w hw
      · by_cases h3 : θ c.1 < θ c.2
        · simp only [h1, h2, h3, ↓reduceIte]
          exact fin_lt N rest hrest _ _ hlt w hw
        · simp only [h1, h2, h3, ↓reduceIte]
          exact fin_lt N rest hrest _ _ hlt' w hw

/-! ## Leaving out the wire of the largest value -/

/-- The wires other than `x`, counted again from 0. -/
def squeeze (x w : Nat) : Nat := if w < x then w else w - 1

/-- The other way: the `k`-th wire other than `x`. -/
def spread (x k : Nat) : Nat := if k < x then k else k + 1

theorem spread_ne (x k : Nat) : spread x k ≠ x := by
  unfold spread
  split <;> omega

theorem spread_inj (x a b : Nat) (h : spread x a = spread x b) : a = b := by
  unfold spread at h
  repeat' split at h
  all_goals omega

theorem squeeze_spread (x k : Nat) : squeeze x (spread x k) = k := by
  unfold squeeze spread
  by_cases h : k < x
  · simp only [h, ↓reduceIte]
  · have h' : ¬ k + 1 < x := by omega
    simp only [h, h', ↓reduceIte]
    omega

theorem spread_squeeze (x w : Nat) (h : w ≠ x) : spread x (squeeze x w) = w := by
  unfold squeeze spread
  by_cases h1 : w < x
  · simp only [h1, ↓reduceIte]
  · have h' : ¬ w - 1 < x := by omega
    simp only [h1, h', ↓reduceIte]
    omega

/-- Renaming the wires by a one-to-one map changes nothing but the names. -/
theorem fstep_relabel (ι : Nat → Nat) (hι : ∀ a b, ι a = ι b → a = b) (c : Comparator) (f : Nat → Nat) (k : Nat) :
    fstep (ι c.1, ι c.2) f (ι k) = fstep c (fun j => f (ι j)) k := by
  show (if ι k = ι c.1 then min (f (ι c.1)) (f (ι c.2)) else if ι k = ι c.2 then max (f (ι c.1)) (f (ι c.2)) else f (ι k))
    = (if k = c.1 then min (f (ι c.1)) (f (ι c.2)) else if k = c.2 then max (f (ι c.1)) (f (ι c.2)) else f (ι k))
  by_cases e1 : k = c.1
  · subst e1
    simp only [↓reduceIte]
  · have f1 : ¬ ι k = ι c.1 := fun e => e1 (hι _ _ e)
    by_cases e2 : k = c.2
    · subst e2
      simp only [f1, e1, ↓reduceIte]
    · have f2 : ¬ ι k = ι c.2 := fun e => e2 (hι _ _ e)
      simp only [e1, e2, f1, f2, ↓reduceIte]

theorem frun_relabel (ι : Nat → Nat) (hι : ∀ a b, ι a = ι b → a = b) : ∀ (net : Network) (f : Nat → Nat) (k : Nat),
    frun (net.map fun c => (ι c.1, ι c.2)) f (ι k) = frun net (fun j => f (ι j)) k
  | [], _, _ => rfl
  | c :: rest, f, k => by
    have e : (fun j => fstep (ι c.1, ι c.2) f (ι j)) = fstep c (fun j => f (ι j)) :=
      funext fun j => fstep_relabel ι hι c f j
    show frun (rest.map fun c => (ι c.1, ι c.2)) (fstep (ι c.1, ι c.2) f) (ι k) = frun rest (fstep c (fun j => f (ι j))) k
    rw [frun_relabel ι hι rest (fstep (ι c.1, ι c.2) f) k, e]

/-- A network that never names wire `x` leaves it alone. -/
theorem frun_avoid (x : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ x ∧ c.2 ≠ x) → ∀ f : Nat → Nat, frun net f x = f x
  | [], _, _ => rfl
  | c :: rest, h, f => by
    have hc := h c (List.mem_cons_self ..)
    have g1 : ¬ x = c.1 := fun e => hc.1 e.symm
    have g2 : ¬ x = c.2 := fun e => hc.2 e.symm
    rw [frun_cons, frun_avoid x rest (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    show (if x = c.1 then min (f c.1) (f c.2) else if x = c.2 then max (f c.1) (f c.2) else f x) = f x
    simp only [g1, g2, ↓reduceIte]

/-- A network leaves a state alone if each of its comparators finds its two values in order. -/
theorem frun_fix : ∀ (net : Network) (f : Nat → Nat), (∀ c ∈ net, f c.1 ≤ f c.2) → ∀ k, frun net f k = f k
  | [], _, _, _ => rfl
  | c :: rest, f, h, k => by
    have hc := h c (List.mem_cons_self ..)
    have e : fstep c f = f := by
      funext w
      show (if w = c.1 then min (f c.1) (f c.2) else if w = c.2 then max (f c.1) (f c.2) else f w) = f w
      by_cases e1 : w = c.1
      · subst e1
        simp only [↓reduceIte]
        omega
      · by_cases e2 : w = c.2
        · subst e2
          simp only [e1, ↓reduceIte]
          omega
        · simp only [e1, e2, ↓reduceIte]
    rw [frun_cons, e]
    exact frun_fix rest f (fun d hd => h d (List.mem_cons_of_mem _ hd)) k

/-! ## The reduced network sorts -/

/-- The state with the largest value `M` on wire `x` and the values `u` on the other wires. -/
def inp (x M : Nat) (u : List Nat) : Nat → Nat :=
  fun w => if w = x then M else if w < u.length + 1 then u.getD (squeeze x w) 0 else 0

/-- The reduced network for the largest value entering on wire `x`, on the other wires counted
again from 0. -/
def small (net : Network) (x : Nat) : Network :=
  (red net x fun w => w).map fun c => (squeeze x c.1, squeeze x c.2)

theorem getD_le (u : List Nat) (M : Nat) (h : ∀ a ∈ u, a ≤ M) (k : Nat) : u.getD k 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < u.length
  · rw [List.getElem?_eq_getElem hk]
    exact h _ (List.getElem_mem hk)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    exact Nat.zero_le _

theorem getD_big (u : List Nat) (k : Nat) (hk : u.length ≤ k) : u.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

theorem getD_range (n k : Nat) (hk : k < n) : (List.range n).getD k 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
  simp

theorem le_sum : ∀ (u : List Nat) (a : Nat), a ∈ u → a ≤ u.sum
  | [], _, h => by simp at h
  | b :: t, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum t a h
      omega

theorem inp_le (x M : Nat) (u : List Nat) (h : ∀ a ∈ u, a ≤ M) (w : Nat) : inp x M u w ≤ M := by
  unfold inp
  split
  · exact Nat.le_refl _
  · split
    · exact getD_le u M h _
    · exact Nat.zero_le _

theorem inp_at (x M : Nat) (u : List Nat) : inp x M u x = M := by
  unfold inp
  simp only [↓reduceIte]

theorem inp_spread (x M : Nat) (u : List Nat) (hx : x ≤ u.length) (k : Nat) :
    inp x M u (spread x k) = u.getD k 0 := by
  unfold inp
  have h1 : ¬ spread x k = x := spread_ne x k
  simp only [h1, ↓reduceIte, squeeze_spread]
  by_cases hk : k < u.length
  · have h2 : spread x k < u.length + 1 := by unfold spread; split <;> omega
    simp only [h2, ↓reduceIte]
  · have h2 : ¬ spread x k < u.length + 1 := by unfold spread; split <;> omega
    simp only [h2, ↓reduceIte]
    exact (getD_big u k (Nat.le_of_not_lt hk)).symm

theorem inp_list (x M : Nat) (u : List Nat) (hx : x ≤ u.length) :
    (fun k => ((List.range (u.length + 1)).map (inp x M u)).getD k 0) = inp x M u := by
  funext k
  by_cases hk : k < u.length + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
    simp
  · rw [getD_big _ _ (by simpa using Nat.le_of_not_lt hk)]
    have hkx : ¬ k = x := by omega
    unfold inp
    simp only [hkx, hk, ↓reduceIte]

theorem small_length (net : Network) (x : Nat) : (small net x).length + met net x = net.length := by
  unfold small
  rw [List.length_map]
  exact red_length net x _

/-- The reduced network, counted again, is in standard form on one wire fewer. -/
theorem small_std (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (x : Nat) (hx : x ≤ n) : ∀ c ∈ small net x, c.1 < c.2 ∧ c.2 < n := by
  intro c hc
  unfold small at hc
  rw [List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  have h := red_std x (n + 1) net hnet x (fun w => w) (fun _ _ e => e) rfl (fun _ hw => hw) d hd
  show squeeze x d.1 < squeeze x d.2 ∧ squeeze x d.2 < n
  unfold squeeze
  constructor <;> repeat' split
  all_goals omega

theorem small_spread (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (x : Nat) : (small net x).map (fun c => (spread x c.1, spread x c.2)) = red net x fun w => w := by
  unfold small
  rw [List.map_map]
  have h : ∀ d ∈ red net x (fun w => w),
      ((fun c : Comparator => (spread x c.1, spread x c.2)) ∘ fun c : Comparator => (squeeze x c.1, squeeze x c.2)) d = id d := by
    intro d hd
    have h := red_std x (n + 1) net hnet x (fun w => w) (fun _ _ e => e) rfl (fun _ hw => hw) d hd
    show (spread x (squeeze x d.1), spread x (squeeze x d.2)) = d
    rw [spread_squeeze x d.1 h.2.2.1, spread_squeeze x d.2 h.2.2.2]
  rw [List.map_congr_left h, List.map_id]

/-- A strictly increasing list of `n + 1` numbers, none above `n`, is `0, 1, …, n`. -/
theorem strict_id (n : Nat) (a : Nat → Nat) (hmono : ∀ i j, i < j → j ≤ n → a i < a j)
    (hle : ∀ w, w ≤ n → a w ≤ n) : ∀ w, w ≤ n → a w = w := by
  have lower : ∀ w, w ≤ n → w ≤ a w := by
    intro w
    induction w with
    | zero => intro _; exact Nat.zero_le _
    | succ w ih =>
      intro hw
      have h1 := ih (by omega)
      have h2 := hmono w (w + 1) (by omega) hw
      omega
  have upper : ∀ d w, w + d = n → a w + d ≤ n := by
    intro d
    induction d with
    | zero => intro w hw; have := hle w (by omega); omega
    | succ d ih =>
      intro w hw
      have h1 := ih (w + 1) (by omega)
      have h2 := hmono w (w + 1) (by omega) (by omega)
      omega
  intro w hw
  have h1 := lower w hw
  have h2 := upper (n - w) w (by omega)
  omega

/-- Everything that ties the real run to the reduced one, for one input. -/
theorem core (net : Network) (x M : Nat) (u : List Nat)
    (hnet : ∀ c ∈ net, c.1 < u.length + 1 ∧ c.2 < u.length + 1 ∧ c.1 ≠ c.2) (hs : Sorts (u.length + 1) net)
    (hx : x ≤ u.length) (hM : ∀ a ∈ u, a ≤ M) :
    (∀ i j, i < j → j < u.length + 1 → frun net (inp x M u) i ≤ frun net (inp x M u) j) ∧
    (∀ w, frun net (inp x M u) w = frun (red net x fun w => w) (inp x M u) (fin net x (fun w => w) w)) ∧
    (∀ k, frun (red net x fun w => w) (inp x M u) (spread x k) = (run (small net x) u).getD k 0) ∧
    frun (red net x fun w => w) (inp x M u) x = M ∧
    (∀ a b, fin net x (fun w => w) a = fin net x (fun w => w) b → a = b) ∧
    fin net x (fun w => w) (pos net x) = x := by
  have I0 : Inv x M x (fun w => w) (inp x M u) (inp x M u) :=
    ⟨fun _ _ e => e, fun _ => rfl, rfl, inp_at x M u, inp_le x M u hM⟩
  have I := red_inv x M net (fun c hc => (hnet c hc).2.2) x _ _ _ I0
  have hstd := red_std x (u.length + 1) net hnet x (fun w => w) (fun _ _ e => e) rfl (fun _ hw => hw)
  refine ⟨?_, I.rel, ?_, ?_, I.inj, I.at_⟩
  · intro i j hij hj
    have hv : ((List.range (u.length + 1)).map (inp x M u)).length = u.length + 1 := by simp
    have h := le_of_pairwise _ (hs _ hv) i j hij (by rw [length_run, hv]; exact hj)
    rw [run_getD (u.length + 1) net hnet _ hv, run_getD (u.length + 1) net hnet _ hv, inp_list x M u hx] at h
    exact h
  · intro k
    have hsmall : ∀ c ∈ small net x, c.1 < u.length ∧ c.2 < u.length ∧ c.1 ≠ c.2 := by
      intro c hc
      have := small_std u.length net hnet x hx c hc
      omega
    rw [run_getD u.length (small net x) hsmall u rfl k, ← small_spread u.length net hnet x,
      frun_relabel (spread x) (spread_inj x) (small net x) (inp x M u) k]
    have e : (fun j => inp x M u (spread x j)) = fun j => u.getD j 0 := funext (inp_spread x M u hx)
    rw [e]
  · rw [frun_avoid x _ (fun d hd => ⟨(hstd d hd).2.2.1, (hstd d hd).2.2.2⟩), inp_at]

/-- Where the renaming ends: wire `w` of the sorted output is the `w`-th wire other than `x`, and
the largest value ends on the last wire. Seen by sorting `0, 1, …, n - 1` with `n` on wire `x`. -/
theorem fin_eq (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (hs : Sorts (n + 1) net) (x : Nat) (hx : x ≤ n) :
    (∀ w, w < n → fin net x (fun w => w) w = spread x w) ∧ pos net x = n := by
  have hlen : (List.range n).length = n := List.length_range
  have hnet0 : ∀ c ∈ net, c.1 < (List.range n).length + 1 ∧ c.2 < (List.range n).length + 1 ∧ c.1 ≠ c.2 := by
    rw [hlen]; exact hnet
  have hs0 : Sorts ((List.range n).length + 1) net := by rw [hlen]; exact hs
  have hM0 : ∀ a ∈ List.range n, a ≤ n := fun a ha => Nat.le_of_lt (List.mem_range.mp ha)
  obtain ⟨hsorted, hrel, hsp, htop, hinj, hat⟩ := core net x n (List.range n) hnet0 hs0 (by rw [hlen]; exact hx) hM0
  rw [hlen] at hsorted
  have hθlt := fin_lt (n + 1) net hnet x (fun w => w) (fun _ hw => hw)
  have hsmall : ∀ c ∈ small net x, c.1 < n ∧ c.2 < n ∧ c.1 ≠ c.2 := by
    intro c hc
    have := small_std n net hnet x hx c hc
    omega
  -- In the reduced network the values `0, 1, …, n - 1` are already in order and stay where they are.
  have hk : ∀ k, k < n → frun (red net x fun w => w) (inp x n (List.range n)) (spread x k) = k := by
    intro k hk
    rw [hsp k, run_getD n (small net x) hsmall (List.range n) hlen k,
      frun_fix (small net x) _ (fun c hc => by
        have := hsmall c hc
        rw [getD_range n c.1 this.1, getD_range n c.2 this.2.1]
        have := small_std n net hnet x hx c hc
        omega) k, getD_range n k hk]
  have val : ∀ w, w ≤ n →
      (fin net x (fun w => w) w = x ∧ frun net (inp x n (List.range n)) w = n) ∨
      (fin net x (fun w => w) w ≠ x ∧
        frun net (inp x n (List.range n)) w = squeeze x (fin net x (fun w => w) w) ∧
        frun net (inp x n (List.range n)) w < n) := by
    intro w hw
    rw [hrel w]
    by_cases e : fin net x (fun w => w) w = x
    · left
      exact ⟨e, by rw [e, htop]⟩
    · right
      have hl := hθlt w (by omega)
      have hsq : squeeze x (fin net x (fun w => w) w) < n := by
        unfold squeeze
        split <;> omega
      have h := hk _ hsq
      rw [spread_squeeze x _ e] at h
      exact ⟨e, h, by rw [h]; exact hsq⟩
  have hmono : ∀ i j, i < j → j ≤ n →
      frun net (inp x n (List.range n)) i < frun net (inp x n (List.range n)) j := by
    intro i j hij hj
    have hle := hsorted i j hij (by omega)
    rcases val i (by omega) with ⟨ei, vi⟩ | ⟨ei, vi, li⟩ <;> rcases val j hj with ⟨ej, vj⟩ | ⟨ej, vj, lj⟩
    · have := hinj i j (ei.trans ej.symm)
      omega
    · omega
    · omega
    · by_cases e : frun net (inp x n (List.range n)) i = frun net (inp x n (List.range n)) j
      · have h1 : squeeze x (fin net x (fun w => w) i) = squeeze x (fin net x (fun w => w) j) := by
          rw [← vi, ← vj]; exact e
        have h2 : fin net x (fun w => w) i = fin net x (fun w => w) j := by
          rw [← spread_squeeze x _ ei, ← spread_squeeze x _ ej, h1]
        have := hinj i j h2
        omega
      · omega
  have hid := strict_id n (fun w => frun net (inp x n (List.range n)) w) hmono (by
    intro w hw
    rcases val w hw with ⟨_, v⟩ | ⟨_, _, l⟩ <;> omega)
  constructor
  · intro w hw
    have hw' := hid w (by omega)
    rcases val w (by omega) with ⟨_, v⟩ | ⟨e, v, _⟩
    · have : frun net (inp x n (List.range n)) w = w := hw'
      omega
    · have h1 : squeeze x (fin net x (fun w => w) w) = w := by
        rw [← v]; exact hw'
      have h2 := spread_squeeze x _ e
      rw [h1] at h2
      exact h2.symm
  · have hn := hid n (Nat.le_refl _)
    rcases val n (Nat.le_refl _) with ⟨e, _⟩ | ⟨_, _, l⟩
    · exact hinj _ _ (hat.trans e.symm)
    · have : frun net (inp x n (List.range n)) n = n := hn
      omega

/-- The reduced network sorts the other wires. -/
theorem small_sorts (n : Nat) (net : Network) (hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2)
    (hs : Sorts (n + 1) net) (x : Nat) (hx : x ≤ n) : Sorts n (small net x) := by
  intro u hu
  subst hu
  apply pairwise_of_le
  intro i j hij hj
  rw [length_run] at hj
  obtain ⟨hsorted, hrel, hsp, _, _, _⟩ := core net x u.sum u hnet hs hx (le_sum u)
  obtain ⟨hfin, _⟩ := fin_eq u.length net hnet hs x hx
  rw [← hsp i, ← hsp j, ← hfin i (by omega), ← hfin j hj, ← hrel, ← hrel]
  exact hsorted i j hij (by omega)

/-! ## Some wire's largest value meets many comparators -/

theorem pos_append (init : Network) (c : Comparator) (p : Nat) :
    pos (init ++ [c]) p = if pos init p = c.1 then c.2 else pos init p := by
  induction init generalizing p with
  | nil => rfl
  | cons d rest ih => rw [List.cons_append, pos_cons, pos_cons, ih]

theorem met_append (init : Network) (c : Comparator) (p : Nat) :
    met (init ++ [c]) p = met init p + (if pos init p = c.1 ∨ pos init p = c.2 then 1 else 0) := by
  induction init generalizing p with
  | nil =>
    show (if p = c.1 then 0 + 1 else if p = c.2 then 0 + 1 else 0) = 0 + (if p = c.1 ∨ p = c.2 then 1 else 0)
    by_cases h1 : p = c.1 <;> by_cases h2 : p = c.2 <;> simp [h1, h2]
  | cons d rest ih =>
    rw [List.cons_append, met_cons, met_cons, pos_cons]
    by_cases h1 : p = d.1
    · simp only [h1, ↓reduceIte]
      rw [ih]
      omega
    · by_cases h2 : p = d.2
      · subst h2
        simp only [h1, ↓reduceIte]
        rw [ih]
        omega
      · simp only [h1, h2, ↓reduceIte]
        rw [ih]

/-- Induction on a network from its last comparator. -/
theorem snoc_ind {P : Network → Prop} (h0 : P []) (h1 : ∀ init c, P init → P (init ++ [c])) : ∀ l, P l := by
  intro l
  generalize hn : l.length = n
  induction n generalizing l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hn]
    exact h0
  | succ n ih =>
    have hne : l ≠ [] := by
      intro e
      rw [e] at hn
      simp at hn
    rw [← List.dropLast_concat_getLast hne]
    exact h1 _ _ (ih _ (by rw [List.length_dropLast, hn]; rfl))

/-- How many of the wires below `N` send their largest value to wire `q` past at most `k` comparators. -/
def reach (N : Nat) (net : Network) (q k : Nat) : Nat :=
  (List.range N).countP fun y => decide (pos net y = q ∧ met net y ≤ k)

theorem countP_or_le (l : List Nat) (p q r : Nat → Bool) (h : ∀ y, p y = true → q y = true ∨ r y = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ha := h a
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

theorem countP_eq_le_one (N q : Nat) : (List.range N).countP (fun y => decide (y = q)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases e : N = q
    · have hz : (List.range N).countP (fun y => decide (y = q)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        have := List.mem_range.mp ha
        simp only [decide_eq_true_eq]
        omega
      rw [hz]
      simp [e]
    · simp [e]
      exact ih

/-- At most `2 ^ k` wires reach one wire past at most `k` comparators: each comparator on the way
joins two groups. -/
theorem reach_le (N : Nat) : ∀ (net : Network), (∀ c ∈ net, c.1 ≠ c.2) → ∀ q k, reach N net q k ≤ 2 ^ k := by
  intro net
  induction net using snoc_ind with
  | h0 =>
    intro _ q k
    have h1 : reach N [] q k ≤ (List.range N).countP (fun y => decide (y = q)) := by
      unfold reach
      apply List.countP_mono_left
      intro y _ hy
      simp only [decide_eq_true_eq] at hy ⊢
      exact hy.1
    exact Nat.le_trans h1 (Nat.le_trans (countP_eq_le_one N q) (Nat.one_le_two_pow))
  | h1 init c ih =>
    intro hstd q k
    have hc : c.1 ≠ c.2 := hstd c (by simp)
    have ih' := ih (fun d hd => hstd d (by simp [hd]))
    by_cases hq2 : q = c.2
    · cases k with
      | zero =>
        have hz : reach N (init ++ [c]) q 0 = 0 := by
          unfold reach
          rw [List.countP_eq_zero]
          intro y _
          simp only [decide_eq_true_eq]
          rw [pos_append, met_append]
          intro ⟨hp, hm⟩
          by_cases e1 : pos init y = c.1
          · simp [e1] at hm
          · simp only [e1, ↓reduceIte] at hp
            have e2 : pos init y = c.2 := by rw [hp, hq2]
            simp [e2] at hm
        rw [hz]
        exact Nat.zero_le _
      | succ k =>
        have h := countP_or_le (List.range N)
          (fun y => decide (pos (init ++ [c]) y = q ∧ met (init ++ [c]) y ≤ k + 1))
          (fun y => decide (pos init y = c.1 ∧ met init y ≤ k))
          (fun y => decide (pos init y = c.2 ∧ met init y ≤ k)) (by
            intro y hy
            simp only [decide_eq_true_eq] at hy ⊢
            rw [pos_append, met_append] at hy
            obtain ⟨hp, hm⟩ := hy
            by_cases e1 : pos init y = c.1
            · left
              simp [e1] at hm
              exact ⟨e1, hm⟩
            · right
              simp only [e1, ↓reduceIte] at hp
              have e2 : pos init y = c.2 := by rw [hp, hq2]
              simp [e2] at hm
              exact ⟨e2, hm⟩)
        have ha := ih' c.1 k
        have hb := ih' c.2 k
        unfold reach at ha hb ⊢
        rw [Nat.pow_succ]
        omega
    · by_cases hq1 : q = c.1
      · have hz : reach N (init ++ [c]) q k = 0 := by
          unfold reach
          rw [List.countP_eq_zero]
          intro y _
          simp only [decide_eq_true_eq]
          rw [pos_append]
          intro ⟨hp, _⟩
          by_cases e1 : pos init y = c.1
          · simp only [e1, ↓reduceIte] at hp
            exact hc (hq1 ▸ hp).symm
          · simp only [e1, ↓reduceIte] at hp
            exact e1 (hp.trans hq1)
        rw [hz]
        exact Nat.zero_le _
      · have h : reach N (init ++ [c]) q k ≤ reach N init q k := by
          unfold reach
          apply List.countP_mono_left
          intro y _ hy
          simp only [decide_eq_true_eq] at hy ⊢
          rw [pos_append, met_append] at hy
          obtain ⟨hp, hm⟩ := hy
          by_cases e1 : pos init y = c.1
          · simp only [e1, ↓reduceIte] at hp
            exact absurd hp.symm hq2
          · simp only [e1, ↓reduceIte] at hp
            have e2 : ¬ pos init y = c.2 := fun e => hq2 (hp.symm.trans e)
            simp [e1, e2] at hm
            exact ⟨hp, hm⟩
        exact Nat.le_trans h (ih' q k)

theorem clog2_le (m k : Nat) (h : m ≤ 2 ^ k) : clog2 m ≤ k := by
  unfold clog2
  cases hf : (List.range m).find? (fun j => decide (m ≤ 2 ^ j)) with
  | none => exact Nat.zero_le _
  | some j =>
    show j ≤ k
    have hj := List.find?_range_eq_some.mp hf
    apply Nat.le_of_not_lt
    intro hkj
    have := hj.2.2 k hkj
    simp [h] at this

/-- If every largest value ends on the same wire, one of them meets at least `clog2 N` comparators. -/
theorem exists_deep (N : Nat) (hN : 0 < N) (net : Network) (hstd : ∀ c ∈ net, c.1 ≠ c.2) (q : Nat)
    (hall : ∀ y, y < N → pos net y = q) : ∃ x, x < N ∧ clog2 N ≤ met net x := by
  apply Classical.byContradiction
  intro hno
  have hlt : ∀ y, y < N → met net y < clog2 N := fun y hy => Nat.lt_of_not_le fun hle => hno ⟨y, hy, hle⟩
  have hpos := hlt 0 hN
  have hcount : reach N net q (clog2 N - 1) = N := by
    unfold reach
    have hfull : ∀ y ∈ List.range N, decide (pos net y = q ∧ met net y ≤ clog2 N - 1) = true := by
      intro y hy
      have hy' := List.mem_range.mp hy
      have := hlt y hy'
      simp only [decide_eq_true_eq]
      exact ⟨hall y hy', by omega⟩
    rw [List.countP_eq_length.mpr hfull, List.length_range]
  have hle := reach_le N net hstd q (clog2 N - 1)
  rw [hcount] at hle
  have := clog2_le N (clog2 N - 1) hle
  omega

end Sorting.VV

open Sorting.VV in
theorem Sorting.vv : Sorting.vv.Statement := by
  rintro n s ⟨net, hlen, hstd, hs⟩
  have hnet : ∀ c ∈ net, c.1 < n + 1 ∧ c.2 < n + 1 ∧ c.1 ≠ c.2 := fun c hc => by
    have := hstd c hc
    omega
  -- Wherever the largest value enters, it ends on the last wire.
  have hall : ∀ y, y < n + 1 → pos net y = n := fun y hy => (fin_eq n net hnet hs y (by omega)).2
  obtain ⟨x, hx, hdeep⟩ := exists_deep (n + 1) (by omega) net (fun c hc => (hnet c hc).2.2) n hall
  refine ⟨small net x, ?_, small_std n net hnet x (by omega), small_sorts n net hnet hs x (by omega)⟩
  have := small_length net x
  omega
/- Comparator wiring credited to Bert Dobbelaere, https://bertdobbelaere.github.io/sorting_networks.html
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

theorem Sorting.up_8 : Sorting.up_8.Statement := by
  let cs : Network := [(0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7), (0, 1), (2, 3), (4, 5), (6, 7), (2, 4), (3, 5), (1, 4), (3, 6), (1, 2), (3, 4), (5, 6)]
  refine ⟨cs, by decide, ?_, bits_sound 8 cs (by decide +kernel)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 8)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)

theorem Sorting.exact_8 : Sorting.exact_8.Statement := ⟨Sorting.up_8, fun h => Sorting.low_7 (Sorting.vv 7 15 h)⟩
