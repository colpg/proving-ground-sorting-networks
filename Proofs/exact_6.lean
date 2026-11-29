import Sorting.Statements
-- Independent direct six-wire certificate and known Batcher construction. No use of vv.
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Seven-wire certificate semantics. These are local lemmas, not the requested
-- theorem until the reflected frontier and its end-to-end bridge are joined.
namespace SixLocal
abbrev W := Fin 6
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
end SixLocal

-- Fast arithmetic replay. Its relationship to Sorting.run is a separate obligation.
private def all7 : Nat := 0xffffffffffffffff
private def wm7 : Array Nat := #[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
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
private def invert7 (m : Nat) := (List.range 6).foldl flipStage7 m
private def perm7 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => m
  | k+1, i, p, m => if p == 0 then m else
    perm7 k (i+1) (p/(6-i)) (swap7 i (i+p%(6-i)) m)
private def ops7 : Array (Nat × Nat) := #[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,0)]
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
    let transformed := perm7 5 0 (pp/2) (if pp%2==1 then invert7 q else q)
    let g := ops7[gi]!
    return transformed &&& image7 g.1 g.2 m == transformed
private def quick7 (nx : T7) (w m data gi : Nat) : Bool :=
  (gi != 15 && image7 ops7[gi]!.1 ops7[gi]!.2 m == image7 0 0 m) || edge7 nx w m data gi
private def hop7 (ms nx es : T7) (w s count : Nat) : Bool :=
  (List.range count).all fun t => (List.range 16).all fun gi => quick7 nx w (ms.atN (s+t)) (es.atN (s+t)) gi

namespace SixLocal
def row (v : Nat) : Row := fun i => v.testBit i.val
def den (m : Nat) : Region := fun r => ∃ v, v<64 ∧ m.testBit v=true ∧ row v=r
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
  have t : ∀ (i j : W) (x : Fin 64), i≤j →
      swrow i j x < 64 ∧ (swap7 i j (2^x.val)).testBit (swrow i j x)=true ∧
      ∀ a : W, (row (swrow i j x)) a = rel i j (row x) a := by decide +kernel
  obtain ⟨lt,mem,eq⟩ := t i j ⟨v,hv⟩ le
  exact ⟨_,lt,swap_mon i j (singles hm) _ mem,funext eq⟩
private theorem pull_inv {k m} (h : Possible k (den (invert7 m))) : Possible k (den m) := by
  apply pull inv (fun r => by funext i;simp [inv]) (fun h => inv_possible h) _ h
  rintro _ ⟨v,hv,hm,rfl⟩
  have t : ∀ x : Fin 64, (invert7 (2^x.val)).testBit (63-x.val)=true ∧
      ∀ a : W, (row (63-x.val)) a = inv (row x.val) a := by decide +kernel
  obtain ⟨b,eq⟩ := t ⟨v,hv⟩
  exact ⟨_,by omega,invert_mon (singles hm) _ b,funext eq⟩
private theorem pull_perm (fuel i p m k : Nat) (hi : i+fuel≤6)
    (h : Possible k (den (perm7 fuel i p m))) : Possible k (den m) := by
  induction fuel generalizing i p m with
  | zero => exact h
  | succ fuel ih =>
    by_cases z : p=0
    · simpa [perm7,z] using h
    · simp [perm7,z] at h
      have ip : i<6 := by omega
      have hp : p%(6-i)<6-i := Nat.mod_lt _ (by omega)
      exact pull_swap (i:=⟨i,ip⟩) (j:=⟨i+p%(6-i),by omega⟩) (by change i≤i+_;omega)
        (ih (i+1) _ _ (by omega) h)
private theorem gate_coverage (a b : W) (ab : a≤b) (m : Nat) (r : Row) (h : den (image7 a b m) r) :
    im (op (a,b)) (den m) r := by
  have t : ∀ (a b : W) (x : Fin 64), a≤b →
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
    ∃ i : Fin 16, ops7[i.val]! = (a.val,b.val) := by
  have t : ∀ a b : W, a<b → ∃ i : Fin 16, ops7[i.val]! = (a.val,b.val) := by decide +kernel
  exact t _ _ lt
private theorem normalize {m k} (g : Gate) (h : Possible k (im (op g) (den m))) :
    ∃ i : Fin 16, Possible k (den (image7 ops7[i.val]!.1 ops7[i.val]!.2 m)) := by
  rcases g with ⟨a,b⟩
  by_cases eq : a=b
  · subst b
    refine ⟨15,smaller h _ ?_⟩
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
end SixLocal

namespace SixLocal
def toList (r : Row) := List.ofFn fun i => (r i).toNat
theorem stepList (a b : W) (lt : a<b) (r : Row) :
    Sorting.step (a.val,b.val) (toList r) = toList (op (a,b) r) := by
  have len : ∀ r, (toList r).length=6 := fun _ => List.length_ofFn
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
    have ii : i<6 := by simpa only [len] using hi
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
    (hg : ∀ c∈cs,c.1<c.2 ∧ c.2<6) (s : Region)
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
end SixLocal

namespace SixLocal
private def impossible (k : Nat) (ms : T7) := ∀ i, i<ms.size → ¬Possible k (den (ms.atN i))
private theorem nth_hop {ms nx es w s count} (h : hop7 ms nx es w s count=true)
    (i : Nat) (lo : s≤i) (hi : i<s+count) (g : Fin 16) : quick7 nx w (ms.atN i) (es.atN i) g=true := by
  have a := List.all_eq_true.mp h (i-s) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a g.val (List.mem_range.mpr g.isLt)
  simpa only [show s+(i-s)=i by omega] using b
private theorem propagate {ms nx es : T7} {k w : Nat} (nz : 0<nx.size) (ih : impossible k nx)
    (check : ∀ i, i<ms.size → ∀ g : Fin 16,quick7 nx w (ms.atN i) (es.atN i) g=true) :
    impossible (k+1) ms := by
  intro i hi pos
  cases pos with
  | step g sol =>
    obtain ⟨j0,hj0⟩ := normalize g sol
    have both : ∃ j : Fin 16, Possible k (den (image7 ops7[j.val]!.1 ops7[j.val]!.2 (ms.atN i))) ∧
        edge7 nx w (ms.atN i) (es.atN i) j=true := by
      rcases Bool.or_eq_true_iff.mp (check i hi j0) with short|normal
      · refine ⟨15,?_,?_⟩
        · exact eq_of_beq (Bool.and_eq_true_iff.mp short).2 ▸ hj0
        · exact check i hi (15 : Fin 16)
      · exact ⟨j0,hj0,normal⟩
    obtain ⟨j,hj,checked⟩ := both
    let p := hint7 nx w (es.atN i) j
    let b := p/nx.size
    let q := nx.atN (p%nx.size)
    let v := if b%2==1 then invert7 q else q
    have sub : (perm7 5 0 (b/2) v) &&& image7 ops7[j.val]!.1 ops7[j.val]!.2 (ms.atN i) = perm7 5 0 (b/2) v :=
      eq_of_beq checked
    have small : Possible k (den (perm7 5 0 (b/2) v)) := by
      apply smaller hj
      rintro _ ⟨r,hr,hm,rfl⟩
      have z := congrArg (fun t : Nat => t.testBit r) sub
      simp only [Nat.testBit_and,hm,Bool.true_and] at z
      exact ⟨r,hr,z,rfl⟩
    have hv := pull_perm 5 0 (b/2) v k (by decide) small
    apply ih (p%nx.size) (Nat.mod_lt _ nz)
    change Possible k (den q)
    by_cases f : b%2==1
    · exact pull_inv (by simpa [v,f] using hv)
    · simpa [v,f] using hv
private theorem terminal (m x y : Nat) (i j : W) (hx : x<64 ∧ m.testBit x=true)
    (hy : y<64 ∧ m.testBit y=true) (h1 : row x i=true ∧ row y i=false)
    (h2 : row y j=true ∧ row x j=false) : ¬Possible 0 (den m) := by
  intro h;cases h with
  | done ord =>
    rcases ord _ ⟨_,hx.1,hx.2,rfl⟩ _ ⟨_,hy.1,hy.2,rfl⟩ with bad|bad
    · have t := bad i h1.1;simp [h1.2] at t
    · have t := bad j h2.1;simp [h2.2] at t
private def after7 (ms nx es : T7) (w s : Nat) :=
  ∀ i, s≤i → i<ms.size → ∀ g : Fin 16, quick7 nx w (ms.atN i) (es.atN i) g=true
private theorem glue {ms nx es w s count} (h : hop7 ms nx es w s count=true)
    (rest : after7 ms nx es w (s+count)) : after7 ms nx es w s := by
  intro i lo hi g
  by_cases before : i<s+count
  · exact nth_hop h i lo before g
  · exact rest i (by omega) hi g
private theorem noMore {ms nx es w s} (h : ms.size≤s) : after7 ms nx es w s :=
  fun _ lo hi => False.elim (by omega)
end SixLocal

private def m0 : T7 := ⟨1,64,#[0xffffffffffffffff]⟩
private def e0 : T7 := ⟨1,176,#[0x4e82500e0040018d2de5a4b40f71e23c02d85a030]⟩
private def m1 : T7 := ⟨1,64,#[0xffffffff55555555]⟩
private def e1 : T7 := ⟨1,192,#[0x5b397371b6130000900180000011f81e01e10f00f1049]⟩
private def m2 : T7 := ⟨2,64,#[0xffff555555555555ffff333355551111]⟩
private def e2 : T7 := ⟨2,208,#[0x1186c2d80400020001ef8e5070a000133a9610b5339407c0020003cbe7a962c00700026e15c8000385000000b70884dde7a002]⟩
private def m3 : T7 := ⟨5,64,#[0xffff555511111111dddddddd11111111dddd555555551111ff55555533111111ff0f330355051101]⟩
private def e3 : T7 := ⟨5,224,#[0x18ce42f6462b0000000ab22ff000280001ab0007002029b0018ce40000ce40a5000000000000c680860028ce42b58a5a0a5053200000000024ce40c7808a33900008839f7aaf5000054954a80025c640a740000004eef127c00500000088619ef3a51c000ce4d4a700029440004009528f2d6c31802f2c0c000bfa9dca000259c0000f5a528c0177bc5525]⟩
private def m4 : T7 := ⟨11,64,#[0xff33551111111111f5f5555511110101ff55555503010101f333511151115111ff55331105050101f5f5313105050101f555550531111101d5d5d5d501010101,0xffff111111111111dd55555555111111ff55551111111111]⟩
private def e4 : T7 := ⟨11,240,#[0xc627c28c8007000000004ce09a30a32000313d0000313e4f80003001400060fa027a0003000000028d33b1300060000a5b8006001e3704000000c0004332503c80000000001503481060014000066093ba00000008009010e4ec46320279800727c00002001bb17582200013b1000058a400007652773000072180000000276e00021eebc160000002c73213e4000000c0000010b000036fc0000000000600028d0bc1a0000000c732002c00013a3c0000108001e5e4c1f181010000003dd883b109d8c000313827660001858c0000010000203d0a520000000000002f400ff00060034a5793b3277a00040000000,0x662742778003000000004ce04b0000000013b4851909de00b4001989d002062a427c810e002800020823c1b764800031bda774000127940080000000a627c277800500000001fffbb1b09de000313d989f0000232c0088014]⟩
private def m5 : T7 := ⟨21,64,#[0xf733551101010101f531551111110101df55551101010101bfff001501010001f5f5111101010101f351515103010101d1d1d1d101010101f555311100050001,0xf555550511110101dfdf111101010101d5d5555501010101d5d5454511110101ff55111105010101ff55111103010101ff1111110f010101f755515501010001,0xdd55551111111111d551515155111111f555555511010101f555511111111111d555550551111101]⟩
private def e5 : T7 := ⟨21,256,#[0xb1c67000b00000000000006b8004a004900001c2e00001c2d00491c2d0012071221a613931c2d0000000059f20db7071200008caf00001c2d13930000001c00011c37001700000000000000010177000100001d97000800000c8b00120012003d001b08c4000000000000000001a5003d000001a5003d00015ba55b695e3900070589058f0000000000005b69058b0000000000056217000d000900000007000223330713000000000c8b0002546e0c8b00008cae28ab0000000013a80011000602b81ed8000000000000070810cb000900062ceb1c291c260000000000000004058500000000058600005cd155c90000000401689a570000702700000003,0x16b1c3a016b017a000000005464017b546d00001d9b5479000013aa0000016b000110c80016000000000000000117970000000001b20041000100090007000700061c3d088a0000000000000874016f000700001d951c2d0012000600000000016b1c3d016b016e0000000074a55467546700001d945479016b00060000000000010c9e0c97000000010000000155d70000000000050c9800000c8b000c001300010c9d0c970000000000010001546e000000000005148700000c8b000d001314878abb527b000014870c98546030a70000000014870000000000550019546000101395059c0000000000000169016900100000017028ab000028ab059c0873,0x12232e070e0012000000005b6f5473070f00008cb3070e000013aa001200000011233a071a0011059d00005b795472547c000038523ddd00001ab500000000000d1c3a001a000d00000000058d017b000d00001d9b1c2d000013a800000012000d05970715000d000000005b75546d000d00008cac21ba000013aa0000059d017a1d8b016b017a016b000054635463709c00008ca3385c00001ab500000000]⟩
private def m6 : T7 := ⟨30,64,#[0xd5d5111101010101d1d1515101010101ff05110101010101f555111100050001d555511100050001f351005103010001df55001101010001dd110d0100110001,0xf755110101010101f755030101010101f555111101010101f551111105010101f533551100010001f351111111110001f1f1111101010101df11551101010001,0xdf55551100010001dddf111100010001dddd111500010001dd55151101010101dd55111105010101d555551101010101d551515105010101f755111101010001,0xd555d55500010001d551551111110101bfff011500000001f555551500010001f511111155010101dfdf011100010001]⟩
private def e6 : T7 := ⟨30,256,#[0x21d24074f00000000000000020018000000001e91000e000200130000000000122468075d00000000000007470018001300001ea022c10012000000000000000d12d20d020000000000008713017a0000000000001d160000004c000d1e91001d05c700000000001d00005fea58a6000000000177000f00000753000058a60016001700000000001600005fea58a658a60000017500090000074d0000000000055e21078e0000000000050000573c000500002b426567000000005ced000a00022fde07440000000000000000871400000000017a00040000000500020002000312c6000012c8000000005fe800005734000370ff00000000ae0300010000,0x60d0f0d040000000000006434000600000000000d00060000004c000d00150006655e000c00000000000064340000000000063bd9000600000cf9000d018900020d00001d0000000000000002001c00000000000d000e000005b100000002000e0d00001d0000000e00006435744d000000003a2d000e000005b100001d190010655d000000000000000005c0004a655d00009f7e00002a1073e60010001600055e190753000500000000000506e9000000002b43004d000000000753001e00135e2f5e330000000000005e78001b000000001d165e1705b1000000000013000412ce0019000000000000000201850004000012c900000000004d00090009,0xb12ce000000000000000007442fe4000b000012df0019000014440016000b000b214e000000000000000008b801740000000001be6568000b5e24074f000b000b214e000000000000000002f30174000b000001846577000b5e33074f000000021d29000b000000000000000201810002000001820181000005b10002000000021d29000b00000002000000020190000000001e915733000005b10002000000021d26001600000000000000020189000200001e990009000000120000000000091d260016000000090000000a58b91d19000092d90009000000120000000000025e19001d0000000000000002000600000000001100060000000500020002,0x140017000000000000000008d50191001d001601880014000007580000000000011d26000100090000000000027449001e00009165000100000012000000004afe000000000000000000004afe36717af20000552a897a2fde7af22156272600160017000000000000000008c3017f001d0000018d2a100000144400000016000e1d2d001d000e000e00005731573e000000003a2d00000000887900005731000b272f00000000000000000744017400000000ab2a897f000b003e074f000b]⟩
private def m7 : T7 := ⟨31,64,#[0xbf01050111010001f711010101010001f351001101010001df11001101010001dd11050100110001d555001101010001d511450100110001c5f5010100010001,0xf511111101010001f511110101010101f505110101010101f355030100010001dd55011100010001d551005105010001d511511101010001bf15010101010001,0xd555511500000001d555511100010001d555110101010101d511d51100010001d1d1111101010101d151511101010101f705110101010001f531051100010001,0xd551111111110001f555111100010001f555010101010101f1f1010101010101dd15111101010001dd11551100010001d5d5010101010101]⟩
private def e7 : T7 := ⟨31,256,#[0x751773004000750000000047bc00000075000000000000000022e001380f31000151be00020000000000000b6e00000000000000110000000000330001000105de4be1049900000000000000000b6f000000000011003200000000049900000000269a05e20000000000000000465e00000000013d00000000003200000000013c269b0000013c000000004c310000465000000f310000000005eb46500000000004a105e70000000000000000465b00000000012d000000004c2c000000000134177900000134000000004c3746504650000001330000000027c3000000000004000400000000000000001aea00000000000001600002000b000600000131,0xa7e0002000000000000000000010000000021f100000000000f0000000000011772000200000000000046520001000000001771000000000017000000010010177200100000000000004652012d0000000000001771000000170000177100340a73000000000000000005a0000000000034013a0034000000340018000b000b04a1000000000000000005e1000b00000000012e000d00000499000b00000000001605e70000000000000000465b000000003e06000000004c2c000000000000177a177a00000000000000000001000000000007000000001c0b000000000003000300030000000000004653000000000000007500330000003300010001,0x9000000000000000000001f950e01000900000f2c177a00000bc20000000000080009000000000000000005e7000b000900000008177a00000bc200000000000118a4000b000000000000465b0001000000001771000100000013000000000012094f000000000000000005e7013c00020134082d000000000012000000000013178205e90000000000004c2c001400000000000c000f001300000000000000130bc20bc20000000000004c2c0001001300000007178300000000000000000010809e00100000000000000b6e00110000000000000011000000330010012d000251bd0000000000000000049700020002000021ef00000002061000000015,0xa000a000000000000000000010000000039560000000005dc00000000000200090000000000000000049900020000000000100002000004990000000900010a8000020000000000004652000000000000012d00010000049d0000000100064bf50006000000000000465600000000000000110597049d00000000001400000f2b000d0000000000000000000100000000000c00000000000f00000000000d1779000000000000000005e1013c000d00000f30000000001c0c0134000000011f9d00050000000000004655000000000000012d00010001001400000000]⟩
private def m8 : T7 := ⟨25,64,#[0xd501510101010001d1f1010100010001d1d5010100010001c5f5010100000001bf15010100000001f511010100010001d511010101010001d511001101010001,0xf111101101010001df11010100010001dd11011100010001dd01110101010001d555010100010001d551111100000001d545111100000001d505510100010001,0xf111110101010101d551055100000001d551051100010001d1d1010101010101d151110101010101d111d11100010001f701010101010001f505110100010001,0xf155110100010001]⟩
private def e8 : T7 := ⟨25,240,#[0x830c06180000000000012480004000800000000000000000200000000000637fc00000000000000018c0000000000000510005000600000000003000638040000000000000006fe00000000000004e00050006000c000000020e2000000000000000000208700000000000005b0000000037fc0001071000e000000000000000000000380000000000005b001a000000680000000000000000000000000000002ba0000000000000030000000000140000000000000000000000000000012480000000000000020000000000080000000000200001878000000000000002490000000000020000000000040000000,0x29e00188800000000000000a495000000021768000000000000000001000000000000000000000000060000000000000510000000000140000000000000000000000000000001878000000000000510000000000140000000000830c0051000000000001248000400000000000000000010bb400200000000000000000000000000000580000000000004e00000000000c00000000000000000000000000000013180000000000061800000000098c000000018600000000000000000000186009c000000006180c300000098c0000000186030c0000000000000000005809c186000000000c30000000280000000,0x430d400280000000000124a8002000000006190000000000000000002000000000000000000000001860000000000003ef800000000c300000000000000000000000000000000058000000000003ef80000000000c0000000000430e40018000000000012498000000000000020002000400000000000000430e8001800000000001249800200000000002000200000000000000000123a4c0000000000000001318000000a002800480000000000000000000008aa140030000000000002fa8000000000000000000000000780020004000c30c00000000000000002ba0006000000000000006000000140000c30,0x6099800000000000000013400030000000000300050000000c0000003]⟩
private def m9 : T7 := ⟨13,64,#[0xbf15000100000001f501010100010001f111010100010001d501010101010001d151010100010001d111010101010001d111001101010001d511010100000001,0xdf11000100010001d555000100010001d111510100010001d101d10100010001d101510101010001]⟩
private def e9 : T7 := ⟨13,208,#[0x6de800000000000000000000000000001b7adbd0004164f6e7b7000800400000000000004340000000000000000000000c000001000000000000000000000080000000000006000000000000000000080040020000000001c2200000000000000000000008000000000000000000000000001d60000000000002000000000000000000000000000000000001c200000000000004000000000000000070800002580000000000000e10000000000400000000000000000000000000000000000042e00000000000020000000000000000,0x10b885c00000000000000000000000001b16000000001042e217327993c00000000000000000000000000f6e21700003ac000000000000000000000000001d60000000000960000000000000000025812c000000000000001d600100192c0000000000000000000000112c096000000000001d600100100000000000000000000000]⟩
private def m10 : T7 := ⟨5,64,#[0xf111000100010001f101010100010001d101010101010001d501010100000001d111010100000001]⟩
private def e10 : T7 := ⟨5,208,#[0x80040000000000000000000000000000400000000000000010000000000000000000000400000000000000000000000000000000000000000000000010e00000000000000000000000000000000000000000000000000942000000000000000000000000000000000000000000000000000200000000000000000000000000000]⟩
private def m11 : T7 := ⟨3,64,#[0xf101000100010001d111000100000001d101010100000001]⟩
namespace SixLocal
private theorem last : impossible 0 m11 := by
  intro i hi
  change i<3 at hi
  by_cases e : i=0
  · subst i; exact terminal _ 40 48 3 4 (by decide) (by decide) (by decide) (by decide)
  by_cases e : i=1
  · subst i; exact terminal _ 52 56 2 3 (by decide) (by decide) (by decide) (by decide)
  by_cases e : i=2
  · subst i; exact terminal _ 32 16 5 4 (by decide) (by decide) (by decide) (by decide)
  omega
private theorem h10 : hop7 m10 m11 e10 13 0 5 = true := by decide +kernel
private theorem v10 : impossible 1 m10 := by
  apply propagate (nx:=m11) (es:=e10) (w:=13) (by decide) last
  intro i hi;exact glue h10 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h9 : hop7 m9 m10 e9 13 0 13 = true := by decide +kernel
private theorem v9 : impossible 2 m9 := by
  apply propagate (nx:=m10) (es:=e9) (w:=13) (by decide) v10
  intro i hi;exact glue h9 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h8 : hop7 m8 m9 e8 15 0 25 = true := by decide +kernel
private theorem v8 : impossible 3 m8 := by
  apply propagate (nx:=m9) (es:=e8) (w:=15) (by decide) v9
  intro i hi;exact glue h8 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h7 : hop7 m7 m8 e7 16 0 31 = true := by decide +kernel
private theorem v7 : impossible 4 m7 := by
  apply propagate (nx:=m8) (es:=e7) (w:=16) (by decide) v8
  intro i hi;exact glue h7 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h6 : hop7 m6 m7 e6 16 0 30 = true := by decide +kernel
private theorem v6 : impossible 5 m6 := by
  apply propagate (nx:=m7) (es:=e6) (w:=16) (by decide) v7
  intro i hi;exact glue h6 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h5 : hop7 m5 m6 e5 16 0 21 = true := by decide +kernel
private theorem v5 : impossible 6 m5 := by
  apply propagate (nx:=m6) (es:=e5) (w:=16) (by decide) v6
  intro i hi;exact glue h5 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h4 : hop7 m4 m5 e4 15 0 11 = true := by decide +kernel
private theorem v4 : impossible 7 m4 := by
  apply propagate (nx:=m5) (es:=e4) (w:=15) (by decide) v5
  intro i hi;exact glue h4 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h3 : hop7 m3 m4 e3 14 0 5 = true := by decide +kernel
private theorem v3 : impossible 8 m3 := by
  apply propagate (nx:=m4) (es:=e3) (w:=14) (by decide) v4
  intro i hi;exact glue h3 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h2 : hop7 m2 m3 e2 13 0 2 = true := by decide +kernel
private theorem v2 : impossible 9 m2 := by
  apply propagate (nx:=m3) (es:=e2) (w:=13) (by decide) v3
  intro i hi;exact glue h2 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h1 : hop7 m1 m2 e1 12 0 1 = true := by decide +kernel
private theorem v1 : impossible 10 m1 := by
  apply propagate (nx:=m2) (es:=e1) (w:=12) (by decide) v2
  intro i hi;exact glue h1 (noMore (by decide)) i (Nat.zero_le _) hi
private theorem h0 : hop7 m0 m1 e0 11 0 1 = true := by decide +kernel
private theorem v0 : impossible 11 m0 := by
  apply propagate (nx:=m1) (es:=e0) (w:=11) (by decide) v1
  intro i hi;exact glue h0 (noMore (by decide)) i (Nat.zero_le _) hi
end SixLocal
open SixLocal

open Sorting

theorem Sorting.zero_one_six_helper : Sorting.zero_one.Statement := by
  intro n net binary v hv
  let bit (t a : Nat) : Nat := if t < a then 1 else 0
  have commuteStep (t : Nat) (c : Comparator) (w : List Nat) :
      (step c w).map (bit t) = step c (w.map (bit t)) := by
    have read (i : Nat) (hi : i < w.length) :
        (w.map (bit t)).getD i 0 = bit t (w.getD i 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have small (a b : Nat) : bit t (min a b) = min (bit t a) (bit t b) := by
      simp only [bit, Nat.min_def]; split <;> split <;> split <;> grind
    have large (a b : Nat) : bit t (max a b) = max (bit t a) (bit t b) := by
      simp only [bit, Nat.max_def]; split <;> split <;> split <;> grind
    by_cases good : c.1 < w.length ∧ c.2 < w.length
    · simp only [step, List.length_map, ite_eq_left good, List.map_set, read _ good.1, read _ good.2, small, large]
    · simp [step, good]
  have commute (t : Nat) (cs : Network) (w : List Nat) :
      (run cs w).map (bit t) = run cs (w.map (bit t)) := by
    induction cs generalizing w with
    | nil => rfl
    | cons c cs ih => exact (ih (step c w)).trans (congrArg (run cs) (commuteStep t c w))
  have each (t : Nat) : (run net v).Pairwise (fun a b => bit t a ≤ bit t b) := by
    apply List.pairwise_map.mp
    rw [commute]
    apply binary _ (by simpa using hv)
    intro b hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    simp [bit]; split <;> decide
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have order := List.pairwise_iff_getElem.mp (each (run net v)[j]) i j hi hj hij
  by_cases inverted : (run net v)[j] < (run net v)[i]
  · simp [bit, inverted] at order
  · omega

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

theorem Sorting.bits_sound_six_helper : Sorting.bits_sound.Statement := by
  intro n net h
  apply zero_one_six_helper n net
  intro v hv hbin
  obtain ⟨k, _, heq⟩ := columns v.reverse (by simpa using hbin)
  simp only [List.length_reverse, List.reverse_reverse, hv] at heq
  have hs := sortedColumn k _ h
  rw [runColumn, heq] at hs
  exact hs

open Sorting

-- Batcher's odd-even mergesort wiring, with comparators on padded high wires omitted.
-- The witness below is verified on its own: the proof does not assume the generator is correct.
theorem Sorting.up_6_six_helper : Sorting.up_6.Statement := by
  let cs : Network := [(0,1), (2,3), (0,2), (1,3), (1,2), (4,5), (0,4), (2,4), (1,5), (3,5), (1,2), (3,4)]
  refine ⟨cs, by decide, ?_, bits_sound_six_helper 6 cs (by decide)⟩
  intro c hc
  have hw : cs.all (fun d => decide (d.1 < d.2 ∧ d.2 < 6)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hw c hc)
theorem Sorting.exact_6 : Sorting.exact_6.Statement := by
  refine ⟨Sorting.up_6_six_helper,?_⟩
  intro ⟨cs,hl,hg,ok⟩
  apply v0 0 (by decide)
  exact from_sorter cs 11 hl hg _ (fun r _ => ok (toList r) (by simp only [toList,List.length_ofFn]))
