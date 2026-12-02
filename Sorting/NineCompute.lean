import Sorting.NineTable
namespace SortingCapacityPilot
def mirror (n i : Nat) := n-1-i

end SortingCapacityPilot
namespace SortingCapacityPilot.Sections
structure Row where
  wires : Nat
  bound : Nat
  bitmap : Nat

end SortingCapacityPilot.Sections
namespace SortingCapacityPilot
structure CrossHint where
  u : Nat
  v : Nat
  i : Nat
  j : Nat

def crossOK (n bitmap : Nat) (h : CrossHint) : Bool :=
  decide (h.u < 2^n ∧ h.v < 2^n ∧ h.i < n ∧ h.j < n) &&
  bitmap.testBit h.u && bitmap.testBit h.v &&
  h.u.testBit h.i && !h.v.testBit h.i && h.v.testBit h.j && !h.u.testBit h.j

def trivialFloor (n bitmap : Nat) (h : CrossHint) := if crossOK n bitmap h then 1 else 0

end SortingCapacityPilot
namespace SortingCapacityPilot
def fact : Nat→Nat | 0=>1 | n+1=>(n+1)*fact n

def unrank : Nat→List Nat→Nat→List Nat
  | 0,_,_ => []
  | k+1,avail,r =>
    let d := r/fact k
    (avail[d]?.getD (k+1)) :: unrank k (avail.eraseIdx d) (r%fact k)

def packRow : Nat→(Nat→Bool)→Nat
  | 0,_ => 0
  | k+1,f => packRow k f ||| (if f k then 2^k else 0)

end SortingCapacityPilot
namespace SortingCapacityPilot
def extremeWord (n i : Nat) (positive : Bool) := packRow n (fun k=>decide (k=i) == positive)

def extremeOK (n bitmap i : Nat) (positive : Bool) :=
  let w:=extremeWord n i positive
  decide (w<2^n) && bitmap.testBit w

end SortingCapacityPilot
namespace SortingCapacityPilot
structure GateChild where
  a : Nat
  b : Nat
  mask : Nat
  bound : Nat

end SortingCapacityPilot
namespace SortingCapacityPilot
structure PruneKid where
  slot : Nat
  mask : Nat
  bound : Nat

def boundAt (kids : List PruneKid) (i : Nat) :=
  ((kids.find? (fun e=>e.slot==i)).map PruneKid.bound).getD 0

def phys (n : Nat) (positive : Bool) (i : Nat) := if positive then i else mirror (n+1) i

end SortingCapacityPilot
namespace SortingCapacityPilot.Checked
open Sections
inductive Ref where
  | trivial : CrossHint → Ref
  | earlier : Nat → Nat → Bool → Ref

inductive Packet where
  | prune : Bool → Nat → List (PruneKid × Ref) → Packet
  | successor : CrossHint → List (GateChild × Ref) → Packet

end SortingCapacityPilot.Checked
namespace SortingCapacityPilot.WordGate
open Sections Checked
def plane : Nat → Nat → Nat
 | 1,0 => 2
 | 2,0 => 10
 | 2,1 => 12
 | 3,0 => 170
 | 3,1 => 204
 | 3,2 => 240
 | 4,0 => 43690
 | 4,1 => 52428
 | 4,2 => 61680
 | 4,3 => 65280
 | 5,0 => 2863311530
 | 5,1 => 3435973836
 | 5,2 => 4042322160
 | 5,3 => 4278255360
 | 5,4 => 4294901760
 | 6,0 => 12297829382473034410
 | 6,1 => 14757395258967641292
 | 6,2 => 17361641481138401520
 | 6,3 => 18374966859414961920
 | 6,4 => 18446462603027742720
 | 6,5 => 18446744069414584320
 | 7,0 => 226854911280625642308916404954512140970
 | 7,1 => 272225893536750770770699685945414569164
 | 7,2 => 320265757102059730318470218759311257840
 | 7,3 => 338958311018522360492699998064329424640
 | 7,4 => 340277174703306882242637262502835978240
 | 7,5 => 340282366841710300967557013907638845440
 | 7,6 => 340282366920938463444927863358058659840
 | 8,0 => 77194726158210796949047323339125271902179989777093709359638389338608753093290
 | 8,1 => 92633671389852956338856788006950326282615987732512451231566067206330503711948
 | 8,2 => 108980789870415242751596221184647442685430573802955824978313020242741769072880
 | 8,3 => 115341536360906404779899502576747487978354537254490211650198994186870666100480
 | 8,4 => 115790322417210952336529717160220497262186272106556906860092653394915770695680
 | 8,5 => 115792089210356248762697446947946071893095522863849111501270640965525260206080
 | 8,6 => 115792089237316195417293883273301227089774477609353836086800156426807153786880
 | 8,7 => 115792089237316195423570985008687907852929702298719625575994209400481361428480
 | 9,0 => 8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730
 | 9,1 => 10726246343954077679659219998564676901983492656473914702178849154977411224058837581441499438533522742152025486549188840683003106249557255957146919204867276
 | 9,2 => 12619113345828326681952023527723149296451167831145782002563351947032248498892750095813528751215909108414147631234339812568238948528890889361349316711608560
 | 9,3 => 13355637471071225126423931515722554897411352724014212858744092333045803858750303603351283347590378511628981150567083381395178964979993470452478654262869760
 | 9,4 => 13407603346151304507647333602124270744930157291580986197148043437687863763597662002711256755796972443613438635551055889478487182262900810351549134401372160
 | 9,5 => 13407807926820848549984871490950625460264621687587329935306297008442977448960781863686381587396241115434734742314166555940848600484775015044616064818216960
 | 9,6 => 13407807929942597098847186273910239236969444018900783322580063136098668673514857287274768220802268387129003177701362428774192761570871467260109520434626560
 | 9,7 => 13407807929942597099574024998205846127439963814395998898511282403621620416268583029620646167694378705270794824322841769944638336182637648515027502377205760
 | 9,8 => 13407807929942597099574024998205846127479365820592393377723561443721764030073431184712636981971479856705023170278632780869088242247907112362425735876444160
 | _,_ => 0

end SortingCapacityPilot.WordGate
namespace SortingCapacityPilot.WordGate
open Sections Checked
structure Layout where
  down : Nat
  up : Nat
  kept : Nat
  shift : Nat

def layout (n a b : Nat) : Layout :=
  let pa:=plane n a; let pb:=plane n b
  let common:=pa &&& pb
  let down:=pa ^^^ common
  ⟨down,pb ^^^ common,(2^(2^n)-1) ^^^ down,2^b-2^a⟩

def image (s : Nat) (l : Layout) := (s &&& l.kept) ||| ((s &&& l.down) <<< l.shift)

def contains (s m : Nat) := (s &&& m)==m

def wordCover (n s bound : Nat) (kids : List GateChild) :=
  (List.range n).all fun a=>(List.range n).all fun b=>if a<b then
    let l:=layout n a b
    if ((s &&& l.down) != 0) && ((s &&& l.up) != 0) then
      kids.any (fun k=>decide (k.a=a ∧ k.b=b ∧ bound≤k.bound+1) && contains (image s l) k.mask)
    else true
  else true

end SortingCapacityPilot.WordGate
namespace SortingCapacityPilot.WordGate
open Sections Checked
def fixed (n : Nat) (l : Layout) := (2^(2^n)-1) ^^^ (l.down ||| l.up)

def pull (n a b S : Nat) :=
  let l:=layout n a b
  (S &&& fixed n l) ||| ((S >>> l.shift) &&& l.down) ||| ((S <<< l.shift) &&& l.up)

def pullAll (n : Nat) (ops : List (Nat×Nat)) (T : Nat) := ops.foldr (fun g t=>pull n g.1 g.2 t) T

def route (n rank : Nat) :=
  let target:=unrank n (List.range n) rank
  let result:= (List.range n).foldl (fun (state : List Nat × List (Nat×Nat)) i =>
    let j:=state.1.idxOf (target[i]?.getD n)
    if i<j ∧ j<n then
      (state.1.mapIdx (fun k v=>if k=i then state.1[j]?.getD n else if k=j then state.1[i]?.getD n else v),(i,j)::state.2)
    else state) (List.range n,[])
  result.2.reverse

def byRoute (n S T rank : Nat) :=
  let r:=route n rank
  r.all (fun c=>decide (c.1<c.2 ∧ c.2<n)) && contains (pullAll n r T) S

end SortingCapacityPilot.WordGate
namespace SortingCapacityPilot.WordGate
open Sections Checked
def reflectStep (n j S : Nat) :=
  ((S >>> 2^j) &&& ((2^(2^n)-1) ^^^ plane n j)) ||| ((S <<< 2^j) &&& plane n j)

def reflected (n : Nat) (js : List Nat) (T : Nat) := js.foldr (reflectStep n) T

end SortingCapacityPilot.WordGate
namespace SortingCapacityPilot.WordGate
open Sections Checked
def routed (n S T rank : Nat) (flip : Bool) :=
  decide (n ≤ 9 ∧ rank < fact n) && byRoute n S (if flip then reflected n (List.range n) T else T) rank

def routeWitness (t : Nat→Row) (i w mask b : Nat) : Ref → Bool
  | .trivial h => decide (b≤trivialFloor w mask h)
  | .earlier j r f => decide (j<i ∧ (t j).wires=w ∧ b≤(t j).bound) && routed w (t j).bitmap mask r f

end SortingCapacityPilot.WordGate
namespace SortingCapacityPilot.WordGate
open Sections Checked
def shifts (n j : Nat) := ((List.range n).filter (fun i=>j≤i)).reverse.map (fun i=>(i,i+1))

def offset (n : Nat) (high : Bool) := if high then 2^n else 0

def project (n j : Nat) (hi : Bool) (S : Nat) := pullAll (n+1) (shifts n j) S >>> offset n hi

def pruneWord (n src b anc : Nat) (pos : Bool) (ks : List PruneKid) :=
  let s:=ks.map PruneKid.slot
  decide (s.Nodup ∧ anc∈s ∧ 2^b<2*(s.map (fun i=>2^(boundAt ks i))).sum) &&
  ks.all (fun e=>let j:=phys n pos e.slot
    decide (e.slot≤n ∧ boundAt ks e.slot=e.bound) &&
    extremeOK (n+1) src j pos && contains (project n j pos src) e.mask)

end SortingCapacityPilot.WordGate
namespace Sorting.Nine.Compute
open SortingCapacityPilot SortingCapacityPilot.Sections SortingCapacityPilot.Checked SortingCapacityPilot.WordGate
def rows (i : Nat) : SortingCapacityPilot.Sections.Row :=
  ⟨(Sorting.Nine.table i).wires,(Sorting.Nine.table i).bound,(Sorting.Nine.table i).bitmap⟩
def one (i : Nat) (p : Packet) : Bool :=
  let r := rows i
  match p with
  | .prune pos anc kids =>
    let n := r.wires-1
    decide (r.wires=n+1 ∧ n≤8) && pruneWord n r.bitmap r.bound anc pos (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>routeWitness rows i n k.mask k.bound ref)
  | .successor h kids =>
    decide (r.wires≤9) && crossOK r.wires r.bitmap h && wordCover r.wires r.bitmap r.bound (kids.map Prod.fst) &&
      kids.all (fun (k,ref)=>routeWitness rows i r.wires k.mask k.bound ref)
def HasRows (lo hi : Nat) : Prop := ∀ i, lo≤i → i<hi → ∃ p, one i p=true
end Sorting.Nine.Compute
