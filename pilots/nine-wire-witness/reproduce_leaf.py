"""Reproduce one fixed-table witness leaf offline, using the published focus.py --emit-only inputs output.
Refuses changed inputs and existing output files. Does not contact the ledger."""
from pathlib import Path
from functools import cache
import argparse,hashlib,re
N=12359
P=None
def need(ok,why):
    if not ok:raise ValueError(why)
def digest(paths):
    h=hashlib.sha256()
    for p in sorted(paths):h.update(p.name.encode()+bytes([0])+p.read_bytes())
    return h.hexdigest()
@cache
def notes():
    blocks=list(P.glob('FocusBlock*.lean'))
    need(len(blocks)==997 and digest(blocks)=='4dbd11d9c89be52f601b509d329049457ac34e739102287a114f1476f7719a72','wrong witness blocks')
    tables=list(P.glob('Stable9Rows*.lean'))+[P/'Stable9Table.lean']
    need(len(tables)==10 and digest(tables)=='7196ef85c4a4b1c1168b6f8441a1ede12dd1f0dd6c78507ffd264ef28c875088','wrong public table')
    arr=[]
    for f in sorted(blocks,key=lambda f:int(f.stem[10:])):
        need(len(arr)==int(f.stem[10:]),'not a contiguous certificate')
        text=f.read_text().split(' : Array Packet := #[\n',1)[1].split(']\nprivate def pkt',1)[0]
        arr+=text.split(',\n')
    need(len(arr)==N,'wrong length');return arr

def compute(a,b,role=None):
    """A balanced tree of proof terms. Cases use their actual row index and packet."""
    role=role or f'nine_w{a}_{b}';target=f'Sorting.Nine.Compute.HasRows {a} {b}'
    out=['import Sorting.Statements','namespace Sorting.Nine.Witness','open SortingCapacityPilot SortingCapacityPilot.Checked Sorting.Nine.Compute',
         'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    for i in range(a,b):
        out+=[f'private def p{i} : Packet := '+notes()[i],
              f'private theorem w{i} : ∃ p, one {i} p = true := ⟨p{i}, by decide +kernel⟩']
    out+=['private theorem single (a : Nat) (w : ∃ p, one a p = true) : HasRows a (a+1) := by',
          '  intro i lo hi','  have e : i = a := by omega','  subst i','  exact w',
          'private theorem combine {a m b : Nat} (l : HasRows a m) (r : HasRows m b) : HasRows a b := by',
          '  intro i lo hi; by_cases h : i<m','  · exact l i lo h','  · exact r i (by omega) hi']
    def tree(a,b):
        if b==a+1:
            return f'(single {a} w{a})'
        m=(a+b)//2;l=tree(a,m);r=tree(m,b)
        name=f'b{a}_{b}';out.append(f'private theorem {name} : HasRows {a} {b} := combine (m:={m}) {l} {r}')
        return name
    t=tree(a,b)
    out+=['end Sorting.Nine.Witness','open Sorting.Nine.Witness',f'theorem Sorting.{role} : {target} := {t}']
    return '\n'.join(out)+'\n'

def hint(h):u,v,i,j=h;return u+(v<<9)+(i<<18)+(j<<22)

def unhint(h):return (h%512,(h>>9)%512,(h>>18)%16,(h>>22)%16)

def physical_image(n,S,a,b):
    return sum(1<<v for v in {x if not ((x>>a)&1 and not (x>>b)&1) else x^(1<<a)^(1<<b) for x in range(1<<n) if S>>x&1})

def physical_project(n,S,j,pos):
    low=(1<<j)-1
    return sum(1<<((x&low)|((x>>(j+1))<<j)) for x in range(1<<n) if S>>x&1 and (x>>j)&1==int(pos))

rx=re.compile('\\(⟨([\\d,]+)⟩,\\.(?:earlier (\\d+) (\\d+) (true|false)|trivial ⟨([\\d,]+)⟩)\\)')

@cache
def encode():
    rows=[]
    for f in sorted(P.glob('Stable9Rows*.lean'),key=lambda f:int(f.stem[11:])):
        rows+= [tuple(map(int,word.split(','))) for word in re.findall(r'⟨(\d+,\d+,\d+)⟩',f.read_text())]
    need(len(rows)==12359,'wrong row count');out=[];counts=[]
    for i,line in enumerate(notes()):
        w,b,S=rows[i];prefix,k=line.split(' [',1);kp=k[:-1]
        if prefix.startswith('.successor'):
            cross=tuple(map(int,re.search(r'⟨([\d,]+)⟩',prefix)[1].split(',')))
            h=2+4*hint(cross);assert unhint(h//4)==cross;succ=True
        else:
            _,pos,anchor=prefix.split();pos=pos=='true';anchor=int(anchor);h=int(not pos)+4*anchor;succ=False
        codes=[]
        ms=list(rx.finditer(kp));need(','.join(m[0] for m in ms)==kp,'unparsed witness list')
        for m in ms:
            xy=list(map(int,m[1].split(',')));a=xy[0];z=xy[1] if succ else 0
            mask=physical_image(w,S,a,z) if succ else physical_project(w,S,a if pos else w-1-a,pos)
            need(mask==xy[-2],f'bad reconstructed child at {i}')
            if m[2] is not None:
                j=int(m[2]);r=int(m[3]);tag=int(m[4]=='true');payload=j+(r<<14)
                need(j<i and 0<=r<362880 and rows[j][1]==xy[-1],'bad reference')
            else:
                cross=tuple(map(int,m[5].split(',')));tag=2;payload=hint(cross)
                u,v,x,y=cross
                floor=int(u<1<<(w if succ else w-1) and v<1<<(w if succ else w-1) and x<(w if succ else w-1) and y<(w if succ else w-1) and all([mask>>u&1,mask>>v&1,u>>x&1,not(v>>x&1),v>>y&1,not(u>>y&1)]))
                need(unhint(payload)==cross and floor==xy[-1],'wrong trivial bound')
            code=a+(z<<4)+(tag<<8)+(payload<<10)
            assert (code%16,(code>>4)%16,(code>>8)%4,code>>10)==(a,z,tag,payload)
            codes.append(code)
        out.append((h,codes));counts.append(len(codes))
    return out

COMMON='import Sorting.Statements\nnamespace Sorting.Nine.CompactAnswer\nopen SortingCapacityPilot SortingCapacityPilot.Sections SortingCapacityPilot.Checked SortingCapacityPilot.WordGate Sorting.Nine.Compute\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nprivate def unpackHint (v : Nat) : CrossHint := ⟨v%512,v/512%512,v/262144%16,v/4194304%16⟩\nprivate def refOf (x : Nat) : Ref :=\n  let tag:=x/256%4; let v:=x/1024\n  if tag=2 then .trivial (unpackHint v) else .earlier (v%16384) (v/16384) (decide (tag=1))\nprivate def floorOf (w m : Nat) : Ref → Nat\n  | .trivial h => trivialFloor w m h\n  | .earlier j _ _ => (rows j).bound\nprivate def decode (i h : Nat) (codes : List Nat) : Packet :=\n  let r:=rows i\n  if h%4=2 then .successor (unpackHint (h/4)) (codes.map fun x=>\n    let a:=x%16;let b:=x/16%16;let ref:=refOf x;let m:=image r.bitmap (layout r.wires a b)\n    (⟨a,b,m,floorOf r.wires m ref⟩,ref))\n  else\n    let pos:=decide (h%4=0);let n:=r.wires-1\n    .prune pos (h/4) (codes.map fun x=>\n      let a:=x%16;let ref:=refOf x;let m:=(project n (phys n pos a) pos r.bitmap) &&& (2^(2^n)-1)\n      (⟨a,m,floorOf n m ref⟩,ref))\nprivate theorem singleton (a : Nat) (w : ∃ p, one a p=true) : HasRows a (a+1) := by\n  intro i lo hi\n  have e : i=a := by omega\n  subst i\n  exact w\nprivate theorem join {a m b : Nat} (l : HasRows a m) (r : HasRows m b) : HasRows a b := by\n  intro i lo hi\n  by_cases h : i<m\n  · exact l i lo h\n  · exact r i (by omega) hi\n'

def answer(a,b,role):
    rows=encode();out=[COMMON]
    for i in range(a,b):
        h,cs=rows[i];codes='['+','.join(map(str,cs))+']'
        out += [f'private def x{i} := decode {i} {h} {codes}',
                f'private theorem w{i} : HasRows {i} {i+1} := singleton {i} ⟨x{i},by decide +kernel⟩']
    def tr(a,b):
        if b==a+1:return f'w{a}'
        m=(a+b)//2;l=tr(a,m);r=tr(m,b);n=f't{a}_{b}'
        out.append(f'private theorem {n} : HasRows {a} {b} := join {l} {r}');return n
    result=tr(a,b)
    out+=['end Sorting.Nine.CompactAnswer',f'theorem Sorting.{role} : Sorting.Nine.Compute.HasRows {a} {b} := Sorting.Nine.CompactAnswer.{result}']
    return '\n'.join(out)+'\n'

PAGES='\nprivate abbrev Entries := Array (Nat × List Nat)\nprivate def packetAt (a j : Nat) (xs : Entries) :=\n  let t:=xs[j]?.getD (3,[])\n  decode (a+j) t.1 t.2\nprivate def pageOK (a n : Nat) (xs : Entries) :=\n  (xs.size==n) && (List.range n).all (fun j=>one (a+j) (packetAt a j xs))\nprivate theorem checkedPage (a n : Nat) (xs : Entries) (ok : pageOK a n xs=true) : HasRows a (a+n) := by\n  intro i lo hi\n  have j : i-a<n := by omega\n  have e : a+(i-a)=i := by omega\n  simp only [pageOK,Bool.and_eq_true] at ok\n  have h := List.all_eq_true.mp ok.2 (i-a) (List.mem_range.mpr j)\n  refine ⟨packetAt a (i-a) xs,?_⟩\n  simpa only [e] using h\n'

def pageAnswer(a,b,role,chunk=12):
    rs=encode();out=[COMMON,PAGES];pieces=[]
    for x in range(a,b,chunk):
        y=min(x+chunk,b);data=[]
        for i in range(x,y):
            h,cs=rs[i];data.append(f'({h},['+','.join(map(str,cs))+'])')
        out.append(f'private def pg{x} : Entries := #[\n'+',\n'.join(data)+']')
        out.append(f'private theorem seg{x} : HasRows {x} {y} := checkedPage {x} {y-x} pg{x} (by decide +kernel)')
        pieces.append((x,y,f'seg{x}'))
    def tr(items):
        if len(items)==1:return items[0][2]
        m=len(items)//2;l=tr(items[:m]);r=tr(items[m:]);x=items[0][0];y=items[-1][1]
        name=f'l{x}_{y}';out.append(f'private theorem {name} : HasRows {x} {y} := join {l} {r}');return name
    root=tr(pieces)
    out+=['end Sorting.Nine.CompactAnswer',f'theorem Sorting.{role} : Sorting.Nine.Compute.HasRows {a} {b} := Sorting.Nine.CompactAnswer.{root}']
    return '\n'.join(out)+'\n'

def canonical(src,role,a,b):
    old=f'theorem Sorting.{role} : Sorting.Nine.Compute.HasRows {a} {b} :='
    new=f'theorem Sorting.{role} : Sorting.{role}.Statement :='
    assert src.count(old)==1;return src.replace(old,new)


def main():
    global P
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,required=True)
    p.add_argument('--from-row',dest='a',type=int,required=True)
    p.add_argument('--to-row',dest='b',type=int,required=True,help='exclusive end')
    p.add_argument('--mode',choices=['literal','compact','page12'],required=True)
    p.add_argument('--expected-sha256',required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();P=a.inputs
    need(0<=a.a<a.b<=N,'out-of-range interval')
    role=f'nine_w{a.a}_{a.b}'
    fn={'literal':compute,'compact':answer,'page12':pageAnswer}[a.mode]
    src=canonical(fn(a.a,a.b,role),role,a.a,a.b).encode()
    sha=hashlib.sha256(src).hexdigest()
    need(len(src)<=262144 and sha==a.expected_sha256,'source exceeds limit or does not match the published leaf digest')
    with a.out.open('xb') as fd:fd.write(src)
    print(role,len(src),sha)
if __name__=='__main__':main()
