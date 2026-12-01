"""Generate the entire prefix chain and a SEPARATE five-row conditional test."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,re,runpy,tarfile,subprocess as sp

N=12359
OUT=None
def need(ok,why):
    if not ok:raise ValueError(why)
def emit(name,imps,lines):
    src=(''.join('import Proofs.'+s+'\n' for s in imps)+'namespace SortingCapacityPilot.Stable9\nopen Sections Checked\n'
         +'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+'\n'.join(lines)+'\nend SortingCapacityPilot.Stable9\n')
    path=OUT/(name+'.lean')
    need(not path.exists() or path.read_text()==src,'different pre-existing module: '+name)
    if not path.exists():path.write_text(src)
def checked_py(path,digest):
    need(sha256(path.read_bytes()).hexdigest()==digest,'wrong runner: '+str(path))
    return runpy.run_path(str(path))
def prepare(archive,seven):
    need(archive.stat().st_size==1692808 and sha256(archive.read_bytes()).hexdigest()=='9f6aec78f6d5e8ad1d19b171c146ad45fc22445570afa35c9aa10948444f48a2','wrong archive')
    seven=checked_py(seven,'e54c1e7b74b8e6c574a7312dc67e67cc7db302324b8a1733cad1a5163da48adf')
    lit=seven['lit']; children=seven['children'];crossing=seven['crossing']
    with tarfile.open(archive,'r:gz') as t:
        m=t.getmember('lean_s45/data/small/cert9.s7')
        need(m.isfile() and m.size==1144181,'wrong certificate member')
        buf=t.extractfile(m).read()
    need(sha256(buf).hexdigest()=='967cc3da7fddf51af4f2bfcb4553a49ec2d7e97f3451a8eaaba1baba0e1a815e','wrong S7 digest')
    def num(b):
        need(len(b)>0 and max(b)<128,'bad base128');return sum(x<<(7*i) for i,x in enumerate(b))
    need(num(buf[:4])==N,'wrong count')
    notes=[];weights=[];bounds=[];sizes=[];off=4
    for ix in range(N):
        w,b,k,rr=buf[off:off+4];off+=4
        need(1<=w<=9 and k<=2,'bad header')
        size=((1<<w)+6)//7;mask=num(buf[off:off+size]);off+=size
        need(mask.bit_length()<=1<<w,'bad padding')
        points={z for z in range(1<<w) if mask>>z&1};refs=[]
        for _ in range(rr):
            h=num(buf[off:off+4]);rank=num(buf[off+4:off+8]);off+=8
            tag,j=h%4,h//4
            need((tag<=1 and j<ix) or (h==2 and rank==0),'bad predecessor')
            refs.append((tag,j,rank))
        kv=[];slots=[]
        for (coord,small),(tag,j,rank) in zip(children(w,k,points),refs,strict=True):
            if tag==2:
                hint=crossing(small);floor=int(hint[0]!=hint[1]);witness='.trivial '+lit(hint)
            else:floor=bounds[j];witness=f'.earlier {j} {rank} '+('true' if tag else 'false')
            kv.append('('+lit((*coord,sum(1<<z for z in small),floor))+','+witness+')');slots.append(coord[0])
        arr='['+','.join(kv)+']'
        notes.append('.successor '+lit(crossing(points))+' '+arr if k==2 else
                     '.prune '+('false' if k else 'true')+f' {slots[0]} '+arr)
        cw=w if k==2 else w-1;sz=len(points)
        weights.append((1<<w)+rr*((1<<cw)+sz*cw)+sum(cw*sizes[j] for tag,j,r in refs if tag!=2))
        sizes.append(sz);bounds.append(b)
    need(off==len(buf),'trailing input');return notes,weights
def payload(notes,a,b):
    return f'private def pkts{a} : Array Packet := #[\n'+',\n'.join(notes[a:b])+']\n'+f'private def pkt{a} (i : Nat) : Packet := pkts{a}[i-{a}]?.getD (.prune true 0 [])'
def checked(a,b):
    return f'private theorem rowTest{a} : sectionOK (fasterRow table pkt{a}) {a} {b-a}=true := by decide +kernel'
def write_five(notes):
    a,b=N-5,N
    st='theorem finalFive (prior : Prefix table 12354) : Sorting.low_9.Statement := '
    emit('FocusFiveQ',['Stable9Table'],[st+'sorry'])
    emit('FocusFiveA',['Stable9Table','FastRowPilot'],[payload(notes,a,b),checked(a,b),st+'by',
        '  have all := extend table _ (fast_sound table pkt12354) 12354 5 prior rowTest12354',
        '  have h := all 12358 (by decide)','  unfold Claim at h',
        '  exact bitmap_excludes_short_sorter 9 _ 25 24 h (by decide)'])
def assemble(notes,weights,through):
    write_five(notes);summary=[]
    stage=0;prior_thm='emptyPrefix table'; prior_mod='Stable9Table'
    marks=[878,2291,2963,4000,5000,6000,7000,8000,9000,10000,10750,11500,12000,12354,N]
    need(through in marks,'not a checkpoint')
    for boundary in marks[:marks.index(through)+1]:
        lines=[]; tags=[]; ends=[prior_mod]*6;sums=[0]*6;a=stage
        while a<boundary:
            b=a+1;total=weights[a]
            while b<boundary and b-a<36 and total+weights[b]<=92000:
                total+=weights[b];b+=1
            lane=min(range(6),key=sums.__getitem__);nm=f'FocusBlock{a}'
            imports=list(dict.fromkeys(['Stable9Table','FastRowPilot',ends[lane]]))
            emit(nm,imports,[payload(notes,a,b),checked(a,b),
                 f'theorem move{a} : Prefix table {a} → Prefix table {b} := fun h => extend table _ (fast_sound table pkt{a}) {a} {b-a} h rowTest{a}'])
            lines+=[f'  have p{b} := move{a} p{a}'];summary.append([a,b,total,lane])
            tags.append(nm);ends[lane]=nm;sums[lane]+=total;a=b
        nm=f'FocusReached{boundary}'
        emit(nm,list(dict.fromkeys([prior_mod]+ends)),[f'theorem focusThrough{boundary} : Prefix table {boundary} := by',
            f'  have p{stage} : Prefix table {stage} := {prior_thm}',*lines,f'  exact p{boundary}'])
        stage=boundary;prior_mod=nm;prior_thm=f'focusThrough{boundary}'
    if through==N:
        emit('FocusNineAnswer',[prior_mod],['theorem fullNine : Sorting.low_9.Statement := by',
            '  have h := focusThrough12359 12358 (by decide)','  unfold Claim at h',
            '  exact bitmap_excludes_short_sorter 9 _ 25 24 h (by decide)','#print axioms fullNine'])
    print('Prepared',len(summary),'ordered blocks through',stage,flush=True)
    return summary
def main():
    global OUT
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('goal','archive','trial','seven'):p.add_argument('--'+n,required=True,type=Path)
    p.add_argument('--through',type=int,default=N);p.add_argument('--emit-only',type=Path,
        help='reconstruct and keep the inputs in a NEW directory; do not compile')
    a=p.parse_args()
    trial=checked_py(a.trial/'hosted-trial.py','532e53cbec775eec0fbf41e24b26474f1a86b237f814c2dafbde7ae3d44f6405')
    notes,weights=prepare(a.archive,a.seven/'generate.py')
    with TemporaryDirectory(prefix='pg-nine-full-') as td:
        g=Path(td)/'goal'
        if a.emit_only:
            OUT=a.emit_only;OUT.mkdir(parents=True,exist_ok=False)
        else:
            sp.run(['git','clone','-q','--no-checkout','--no-hardlinks',str(a.goal.resolve()),str(g)],check=True)
            sp.run(['git','-c','advice.detachedHead=false','checkout','-q','--detach',trial['BASE']],cwd=g,check=True)
            OUT=g/'Proofs'
        trial['prepare'](a.archive,a.seven/'kernel',a.trial,OUT)
        assemble(notes,weights,a.through)
        if not a.emit_only:
            for args in (['--check-sandbox'],['Proofs.FocusNineAnswer' if a.through==N else f'Proofs.FocusReached{a.through}']):
                sp.run(['bash','tools/build.sh',*args],cwd=g,check=True)
if __name__=='__main__':main()
