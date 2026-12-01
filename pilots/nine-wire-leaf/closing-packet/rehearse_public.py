"""Reproduce an actual generated closing proof, in a disposable copy only.

--preflight-only installs and checks source hashes without running inference or a
judge. The optional whole case is a resource diagnostic, not a submission.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,sys,subprocess as sp,json,shutil,importlib.util,os

def need(x,msg):
    if not x:raise ValueError(msg)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def checked(p,h):
    need(p.is_file() and digest(p)==h,'incorrect packet source: '+str(p));return p
def load(name,p):
    s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('goal','inputs','old-packet','witness-packet'):p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--case',choices=['tail','whole'],default='tail')
    p.add_argument('--preflight-only',action='store_true');p.add_argument('--throttle-build',action='store_true');a=p.parse_args()
    if a.case=='whole' and not a.preflight_only:
        cg=Path('/sys/fs/cgroup')
        def limit(n):
            x=(cg/n).read_text().strip()
            return int(x) if x.isdigit() else float('inf')
        need(limit('memory.max')<=10*2**30 and limit('memory.swap.max')==0 and limit('pids.max')<=4096 and len(os.sched_getaffinity(0))<=4,
             'Whole replay needs a disposable capped cgroup (<=10 GiB, no swap, <=4096 tasks, <=4 CPUs). Use --preflight-only otherwise.')
    here=Path(__file__).resolve().parent;old=a.old_packet.resolve();w=a.witness_packet.resolve()
    man=json.loads((here/'closing-plan.json').read_text())
    for base,k in [(here,'here'),(w,'witness'),(old,'old')]:
        for n,h in man[k].items():checked(base/n,h)
    tree=load('tree',here/'registry_tree.py');gen=load('witness',w/'reproduce_leaf.py');gen.P=a.inputs.resolve()
    records=man['ranges'];ls=[(x['a'],x['b']) for x in records if x['b']<=12354]
    o={tree.wid(x['a'],x['b']):x for x in records}
    with TemporaryDirectory(prefix='nine-closing-') as tmp:
        t=Path(tmp);g=t/'goal'
        def run(args):sp.run(args,check=True,cwd=g)
        sp.run(['git','clone','-q','--no-checkout','--no-hardlinks',str(a.goal.resolve()),str(g)],check=True)
        run(['git','-c','advice.detachedHead=false','checkout','-q','--detach',tree.PIN])
        run([sys.executable,str(old/'register_model.py'),str(g),str(gen.P)])
        _,groups=tree.materialize(g,w/'NineCompute.lean',ls)
        cuts={par:(c,kids) for c,(par,kids,_) in groups.items()}
        cuts['low_9']=('low_9_by_certificate',['nine_head','nine_tail5'])
        seen=set()
        def install(n):
            if n in seen:return
            dep=g/'Proofs'/(n+'.lean');need(not dep.exists(),'occupied '+n)
            if n in cuts:
                c,kids=cuts[n]
                for k in kids:install(k)
                run([sys.executable,'tools/make_challenges.py','--closing',c])
            elif n=='nine_witness_sound':shutil.copyfile(w/'nine_witness_sound.lean',dep)
            elif n=='nine_root_bridge':shutil.copyfile(here/'nine_root_bridge.lean',dep)
            else:
                r=o[n];aa,bb=r['a'],r['b']
                f={'literal':gen.compute,'compact':gen.answer,'page12':gen.pageAnswer}[r['mode']]
                dep.write_text(gen.canonical(f(aa,bb,n),n,aa,bb))
                checked(dep,r['sha256'])
            checked(dep,man['modules'][n]);seen.add(n)
        target='nine_tail5' if a.case=='tail' else 'low_9';install(target)
        if a.throttle_build:
            f=g/'lakefile.toml';s=f.read_text();key='name = "Proofs"\n';need(s.count(key)==1,'unknown Lake layout')
            f.write_text(s.replace(key,key+'moreLeanArgs = ["-j1", "-DElab.async=false"]\n'))
        run([sys.executable,'tools/make_challenges.py','--jobs',str(t/'jobs.json')])
        j=next(x for x in json.loads((t/'jobs.json').read_text()) if x['solution_module']=='Proofs.'+target)
        j.pop('label',None);jf=t/'job.json';jf.write_text(json.dumps(j))
        run(['bash','tools/build.sh','--check-sandbox'])
        print(target,len(seen),'source modules match',digest(g/'Proofs'/(target+'.lean')),flush=True)
        if not a.preflight_only:run(['bash','tools/build.sh','--judge',str(jf)])
if __name__=='__main__':main()
