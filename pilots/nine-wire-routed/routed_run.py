"""Optional fallback on the same five-row statement; use only if the baseline is costly."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,re,subprocess as s

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--goal',type=Path,required=True)
    p.add_argument('--inputs',type=Path,required=True,help='the public result of focus.py --emit-only inputs')
    p.add_argument('--emit-only',type=Path,help='write the exact new verifier files into a new directory; do not compile')
    p.add_argument('--preflight-only',action='store_true',help='construct the exact job and check the sandbox; do not run the proof')
    a=p.parse_args(); here=Path(__file__).resolve().parent; data=a.inputs
    extra=json.loads((here/'routed-modules.json').read_text())
    assert len(extra)==28 and all(re.fullmatch('Focus[A-Za-z0-9]+',k) for k in extra)
    old=(data/'FocusFiveA.lean').read_bytes()
    if sha256(old).hexdigest()!='6c322f19201dcce9f20e654a710e23b224c7c4a725c372b6178964659b529398':raise ValueError('wrong source for the frozen trial')
    src=old.decode().replace('import Proofs.FastRowPilot','import Proofs.FocusRoutes').replace('fasterRow table pkt12354','WordGate.newRow table pkt12354').replace('fast_sound table pkt12354','WordGate.new_sound table pkt12354')
    extra['FocusFiveRouted']=src
    def emit(directory):
        for name,body in extra.items():
            with (directory/(name+'.lean')).open('x') as f:f.write(body)
    if a.emit_only:
        a.emit_only.mkdir(parents=True,exist_ok=False);emit(a.emit_only);return
    with TemporaryDirectory(prefix='pg-routed-trial-') as tmp:
        t=Path(tmp);g=t/'goal';run=lambda cmd:s.run(cmd,cwd=g,check=True)
        s.run(['git','clone','--no-hardlinks','--no-checkout','-q',str(a.goal.resolve()),str(g)],check=True)
        run(['git','-c','advice.detachedHead=false','checkout','-q','--detach','c45260f0021f874098e9654a6ad9b5aa2d839aae'])
        # Materialize only dependencies used by this job, never the full-proof answer or an unrelated challenge.
        def copy(name):
            f=g/'Proofs'/(name+'.lean')
            if f.exists():return
            if name in extra:
                text=extra[name]
            else:
                text=(data/(name+'.lean')).read_text()
            for dep in re.findall(r'^import Proofs\.(\w+)$',text,re.M):copy(dep)
            with f.open('x') as out:out.write(text)
        for name in ('FocusFiveQ','FocusFiveRouted','FixedLateFault'):copy(name)
        job=t/'job.json';job.write_text(json.dumps(dict(challenge_module='Proofs.FocusFiveQ',solution_module='Proofs.FocusFiveRouted',theorem_names=['SortingCapacityPilot.Stable9.finalFive'],permitted_axioms=['propext','Quot.sound','Classical.choice'])))
        run(['bash','tools/build.sh','--check-sandbox'])
        if a.preflight_only:return
        for args in (['Proofs.FixedLateFault'],['--judge',str(job)]):run(['bash','tools/build.sh',*args])
if __name__=='__main__':main()
