"""Prepare or judge one private, exact-format auxiliary. No writes to the input repo."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,shutil,subprocess as sp,sys
PINS={'register_model.py':'31fab240bbd5aa4048e0cfd6bcc6967aa42c1df2d453d8b84ab848be9b9c6d2b',
      'NineSemantics.lean':'c3aa2acdfb5dce04da1261c4f0ab9b8fdfe5a9820fe8b8f41746a26a08ee1209',
      'NineCompute.lean':'7971872722993e73bf251c931269c9b6cbbcae60d488dd6924fc9e3be9416017',
      'nine_witness_sound.lean':'4695e9ec221ef14eccb861073fbecd6f7c129c5d711dc5cdebdc6e2230fbf986',
      'reproduce_leaf.py':'995f8501aeafc33bd4c5bbc6ae96f5d3e3957666dbd48c213d790d60a0c448b0'}
PIN='d4dd8d314dcf40204e16b455371afa127aceb1a8'
LATE='49ede4189430a3910b3d5060a5416dc10dd5428cdeaf7cae92c6762ed1b4890d'
def need(ok,msg):
    if not ok:raise ValueError(msg)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('goal','inputs','old-packet'):p.add_argument('--'+arg,required=True,type=Path)
    p.add_argument('--case',choices=['rule','late46'],default='rule')
    p.add_argument('--preflight-only',action='store_true');a=p.parse_args()
    here=Path(__file__).resolve().parent;old=a.old_packet.resolve()
    for n,h in PINS.items():
        d=old if n in ('register_model.py','NineSemantics.lean') else here
        need(sha256((d/n).read_bytes()).hexdigest()==h,'wrong packet source: '+n)
    with TemporaryDirectory(prefix='nine-witness-host-') as tmp:
        t=Path(tmp);g=t/'goal'
        def run(cmd):sp.run(cmd,cwd=g,check=True)
        sp.run(['git','clone','--no-checkout','--no-hardlinks','-q',str(a.goal.resolve()),str(g)],check=True)
        run(['git','-c','advice.detachedHead=false','checkout','-q','--detach',PIN])
        run([sys.executable,str(old/'register_model.py'),str(g),str(a.inputs.resolve())])
        shutil.copyfile(here/'NineCompute.lean',g/'Sorting/NineCompute.lean')
        if a.case=='rule':
            role='nine_witness_sound';uses=['vv'];target='∀ i, i<12359 → ∀ p, Sorting.Nine.Compute.one i p=true → Sorting.Nine.Prefix i → Sorting.Nine.rowClaim (Sorting.Nine.table i)'
        else:
            role='nine_w12287_12333';uses=[];target='Sorting.Nine.Compute.HasRows 12287 12333'
        s=g/'Sorting/Statements.lean';s.write_text('import Sorting.NineCompute\n'+s.read_text()+f'\nabbrev Sorting.{role}.Statement := {target}\n')
        (g/f'proving-ground/problems/{role}.toml').write_text(f'id = "{role}"\nkind = "settle"\ntheorem = "Sorting.{role}"\nstatement = "Sorting.{role}.Statement"\nlevel = "hard"\nplaces = 2\nuses = {json.dumps(uses)}\nfidelity = "unreviewed"\nnote = "Private resource calibration."\n[source]\nid = "Harder certificate in the S7 archive"\nin_words = "Private resource calibration."\n')
        run([sys.executable,'tools/make_challenges.py']);run([sys.executable,'tools/make_challenges.py','--check'])
        src=g/f'Proofs/{role}.lean';need(not src.exists(),'answer already present')
        if a.case=='rule':shutil.copyfile(here/'nine_witness_sound.lean',src);expected=PINS['nine_witness_sound.lean']
        else:
            expected=LATE;run([sys.executable,str(here/'reproduce_leaf.py'),'--inputs',str(a.inputs.resolve()),'--from-row','12287','--to-row','12333','--mode','literal','--out',str(src),'--expected-sha256',expected])
        need(sha256(src.read_bytes()).hexdigest()==expected,'wrong answer')
        need(f'theorem Sorting.{role} : Sorting.{role}.Statement :=' in src.read_text(),'wrong named statement')
        run([sys.executable,'tools/make_challenges.py','--jobs',str(t/'jobs.json')])
        job=next(j for j in json.loads((t/'jobs.json').read_text()) if j['solution_module']=='Proofs.'+role)
        job.pop('label',None);(t/'job.json').write_text(json.dumps(job))
        print(role,'bytes',src.stat().st_size,'sha256',expected,flush=True)
        run(['bash','tools/build.sh','--check-sandbox'])
        if not a.preflight_only:run(['bash','tools/build.sh','--judge',str(t/'job.json')])
if __name__=='__main__':main()
