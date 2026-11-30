"""Run the five consecutive terminal rows on the already tested nine-wire trial branch."""
import argparse,json,runpy,shutil,subprocess as sp,tempfile
from pathlib import Path
from hashlib import sha256

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('goal','archive','trial','seven-kernel'):p.add_argument('--'+n,type=Path,required=True)
    a=p.parse_args();here=Path(__file__).resolve().parent
    # Validate the runner before loading it, even on an otherwise correct branch.
    rr=a.trial/'hosted-trial.py'
    if sha256(rr.read_bytes()).hexdigest()!=RUNNER_SHA:raise ValueError('unexpected upstream runner')
    r=runpy.run_path(str(rr))
    with tempfile.TemporaryDirectory(prefix='pg-five-') as t:
        t=Path(t); goal=t/'goal'
        def run(cmd,cwd):sp.run(cmd,cwd=cwd,check=True)
        run(['git','clone','--no-hardlinks','--no-checkout','-q',str(a.goal.resolve()),str(goal)],t)
        run(['git','-c','advice.detachedHead=false','checkout','-q','--detach',r['BASE']],goal)
        r['prepare'](a.archive,a.seven_kernel,a.trial,goal/'Proofs')
        for f in ('FocusFiveQ.lean','FocusFiveA.lean'):
            dst=goal/'Proofs'/f
            if dst.exists():raise ValueError('target already exists')
            shutil.copyfile(here/f,dst)
        config=t/'five.json'
        config.write_text(json.dumps(dict(challenge_module='Proofs.FocusFiveQ',solution_module='Proofs.FocusFiveA',
            theorem_names=['SortingCapacityPilot.Stable9.finalFive'],permitted_axioms=['propext','Quot.sound','Classical.choice'])))
        for args in (['--check-sandbox'],['Proofs.FixedLateFault'],['--judge',str(config)]):
            run(['bash','tools/build.sh',*args],goal)
RUNNER_SHA='532e53cbec775eec0fbf41e24b26474f1a86b237f814c2dafbde7ae3d44f6405'
if __name__=='__main__':main()
