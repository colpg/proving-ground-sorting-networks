"""Select one range in the public closing rehearsal; no registration, no lease."""
import hashlib,sys
from pathlib import Path
def main():
    if len(sys.argv)<4:raise SystemExit('usage: python3 leaf_host.py PATH/TO/rehearse_public.py LEAF_ID [standard runner arguments]')
    _,name,target,*args=sys.argv
    if not (target.startswith('nine_w') and target[6:].replace('_','').isdigit() and target.count('_')==2):raise ValueError('not a leaf ID')
    if '--case' in args:raise ValueError('provide only the leaf ID')
    p=Path(name).resolve();s=p.read_bytes()
    if hashlib.sha256(s).hexdigest()!='609a4d747eff86a48e161c5342d6bd660b18bb4bb8171337783819a8975d9188':raise ValueError('different base runner')
    key="target='nine_tail5' if a.case=='tail' else 'low_9';install(target)"
    code=s.decode();assert code.count(key)==1
    code=code.replace(key,'target='+repr(target)+";need(target in o,'range not in plan');install(target)")
    sys.argv=[str(p),*args];exec(compile(code,str(p),'exec'),{'__name__':'__main__','__file__':str(p)})
if __name__=='__main__':main()
