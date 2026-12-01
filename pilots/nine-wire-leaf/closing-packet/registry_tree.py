"""Add ONLY definitions, problem declarations, and cut implications to the two-child
rehearsal. No answer is installed. This script does not push, lease or submit.
"""
from pathlib import Path
import argparse,hashlib,json,re,subprocess as sp
PIN='d4dd8d314dcf40204e16b455371afa127aceb1a8'
S7='967cc3da7fddf51af4f2bfcb4553a49ec2d7e97f3451a8eaaba1baba0e1a815e'
COMPUTE_SHA='7971872722993e73bf251c931269c9b6cbbcae60d488dd6924fc9e3be9416017'
def put(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        if p.read_text()!=s:raise ValueError('Refusing to overwrite '+str(p))
    else:p.write_text(s)
def wid(a,b):return f'nine_w{a}_{b}'
def design(leaves):
    if not (leaves and leaves[0][0]==0 and leaves[-1][1]==12354 and all(a<b for a,b in leaves) and all(b==c for (_,b),(c,_) in zip(leaves,leaves[1:]))):
        raise ValueError('not a partition of the head')
    problems={};cuts={};decl=[]
    def prob(pid,body,desc,uses=()):
        if pid not in problems:
            problems[pid]=(desc,list(uses))
            decl.append('abbrev Sorting.'+pid+'.Statement := '+body)
    def cut(parent,children,body):
        assert len(children)==len(set(children)) and 2<=len(children)<=8
        pid=parent+'_by_evidence'
        sig=' '.join(f'(h{i+1} : Sorting.{c}.Statement)' for i,c in enumerate(children))
        theorem=f'import Sorting.Statements\n\ntheorem Sorting.{pid} {sig} : Sorting.{parent}.Statement := '+body+'\n'
        cuts[pid]=(parent,children,theorem)
    def rangeprob(a,b):
        k=wid(a,b);prob(k,f'Sorting.Nine.Compute.HasRows {a} {b}',f'Every fixed row with index {a} through {b-1} inclusive has an accepted witness.');return k
    def tree(ls):
        a,b=ls[0][0],ls[-1][1];parent=rangeprob(a,b)
        if len(ls)==1:return parent
        n=min(8,len(ls));groups=[ls[len(ls)*i//n:len(ls)*(i+1)//n] for i in range(n)]
        kids=[tree(g) for g in groups]
        lines=['by','  intro i lo hi']
        for j,g in enumerate(groups[:-1],1):
            lines += [f'  by_cases t{j} : i < {g[-1][1]}',f'  · exact h{j} i (by omega) t{j}']
        lines += [f'  exact h{n} i (by omega) hi']
        cut(parent,kids,'\n'.join(lines));return parent
    rules='nine_witness_sound';bridge='nine_root_bridge'
    prob(rules,'∀ i, i<12359 → ∀ p, Sorting.Nine.Compute.one i p=true → Sorting.Nine.Prefix i → Sorting.Nine.rowClaim (Sorting.Nine.table i)',
         'A successful decoded witness, together with all earlier claims, proves the corresponding row claim.',['vv'])
    prob(bridge,'Sorting.Nine.rowClaim (Sorting.Nine.table 12358) → Sorting.low_9.Statement',
         'The fixed terminal row implies that 24 comparators cannot sort nine wires.',['vv'])
    head=tree(leaves);tail=rangeprob(12354,12359)
    cut('nine_head',[rules,head],'''by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨p,hp⟩ := h2 i (Nat.zero_le _) hi
    apply h1 i (by omega) p hp
    intro j hj
    exact ih j hj (Nat.lt_trans hj hi)''')
    cut('nine_tail5',[rules,tail,bridge],'''by
  intro prior
  have all (i : Nat) (hi : i<12359) : Sorting.Nine.rowClaim (Sorting.Nine.table i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i<12354
      · exact prior i early
      · obtain ⟨p,hp⟩ := h2 i (by omega) hi
        apply h1 i hi p hp
        intro j hj
        exact ih j hj (Nat.lt_trans hj hi)
  exact h3 (all 12358 (by decide))''')
    return problems,cuts,'\n'.join(decl)+'\n'
def materialize(g,proofdata,leaves):
    if sp.check_output(['git','rev-parse','HEAD'],cwd=g,text=True).strip()!=PIN or sp.run(['git','symbolic-ref','-q','HEAD'],cwd=g,stdout=sp.DEVNULL).returncode==0:
        raise ValueError('use a disposable detached checkout at '+PIN)
    if not (g/'Cuts/low_9_by_certificate.lean').exists():raise ValueError('apply the data-only two-child register_model.py rehearsal first')
    if sp.check_output(['git','status','--porcelain','--','Proofs'],cwd=g).strip():raise ValueError('new answers do not belong on the registry branch')
    data=proofdata.read_text()
    if hashlib.sha256(data.encode()).hexdigest()!=COMPUTE_SHA:raise ValueError('incorrect data-only checker')
    put(g/'Sorting/NineCompute.lean',data)
    probs,cuts,decl=design(leaves)
    s=g/'Sorting/Statements.lean';t=s.read_text()
    if 'import Sorting.NineCompute' not in t:s.write_text('import Sorting.NineCompute\n'+t+'\n'+decl)
    elif not t.endswith(decl):raise ValueError('existing plan differs')
    for pid,(desc,uses) in probs.items():
        put(g/f'proving-ground/problems/{pid}.toml',f'id = "{pid}"\nkind = "settle"\ntheorem = "Sorting.{pid}"\nstatement = "Sorting.{pid}.Statement"\nlevel = "hard"\nplaces = 2\nuses = {json.dumps(uses)}\nfidelity = "unreviewed"\nnote = "{desc}"\n\n[source]\nid = "Harder, S7 nine-wire data, SHA-256 {S7}"\nin_words = "{desc}"\n')
    for cid,(par,kids,src) in cuts.items():
        put(g/f'proving-ground/cuts/{cid}.toml',f'id = "{cid}"\nparent = "{par}"\nchildren = {json.dumps(kids)}\ntheorem = "Sorting.{cid}"\n')
        put(g/f'Cuts/{cid}.lean',src)
    for args in ([],['--check']):sp.run(['python3','tools/make_challenges.py',*args],cwd=g,check=True)
    return probs,cuts
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('registration',type=Path);p.add_argument('manifest',type=Path);p.add_argument('--checker',type=Path,default=Path('NineCompute.lean'));a=p.parse_args()
    records=json.loads(a.manifest.read_text())['leaves'];leaves=[(r['a'],r['b']) for r in records]
    materialize(a.registration,a.checker,leaves)
