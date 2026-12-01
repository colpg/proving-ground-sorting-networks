"""Materialize a PRIVATE two-child registration rehearsal in a clean sorting checkout.

Only semantic vocabulary and immutable table rows enter the statement library.
Answers remain separate. No ledger or network writes.
"""
from pathlib import Path
from hashlib import sha256
import re,json,subprocess as sp
import argparse
H=Path(__file__).resolve().parent
def digest(paths):
    h=sha256()
    for f in sorted(paths):h.update(f.name.encode()+bytes([0])+f.read_bytes())
    return h.hexdigest()
def put(p,content):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists() and p.read_text()!=content:raise ValueError(f'Refusing overwrite: {p}')
    if not p.exists():p.write_text(content)
def main():
    p=argparse.ArgumentParser();p.add_argument('goal',type=Path);p.add_argument('data',type=Path)
    p.add_argument('--candidate',action='store_true');a=p.parse_args();g=a.goal;s=a.data
    base=sp.check_output(['git','rev-parse','HEAD'],cwd=g,text=True).strip()
    if base!='d4dd8d314dcf40204e16b455371afa127aceb1a8' or sp.run(['git','symbolic-ref','-q','HEAD'],cwd=g,stdout=sp.DEVNULL).returncode==0:
        raise ValueError('Use a disposable detached checkout at the documented pin.')
    if not (g/'Sorting/NineSemantics.lean').exists() and sp.check_output(['git','status','--porcelain'],cwd=g).strip():
        raise ValueError('The initial disposable checkout must be clean.')
    arrays=sorted(s.glob('Stable9Rows*.lean'))+[s/'Stable9Table.lean']
    if len(arrays)!=10 or digest(arrays)!='7196ef85c4a4b1c1168b6f8441a1ede12dd1f0dd6c78507ffd264ef28c875088':
        raise ValueError('Not the canonical complete row table')
    put(g/'Sorting/NineSemantics.lean',(H/'NineSemantics.lean').read_text())
    for path in arrays:
        text=path.read_text().replace('import Proofs.HarderCheckedRow','import Sorting.NineSemantics').replace(
            'import Proofs.Stable9Rows','import Sorting.NineRows').replace('namespace SortingCapacityPilot.Stable9','namespace Sorting.Nine').replace(
            'end SortingCapacityPilot.Stable9','end Sorting.Nine').replace('open Sections Checked\n','')
        assert not any(bad in text for bad in ('sorry','theorem','axiom','import Proofs.'))
        put(g/'Sorting'/path.name.replace('Stable9','Nine'),text)
    stm=g/'Sorting/Statements.lean';text=stm.read_text()
    if 'import Sorting.NineTable' not in text:
        assert text.startswith('import Sorting.Defs\n')
        text=text.replace('import Sorting.Defs\n','import Sorting.Defs\nimport Sorting.NineTable\n',1)
        # The tail depends on the original problem's exact statement. Keep these
        # declarations in the goal's umbrella *after* the original definition.
        text+='\nnamespace Sorting.Nine\ndef Prefix (k : Nat) := ∀ i, i < k → rowClaim (table i)\nend Sorting.Nine\n'
        text+='abbrev Sorting.nine_head.Statement := Sorting.Nine.Prefix 12354\n'
        text+='abbrev Sorting.nine_tail5.Statement := Sorting.Nine.Prefix 12354 → Sorting.low_9.Statement\n'
        stm.write_text(text)
    for pid,uses,explain in [
        ('nine_head',[],'Every one of the first 12,354 fixed-table claims holds.'),
        ('nine_tail5',['vv'],'Those claims imply the official nine-wire lower bound via the five terminal rows.')]:
        put(g/f'proving-ground/problems/{pid}.toml',f'id = "{pid}"\nkind = "settle"\ntheorem = "Sorting.{pid}"\nstatement = "Sorting.{pid}.Statement"\nlevel = "hard"\nplaces = 2\nuses = {json.dumps(uses)}\nfidelity = "unreviewed"\nnote = "Auxiliary for low_9. {explain}"\n\n[source]\nid = "Harder certificate, S7 nine-wire data, SHA-256 967cc3da7fddf51af4f2bfcb4553a49ec2d7e97f3451a8eaaba1baba0e1a815e"\nin_words = "{explain}"\n')
    put(g/'proving-ground/cuts/low_9_by_certificate.toml','id = "low_9_by_certificate"\nparent = "low_9"\nchildren = ["nine_head", "nine_tail5"]\ntheorem = "Sorting.low_9_by_certificate"\n')
    put(g/'Cuts/low_9_by_certificate.lean','import Sorting.Statements\n\ntheorem Sorting.low_9_by_certificate (h : Sorting.nine_head.Statement) (t : Sorting.nine_tail5.Statement) : Sorting.low_9.Statement := t h\n')
    sp.run(['python3','tools/make_challenges.py'],cwd=g,check=True)
    sp.run(['python3','tools/make_challenges.py','--check'],cwd=g,check=True)
    if not a.candidate:return
    # Flatten only our generic ordinary Lean proof modules (not the row table).
    # VV is an already accepted, explicit prerequisite of this leaf.
    mods=[];seen=set()
    def add(n):
        if n=='vv' or n in seen:return
        seen.add(n);src=(s/(n+'.lean')).read_text()
        for dep in re.findall('^import Proofs\\.(\\w+)$',src,re.M):add(dep)
        stripped=re.sub('^import [^\n]+\n','',src,flags=re.M)
        mods.append(stripped)
    add('FastRowPilot')
    if digest([s/(n+'.lean') for n in seen])!='83b07444b6af8b95efb5dcef63538779538b6d11042fddfb09b505494e4bd1fe':
        raise ValueError('Wrong verifier modules')
    if sha256((s/'FocusFiveA.lean').read_bytes()).hexdigest()!='6c322f19201dcce9f20e654a710e23b224c7c4a725c372b6178964659b529398':
        raise ValueError('Wrong final-five answer packet')
    adapter='''namespace SortingCapacityPilot.Stable9
open Sections Checked
def table (i : Nat) : Row :=
  ⟨(Sorting.Nine.table i).wires, (Sorting.Nine.table i).bound, (Sorting.Nine.table i).bitmap⟩
-- The public and trial predicates reduce to the same sorter semantics.
theorem samePrefix (k : Nat) : Sorting.Nine.Prefix k ↔ Prefix table k := Iff.rfl
end SortingCapacityPilot.Stable9
'''
    tail=re.sub('^import [^\n]+\n','',(s/'FocusFiveA.lean').read_text(),flags=re.M)
    source='import Sorting.Statements\nimport Proofs.vv\n\n'+'\n'.join(mods)+'\n'+adapter+'\n'+tail
    source+='\ntheorem Sorting.nine_tail5 : Sorting.nine_tail5.Statement := fun prior => SortingCapacityPilot.Stable9.finalFive ((SortingCapacityPilot.Stable9.samePrefix _).mp prior)\n'
    assert len(source.encode())<256*1024 and 'native_decide' not in source
    put(g/'Proofs/nine_tail5.lean',source)
    print('Leaf candidate',len(source.encode()),sha256(source.encode()).hexdigest())
if __name__=='__main__':main()
