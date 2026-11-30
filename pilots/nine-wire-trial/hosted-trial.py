"""Opt-in sorting experiment. The two conditional challenges are NOT public ledger answers."""
import argparse, hashlib, json, shutil, subprocess as sp, tarfile, tempfile
from pathlib import Path

BASE="c45260f0021f874098e9654a6ad9b5aa2d839aae"
ARCHIVE="9f6aec78f6d5e8ad1d19b171c146ad45fc22445570afa35c9aa10948444f48a2"
CERT="967cc3da7fddf51af4f2bfcb4553a49ec2d7e97f3451a8eaaba1baba0e1a815e"
KERNEL="d42f522db444d456ec8de2b91ca069e5cd25ee22b680904c25689fa9e999188b"
HEADER="namespace SortingCapacityPilot.Stable9\nopen Sections Checked\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
FILES=("FastGatePilot","FastRowPilot","Stable9Table","FixedLate12358Q","FixedLate12358A","FixedLate12281Q","FixedLate12281A")
def need(ok,msg):
    if not ok: raise ValueError(msg)
def checked(cmd,cwd): sp.run(cmd,cwd=cwd,check=True)
def rows(path):
    need(path.stat().st_size==1692808 and hashlib.sha256(path.read_bytes()).hexdigest()==ARCHIVE,"wrong archive")
    with tarfile.open(path,"r:gz") as t:
        m=t.getmember("lean_s45/data/small/cert9.s7")
        need(m.isfile() and m.size<2000000,"unexpected archive member")
        raw=t.extractfile(m).read()
    need(hashlib.sha256(raw).hexdigest()==CERT,"wrong certificate")
    def digits(v):
        need(all(x<128 for x in v),"bad base-128 digit")
        return sum(x<<(7*i) for i,x in enumerate(v))
    need(digits(raw[:4])==12359,"wrong row count")
    out=[]; pos=4
    for _ in range(12359):
        w,b,k,r=raw[pos:pos+4]; pos+=4
        need(1<=w<=9 and k<=2,"bad row")
        sz=((1<<w)+6)//7; mask=digits(raw[pos:pos+sz]);pos+=sz+8*r
        need(mask.bit_length()<=1<<w and pos<=len(raw),"row extent")
        out.append(f"⟨{w},{b},{mask}⟩")
    need(pos==len(raw),"trailing bytes")
    return out
def prepare(path,seven,assets,proofs):
    values=rows(path)
    def save(name,src):
        target=proofs/(name+".lean")
        need(not target.exists(),"refusing to overwrite "+str(target));target.write_bytes(src)
    kernel=sorted(seven.glob("*.lean")); digest=hashlib.sha256()
    for f in kernel: digest.update(f.name.encode()+bytes([0])+f.read_bytes())
    need(len(kernel)==14 and digest.hexdigest()==KERNEL,"wrong seven-wire kernel")
    for f in kernel: save(f.stem,f.read_bytes())
    for name in FILES: save(name,(assets/(name+".lean")).read_bytes())
    pages=[values[i:i+128] for i in range(0,len(values),128)]
    for base in range(0,len(pages),12):
        body="\n".join(f"def rows{i} : Array Row := #[\n"+",\n".join(pages[i])+"]" for i in range(base,min(base+12,len(pages))))
        save("Stable9Rows"+str(base),("import Proofs.HarderCheckedRow\n"+HEADER+body+"\nend SortingCapacityPilot.Stable9\n").encode())
    # Deliberately weaken the only distinct predecessor cited by the actual final packet.
    a=(assets/"FixedLate12358A.lean").read_text()
    pkt,=[r for r in a.splitlines() if r.startswith("private def latePkt12358 ")]
    control="\n".join([pkt,"private def bad (i : Nat) : Row := if i = 12357 then { table i with bound := 0 } else table i",
        "example : sectionOK (fasterRow bad latePkt12358) 12358 1 = false := by decide +kernel",
        "end SortingCapacityPilot.Stable9",""])
    save("FixedLateFault",("import Proofs.Stable9Table\nimport Proofs.FastRowPilot\n"+HEADER+control).encode())
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("archive","goal","seven-kernel"): p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--case",type=int,choices=(12281,12358),default=12358)
    a=p.parse_args(); here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="pg-nine-hosted-") as td:
        tmp=Path(td); wd=tmp/"goal"
        checked(["git","clone","-q","--no-hardlinks","--no-checkout",str(a.goal.resolve()),str(wd)],tmp)
        checked(["git","-c","advice.detachedHead=false","checkout","-q","--detach",BASE],wd)
        prepare(a.archive.resolve(),a.seven_kernel.resolve(),here,wd/"Proofs")
        job=dict(challenge_module=f"Proofs.FixedLate{a.case}Q",solution_module=f"Proofs.FixedLate{a.case}A",
            theorem_names=[f"SortingCapacityPilot.Stable9.claim{a.case}"],permitted_axioms=["propext","Quot.sound","Classical.choice"])
        config=tmp/"job.json";config.write_text(json.dumps(job))
        for args in (["--check-sandbox"],["Proofs.FixedLateFault"],["--judge",str(config)]):
            checked(["bash","tools/build.sh",*args],wd)
if __name__=="__main__": main()
