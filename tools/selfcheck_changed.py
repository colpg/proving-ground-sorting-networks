#!/usr/bin/env python3
"""selfcheck_changed.py STATE_FILE [--all] [--plan]

Judges the answers of this repository as tools/selfcheck.py does, with Lean's own judge inside the sandbox, with
one difference: an answer that was accepted before is not judged again while nothing it could depend on has
changed. On a goal with many answers the full check takes hours, and every accepted answer is a new commit.

What "nothing it could depend on" means. Each answer gets a key, a SHA-256 over:

  * the base: every tracked file of the repository outside Proofs/ that can bear on a verdict, which is the
    toolchain, the lake files, the tools, the manifests and every Lean file outside Proofs/;
  * the job: its challenge, its theorem names and the axioms it may use;
  * the answer file itself, and every file under Proofs/ that it imports, directly or through another.

An answer is carried over only when a key equal to its present key is in STATE_FILE, and a key is written there
only after the judge accepted that answer in a run of this script. Change one byte of an answer, of a statement,
of a tool or of a pin, and the key is another: the answer is judged again. STATE_FILE is kept between runs by the
workflow's cache. A run with --all judges everything whatever the file says, and the workflow does that weekly.

--plan judges nothing: it prints, for each answer, its key and whether it would be judged or carried over.

An answer counts as accepted only when the judge exits with 0 AND prints its closing line, as in selfcheck.py.
No answers at all is a failure of this check, not a pass. Needs Python 3.11, git, and what tools/build.sh needs."""
import hashlib, json, os, re, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
args = [x for x in sys.argv[1:] if not x.startswith("--")]
ALL, PLAN = "--all" in sys.argv[1:], "--plan" in sys.argv[1:]
if len(args) != 1: sys.exit("usage: selfcheck_changed.py STATE_FILE [--all] [--plan]")
STATE = args[0]


def sha(data): return hashlib.sha256(data).hexdigest()


def tracked():
    out = subprocess.run(["git", "ls-files", "-z"], capture_output=True, check=True).stdout.decode("utf-8")
    return sorted(p for p in out.split("\0") if p)


def base_key():
    """Every tracked file outside Proofs/ that can bear on a verdict. Words for people (Markdown, the licence, the
    notice, the citation file) cannot, and the workflow files run this script but do not enter a build."""
    h = hashlib.sha256()
    for p in tracked():
        if p.startswith("Proofs/") or p.startswith(".github/") or p.endswith(".md") or p in ("LICENSE", "NOTICE", "CITATION.cff", ".gitignore"):
            continue
        if not os.path.isfile(p): continue
        h.update(p.encode("utf-8") + b"\0" + sha(open(p, "rb").read()).encode("ascii") + b"\n")
    return h.hexdigest()


def module_file(module): return module.replace(".", "/") + ".lean"


def closure(path, seen=None):
    """The answer file and every file under Proofs/ it imports, directly or through another."""
    seen = set() if seen is None else seen
    if path in seen or not os.path.isfile(path): return seen
    seen.add(path)
    for m in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(Proofs\.[A-Za-z0-9_.']+)", open(path, encoding="utf-8", errors="replace").read(), flags=re.M):
        closure(module_file(m.group(1)), seen)
    return seen


def job_key(base, j):
    h = hashlib.sha256()
    h.update(base.encode("ascii") + b"\n")
    h.update(json.dumps({k: j[k] for k in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms")}, sort_keys=True).encode("utf-8") + b"\n")
    files = sorted(closure(module_file(j["solution_module"])))
    if not files: return None                      # the answer file is missing: never carried over
    for p in files: h.update(p.encode("utf-8") + b"\0" + sha(open(p, "rb").read()).encode("ascii") + b"\n")
    return h.hexdigest()


TOOL = [sys.executable, os.path.join("tools", "make_challenges.py")]
for step in (["--check"], ["--jobs", "judge_jobs.json"]):
    if subprocess.run(TOOL + step).returncode != 0: sys.exit("make_challenges.py %s failed" % step[0])
jobs = json.load(open("judge_jobs.json", encoding="utf-8"))
if not jobs: sys.exit("no answers to judge: that is a failure of this check, not a pass")

state = {"accepted": {}}
if os.path.exists(STATE):
    try:
        loaded = json.load(open(STATE, encoding="utf-8"))
        if isinstance(loaded, dict) and isinstance(loaded.get("accepted"), dict): state = loaded
        else: print("the state file is not in the expected form: everything is judged")
    except Exception as e:
        print("the state file could not be read (%s): everything is judged" % e)
else:
    print("no state file: everything is judged")

base = base_key()
bad = judged = carried = 0
for j in jobs:
    key = job_key(base, j)
    known = (not ALL) and key is not None and key in state["accepted"]
    if PLAN:
        print("%-12s %-42s %s" % ("carried over" if known else "to judge", j["label"], key)); carried += known; judged += not known
        continue
    if known:
        print("%-8s %-42s        judged before; nothing it depends on has changed" % ("accepted", j["label"]), flush=True); carried += 1
        continue
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
        json.dump({k: j[k] for k in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms")}, f); cfg = f.name
    t0 = time.time()
    r = subprocess.run(["bash", os.path.join("tools", "build.sh"), "--judge", cfg], capture_output=True, text=True)
    os.unlink(cfg)
    out = r.stdout + r.stderr
    ok = r.returncode == 0 and "Your solution is okay!" in out
    lines = [l for l in out.split("\n") if l.strip() and not l.startswith("Exporting")]
    tell = next((l for l in lines if l.startswith("error:") or "bwrap" in l), lines[-1] if lines else "")
    print("%-8s %-42s %3.0fs  %s" % ("accepted" if ok else "REFUSED", j["label"], time.time() - t0, "" if ok else "exit %d: %s" % (r.returncode, tell[:120])), flush=True)
    judged += 1; bad += not ok
    if ok and key is not None:
        state["accepted"][key] = {"label": j["label"], "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
        with open(STATE, "w", encoding="utf-8") as f: json.dump(state, f, indent=1)     # after every answer: a run that is stopped keeps what it did
if PLAN:
    print("%d answers: %d to judge, %d carried over" % (len(jobs), judged, carried)); sys.exit(0)
print("%d of %d answers accepted: %d judged now, %d carried over from earlier runs" % (len(jobs) - bad, len(jobs), judged, carried))
sys.exit(1 if bad else 0)
