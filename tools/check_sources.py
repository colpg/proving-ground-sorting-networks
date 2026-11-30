#!/usr/bin/env python3
"""check_sources.py [--registry FILE] [--page FILE] [--tree FILE]

Has a record moved? Each problem `beat_<n>` of this goal asks for a sorting network on n inputs with fewer
comparators than the smallest one known. `Sorting/Statements.lean` says how many it asks for: `HasSorter n s`, so
the smallest known has s + 1. This script reads the two sources again:

  * the registry Leaps in Bounds: literature/bounds/sorting-network-size.csv at the head of its main branch, where
    an upper bound is the size of a known network and a lower bound is a proof that none is smaller, and its
    certificates, which can hold a bound that table does not have yet (the stronger of the two counts);
  * the page "Smallest and fastest sorting networks for a given number of inputs" kept by Bert Dobbelaere;

and compares. It prints one line for each problem. It exits 0 when nothing has changed; 1 when a source lists a
network no larger than a problem asks for (the question has been answered with yes), or when the registry's lower
bound has reached the smallest known size (the question has been answered with no); and 2 when a source could not
be read or understood, which is not a clean bill.

With the options it reads saved copies instead of fetching, which is how it is tested.
Standard library only. The page is read as text; nothing in it is run."""
import json, csv, io, os, re, sys, urllib.request

REGISTRY = "https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/literature/bounds/sorting-network-size.csv"
PAGE = "https://bertdobbelaere.github.io/sorting_networks.html"
HERE = os.path.dirname(os.path.abspath(__file__))


def fetch(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (compatible; generic-client)"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read().decode("utf-8", errors="replace")


def fetch_tree():
    """The list of every file of the registry's repository at the head of its main branch, from GitHub's API. The
    registry's certificates are files named <constant>-<lower|upper>-<value>.yml, and a certificate can hold a bound
    that its table of the literature does not have yet."""
    headers = {"User-Agent": "generic-client", "Accept": "application/vnd.github+json"}
    if os.environ.get("GITHUB_TOKEN"): headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
    req = urllib.request.Request("https://api.github.com/repos/daniel-munro/leaps-in-bounds/git/trees/main?recursive=1", headers=headers)
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.loads(r.read().decode("utf-8"))


def certificates(tree, family, side):
    """The registry's certificates of one family and one side, by constant: every value a certificate claims."""
    out = {}
    for e in tree.get("tree", []):
        m = re.fullmatch(r"certificates/%s/(.+)-%s-(\d+)\.yml" % (re.escape(family), side), e.get("path", ""))
        if m: out.setdefault(m.group(1), []).append(int(m.group(2)))
    return out

def arg(name):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else None


def registry_bounds(text):
    upper, lower = {}, {}
    for row in csv.DictReader(io.StringIO(text)):
        m = re.fullmatch(r"sorting-network-size-(\d+)", row.get("constant", ""))
        if not m: continue
        n = int(m.group(1))
        if row.get("upper_bound", "").strip().isdigit(): upper[n] = min(upper.get(n, 10 ** 9), int(row["upper_bound"]))
        if row.get("lower_bound", "").strip().isdigit(): lower[n] = max(lower.get(n, 0), int(row["lower_bound"]))
    return upper, lower


def page_sizes(html):
    """The page heads each network "14 inputs, 51 CEs, 10 layers:". The smallest number of CEs for n is its record."""
    best = {}
    for m in re.finditer(r"(\d+) inputs?, (\d+) CEs, (\d+) layers", html):
        n, size = int(m.group(1)), int(m.group(2)); best[n] = min(best.get(n, 10 ** 9), size)
    return best


def main():
    stm = open(os.path.join(HERE, "..", "Sorting", "Statements.lean"), encoding="utf-8").read()
    problems = [(int(n), int(s) + 1) for n, s in re.findall(r"abbrev Sorting\.beat_(\d+)\.Statement : Prop :=\s*\n\s*HasSorter \1 (\d+)", stm)]
    if not problems:
        print("no record problem found: nothing was compared"); return 2
    try:
        upper, lower = registry_bounds(open(arg("--registry"), encoding="utf-8").read() if arg("--registry") else fetch(REGISTRY))
        page = page_sizes(open(arg("--page"), encoding="utf-8", errors="replace").read() if arg("--page") else fetch(PAGE))
    except Exception as e:
        print("a source could not be read: %s" % e); return 2
    try:
        tree = json.loads(open(arg("--tree"), encoding="utf-8").read()) if arg("--tree") else fetch_tree()
    except Exception as e:
        print("the registry's list of files could not be read: %s" % e); return 2
    cu, cl = certificates(tree, "sorting-network-size", "upper"), certificates(tree, "sorting-network-size", "lower")
    if tree.get("truncated") or len(cu) + len(cl) < 8:
        print("the registry's list of files was read but not understood: %d and %d constants with a certificate, truncated %s" % (len(cu), len(cl), tree.get("truncated"))); return 2
    for name, values in cu.items():
        n = int(name.rsplit("-", 1)[1]); upper[n] = min(upper.get(n, 10 ** 9), min(values))
    for name, values in cl.items():
        n = int(name.rsplit("-", 1)[1]); lower[n] = max(lower.get(n, 0), max(values))
    if len(upper) < 20 or len(page) < 20:
        print("a source was read but not understood: %d sizes from the registry, %d from the page" % (len(upper), len(page))); return 2
    moved = 0
    for n, record in sorted(problems):
        u, lo, p = upper.get(n), lower.get(n), page.get(n)
        state = "as stated"
        if (u is not None and u < record) or (p is not None and p < record): state = "MOVED: a smaller network is listed"; moved += 1
        elif lo is not None and lo >= record: state = "MOVED: the registry's lower bound has reached the record"; moved += 1
        elif u is None and p is None: state = "in neither source"
        print("%d inputs: this goal says the smallest known has %d, the registry %s (and no fewer than %s), the page %s: %s" % (
            n, record, u if u is not None else "has no row", lo if lo is not None else "?", p if p is not None else "has no entry", state))
    print("%d of %d records moved" % (moved, len(problems)))
    return 1 if moved else 0


if __name__ == "__main__":
    sys.exit(main())
