"""Expand the pinned seven-wire S7 certificate into untrusted Lean data.

No code from the archive is extracted or executed. Correctness does not rely
on this parser: the proved Lean checker must verify every supplied witness.
"""

from hashlib import sha256
from pathlib import Path
import tarfile

ARCHIVE_SHA256 = "9f6aec78f6d5e8ad1d19b171c146ad45fc22445570afa35c9aa10948444f48a2"
CERT_SHA256 = "bbec7e5314036fe08e2d161cde61b45c1c9d8022c09fd33470a51290c63aa68d"
RANGES = (0, 58, 101, 132, 167, 199, 206)
PAGE = 64


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_source(path):
    need(path.stat().st_size == 1_692_808, "wrong archive size")
    need(sha256(path.read_bytes()).hexdigest() == ARCHIVE_SHA256, "wrong archive digest")
    with tarfile.open(path, "r:gz") as archive:
        member = archive.getmember("lean_s45/data/small/cert7.s7")
        need(member.isfile() and member.size == 11_197, "wrong S7 member")
        raw = archive.extractfile(member).read()
    need(sha256(raw).hexdigest() == CERT_SHA256, "wrong S7 digest")
    return raw


def decode(raw):
    def word(k):
        digits = raw[k:k + 4]
        need(len(digits) == 4 and max(digits) < 128, "bad base-128 word")
        return sum(v << (7 * j) for j, v in enumerate(digits))

    need(word(0) == RANGES[-1], "wrong record count")
    pos = 4
    for ix in range(RANGES[-1]):
        width, bound, kind, count = raw[pos:pos + 4]
        need(1 <= width <= 7 and kind in (0, 1, 2), "bad header")
        pos += 4
        size = ((1 << width) + 6) // 7
        digits = raw[pos:pos + size]
        need(len(digits) == size and max(digits) < 128, "bad bitmap digit")
        mask = sum(v << (7*j) for j, v in enumerate(digits))
        need(mask.bit_length() <= 1 << width, "nonzero padding")
        pos += size
        refs = []
        for _ in range(count):
            h, rank = word(pos), word(pos + 4)
            pos += 8
            tag, prior = h % 4, h // 4
            need((tag in (0, 1) and prior < ix) or (h, rank) == (2, 0), "bad reference")
            refs.append((tag, prior, rank))
        yield width, bound, mask, kind, refs
    need(pos == len(raw), "trailing bytes")


def children(w, kind, rows):
    if kind == 2:
        for j in range(w):
            for i in range(j):
                a, b = 1 << i, 1 << j
                if (any(r & a and not r & b for r in rows) and
                        any(r & b and not r & a for r in rows)):
                    yield (i, j), {r ^ a ^ b if r & a and not r & b else r for r in rows}
    else:
        for i in range(w):
            a = 1 << i
            if (a ^ ((1 << w)-1 if kind else 0)) in rows:
                # For a negative extremum, the checked rule takes reflected
                # slot numbers but deletes the corresponding original wire.
                slot = w - 1 - i if kind else i
                yield (slot,), {(r & (a-1)) | ((r >> (i+1)) << i)
                                for r in rows if bool(r & a) == (not kind)}


def crossing(rows):
    """Return a sound hint or a zero-floor sentinel if weights are distinct."""
    seen = {}
    for v in sorted(rows):
        u = seen.setdefault(v.bit_count(), v)
        if u != v:
            a, b = u & ~v, v & ~u
            return u, v, (a & -a).bit_length()-1, (b & -b).bit_length()-1
    return 0, 0, 0, 0


def lit(items):
    return "⟨" + ",".join(map(str, items)) + "⟩"


def generate(path: Path, destination: Path):
    raw = read_source(path)
    vals, notes, bounds = [], [], []
    for w, bound, mask, kind, refs in decode(raw):
        rows = {i for i in range(1 << w) if mask >> i & 1}
        kids, slots = [], []
        for (coord, small), (tag, prior, rank) in zip(children(w, kind, rows), refs, strict=True):
            small_mask = sum(1 << x for x in small)
            if tag == 2:
                h = crossing(small)
                floor = int(h[0] != h[1])
                ref = ".trivial " + lit(h)
            else:
                floor = bounds[prior]
                ref = f".earlier {prior} {rank} " + ("true" if tag else "false")
            slots.append(coord[0])
            kids.append("(" + lit((*coord, small_mask, floor)) + "," + ref + ")")
        arr = "[" + ",".join(kids) + "]"
        if kind == 2:
            packet = ".successor " + lit(crossing(rows)) + " " + arr
        else:
            need(slots, "missing extremal witness")
            packet = ".prune " + ("false" if kind else "true") + f" {slots[0]} " + arr
        vals.append(lit((w, bound, mask)))
        notes.append(packet)
        bounds.append(bound)

    def save(name, imports, lines):
        pre = ["namespace SortingCapacityPilot.Packet7", "open Sections Checked",
               "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
        text = [*("import Proofs." + x for x in imports), *pre, *lines, "end SortingCapacityPilot.Packet7"]
        (destination / (name + ".lean")).write_text("\n".join(text) + "\n", encoding="utf-8")

    pages = []
    for j, start in enumerate(range(0, len(vals), PAGE)):
        pages.append(f"Packet7Data{j}")
        save(pages[-1], ["HarderCheckedRow"],
             [f"def vals{j} : Array Row := #[", ",\n".join(vals[start:start+PAGE]) + "]",
              f"def notes{j} : Array Packet := #[", ",\n".join(notes[start:start+PAGE]) + "]"])
    lines = []
    for name, typ, arr, fallback in [("tbl","Row","vals","⟨0,0,0⟩"), ("pkt","Packet","notes",".prune true 0 []")]:
        lines.append(f"def {name} (i : Nat) : {typ} := match i / {PAGE} with")
        lines.extend(f"  | {j} => {arr}{j}[i%{PAGE}]?.getD ({fallback})" for j in range(len(pages)))
        lines.append("  | _ => " + fallback)
    save("Packet7Table", pages, lines)
    checks = []
    join = ["theorem through : Prefix tbl 206 := by", "  have p0 : Prefix tbl 0 := emptyPrefix _"]
    for j, (a, b) in enumerate(zip(RANGES, RANGES[1:])):
        checks.append(f"Packet7Check{j}")
        save(checks[-1], ["Packet7Table"], [f"theorem check{j} : sectionOK (rowOK tbl pkt) {a} {b-a}=true := by decide +kernel"])
        join.append(f"  have p{j+1} : Prefix tbl {b} := checked_section tbl pkt {a} {b-a} p{j} check{j}")
    join += ["  exact p6", "theorem finalBound : ¬ Sorting.HasSorter 7 15 := by",
             "  have h:=through 205 (by decide)", "  unfold Claim at h",
             "  exact bitmap_excludes_short_sorter 7 _ 16 15 h (by decide)"]
    save("Packet7Assembly", checks, join)
