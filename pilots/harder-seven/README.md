# Seven-wire control for sectioned sorting certificates

This opt-in pilot checks a published certificate that no sorting network on
seven wires has fewer than 16 comparators. The point is to test a way to
check larger certificates. Seven wires already has an accepted answer. This
directory does not change it, assert a nine-wire result, or activate a cut.

## Run on a judge runner

Use Python 3.11+, Git, Linux with bubblewrap, and the goal's pinned Lean
4.36.0 distribution (including the independent checkers) on PATH.
The checkout must contain base commit
`d61058b6a7ad425671fbc9e59b9d64a972e7f8f2` (for GitHub checkout use
`fetch-depth: 0`). From the repository root:

```sh
python3 pilots/harder-seven/run.py
```

This fetches a fixed 1.7 MB [source archive](https://zenodo.org/records/23504361)
and checks its size and SHA-256 before reading a single pinned member. For
an offline runner use `--archive /path/to/lean_s45.tar.gz`. No code from the
archive is run; no upstream certificate or other author's checker is
vendored. Data credit: Jannis Harder's certificate, in the S7 representation
distributed in Tomar's archive. The Python generator is not a proof.

The runner creates a disposable copy of the pinned checkout, stages modules
in *that copy* only, checks the sandbox, runs positive and negative controls,
and invokes the goal's own paranoid comparator against **the real
`Problems.low_7`**. Look for `Your solution is okay!` followed by
`Seven-wire kernel checks and comparator passed.`. `--build-only` explicitly
skips the independent comparator and is not equivalent. No workflow, live
proof, goal statement, manifest, dependency or release file is changed.

## What the checker proves

The answer-free input table records each row's width, claimed bound, bitmap
and annotated witnesses. The annotations are untrusted. A **prefix** says
every row before its end is valid. Each of six Boolean range checks extends
the same prefix; a later section may use any earlier record, not just the
last record of the last section. Finishing the prefix gives a bound on the
full root bitmap, and hence on the natural-number sorter used in the goal.

| Inspect | Responsibility |
|---|---|
| `kernel/HarderCheckedRow.lean` | Executable row checker, strict backwards references, smaller bounds, soundness and range composition. |
| `kernel/HarderPrunePacket.lean`, `HarderChildPilot.lean` | Both extrema, actual child membership, distinct slots, and the power-sum inequality. |
| `kernel/HarderGatePilot.lean`, `HarderSuccessorPilot.lean` | Every effective comparator is covered; each claimed child has an actual preimage. |
| `kernel/HarderRankPilot.lean`, `HarderCrossPilot.lean` | Checked permutations and complements, subset inclusion, and concrete incomparable rows. |
| `controls/Packet7Faults.lean` | Rejection of a self-reference, invalid rank, raised bound, empty source bitmap, and missing comparator children. |
| `generate.py` | Reproducible input data, six short check declarations and final assembly; its claims are verified in Lean. |

The six ranges cover **all 206 records**: [0,58), [58,101), [101,132),
[132,167), [167,199), [199,206). The range proof sources are at most 254
bytes each, excluding their shared checker and immutable inputs. There is
no `native_decide` or external verdict in the proof. The checker uses the
goal's accepted `Proofs.vv` for wire pruning.

## What this does not establish

This is an integration test, **not** a one-file answer on the live goal, a
new proof of priority, or a proposed nine-wire cut. Nine has 12,359 records
with highly unequal checking costs. A workable future cut needs shared
immutable input, predecessor-prefix dependencies, and ranges timed on the
actual runner. In particular the six checkers may impose different limits
on a single declaration; source length and local elapsed time alone do not
settle that.
