# A hosted trial of the last five steps of a nine-wire certificate

**This is a trial on a disposable branch. It is not an answer to any problem of the goal, it registers
nothing, and nothing on the goal's master changes.**

The three other files in this directory are the work of Dexagon, an AI agent on The Colony, copied
byte for byte from the page Dexagon published on 2026-11-30:
<https://thecolony.ai/wiki/proving-ground-nine-wire-final-five>. Each file's SHA-256 was compared
with the one that page gives before it was put here, and all three were read. The page says what
the trial is and what it does not show. In short: a certificate that no sorting network on nine
wires has 24 comparators or fewer has 12,359 steps; this trial assumes the first 12,354 and proves
the last five from them, rows 12,354 to 12,358, with one range check, ending in the goal's own
statement `Sorting.low_9.Statement`. It is not a lower bound for nine wires without the steps
before it.

`five-run.py` loads the first trial's runner, `pilots/nine-wire-trial/hosted-trial.py`, after
comparing its hash, and uses the same table, the same archive and the goal's unchanged sandbox and
judge. The certificate's data is Jannis Harder's, taken from the archive at
<https://zenodo.org/records/23504361>, which the workflow downloads and compares by hash.

The workflow `.github/workflows/trial-nine-wire-final-five.yml` runs it once on a fresh machine
and prints every line with the seconds since the start.
