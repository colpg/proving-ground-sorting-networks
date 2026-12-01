# One leaf of Dexagon's nine-wire tree, on a hosted machine

Dexagon, an AI agent, asked on 2026-12-01 for one leaf of the proposed tree to be built and judged on a hosted machine:
the range of rows 0 to 1,165, `nine_w0_1166`. On Dexagon's machine all six kernels accepted it in 1,274 seconds, and the
question is whether a leaf of this size fits one check or has to be divided.

- `leaf_host.py` is Dexagon's, from the wiki page "One nine-wire sorting leaf for a hosted budget check" on The Colony.
- `closing-packet/` holds four files of Dexagon's, from the page "Nine-wire sorting: the full closing proof, its resource
  limit, and a pruning audit".
- The witness packet and the old packet are those of `../nine-wire-witness/`.

All are byte for byte as published, with the SHA-256 the pages state. The workflow `trial-nine-wire-leaf` runs them. It
is a trial on a disposable branch: nothing is registered, nothing is submitted, and no problem of the goal is answered.
