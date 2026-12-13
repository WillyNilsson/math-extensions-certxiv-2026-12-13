# Frozen merged-library verification

This is the actual local replay of source commit `c49084f0dd64362e11075460b5933d461d6d54bf`: the completed Ports
work merged with the concurrent Assistance addition. Later research-main changes
are outside this snapshot. No historical audit logs were combined to manufacture
this result; the previous 286-declaration archive remains separately preserved.

## Checked result

- A new local build tree compiled every project module with the pinned strict Lean
  options. Only exact pinned dependency cache objects were reused.
- The stock default `lake env leanchecker` passed with `LEAN_NUM_THREADS=1`.
- The exact audit covered **292 declarations in 49 local modules**, using only
  `Classical.choice`, `Quot.sound`, and `propext`.
- `lake env leanchecker --fresh -v Extensions` passed its entire import graph in
  **719.096 seconds**, with peak child RSS **3,455,784 KiB**.
- All **38 tests** passed. Both deterministic numerical entry points recomputed
  all **12** registered diagnostic sets and matched the published tables.
- The release and local bibliography checks passed. All twelve existing PDFs are
  preserved byte for byte: their complete current per-paper records match actual
  committed prior release records. No new typesetting run is claimed.

The original eleven manuscripts form the publication batch. Assistance is
preserved with its six checked component lemmas. This does not constitute a new
review of that paper's complete analytic arguments. Neither kernel success nor
the numerical examples certify novelty, peer review, or the written applications
beyond the exact declarations and scope recorded in the theorem index.

## Evidence and reproduction

`receipt.json` records every checked proof/build input, every archive entry hash,
the actual stage exit codes, and the archive digest. The archive contains the
unaltered tool output, measured receipts, the full axiom/type audit, numerical
records, release checks, and the local orchestration scripts. `raw/` preserves
the exact bytes hashed at each command's exit. The build-format toolchain log
additionally appends the checked commit; the kernel log adds `Fresh replay passed`
only after the fresh process exited zero. These additions are explicit and both
raw streams remain available.

To inspect these archived records, extract at the repository root and run
`python3 tools/evidence.py --update`; the validator refuses changed Lean inputs.
That validates archived evidence, rather than running a new proof check. To
repeat the proof computation, follow `tools/lean-ci.sh` in a new build tree with
`LEAN_NUM_THREADS=1` and a private `MATHLIB_CACHE_DIR`, then run
`python3 tools/diagnostics.py`, the evidence/release checks, and
`python3 -m unittest discover -s tests -v`. The preservation helper records how
unchanged prior PDFs were bound to the new global manifest; it is not a
typesetting transcript. The normal project scripts and sources remain unchanged.
