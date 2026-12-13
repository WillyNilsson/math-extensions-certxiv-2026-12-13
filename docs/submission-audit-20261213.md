# Submission preparation audit, 13 December 2026

Project direction: Willy Nilsson. Technical verification and this audit: ChatGPT/Codex.

## Result

The exact source revision `07bab8640c21eb9e7e89cc9c2d134754cdb4c585` passed a fresh local build, an empty-environment Lean kernel replay, the 202-declaration axiom audit, all ten numerical suites, the 135-claim evidence validation, and the ten manuscript release-hash checks. The first preparation commit added that evidence and a submission-scope assessment. The subsequent focused reviews described below add two editorial scope clarifications to the Laws manuscript. They change no mathematical theorem, Lean proof or expected numerical result.

These are meaningful reproducibility results. They do not turn the written or conditional parts of the papers into formal theorems. The existing claim registry is careful about this distinction and passed the independent replay without requiring a scope change.

## Checks actually completed

| Check | Result |
|---|---|
| Pinned project build | Passed with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; all project sources rebuilt against matching dependency objects |
| Empty-environment replay | `lake env leanchecker --fresh -v Extensions` exited zero in 488.942 seconds; peak child resident memory 3,311,064 KiB |
| Named declaration audit | All 202 declarations have only subsets of `propext`, `Classical.choice` and `Quot.sound` |
| Numerical replay with a memory cap | `python3 -I -S -B verify.py` exited zero under a 512 MiB address-space limit and 180-second timeout; 51.187 seconds; peak child resident memory 30,932 KiB |
| Recomputed numerical artifact | `tools/diagnostics.py` recomputed the full result and all manuscript table substitutions agreed |
| Claim registry validation | `tools/evidence.py` checked 202 declarations, 135 claims and ten manuscripts |
| Manuscript assembly and release hashes | `tools/papers.py --check` passed for all ten papers |
| Bibliography structure | `tools/references.py` passed for all ten bibliographies; this is a local structure/key check, not an exhaustive external literature review |

The numerical runtime was Python 3.12.16. The memory and time limits were enforced locally. Operating-system network isolation and a read-only filesystem were not independently enforced; the entry point and invoked checks use local inputs and were inspected for that behavior. This is not a new certXiv sandbox receipt.

The first default `leanchecker` attempt was killed with exit 137. Lean 4.33.1 launches concurrent import environments for the matched modules. The single-target fresh replay above succeeded and rechecked the imported declarations as well. A small runner should use that explicit command. The source and cache were not changed to obtain a pass. Saved transcripts are evidence of the run, not substitutes for replaying its pinned inputs.

## What can be claimed for each paper

| Paper | Substantial formal coverage | What still requires written mathematical review |
|---|---|---|
| **Packing trees when each resource offers a choice of pairs** | Exact one- and two-helper packing criteria, prescribed connected slots, partition optimization and integer profiles | Algorithmic cut-count claims, the link from component rounding to the full orientation relaxation, and nonleaf-helper refinements |
| **Prescribing information variance at channel capacity** | Complete two-way classification of attainable variance intervals at rational exponentiated capacity and rational optimal output, including strict positivity | The full likelihood-polytope description, sharp positive floor and arithmetic decision claims; some arithmetic claims use explicit external hypotheses |
| **The alphabet cost of pairwise independence** | Unconditional constant-factor constructions, arbitrary-array obstruction, one-column completion, exact minima at 7, 22 and 70 columns | The decreasing-window source bridge and several density/second-worst-order consequences; the external bridge was not freshly rebuilt in this audit |
| **Rank with unrestricted divisible errors** | Exact integral rectangle optimum, field rigidity, minors/divisibility and scalar spectral implications | General bounded-denominator sharpness, matrix-to-spectrum conversion, attaining sequences and equidistribution consequences |
| **Algebraic relations in binary information theory** | Exact formulas, optimization and independence implications with the prime-logarithm premise explicit | Closure of external logarithm hypotheses, general algebraic-parameter cases and the stronger Schanuel-dependent families |
| **Prescribing the capacity and optimal output field of a rational channel** | Explicit rational-channel example with irrational optimal output and supporting capacity identities | The arbitrary-number-field realization theorem, Laurent interpolation and conditional variance-field criterion |
| **Extremal information variance at fixed capacity** | Balanced-channel finite bound and several scalar optimization and moment estimates | Sharp asymptotics, the next coefficient, matching constructions, and pure/mixed quantum and unrestricted joint-law extrema |
| **Tree entanglement costs beyond the entropy rate** | Finite slice, symmetry and abstract loss-comparison ingredients | Quantum realization, exact one-shot reductions, joint spectral limits and second/third-order formulas |
| **Tree packings and GHZ fidelity with up to two helpers** | Extensive packing and helper-profile ingredients shared with the port paper | Operational key/GHZ identifications, fidelity bounds, critical windows and deviation exponents |
| **Simultaneous tensor cuts through logarithmic order** | Finite common-loss and tail accounting, plus arithmetic ingredients shared with other papers | Joint normal approximation, logarithmic corrections, noncommuting examples and spatial network interpretation |

For a submission whose headline claim is closely matched by a large formal theorem, the first two papers are the strongest starting points from this bundle. The alphabet paper is also strong when its formal core and external bridge are described separately. This is an assessment of preparation and claim alignment, not a ranking of scientific importance or a guarantee of originality.

The information-variance, optimal-field, entanglement and coherent-cut directions remain scientifically interesting. Their ambitious conclusions depend on substantial written arguments, so they should receive direct mathematical review before being described as completely machine-verified papers. The fresh build is not an independent proof of those omitted arguments.

## Focused review of the two leading candidates

The [Laws review](targeted-review-laws-20261213.md) unfolds the actual probability,
channel, capacity and joint-variance definitions. Its headline theorem concerns
rational stochastic channels, optimization over all real input distributions,
and the complete interval of variances attained at capacity. The construction
direction builds cyclic stochastic rows and proves the required capacity and
variance identities. The reverse implication derives the cone conditions; it
does not assume the interval witness as a construction premise.

The same review reconstructed the written likelihood-polytope converse, sharp
positive floor and attainment condition, and arithmetic-decision argument. No
material gap was found in that bounded inspection. Two clarifications make the
existing scope easier to read: the Gram proposition repeats the (P) condition
before its final assertion about algebraic cone members, and the reproduction
section explicitly lists the sharp floor and attainment criterion as written
arguments. Only the affected Laws PDF and its release metadata were rebuilt;
the other nine releases were preserved. The review records the actual check.

The [Ports review](targeted-review-ports-20261213.md) confirms that the core
one- and two-helper conclusions select actual permitted endpoint pairs, use
each resource at most once across all slots, and construct connected minimal
edge sets. Its headline hypotheses contain concrete partition inequalities,
not an assumed packing or exchange witness. The targeted written review also
reconstructed the orientation-to-component bridge, the cut-count reductions
and the nonleaf-helper exchange, including pure helper-pair resources. No
correction was indicated. Its separate rounding theorem retains the explicit
component-increment hypotheses recorded in the registry.

These reviews strengthen the source-to-prose assessment of the two candidates.
They do not expand their formal claims or establish exhaustive novelty. They
required no further Lean rebuild because all proof inputs remained unchanged.

## External bridges and provenance

The portable project's statements deliberately expose certain analytic/logarithm inputs. `research/upstream.json` links earlier source builds with exact revisions and archived evidence. The source hashes of those links were validated by the registry check. Their separate Lean toolchains were not rebuilt here. In particular, do not report the conditional prime-logarithm theorem as unconditionally reproved by this 4.33.1 replay, and do not conflate an archived external build with the fresh local run.

The complete statement and axiom output, numerical result, input hashes, resource measurements and manuscript metadata are in `verification-audit/2026-12-13/`. The retained `evidence.json` identifies the original checked revision. This later evidence-only branch is not itself a new mathematical source version.

## Submission use

Select one paper's matching PDF and source, disclose the exact public commit, and keep the existing formal/written/conditional labels. The root `certxiv.json` already explicitly selects the offline numerical wrapper with a 180-second timeout. The Lean project is pinned and discoverable. No certXiv submission, venue evaluation, new public certificate or external review request occurred in this audit.

All work retains the established credit: Willy Nilsson directed the project; ChatGPT/Codex performed the technical work, with specific Claude contributions retained where the repository already records them.
