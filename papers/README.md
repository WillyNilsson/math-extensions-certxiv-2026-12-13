# Current article files

Each row identifies one proposed article. The PDF, complete TeX source, bibliography, public metadata and reading record belong together. [One manifest](manifest.json) records their hashes. The submission metadata includes a proposed licence and verification tier. Nothing in this directory accepts a licence, sends a paper to a journal or records a journal decision.

| Research note | Manuscript | Journal preparation | Contributions |
|:--|:--|:--|:--|
| 01 · Tree entanglement costs beyond the entropy rate | [PDF](tree.pdf) · [Full TeX](tree.tex) | [Metadata](tree.json) · [BibTeX](tree.bib) | [Reading record](../reviews/tree.md) |
| 02 · Tree packings and GHZ fidelity with up to two helpers | [PDF](relay.pdf) · [Full TeX](relay.tex) | [Metadata](relay.json) · [BibTeX](relay.bib) | [Reading record](../reviews/relay.md) |
| 03 · Packing trees when each resource offers a choice of pairs | [PDF](ports.pdf) · [Full TeX](ports.tex) | [Metadata](ports.json) · [BibTeX](ports.bib) | [Reading record](../reviews/ports.md) |
| 04 · Rank with unrestricted divisible errors | [PDF](rectangles.pdf) · [Full TeX](rectangles.tex) | [Metadata](rectangles.json) · [BibTeX](rectangles.bib) | [Reading record](../reviews/rectangles.md) |
| 05 · The alphabet cost of pairwise independence | [PDF](arrays.pdf) · [Full TeX](arrays.tex) | [Metadata](arrays.json) · [BibTeX](arrays.bib) | [Reading record](../reviews/arrays.md) |
| 06 · Algebraic relations in binary information theory | [PDF](entropy.pdf) · [Full TeX](entropy.tex) | [Metadata](entropy.json) · [BibTeX](entropy.bib) | [Reading record](../reviews/entropy.md) |
| 07 · Extremal information variance at fixed capacity | [PDF](dispersion.pdf) · [Full TeX](dispersion.tex) | [Metadata](dispersion.json) · [BibTeX](dispersion.bib) | [Reading record](../reviews/dispersion.md) |
| 08 · Prescribing information variance at channel capacity | [PDF](laws.pdf) · [Full TeX](laws.tex) | [Metadata](laws.json) · [BibTeX](laws.bib) | [Reading record](../reviews/laws.md) |
| 09 · Prescribing the capacity and optimal output field of a rational channel | [PDF](fields.pdf) · [Full TeX](fields.tex) | [Metadata](fields.json) · [BibTeX](fields.bib) | [Reading record](../reviews/fields.md) |
| 10 · Simultaneous tensor cuts through logarithmic order | [PDF](coherent.pdf) · [Full TeX](coherent.tex) | [Metadata](coherent.json) · [BibTeX](coherent.bib) | [Reading record](../reviews/coherent.md) |
| 11 · When Bell pairs beat private bits | [PDF](advantage.pdf) · [Full TeX](advantage.tex) | [Metadata](advantage.json) · [BibTeX](advantage.bib) | [Reading record](../reviews/advantage.md) |
| 12 · Reliability of entanglement distillation with many helpers | [PDF](assistance.pdf) · [Full TeX](assistance.tex) | [Metadata](assistance.json) · [BibTeX](assistance.bib) | [Reading record](../reviews/assistance.md) |

## What is checked

* **Reliability of entanglement distillation with many helpers** treats a pure state and two recipients. The direct exponent and the joint threshold are analytical. Lean checks the weighted norm identity, elimination and projection inequalities and adaptive iteration. The regularized strong converse calculation concerns unconditional fidelity.
* **When Bell pairs beat private bits** gives a direct operational separation. The sharp 12/11 comparison is an analytic result. Lean covers the common-center identity, grid arithmetic, six-site amplitudes, matching reconstruction and rigidity, several inequalities and the integer descent implication. The additional whole-bit result through six sites uses finite computation. The seven-site obstruction is an analytic proof, with a separate partial formalization of the stabilizer converse. The offline checker reconstructs both cones and every descent test. The general conversion with trusted helpers covers both vanishing and zero error. It and the logarithmic converse use written arguments with partial support from scalar inequalities checked in Lean.

* **Tree packing** has an end-to-end Lean partition criterion for one or two optional vertices. The proof covers connectivity, pruning, resource choices, the one-helper interval and the joint inequalities. For two helpers, Lean identifies the rows with components of actual resource graphs and proves both directions between the root-flow formulation and resource-disjoint minimal connected trees at integer demand and appearance counts. A companion equivalence allows a real second appearance count on the orientation side and supplies an integer count with an actual packing. The minimum-cut algorithms, nonleaf refinements and the several-helper running time remain written theorems.
* **Rectangles** has Lean proofs for the largest-area solution over integers and the corresponding Hamming optimum over any field. Limits for general matrices, the denominator results and the tensor applications have written proofs.
* **Arrays** has a portable elementary proof of both constant factors, the general first-power obstruction and the exact minima at 7, 22 and 70 columns. The decreasing window uses a separate analytic estimate.
* **Prescribed information variance** has a Lean proof of both directions of the interval classification, including positive channels. The general likelihood polytope converse and the arithmetic decision procedure are written.
* **Simultaneous tensor cuts** gives joint bounds for arithmetic error and complex overlap through logarithmic order. Lean proves the finite shared-loss implication. The geometric, quantum and asymptotic arguments are written.
* **Optimal output fields** includes an exact Lean proof for the nine-input example, a positive example and rational tests of the interpolation systems. The general realization theorem is a written proof.
* **Binary information theory** has portable Lean results under the prime logarithm premise. See the [separate compiled applications](../docs/theorems.md#separate-upstream-checks) for the exact conclusions reached by connecting the upstream sources. Further results are labeled in the papers.
* **Tree entanglement, GHZ fidelity and extremal variance** ask for numerical reproduction of the accompanying calculations. Their quantum and asymptotic statements are written proofs. Scalar and combinatorial Lean statements have their own entries.

Use [the theorem index](../docs/theorems.md) to compare a claim with the precise proposition checked by Lean. The default root replay does not rerun the two separate source builds. The [numerical entry point](../verify.py) reproduces the recorded examples in read-only Python. Each DOI or preprint identifier can also be compared with its original publication. Code, lab papers and web references may be absent from scholarly indexes.

## Citation checks

Run `python3 tools/references.py` to validate all local release files and match the bibliographies with the complete manuscripts. After the material is public, `python3 tools/references.py --paper ports --send-public` sends only that public article's text, abstract, title, references, requested tier and public repository address to [certXiv's reference checker](https://certxiv.org/developers). It requests no shared report, uses no account and cannot submit the work. The results are written under `build/references/`. Treat an inferred match on a source without a supplied identifier as a warning, even if an external tool marks it verified. Inspect the returned title and the original source. Reference checks do not assess the proofs.

## Editing and rebuilding

Edit the canonical bodies in [notes](../notes), the claim and submission fields in [the registry](../research/registry.json), the BibTeX entries here and the recorded response to each critique in [reviews](../reviews). Follow the [build sequence](../README.md#reproduce-the-results). After inspecting the typeset files, `python3 tools/papers.py --publish` refreshes these local release files. The full TeX documents and metadata here are generated. CI recomputes them and rejects missing entries, unmatched links, stale references and digest changes.

AI-assisted readings are separate from human peer review. The reading records name the model, reviewed revision, feedback run and specific ideas accepted or declined. The author is responsible for any publication decision.
