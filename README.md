# OpenAI Anthropic Math Extensions

[![Research checks](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/verify.yml/badge.svg)](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/verify.yml) · [Theorem registry](docs/theorems.md) · [Numerical results](research/expected.json) · [Release manifest](papers/manifest.json) · [Reading list](docs/reading.md) · [Reviewer inputs](docs/referee.md)

Independent research directed by Willy Nilsson, with mathematical development, formalization, implementation and drafting by ChatGPT/Codex. This project is unaffiliated with the named labs and researchers. Our aim is to take a precise mathematical result, ask what it implies in another setting and build reusable proofs and tests. The papers credit the specific sources used. No priority claim or independent human review is implied.

## Current research

[How reliably can helpers distill Bell pairs?](papers/assistance.pdf) The direct error rate for a general pure input with several separate helpers was left as a difficulty in [Vrana’s discussion](https://arxiv.org/pdf/2507.13778#page=29). Our proposed solution keeps each physical measurement local and uses a different hypothetical truncation for each cut. At the entropy threshold, even cuts whose operators fail to commute enter a joint Gaussian limit. For two W states with separate helpers the predicted limit is **8.04%**, compared with **50%** from each individual cut. The [exact counts](diagnostics/assistance.py) check the corresponding fluctuation events. The [operator tests](tools/test_assistance.py) are optional and use NumPy. The operational results have written proofs and selected inequalities are formalized.

### Joint processing and conference keys

[When Bell pairs beat private bits](papers/advantage.pdf) studies conference keys with three recipients and any number of trusted helpers. The proposed sharp advantage is **12/11 in the limit**. No finite graph attains it. Joint measurements can approach it even when every qubit is measured before the public discussion. The comparison allows unlimited classical interaction and collective processing within each original link.

| Network | Bell pairs | Separate-link key rate | Joint key or GHZ bits | Ratio |
|:--|--:|--:|--:|--:|
| Six sites | 15 | 15/4 | 4 | 16/15 |
| 28 sites | 156 | 13 | 14 | 14/13 |
| 91 sites | 576 | 24 | 26 | 13/12 |

The six-site example addresses [Neumann and coauthors’ first question on page 7](https://arxiv.org/pdf/2605.18399#page=7). Its graph and cut values appeared in [Vazirani, Example 19.2](https://doi.org/10.1007/978-3-662-04565-7). The larger construction builds on [three-terminal rounding](https://arxiv.org/abs/cs/0205051). Each triangular face gets an alternating form. A shared edge needs only enough Bell pairs to implement the difference between adjacent forms. [Pebody’s constant-sum theorem](https://arxiv.org/abs/1608.05740) enters the proof that the grid assignment minimizes the continuous relaxation.

For arbitrary pure inputs with a fixed set of trusted helpers, the manuscript gives a protocol for converting an interactive key scheme into shared GHZ states at the same asymptotic rate. The equality holds separately for vanishing error and for exactly zero error. [Sun's all-recipient argument](https://arxiv.org/abs/2611.32886) uses the local key to erase records. For helpers without such a copy, random bases give a full-size fidelity bound. A different measurement gives an exact state from a perfect key at the cost of a number of bits logarithmic in the key length. A one-helper tetrahedral example shows why the equality of rates permits a finite loss.

The paper also identifies a limit of cut-based reasoning. In the crossed seven-site example, the partition bound allows four bits per copy. Even heralded exact success at that bound is impossible. The exact stabilizer GHZ rate there is **23/6**. Six copies produce 23 GHZ bits, and the best squared fidelity at the 24-bit target is one half. Run `python3 tools/simulate_grid.py --cross 6 12 --samples 18` with Stim to exercise the 342-qubit construction. With unrestricted LOCC, maintaining fixed positive fidelity or key overlap costs at least half the base-two logarithm of the number of copies, up to a constant. The unrestricted vanishing-error capacity of that graph remains open here.

* The [manuscript](notes/advantage.tex) gives a written proof. Its [reading record](reviews/advantage.md) identifies which revisions the two AI readers actually evaluated.
* [Lean](docs/theorems.md#claim-plane) checks the common lift through a symplectic plane, the [rounding arithmetic](Extensions/Mesh.lean), the [six-site amplitudes](Extensions/Circuit.lean) and [matching reconstruction](Extensions/Gap.lean). For the exact stabilizer test, Lean covers the [backward map on branches](Extensions/Lift.lean), [shortening](Extensions/Shorten.lean) and [restriction and overlap bounds](Extensions/Crossing.lean). The full physical reduction and the finite enumeration remain outside Lean.
* `python3 diagnostics/advantage.py` constructs the protocols and checks the dual witnesses for lattice denominators 2 through 14. After installing [Stim 1.16.0](https://pypi.org/project/stim/1.16.0/) optionally run `python3 tools/simulate_grid.py --size 6 --samples 42` for the 28-site circuit. No simulator is needed for the default tests.
* The command `python3 -m tools.test_crossed_ports` constructs the physical port spaces, checks the intermediate dimensions and exercises the restriction proof after shortening the target.
* The optional NumPy command `python3 tools/test_crossed_filter.py` tests complex tensor reshaping, the first operator bound and the helper example. It does not enter the proofs.
* For the separate whole-bit result `python3 tools/normaliz_check.py --exe /path/to/normaliz` reproduces both Hilbert bases independently of the standard-library computation.

## Two applications checked with their dependencies

| Conclusion | Source build and result |
|:--|:--|
| For every integer n ≥ 3 there is a pairwise-independent sampler on q symbols using two uniform seed symbols with n−1 ≤ q ≤ 7(n−1)/6. Outside n = 7 the upper bound improves to 23(n−1)/20. | [Prime-power and sampler proof](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49100120694) · [source](bridges/primes/CertifiedAlphabet.lean) |
| For every reduced rational coin, entropy and information variance are algebraically independent exactly outside the exceptional families. For every integer k ≥ 2 the capacity and dispersion of the Z-channel with a = 1/(k+1) are also algebraically independent. | [Logarithm, coin and optimized channel proofs](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49117855320) · [source](bridges/logarithms/CertifiedEntropy.lean) |

Both runs compiled the relevant upstream proofs and replayed our application modules against their compiled imports. The [audits](docs/theorems.md#separate-upstream-checks) list only the standard axioms. The portable project now proves the [constant factors](docs/theorems.md#claim-elementary) and [sharp case at seven](docs/theorems.md#claim-order-six) without an external prime estimate. The decreasing bound uses the separate prime build. The logarithm build supplies the input to the coin classification and [matrix-defined capacity and variance theorem](bridges/logarithms/Check.lean). It checks the source declaration for general logarithms as well. The general algebraic Z-channel classification remains a written conditional result.

## Read the notes

The [article files](papers/README.md) include complete TeX, PDFs, BibTeX, proposed certXiv metadata and AI contribution records for every paper. The links labeled TeX below lead to the editable source bodies.

| Note | Question | Materials |
|:--|:--|:--|
| 01 · [Tree entanglement costs beyond the entropy rate](papers/tree.pdf) | Can extra relays improve fidelity? Can identical edge spectra lead to different second-order costs? | [TeX](notes/tree.tex) · [Checks](diagnostics/tree.py) · [Reading record](reviews/tree.md) |
| 02 · [Tree packings and GHZ fidelity with up to two helpers](papers/relay.pdf) | How rapidly does fidelity fall above the rate allowed by a network with up to two optional relays? | [TeX](notes/relay.tex) · [Checks](diagnostics/relay.py) · [Reading record](reviews/relay.md) |
| 03 · [Packing trees when each resource offers a choice of pairs](papers/ports.pdf) | Can every ordinary terminal cut be satisfied one at a time, yet the joint packing still fail? | [TeX](notes/ports.tex) · [Lean](Extensions/Packing.lean) · [Checks](diagnostics/ports.py) · [Reading record](reviews/ports.md) |
| 04 · [Rank with unrestricted divisible errors](papers/rectangles.pdf) | Can large multiples of a modulus conceal a low-rank approximation? What changes if we allow a denominator? | [TeX](notes/rectangles.tex) · [Lean](Extensions/Rectangle.lean) · [Checks](diagnostics/rectangles.py) · [Reading record](reviews/rectangles.md) |
| 05 · [The alphabet cost of pairwise independence](papers/arrays.pdf) | How large an alphabet suffices to generate many pairwise independent samples from two symbols? | [TeX](notes/arrays.tex) · [Upstream proof build](bridges/primes) · [Checks](diagnostics/arrays.py) · [Reading record](reviews/arrays.md) |
| 06 · [Algebraic relations in binary information theory](papers/entropy.pdf) | When can entropy and variance satisfy a polynomial equation, and what happens to optimized channels? | [TeX](notes/entropy.tex) · [Lean](Extensions/Entropy.lean) · [Upstream proof build](bridges/logarithms) · [Checks](diagnostics/entropy.py) · [Reading record](reviews/entropy.md) |
| 07 · [Extremal information variance at fixed capacity](papers/dispersion.pdf) | How much can information fluctuate at fixed capacity, and what changes when the outputs are quantum states? | [TeX](notes/dispersion.tex) · [Lean](Extensions/Dispersion.lean) · [Checks](diagnostics/dispersion.py) · [Reading record](reviews/dispersion.md) |
| 08 · [Prescribing information variance at channel capacity](papers/laws.pdf) | Which distributions and variance intervals can one channel realize at capacity? | [TeX](notes/laws.tex) · [Lean](Extensions/Prescribe.lean) · [Checks](diagnostics/laws.py) |
| 09 · [Capacity and optimal output fields](papers/fields.pdf) | Can a rational channel have any specified algebraic optimal output probability? | [TeX](notes/fields.tex) · [Lean example](Extensions/Fields.lean) · [Checks](diagnostics/fields.py) |
| 10 · [Simultaneous tensor cuts through logarithmic order](papers/coherent.pdf) | How much can the common error across every cut save? | [TeX](notes/coherent.tex) · [Lean](Extensions/Windows.lean) · [Checks](diagnostics/coherent.py) |
| 11 · [When Bell pairs beat private bits](papers/advantage.pdf) | Can joint measurements make a longer conference key with trusted helpers? | [TeX](notes/advantage.tex) · [Lean](Extensions/Advantage.lean) · [Checks](diagnostics/advantage.py) |
| 12 · [Reliability of entanglement distillation with many helpers](papers/assistance.pdf) | How do tied minimum cuts change the probability of getting Bell pairs? | [TeX](notes/assistance.tex) · [Lean](Extensions/Assistance.lean) · [Checks](diagnostics/assistance.py) |

**When arithmetic corrections help.** In [the matrix paper](notes/rectangles.tex), the integral optimum is restored once the modulus reaches a sharp cutoff depending only on the rank budget and denominator. [The tensor companion](notes/coherent.tex) uses one common loss across cuts to derive a logarithmic cost correction. Its four-site example fails commutation at every root. The full spectral and asymptotic arguments are written proofs.

**An irrational output at a rational channel.** A question from [Fable’s reading](reviews/laws.md) led to a [nine-input example](Extensions/Fields.lean) with capacity log₂ 3 and a unique optimum. The [general construction](notes/fields.tex) prescribes the capacity, number field and individual optimal output entries. The small example has a full Lean proof. The general construction is a written argument. See the [reading record](reviews/fields.md) for attribution.

**Prescribing a variance interval.** [The eighth note](notes/laws.tex) has a [two-way Lean classification](Extensions/Endpoints.lean), including strictly positive rational channels. It estimates the number of letters needed for a family of wide variance intervals. [The article on matrices](notes/rectangles.tex) characterizes the limiting approximation sets for arbitrary real targets using the Hecke equidistribution theorem. Both size estimates and the matrix limit are written arguments.

**The integral matrix theorem.** For a zero-one matrix made of rectangles disjoint in both rows and columns, adding unrestricted multiples of an integer modulus does not improve the optimal squared error of a rank-constrained integer approximation. Lean checks the optimum for every largest-area selection, including ties and arbitrary input order, and the same Hamming formula over any field. See [the precise Lean statement](docs/theorems.md#claim-top). This extends a matrix question in OpenAI’s [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L518). The denominator bound and the joint limit are partly formalized. The written part gives an exact [Smith normal form test](docs/theorems.md#claim-smith-lift) for a low-rank lift and finds the sharp modulus threshold at corank one.

**A number-theory application.** The fifth note uses the same matrix theorem for coherent orthogonal arrays. An [elementary argument](Extensions/Elementary.lean) proves both constant factors directly. A [character sum](Extensions/Design.lean) proves the obstruction for general arrays, including [exact sizes at 7, 22 and 70](Extensions/Six.lean). A second route uses a precise Chebyshev estimate. A [separate build](bridges/primes) connects it to the compact Lean proof based on Levent Alpöge's work with Claude and to Andrew Sutherland's equivalence. There is also an independent written route to the uniform factor using Dusart's prime interval.

**A sharp comparison in information theory.** At fixed positive capacity, the seventh note derives different large-dimension variance bounds for classical channels and quantum ensembles. The written proof identifies the additive constants and constructs matching families. Lean checks the finite bound for balanced channels and key scalar inequalities. A separate numerical test reconstructs the quantum matrices directly.

**How far does the partition test go?** Take a finite list of resources, each of which can connect a single pair from its own list of vertices. Through all required vertices, the maximum number of disjoint trees is the minimum normalized crossing count rounded down if there are at most two optional vertices. Lean checks the [one-helper theorem](docs/theorems.md#claim-port-packing) and the [two-helper theorem](docs/theorems.md#claim-duo), down to the actual edge choices. At three helpers, an example from the secret-key literature has partition value 2 and fractional packing value 9/5. Both classical key agreement and quantum GHZ distribution can still achieve 2 by coding on this example. The [operational arguments](papers/relay.pdf) are written proofs.

The tree note gives a one-shot reduction, a joint Gaussian limit and a logarithmic correction under an additional commutation condition. The relay note connects a question posed in [2010](https://arxiv.org/abs/1008.1079) with recent results on [secret keys](https://arxiv.org/abs/2611.29616) and [GHZ distillation](https://arxiv.org/abs/2611.37558). These are research manuscripts with written proofs. Only the exact statements in the [Lean index](docs/theorems.md) have machine-checked proof status.

## Reproduce the results

For a read-only numerical replay in a clean checkout run `python3 -I -S -B verify.py`. The [certXiv instructions](certxiv.json) invoke the same script. It compares all computed results with the stored record and checks the corresponding TeX tables. No network, external Python packages, model key or write access is needed.

The root is a single Lean project. Both `lake build` and `lake env leanchecker` target `Extensions`. The [two optional source builds](bridges) use templates with distinct version pins. Their scripts create separate projects under `build/` and fetch the corresponding public sources. The default replay checks the portable implications. The external builds supply the hypotheses separately.

Use a clean Linux checkout with Git, curl, Bash, and Python 3.12.14. The workflow supplies a pinned Lean installer when needed, restores the locked Mathlib imports and rebuilds the project. It uses no third-party Python packages.

~~~sh
python3 -m unittest discover -s tests -v
bash tools/lean-ci.sh
python3 tools/diagnostics.py
python3 tools/evidence.py
python3 tools/papers.py --check
bash tools/pdf-ci.sh
~~~

* **Proofs.** The [build](.github/workflows/verify.yml) treats Lean warnings as errors, inspects the compiled declarations and replays the combined module and its imports in a fresh kernel environment. Only standard Lean axioms are admitted. No project object files are downloaded.
* **Diagnostics.** Independent algorithms check the examples and regenerate tables in memory. CI rejects differences from reviewed data. The graph test enumerates 107,658 labeled multigraphs with two through five terminals, both counting and forbidding a helper leaf. The two-helper test compares the predicted counts with explicit packings in 100,352 inventories, including resources with selectable pairs.
* **Registry.** Every authored public Lean theorem has one record. Missing or extra declarations, unregistered modules, cycles, and unsupported status upgrades fail the build. The compiled type defines the scope of each formal claim.
* **Manuscripts.** The generator combines the [common preamble](tools/preamble.tex), TeX bodies, current audited names, and claim metadata. CI checks the source and release hashes, compiles separate fresh PDFs with Tectonic, and checks the final logs. The OS and font bundle may affect binary PDF bytes. The release manifest attests the checked-in bytes. The workflow artifact contains the freshly generated copies and their own digests.
* **Literature monitoring.** [Search arXiv, OpenAlex and Crossref](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/literature.yml) from the configured public topics. The [reading notes](docs/reading.md) distinguish search matches and sources used in the arguments.
* **Second reading.** The [paired reviewer inputs](docs/referee.md) use a separate manual dispatch. The workflow can call Fable. Astra is run locally against the same public input digest. Model feedback has no route to a verified status.

For a reviewed change, use `python3 tools/diagnostics.py --update` only after inspecting the changed numbers. Run `python3 tools/evidence.py --update` after the proof build to refresh the index. Assemble with `python3 tools/papers.py`, typeset and inspect the pages, then use `python3 tools/papers.py --publish` to update the same current PDFs and manifest. These commands do not push changes.
