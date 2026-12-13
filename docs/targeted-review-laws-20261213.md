# Targeted submission review: information variance at channel capacity

**Decision, 13 December 2026: retain this paper as a strong submission candidate.** I found no material mathematical gap in the three requested written extensions: the likelihood-law polytope converse, the sharp positive floor with its rational attainment condition, and the conditional arithmetic decision procedure. The abstract correctly restricts the rational-output claims and identifies the complete variance-interval classification as the Lean-checked result. No mathematical correction was required. Two editorial clarifications were subsequently applied and released locally, as recorded below.

The revised manuscript repeats “Under (P)” before the Gram proposition's final assertion about algebraic members of the cone, and explicitly includes the sharp lower envelope and its attainment criterion in the reproduction section's list of written arguments. These clarify conditions already present in the section, proof and registry; they do not repair a counterexample or change a hypothesis.

## Review boundary and source identity

This was a targeted mathematical reading by ChatGPT under Willy Nilsson's direction, not independent human peer review. I read the relevant definitions and proofs in `notes/laws.tex`, their assembled presentation in `papers/laws.tex`, the abstract in `papers/laws.json`, the claim registry, the prior reading record, and the corresponding Lean declarations in `Extensions/Laws.lean`, `Extensions/Prescribe.lean` and `Extensions/Endpoints.lean`. I also checked the recorded fresh verification metadata and the external-input descriptions.

The repository HEAD at the initial review was `9a5e70d028b6a4aea7b598c69ba850d733071764`. At that point, all eight source files listed in the baseline hash table below were byte-identical to their versions at the already checked mathematical revision `07bab8640c21eb9e7e89cc9c2d134754cdb4c585`. The later editorial changes affect only the canonical note, its assembled TeX/PDF, and the release manifest. All inspected Lean sources, the diagnostic, the claim registry and the abstract metadata remain byte-identical to that checked mathematical revision. The existing fresh build/kernel evidence therefore still applies to the formal sources. I did not start another Lean/cache run, rerun the numerical suites, verify the upstream logarithm theorem independently, or make a priority claim. No new numerical experiment was needed to resolve the requested proof questions. The dimension-cost proposition, general efficiency, and the diagnostic extreme-ray implementation were outside this bounded review.

## Claim-to-evidence alignment

| Claim | Actual evidence and assessment |
|---|---|
| Complete variance-interval classification, including positive channels | `Extensions.Endpoints.classification` is an equivalence with the stated rational-matrix, rational positive common-output and rational exponentiated-capacity conditions. Its positive flag requires positivity of every matrix entry. The interval condition includes actual attainment, so an empty input domain cannot make the statement vacuous. The manuscript's bit/natural-unit conversion is correct. |
| Realizing prescribed finite lists of likelihood laws | `Law.realization`, `Law.all_laws` and `Law.mixture` supply the cyclic construction, characterize optimizing inputs by their uniform output, realize every mixture of row types, and match every real test function of the ratio. This is substantial formal coverage of the sufficiency direction. |
| Converse for the entire likelihood-law polytope | The rational active-input polytope and its image under the law map are treated in the written argument. The registry correctly marks `all-polytopes` as partial. I found the converse valid. |
| Sharp positive floor, approximation and equality arithmetic | Written proof, with finite diagnostics as supporting checks; no general formal target is claimed. The registry marks `positive-floor` as written. I found the argument valid under its stated conditions. |
| Algebraic optimal data and arithmetic comparison | The semialgebraic argument for algebraicity is unconditional and written. The comparison algorithm is sound without (L); its universal termination is conditional on (L). Gram uniqueness and the algebraic-cone description use (P). The registry preserves this distinction. |

The broad title describes the main result accurately. The abstract does not say that the entire paper is formalized. Its sentence “Lean checks both directions of the variance interval classification” matches the actual target; its separate description of the likelihood converse as written is appropriate. The conditional comparison claim is explicitly labeled conditional.

## Semantic check of the headline formal target

I unfolded the realization predicate rather than relying on its name or the declaration's successful build. The definitions concern genuine stochastic matrices and genuine joint information variance:

| Formal definition | Meaning after unfolding |
|---|---|
| `Laws.Prob p` | Every `p_x` is nonnegative and their finite sum is one. |
| `Laws.out p W` | The actual output `q_y = sum_x p_x W_xy`. |
| `Laws.information p W` | `sum_(x,y) p_x W_xy ln(W_xy/q_y)`. |
| `Laws.capacity W` | The supremum of that information over **all real-valued probability input distributions** on the finite input alphabet. |
| `Prescribe.joint p W` | `sum_(x,y) p_x W_xy (ln(W_xy/q_y) - information p W)^2`. This is the variance of the actual joint information density, not just a variance assigned to an auxiliary row law. |
| `Prescribe.possible W v` | There exists a probability input attaining the actual capacity whose actual joint variance equals `v`. |
| `Endpoints.Cone v` | A finite sum of natural-log squares of rational arguments at least one, with nonnegative rational coefficients. Reciprocation covers smaller positive arguments without changing the square. |

`Endpoints.Realizes B u v positive` existentially supplies finite alphabets, a rational matrix `W`, and a rational output vector `q`. It requires `Prob` for every cast row of `W`, positive `q`, capacity `ln B`, the same output `q` for every capacity-achieving input, and `possible W w` exactly for `w` in the closed interval `[u,v]`. When the Boolean flag is true, **every** channel entry must be strictly positive.

The realization predicate is the **left side of the theorem's equivalence**, not an input assumption used to establish sufficiency. The headline theorem has only the displayed parameter conditions `B in Q`, `B>1`, `u<=v` and the positivity flag. In the construction direction, finite cone presentations feed `prescribe_interval` or `positive_interval`, which build explicit cyclic stochastic matrices. Their proof calls `Law.realization`; `balanced_capacity` bounds every real probability input and exhibits an attaining one before identifying the supremum. The `common` lemma applies `Law.mixture` to the actual squared centered log function and proves the equivalence for `possible` in both directions. Thus the channel, its capacity and its full interval are proved, not inserted as an unexplained witness premise.

In the necessity direction, interval attainment supplies actual minimizing and maximizing inputs; `necessary` uses rationalization in the common-output fiber and `stationary` to preserve each extreme value. These prove cone membership. `zero_impossible` proves the extra strict-positive restriction from the actual variance formula and capacity, without a rationality hypothesis.

Two definition-level edge cases are harmless. Although `Realizes` does not separately declare a nonempty input alphabet or a normalized `q`, attainment of `u` (because `u<=v`) produces a probability input, ruling out an empty alphabet, and `q` equals its actual output, hence is normalized. Lean's totalized logarithm at zero also causes no semantic change: zero joint-mass cells contribute zero, while a positive joint-mass cell forces its output coordinate to be positive. The formal `center` proof treats this fact explicitly. Finally, dividing means by `ln 2` and variances by `(ln 2)^2` gives exactly the manuscript's bit conventions.

**Conclusion:** no abstract-predicate substitution, omitted stochasticity condition, rational-input restriction, conditional variance substitution or vacuous optimizer family was found.

## 1. The likelihood-law polytope converse

The principal potential problem was irrational optimal input weights. Rational channel entries alone would not justify rational likelihood values or rational optimizer vertices. Here the added **rational optimal output** hypothesis supplies both requirements.

After globally unused columns are removed, the optimal output is unique and positive. The written proof uses strict concavity of output entropy for uniqueness and the positive `t log(1/t)` gain from charging a previously missing reachable output for positivity. Neither argument assumes an interior optimal input. The reference-output identity then gives every row divergence at most capacity and identifies the optimizer set as

\[
\{p\ge0:\;\sum_xp_x=1,\ pW=q_*,\ p_x=0\text{ off the active rows}\}.
\]

Although identifying the active rows involves logarithms, once that finite subset is fixed, all coefficients in these equations are rational. The resulting bounded polytope has rational vertices. This is an existence argument, so it does not require an unconditional algorithm for comparing logarithms.

With `q_*` fixed, the law of `W_xy/q_{*,y}` is a linear function of `p`, on a fixed finite rational support. Its image is therefore exactly the convex hull of the laws at those rational vertices. The reciprocal budget is

\[
\mathbb E[1/R\mid x]=\sum_{y:W_{xy}>0}q_{*,y}\le1.
\]

It is one for positive rows. The theorem classifies sets that *can be realized* by a positive channel; it does not incorrectly infer that an original channel has no inactive zero entries from its optimal law set.

The converse construction also closes correctly. Clearing denominators of `pi_a(r)/r` gives integral counts on a common alphabet; the reciprocal budget bounds the total count; the resulting row sums to one. Cyclic shifts produce the uniform reference output for every prescribed mixture of row types. Equal row divergences make precisely the inputs with that output optimal. Thus no extra optimal laws appear and no target mixture is lost. If the reciprocal budget is one, no zero positions remain.

Boundary cases do not require a missing hypothesis: the stated moment conditions themselves imply nonnegative capacity by Jensen's inequality, and at zero capacity they force the point mass at ratio one.

## 2. The sharp floor and its arithmetic attainment condition

The crucial identities are valid because the support rows are positive:

\[
\mathbb E X=0,\qquad \mathbb E e^{-X}=B>1,
\qquad X\ge-L.
\]

All alphabets are finite throughout the manuscript, so the moments used here are finite. `X` cannot be constant, which gives the strict requirement `L>ln B`.

For `Y=-X` and `t=V_e/L`, the Hermite quadratic through `e^L` and tangent at `-t` majorizes `e^y` for every `y<=L`. The interpolation remainder has sign `(y-L)(y+t)^2`, with a strictly positive third derivative. It vanishes only at the two nodes. Evaluating the quadratic on the centered law on `{L,-t}` with the same variance gives

\[
B\le F_L(t),\qquad
F_L(t)=\frac{t e^L+L e^{-t}}{L+t}.
\]

Direct differentiation gives

\[
F_L'(t)=\frac{L e^{-t}}{(L+t)^2}
\bigl(e^{L+t}-1-L-t\bigr)>0.
\]

The endpoint values are `1` and `e^L`. This proves existence and uniqueness of the specified positive root `v`, the bound `V_e>=Lv`, and the two-point equality condition. The strict elementary bound follows by comparing the integral remainder for the negative atom with its strictly larger value at `L`; the claimed strictness is justified.

The rational approximation argument also respects the lower bound. Choose rational `r_k>1` so `u_k=k ln r_k<=L` and `u_k->L`. Then the mesh `ln r_k` tends to zero. At `w=m ln r_k`, the two-point masses are rational, as are both exponentials in `F_{u_k}(w)`. For rational `B`, mixing adjacent values that bracket `B` uses a rational weight. All ratio values and masses remain rational, the reciprocal moment is exactly one, and the resulting positive cyclic channels have variances tending to `Lv`. The construction uses no unproved continuity of a channel optimizer: it realizes the required law explicitly.

The delicate attainment step is also valid. An optimal input itself need not be rational. At equality its likelihood law has just two atoms. Express the input as a mixture of rational optimizer vertices. Every vertex with positive mixture weight must have support contained in those same two atoms, because probabilities cannot cancel. Its fixed mean then forces the same two-point weights. Hence those weights are rational, giving `v/L` rational; rational ratio values and rational `B` give rational `e^L` and `e^v`. Conversely, those arithmetic conditions make the two-point law rational and the likelihood-law theorem realizes it. There is no hidden rational-input assumption.

## 3. Algebraic data and conditional comparison

Let `D` clear the denominators of the rational channel entries. The exponents `D W_xy` are nonnegative integers. With zero entries omitted, the displayed product inequalities are polynomial inequalities with rational coefficients and are exactly the row-divergence inequalities. Requiring equality whenever `p_x>0` is a semialgebraic implication, equivalently a finite disjunction.

Every optimizer supplies a solution. Conversely, for any solution, the reference-output identity gives both an input attaining `log B` and an upper bound of `log B` for every input. Hence the projection to `(B,q)` is the unique optimal pair. A singleton semialgebraic set over the rationals consists of real algebraic coordinates and can be isolated effectively. Active rows are then tested by exact algebraic product comparisons, and optimizer vertices follow from finite linear algebra over real algebraic numbers. This establishes the algebraic-data part **without** (P) or (L), including channels with zero entries and zero capacity after unused columns are removed.

For comparison, every vertex variance is a quadratic expression in normalized logarithms of positive algebraic numbers, with real algebraic weights. Pairwise comparison of these finitely many expressions selects the endpoint values, after which polynomial relations between endpoints are handled by the same procedure.

The two searches have the advertised division of responsibility. Certified interval evaluation eventually detects every nonzero value and reports its sign. Enumerating integer multiplicative relations between the positive algebraic arguments is effective; every successful relation is an actual linear relation between their real logarithms. Reduction to the zero polynomial using such relations is therefore unconditionally sound. Positivity avoids any branch or `2 pi i` ambiguity.

The role of (L) is precisely completeness in the zero case. A finite basis of the rational relation space eventually appears. Choose a complementary logarithm basis containing `ln 2`. Under (L), it is algebraically independent over the algebraic numbers. Dividing by `ln 2` preserves algebraic independence of the remaining normalized coordinates, by homogenizing any proposed relation. Thus every zero polynomial value must reduce identically after the full relation space is known. No bound on multiplicative-relation heights is needed for this termination argument.

The additional algebraicity test for a vertex variance is valid under the same hypothesis: its quadratic pure-square coefficients are sums of positive real algebraic weights times rational squares. A constant polynomial therefore forces every centered log to be rational, equivalently each ratio belongs to `2^Q`. For a positive algebraic number of degree `d`, the proposed test `a^d in 2^Z` is equivalent to membership in `2^Q`; the field norm and the 2-adic valuation prove the needed denominator-divides-degree assertion.

## Submission recommendation

Keep the present main theorem, abstract, conditional labels and claim registry. Ground the formal headline in `Extensions.Endpoints.classification`, together with its stated definitions and the already recorded fresh replay. Present the sharp-envelope and full-polytope arguments as reviewed written mathematics. Retain the explicit logarithm premises for the arithmetic extension; this review does not close that external trust boundary.

## Editorial release and validation

After the review, the two nonblocking clarifications were applied to the canonical source `notes/laws.tex`:

- Gram proposition: “**Under (P),** the algebraic members of `V` are precisely the nonnegative rationals.”
- Reproduction section: added “the sharp lower envelope and its attainment criterion” to the list of written arguments.

The repository workflow was followed: refreshed evidence with `python3 tools/evidence.py`, assembled the manuscript using `python3 tools/papers.py`, and rebuilt only the affected PDF with Tectonic 0.17.0 (`tectonic --untrusted --keep-logs --outdir build/papers build/papers/laws.tex`). The build succeeded. The result has 10 pages and 119,221 bytes. The compiler log has no missing characters, overfull boxes, undefined references/citations or LaTeX errors. Pages 7, 8 and 9 were rendered and visually inspected: the clarified proposition, revised scope list and following evidence appendix are legible, with no clipping or layout defect.

The existing `tools.papers.inspect` and `tools.submission.track` functions validated and updated the Laws release; only its record was replaced in the canonical manifest. The unmodified full command `python3 tools/papers.py --check` then passed for all ten releases. The local bibliography check `python3 tools/references.py` also passed. All nine other manuscripts, their PDFs, metadata and bibliographies remained byte-identical. The Laws abstract metadata and bibliography also remained unchanged. Among the 43 captured source/release files, exactly four changed: `notes/laws.tex`, `papers/laws.tex`, `papers/laws.pdf` and `papers/manifest.json`. No generator, registry, mathematical definition, Lean proof or diagnostic was changed.

This was a manuscript build and release-consistency check, not a new Lean or numerical replay. The previously recorded fresh proof evidence applies because the formal inputs are unchanged. No commit, push or public submission was made as part of this editorial task. Detailed before/after hashes and actual check output are recorded in the accompanying `editorial-release.json`, with the compiler and validation logs retained in the audit evidence.

| Revised file | SHA-256 |
|---|---|
| `notes/laws.tex` | `354b330bd2924e47d326592b42cd7f7478a37387b052154a85332645b3e60332` |
| `papers/laws.tex` | `0dbfb3af47c5ce29b84ffd2a7d7adeb068496ce69ac6fa6cfc9986d66f534953` |
| `papers/laws.pdf` | `2af8033157e9bb1505d5107e9d0ab5eabbab427e560b6ceacbddc2dd543f70dc` |
| `papers/manifest.json` | `14ee9543d1bbb67f43a87d5dbd065c6035b68672500839abc54ef1d38b2379d0` |

## Reviewed baseline source hashes

These SHA-256 values identify the sources as initially reviewed, before the two editorial changes. All matched the checked mathematical revision identified above. The revised manuscript hashes are listed separately in the preceding section.

| File | Hash |
|---|---|
| `notes/laws.tex` | `e1b4002feba38f2730394a4596d9fda2b219d1d253d36abd2a4b9879e23f63c8` |
| `papers/laws.tex` | `2d0cc9a2ea0ba8e8bf0c76731fbb1c6565d22814345d74ec87b4590e7b861d15` |
| `papers/laws.json` | `50cd046429fcb3071b8b3d4356f288f6fc44a491b3477d9d49d806794321eec3` |
| `research/registry.json` | `96500db834be072cabdac54ec3d958f1059354b3c735030a564666ce802bde03` |
| `Extensions/Laws.lean` | `a0505d7cedc3154b13b977a165297e885ecde02892c35c0d8e04ab2d42647b28` |
| `Extensions/Prescribe.lean` | `f152f41618e8c0fa4f964cd303169f18352005b7479230b3f6239a37436a4198` |
| `Extensions/Endpoints.lean` | `3ff9e67a290707176d98a143e2482e907425a857a98f25e3a539329411a47eda` |
| `diagnostics/laws.py` | `04c0e006d274470dd21eaf690e50030e2369f60ce802c944b34615a637f13666` |
