# Ports: focused submission decision

**13 December 2026. Project direction: Willy Nilsson. Source inspection and mathematical review: ChatGPT/Codex.** Existing contributor credit, including Claude Fable's named contributions, is unchanged.

## Decision

**Suitable to retain in the submission shortlist with its present formal/written scope. This focused review found no missing hypothesis, counterexample, or abstract overstatement requiring a correction.** The headline one- and two-helper equivalences concern actual finite resource-pair selections and trees. They do not assume the desired packing through an abstract feasibility or exchange interface. The cut-count algorithms, orientation-to-component bridge and nonleaf refinement also withstand the targeted proof checks below, while remaining written results.

This is a focused source-to-statement and proof audit, not an exhaustive peer review or a novelty determination. No manuscript or repository source was edited, no new Lean run was made, and no submission or venue evaluation occurred. The successful kernel and numerical runs cited below are the existing preparation evidence, not newly repeated checks.

## Exact source and evidence

Repository: `WillyNilsson/OpenAIAnthropicMathExtensions`, preparation commit `9a5e70d028b6a4aea7b598c69ba850d733071764`, branch `certxiv-preparation-20261213`. Its audit identifies mathematical revision `07bab8640c21eb9e7e89cc9c2d134754cdb4c585` as the freshly checked source; the preparation commit adds evidence without changing mathematical sources.

The standalone manuscript is `papers/ports.tex`, **Packing trees when each resource offers a choice of pairs**. Its SHA-256 is `3fc2b3f552fd7ee95336a97ddef66b79a3c37b9c9f4a71b164594429ca1755f4`. The metadata `papers/ports.json` has SHA-256 `7ea713230202a031d597177c41fb8cfbcb308609121fb741b5210a9bd53dae46`.

Existing evidence in `docs/submission-audit-20261213.md`, lines 7–25, records the complete Extensions fresh replay, 202 named declaration axiom reports, all ten numerical suites, claim validation and release-hash checks. The empty-environment replay took 488.942 seconds. Those are bundle-wide totals. The printed types and axiom lists for the headline Ports targets are in `verification-audit/2026-12-13/evidence.json`, under their fully qualified names, and in `docs/theorems.md`, lines 1203–1212 and 4231–4261.

## 1. The formal headline is an actual packing theorem

### Inputs and conclusions

`Extensions/Packing.lean`, lines 14–23, defines an `Inventory` using finite resource and terminal sets, a helper outside the terminal set, nonempty terminal supports contained in that set, and a helper-availability bit. It contains no packing witness or exchange axiom. `choices`, lines 43–47, explicitly enumerates resource indices, slots and distinct endpoint pairs lying both in the resource's ports and in the slot's prescribed vertex set. `Pack`, lines 49–51, requires a selected subset, injectivity of its resource projection, and connectivity in every slot. Opposite endpoint orders cannot spend one resource twice.

`Trees`, lines 602–606, additionally makes every selected edge indispensable for connectivity in its own slot. This is the manuscript's stated minimal-connected definition of a tree, not a separately imported library predicate for acyclicity. Its connectivity is substantive: `Components.lean`, lines 110–133, proves equivalence to crossing every cut that separates two prescribed vertices. The coloring definition therefore does not introduce an abstract connectivity oracle.

The ordinary test in `Packing.lean`, lines 372–381, is the explicit partition score inequality. The final type, lines 635–638, is

```lean
I.Ordinary K.card ↔ ∃ H ⊆ K, I.Trees K H
```

For two helpers, `Duo.Stock`, lines 30–42, similarly contains only port data and basic validity conditions. The helpers are distinct and outside the nonempty terminal set. Empty terminal support is allowed only for a resource offering both helpers, which includes the pure helper pair. `Duo.Ordinary`, lines 49–64, assigns the helpers to terminal blocks, possibly the same block, and removes exactly internal resources; a pure helper pair is internal precisely when the helpers share a block. `choices`, `pack` and `Trees`, lines 240–265, again give actual allowed pairs, global resource injectivity and minimal connected slots. The final theorem, lines 697–704, is

```lean
I.Ordinary k ↔ ∃ m : Kind → ℕ, (slots m).card = k ∧ I.Trees m
```

The complete printed types have no additional feasibility, exchange, component-bound or caller-supplied packing premise. The formal inputs allow harmless singleton ports and even a singleton terminal set; this broadens the manuscript's $n\ge2$, at-least-two-port model rather than excluding a case it claims to cover. The manuscript explains these definitional choices at lines 1073–1110.

### The intervening obligations are proved

The abstract representative theorem does expose component tests, but these tests are discharged in the inventory theorems. For one helper, `Packing.pack_of_bound`, lines 214–233, derives the candidate component tests from the marked partition tests. `largest_pack` and `ordinary_iff`, lines 478–529, derive an integral helper profile from the ordinary tests. `prune`, lines 608–632, then produces the minimal connected selections.

For two helpers, `Duo.mixed`, lines 218–237, constructs the integer profile using `Twin.whole_profile`; its supermodularity, integrality, nonnegativity and partition premises are supplied from the concrete stock. `Duo.obtain_pack`, lines 556–594, derives the actual clique/component bounds for every resource subset and invokes the proved candidate selection theorem. It does not ask the caller for those bounds. The reverse implication and pruning complete `tree_packing`.

This is stronger formal coverage than merely proving a scalar optimization rule under an assumed packing interpretation. The standard axiom reports are consistent with that reading, but it is the inspected definitions and complete theorem types that establish the scope.

## 2. Orientation relaxation and component rounding

The written formulation at manuscript lines 234–268 uses common undirected allocation variables with separate orientation splits for every possible root. The root-specific splits share the same allocations, which is essential. For nonempty $A\subseteq W$, rooting inside $A$ bounds internal allocation by $m_W(|A|-1)$. Summing over the clique components of any resource-copy subset $F$ forces at least $m_W(c_W(F)-1)$ allocation from resource types absent from $F$. All copies of those absent types are outside $F$, so their total capacity is at most the number of copies outside $F$. Summing over $W$ gives the representative criterion.

This remains valid if $F$ contains only some copies of a binary-encoded multiplicity: one present copy already contributes the entire allowed clique, while completely absent types still give a valid lower bound on outside demand. The conceptual expansion is used in the proof, not in the claimed formulation size. Integer type counts then allow actual slots and the representative theorem; the inequality itself is valid for real masses.

The component-increment bridge at lines 572–582 also covers the pure helper-pair case. An explicit reconstruction is useful. Let the terminal clique graph of $F$ have $c$ components. Let $S_i$ be the components touched by helper $h_i$, set $s_i=|S_i|$, and let \(\ell=|S_1\cap S_2|\). Put \(\delta=1\) if the helpers are joined either through a shared terminal component or through a pure helper-pair resource; otherwise put \(\delta=0\). Then

\[
c_0=c,\qquad c_1=c+1-s_1,\qquad c_2=c+1-s_2,
\]
\[
c_{12}=c+2-s_1-s_2+\ell-\delta.
\]

Thus the number of components touched by $h_2$ is `before` $=s_2$ before adjoining $h_1$, and `after` $=s_2-\ell+\delta$ afterwards. Consequently `after ≤ before + 1`; if `before > 0`, then `after > 0`. These are exactly the premises of `TwoHelpers.Row`, lines 17–25. The coefficients $a=c_2-c_0$, $b=c_{12}-c_1$ therefore obey the stated rounding cases. No assumption that every resource has a terminal port has slipped into this bridge.

The ceiling argument, manuscript lines 584–601 and `TwoHelpers.lean`, lines 44–153, preserves every component row simultaneously and fixes an already integral second-helper count. It proves equality on integer points of the projected demand/appearance region. It does not prove integrality of all allocation variables. Lines 604–611 explicitly preserve that distinction.

## 3. Directed-cut counts

The three advertised bounds at manuscript lines 853–868 follow from the written reductions inspected at lines 871–968:

| Task | Bound | Critical reason |
|---|---:|---|
| Test a prescribed integer $(k,p)$, $0\le p\le k$ | $n-1$ cuts | One maximum-weight closure problem for each terminal insertion |
| Return the helper-count interval or reject $k$ | $(n+2)(n-1)$ cuts | Two initial optimizations, at most $n-1$ failed lower-endpoint jumps and one final test |
| Find the largest demand | $n(2n-1)$ cuts | At most $n$ demand evaluations, each using $n-1$ insertion cuts and at most $n$ forced-block cuts |

The insertion network charges the old block score, rewards exactly the resources fully supported in the proposed new block, and implements the clipped helper bonus with a single additional node of cost $p$. This includes selecting no old block. Costs are nonnegative in the stated parameter range, and capacities exceeding the sum of finite weights enforce the dependencies.

The jump counts do not depend on enumerating the possible numerical capacities. At a failed lower-endpoint test, a maximizing line $a-tp$ has integer penalty $1\le t\le n-1$. Feasibility at the already checked upper endpoint establishes positivity of $t$. After jumping to \(\lceil a/t\rceil\), any still-positive maximizing line has strictly smaller penalty. The maximum-demand argument has the same strict decrease for slopes after jumping down to \(\lfloor b/s\rfloor\). Ties do not invalidate this comparison. Binary multiplicities affect bit lengths, not these iteration bounds.

The networks use listed resource types, not expanded copies, and the algorithm returns counts; the manuscript explicitly excludes an equally short bound for printing an exponentially long packing. No numerical experiment was needed to resolve a remaining doubt in these arguments.

## 4. Nonleaf helper counts

The endpoint in manuscript lines 479–485 is

\[
\min\!\left(U,\lfloor Y/2\rfloor,
Y-\max_{t\in T}y(\{t\})\right),
\]

with unchanged lower endpoint $L$. The proof at lines 488–529 correctly handles arbitrary port sets. In a packing maximizing total helper degree, a helper-capable resource used as a terminal edge inside a helper-containing tree can be rerouted directly to its child from the helper. A leaf-helper tree can exchange a terminal edge with a spoke in a tree of helper degree at least three, preserving total degree and improving the leaf tie break.

The critical additional exchange, lines 510–516, addresses a helper-capable resource used in a tree avoiding the helper. Removing its terminal edge determines a cut; a crossing edge on the corresponding terminal path in the leaf-helper tree can be transferred back, while the freed resource joins the helper to the opposite endpoint. Both trees remain connected with the correct edge counts, and helper degree increases. Thus the proof does not silently assume that every helper-capable resource is already spent through the helper.

If a leaf remains, all used helper resources are consequently spokes, numbering at most $2p-1$. Since $Y\ge2p$, an unused resource exists. Optimality forces every unused resource to offer only the leaf's terminal $t$; every helper-containing tree must have an $ht$ spoke, and a flexible resource supplying such a spoke could be replaced to improve the packing. All $p$ such spokes are therefore forced to $t$. At most $p-1$ resources can be nonforced, contradicting $p\le Y-y(\{t\})$. The exchange closes the sufficiency argument without an extra hypothesis.

## Submission wording to retain

The abstract, manuscript lines 62–79 and `papers/ports.json`, already says Lean checks the ordinary partition criteria, construction/pruning, and rounding of the component inequalities. It does not call the whole paper formally verified. The registry agrees: `cuts`, `fixed-optional` and `nonleaf` are `written`; `two-plan` is `partial`; `two-round` explicitly assumes its component-increment conditions; `duo` is the concrete port-to-tree theorem (`research/registry.json`, lines 690–694, 1238–1242 and 1571–1610).

**Recommended action: preserve the manuscript and these scope labels. No corrective mathematical edit is indicated by this focused audit.** A submission can emphasize the exact formal one/two-helper packing equivalence while accurately identifying the further algorithms and refinements as written proofs. This decision adds source interpretation and targeted mathematical scrutiny to the already successful replay; it does not extend what Lean or the venue has certified.
