# Ports converse: exact release delta

13 December 2026. Project direction: Willy Nilsson. Mathematical and Lean development: ChatGPT/Codex. Existing contributor credit is preserved.

The earlier formal release proved concrete component formulas, discharged the rounding-row assumptions, and constructed actual integer tree profiles from explicit root-orientation allocations. It did not yet construct those orientations from the actual tree selections. This delta closes that direction.

`Extensions.TreeOrientation` proves, for a finite graph, a specified root among its vertices, and an edgewise minimal connected selection, both the edge count and an explicit 0/1 endpoint flow. The proof uses the existing independent-representative theorem only after proving its actual cut/component inequalities. It permits loops, parallel labels and inactive labels in the ambient graph; the supplied selected-edge validity hypothesis is explicit, and the proof is stronger than needed because minimal connectedness already excludes unusable selected labels.

`Extensions.AllocationSum` transports and sums the flows from actual tree slots into the four helper types. It proves capacity one for each indexed resource from the injectivity of the original selected resource indices. `Extensions.TreeAllocation` then proves:

```lean
I.OrientationFeasible k p q ↔ I.ProfilePacking k p q
```

for every `k p q : ℕ`, and

```lean
(∃ q : ℝ, I.OrientationFeasible k p q) ↔
  ∃ q : ℕ, I.ProfilePacking k p q
```

for every `k p : ℕ`. `ProfilePacking` explicitly provides four natural type counts and `Stock.Trees`, whose witnesses select allowed indexed endpoint pairs, use no resource twice across slots, connect the prescribed vertices in each slot, and are edgewise minimal there. It is not an abstract interface with a packing implication among its hypotheses.

The mathematical projection theorem in the manuscript is unchanged. Its short converse sentence is expanded to state the root orientations and the capacity argument, and its formal-scope paragraph now names the proved equivalences. The registry changes only the keyed `two-plan` record from partial to Lean and adds its nine exact declaration targets. The default root imports `TreeAllocation`, which imports every new helper module.

All four delta modules passed direct Lean checks with automatic implicit parameters disabled and warnings treated as errors. The complete 286-declaration repository then passed its strict build, axiom audit and full fresh kernel replay at `25adf8e3c0c640e6478696d1ebb5261728639083` in [run 49161015537](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49161015537). The precise artifact digest and subsequent registry-only repair are recorded in `ports-formalization-20261213.md`. The nonleaf refinement, compressed-multiplicity algorithm and running-time claims remain written. No integrality of the full allocation polytope, three-helper extension, human review, or new novelty certification is claimed.
