# Concrete orientation equivalence for Ports

13 December 2026. Project direction: Willy Nilsson. Mathematical development and Lean implementation: ChatGPT/Codex. Existing contributor credit, including Claude Fable's named contributions, is preserved.

## Confirmed extension

Both directions between the paper's concrete root-orientation formulation and actual integer tree profiles now compile with pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The final statements quantify over natural demand and appearance counts; the one-count projection allows a real second count on the orientation side and supplies an integer count with an actual packing.

The work starts from current main `46076d8a5777b2e0bcf186c04b7e6888372fb83d`, preserving its additional manuscript and proof modules. The first implementation commits on the isolated preparation branch are `ed5482d` and `620440a`. The publication checkout also preserves the concurrent main update `f89457df7a9a647e84e9cdb4eb7225277d6f99e2`. No mathematical statement in another paper was weakened or replaced.

The formal chain is concrete throughout:

1. `Duo.Stock.component_count_formula` calculates the components of each actual resource-subinventory clique graph, using an explicit coloring and the existing component upper bound. It includes a resource whose only ports are the two helpers.
2. `component_row_coefficients` identifies every coefficient with the actual clique-component increment. The stock proves both structural rounding conditions; callers do not supply them.
3. `concrete_component_projection` proves an equivalence between actual integer tree profiles and the integer points of these concrete component rows. The output selects permitted endpoint pairs, uses each resource at most once across all slots, and makes each selected slot minimal connected.
4. `Choice.RootFlow` specifies actual nonnegative endpoint flows for one root. `RootedAllocation` requires these splits for every root of the same undirected allocation. Its internal-set and component bounds are proved from the flow equations.
5. `Duo.Stock.RootAllocation` couples the four helper types through capacity one on each indexed resource. `orientation_to_packing` realizes every feasible integer demand and two appearance counts by actual disjoint trees. `orientation_to_one_count` also permits the second count to be real before rounding.
6. `Choice.Graph.rootFlow_of_minimal` constructs a 0/1 flow for every root of an actual minimal connected selection. Its proof assigns candidate edges to nonroot endpoints, proves the independent-representative inequalities by cuts, and uses minimality and proved cardinal bounds to obtain both endpoint bijections. No orientation-existence premise is assumed.
7. `Duo.Stock.rootAllocation_of_slots` sums the slot flows, preserving endpoints and proving the global capacities from resource injectivity. `Trees.rootAllocation` applies this to the actual tree predicate. `orientation_iff_packing` and `orientation_one_count_iff` close the two concrete equivalences.

`ProfilePacking k p q` is an explicit existential statement about four natural type counts and `Stock.Trees`. Their sum is `k`, the first helper appears in exactly `p` slots, and the second in exactly `q`. It is not an abstract predicate whose interpretation or feasibility is assumed.

## Remaining boundary

The registry now marks `two-plan` as Lean-proved, with nine additional public declarations covering the cardinality helpers, root orientation, slot aggregation, and the final two equivalences. The nonleaf exchange, cut-network operation counts, general optional-vertex mixed-integer running time and three-helper example keep their existing written status.

The formal input uses finite indexed unit resources. The paper's compressed binary-multiplicity representation and its size/running-time argument remain written. Nothing here claims integrality of the full allocation polytope or extends two-helper rounding to three helpers.

## Validation and release state

The strict local checks for `Extensions.Duo`, `Extensions.RootFlow`, `Extensions.FlowTransport`, `Extensions.Orientation`, `Extensions.TreeCounts`, `Extensions.TreeOrientation`, `Extensions.AllocationSum`, and `Extensions.TreeAllocation` succeeded. The new committed modules are imported by the default `Extensions` root. Compilation uses the existing strict options: automatic implicit parameters are disabled, and warnings are errors. No new explicit axiom or admitted proof was introduced.

The public preparation commit `992c8df8c93b9142181beb18b1d17bab6e8e6223` passed the full strict source build, the audit of all 264 exported declarations, the default-root check, and `leanchecker --fresh -v Extensions` in [GitHub Actions run 49156235369](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49156235369). All eleven numerical suites then reproduced their recorded outputs. The run stopped afterward because the tracked theorem index had not yet been regenerated for the new proof. Its genuine proof artifact, `16694850244`, has SHA-256 `8c0faeaae529f810397550e7ea461bf60dd24e1feec6ccfc3dcf3714cc010f0d` and ends with `Fresh replay passed`.

The downloaded artifact was checked against that digest and its complete Lean input inventory was matched to that source checkout before regenerating the theorem index, manuscript sources, PDFs and release manifest. The evidence generator confirmed 264 declarations, 165 claims and eleven manuscripts. That receipt is a fresh replay of the forward-only library at the stated commit. It is not a venue certificate or an independent human review; the later manuscript validation and venue status have separate receipts.

The completed converse and all concurrent main research through `d9121c695022d603916677340701119bb0c363e2` then passed the full strict build, compiled axiom audit, default-root check and `leanchecker --fresh -v Extensions` at public preparation commit `25adf8e3c0c640e6478696d1ebb5261728639083`, in [run 49161015537](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49161015537). All eleven numerical suites passed. Artifact `16695748348` has SHA-256 `102f66a5a25e172d758c69f32b3cef65059dd8d4f78ede792ff74350f798681e` and records 286 declarations with only the allowed standard axioms.

After the proof and numerical stages, the run stopped at the registry check: the newly formal `two-plan` record still carried its old written-dependency list, and generated release metadata needed refreshing. Removing that stale list changes no proof input. The downloaded artifact's complete Lean/build input map was matched to the release checkout, and the unchanged evidence generator then validated all 286 declarations, 170 claims and eleven manuscripts. The theorem index, PDF sources and release manifest were regenerated from that genuine receipt. These are source-specific kernel results, not a venue certificate or independent human review.
