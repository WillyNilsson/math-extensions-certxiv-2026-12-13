# Reading record for the tree manuscript

The [2026-12-13 comparison](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49061613163) used Claude Fable 5.2 on [the initial manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/abc64d123357b7b7bae0d95154f4268e04f84321/notes/tree.tex). Its response stopped at the token limit, midway through the ordered projection estimate. The preceding attempt had yielded no report. This record covers only the text actually returned. The model was unable to run tests or check the literature.

## Finding and disposition

The report questioned whether the price of an edge from a new relay to a branch vertex had to satisfy the same triangles as all other prices. We had intended a metric on all vertices. If one were allowed to keep two unrelated tables of distances, a relay could bridge two distant branching points at arbitrarily small prices. That geometry would invalidate the step extending the map by intersecting tree balls.

The revision explicitly uses one metric on the union of tree vertices and relays. It distinguishes what is sufficient for the converse (fixed terminal distances) from what is needed to attain the optimum (available tree realization). The proof does not need any independent assumption about projecting the new relay to a particular branching point.

The returned reasoning agreed with the simultaneous choice of cuts and the order used to attain the projection bound. The incomplete report supplies no independent check of the limit argument. None of these comments changes the Lean status.

## Publication reading of 2696045d

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2696045d75d055338aebb1593fe041aa55b57834/notes/tree.tex), its claim records and diagnostic code in [run 49096592387](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49096592387). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **New argument.** Fable derived the logarithmic third-order term in the equal-label example by the binomial quantile, layer counts and Stirling's formula. We adapted that calculation and proved the independent example and the more general commuting-marginal result by a different argument. The latter uses a union bound weighted by the candidate support projector and a uniform spectral counting bound. Only target marginals, and no candidate projections, are assumed to commute as stated.
* **Fixed supply.** Fable pointed out that an expected-price constraint would permit random preparation at full price on a fraction of trials. We state the hard budget explicitly, explain the counterexample, allow zero-distance relays and isolate the support replacement as a lemma.
* **Checks.** At Fable's suggestion we count both direct searches, vary the fidelity, change the length ratio and record the log-corrected residuals. The 324 small cases are counted by the program. We also added an exact rational computation with nested, noncommuting projectors to check the order of application.
* **Scope.** The three portable Lean tools address finite slice choices, scalar telescoping and comparison. The quantum reduction, ordered operator limit and rate expansions remain written results.

The request SHA-256 was `b231c2014bf7c0d8d990be89fc198f68dd469be92aa05ce27e6b8ef4ec0fe35a`. The GitHub archive for the round was artifact 16668559884, with SHA-256 `5505eac822d6fc855f527a233740b4355b48fa20c89ec8a392f3e876d685cc91`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 98e9d9c2

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/98e9d9c2cde9d65135b7ede4eaf6958b535bc42b/notes/tree.tex), its claim records and diagnostic code in [run 49103545114](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49103545114). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **Root and order.** Fable suggested proving invariance of the information vectors, gave a case where moving the root loses commutation and proposed a one-shot formulation. We checked these statements and included them. The third-order result needs a suitable rooting. The second-order statement does not require commutation.
* **Discontinuous windows.** We expanded the product approximation with explicit norm bounds, one fixed smooth function at a time. We classify the quantum reduction and projection estimates as written. The Lean results are scalar tools only.
* **New test.** Fable suggested mixing one flat and one nonflat leaf. We followed the exact quantile through every length from 256 through 65,536. The residual after the predicted half-log correction spans about 1.31 bits. The proposed estimate of a band about one bit wide was only approximate.

The request SHA-256 was `136691da0d533c312e55ccad5075fd7e967eb6afcb069ed4f59441fc32f2c2e1`. The GitHub archive for the round was artifact 16671823302, with SHA-256 `4edfecb28edeca83afb71505b681f73b905ce8de445ae360e78304eb28a6a3e3`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 97467f32

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/97467f32854d3d02dabe38e0ba8945ef99315a26/notes/tree.tex), its claim records and diagnostic code in [run 49106299944](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49106299944). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable found an omitted justification for flat edges in the commuting achievability argument. We added the support proof by domination and partial trace, and described how to pad the finite slice lists correctly. The root condition is unchanged. With no root system it can only hold for flat spectra.

Fable proved the independent-edge factorization by contracting the state at a leaf. Codex extended this to products of connected pieces meeting at articulation vertices, using the product of support projections at the interface. This also extends the logarithmic correction beyond the class admitting a single commuting root.

Fable proposed testing the label law with probabilities 1/2, 1/4 and 1/4 and predicted a price gap of about five to nine at 4096 copies. Codex derived a two-layer exchange lemma, a disjointness-graph bound, and an independent price certificate using symmetry. The measured integer difference is seven. We also checked the smaller examples, including 256 copies where the price bound alone misses by one. The general symmetry lemma is in Lean. The exchange and spectral arguments are written and the integer calculations are in Python.

The request SHA-256 was `3f35a10d04e52580093c3430650e05517486c443d0c6fffa15ec3a3afedb7c13`. The GitHub archive for the round was artifact 16673723874, with SHA-256 `507063c6654aa0d6bb9baae481f98780541f66a9a506324f721a4e67d7d7a02e`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
