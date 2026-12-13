# Reading record for one optional vertex

Claude Fable 5.2 read [this version](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d9e0f2808d2c9d710b0c9575df9fc70ada524b51/notes/relay.tex) in [this run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49062194727). The report finished normally. The model had neither browsing nor execution tools. The following judgments are ours.

* The reviewer found no defect in the mixed graphic matroid argument, the deficit inequality, or the interval construction. This is a second reading. The analytic proof and the small-graph test stand separately.
* The reviewer could not verify the date and scope of the cited preprints. We checked [Shekhar and Elkouss](https://arxiv.org/abs/2611.37558), Theorem 2.2. Equation (15) is the flat-edge inequality. Equation (17) is the general pure-edge strong converse. The proposed scope mismatch does not occur. To make the input transparent we wrote out the specialized proof from their Section 8, together with a coherent type reduction. The example of a Bell triangle correctly rules out a proof using only bipartitions.
* The exact-key claim concerns a whole number of uniform bits. We made the alphabet explicit. The report's numerical example with a three-letter key and a 1.5-bit upper bound is arithmetically wrong because log base two of three exceeds 1.5. We do not infer general exact alphabet sizes.
* We verified the single-helper question in [Nitinawarat and Narayan, Section III-C](https://arxiv.org/abs/1008.1079). [Pathegama and Bhattacharya](https://arxiv.org/abs/2611.29616) address tightness of a capacity formula. Neither observation establishes priority for a packing proof.
* We repeated the helper-leaf convention in the theorem. The reviewer proposed a test in which only trees using the helper internally count. We implemented both a separate enumeration and the elementary two-terminal formula. The predicted count falls from 2,575 to 1,695, with all maximal packing sizes unchanged.

## Publication reading of 2696045d

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2696045d75d055338aebb1593fe041aa55b57834/notes/relay.tex), its claim records and diagnostic code in [run 49096592387](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49096592387). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **Partial markings.** Fable identified a family where marks on just two of three blocks double the lower bound. We checked the spoke counts directly and tested every even power-of-two demand through 32. We explain why the largest spoke counts suffice at a prescribed marking size.
* **Quantum scope.** Fable recommended removing the short type argument because contractivity and interference between types needed a proof. We replaced it with a quantitative lemma for an actual Kraus map, retaining coherence in the upper bound. We then derived a matching exponent for a pure-edge network with public flags, an active-partition Gaussian limit at continuity points, a moderate deviation law and a separate reliability exponent for observed Bell supplies.
* **Status.** The formal results are in the selectable-pair model. The paper explains how an ordinary edge is represented, why counting a helper leaf matters and exactly which claims concern yield versus fidelity. We kept both the graph specialization and the quantum applications. The latter carry no Lean claim.

The request SHA-256 was `12b0d981bb9bdda066363f683236f440276cca8719ea1e1630a9f790afce98ab`. The GitHub archive for the round was artifact 16668559884, with SHA-256 `5505eac822d6fc855f527a233740b4355b48fa20c89ec8a392f3e876d685cc91`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 98e9d9c2

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/98e9d9c2cde9d65135b7ede4eaf6958b535bc42b/notes/relay.tex), its claim records and diagnostic code in [run 49103545114](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49103545114). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **Scope.** We adopt Fable's request for the explicit edge-to-inventory dictionary, distinguish the lower endpoint inequalities from their ceiling form and require positive probability for every public flag. The quantum exponents are written deductions and the finite type sum remains a proxy for pure edges.
* **Checks on two delicate points.** We supplied the conditional Fano calculation for approximate keys. We adopt Fable's discontinuity example at a Gaussian atom. A single Bell link shows why a square-root offset alone cannot select a limit there.
* **Extra mathematics and testing.** Fable proposed the joint polygon and its dilation under replication. We proved an inventory-level lattice-segment statement in the generalization. A graphic augmenting-path checker, separate from tree enumeration, compared 1,418 prescribed counts on 120 more networks.

The request SHA-256 was `f2de767290d8d6c1ace7452dd3eecf738fa23d93fc5af5a997edec38df0ca33e`. The GitHub archive for the round was artifact 16671823302, with SHA-256 `4edfecb28edeca83afb71505b681f73b905ce8de445ae360e78304eb28a6a3e3`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 97467f32

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/97467f32854d3d02dabe38e0ba8945ef99315a26/notes/relay.tex), its claim records and diagnostic code in [run 49106299944](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49106299944). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

We adopted Fable's distinction between the probability of a shortfall and average infidelity. The table now computes both using exact integer numerators. They have the same exponent and different finite values. At 32 uses, the negative log per use is 0.100697 for a shortfall and 0.120572 for infidelity. We added the three-mark example and the two-sided probability bound at atoms. The graph dictionary remains a written specialization of the companion's formal proof.

Fable highlighted the need for more detail in the moderate-deviation argument. Codex derived sharp endpoint attainability at every atom and a separate change-of-measure proof covering both sides of capacity. It removes the previous logarithmic restriction on the scale. These quantum statements are written arguments. The paper retains them because the distributional limits are its main application. The two-helper and non-graph checks live in the selectable-pair companion.

The request SHA-256 was `d21032b62221aba8e2b7ccf1ecd1c34a449c0a47e999b85a6b6547ddf4c88fa3`. The GitHub archive for the round was artifact 16673723874, with SHA-256 `507063c6654aa0d6bb9baae481f98780541f66a9a506324f721a4e67d7d7a02e`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 140d2bbd

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/140d2bbdcd6ed364b6e24dac92031f036273a681/notes/relay.tex), its claim records and diagnostic code in [run 49117956805](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49117956805). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

The submitted input to this reading still had only one helper. We matched its request hash offline. The supplied records let Fable compare the grouped overlap argument with Shekhar and Elkouss, separate the source-capacity result from the packing statement, and identify which estimates promise fidelity rather than a probability of success.

* The proposed nonleaf bounds were necessary. Codex found an exchange proof of sufficiency for every demand. The check now enumerates all four families of graphs under the stricter convention, with 467,274 positive triples.
* We checked the open question directly in Section III-C and the concluding discussion of [Nitinawarat and Narayan](https://arxiv.org/abs/1008.1079). The trusted-helper premise is explicit. No claim is made that this question was still open immediately before the present work.
* The proposed small-displacement test gives 3.06315 at a displacement of 2 to the power −15. The joint and one-cut limits differ by a factor of two, as predicted.
* The subsequent [two-helper theorem](../notes/ports.tex) changes the attainable range of the operational statements. Its resource-level proof is in Lean. The conversion to this multigraph model and all operational results remain written deductions. The three-helper combination example distinguishes beating tree packing from beating classical key agreement.

The request SHA-256 was `6d3725972540fb5cebf17293c0625b81735f2bd39db91be209d8eb30790c6033`. The GitHub archive for the round was artifact 16678888635, with SHA-256 `f5f8964a770f990aa90a99a5556fe1580cef2347e17c1d9592d38faa3bb39afd`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
