# Reading record for the alphabet cost of pairwise independence

## Publication reading of 2696045d

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2696045d75d055338aebb1593fe041aa55b57834/notes/arrays.tex), its claim records and diagnostic code in [run 49096592387](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49096592387). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **New bound.** Fable proposed checking the second largest value of Q(x)/x after x = 6. The sieve confirms 23/20 at x = 20. The original prediction used 8/7 at x = 14 and 9/8 at x = 8 as examples. The latter is incorrect because 8 is itself a prime power. We give an independent interval certificate for the corrected statement. In Lean, `Alphabets.below_second` uses the decreasing window, and `Alphabets.twenty_tight` excludes 20, 21 and 22 as prime powers. The least alphabet of an arbitrary tight sampler at 21 columns is a separate question.
* **Obstruction.** We adopt Fable's generalization of the determinant argument to odd primes dividing the order exactly once. It is a special case of the classical Bruck–Ryser theorem. Fable left infinitude open. Taking n = 7 raised to any exponent congruent to 1 modulo 6 gives infinitely many exact values, by reduction modulo 36. We do not rely on any claim about the current status of order 12.
* **Scope.** We make the boundary between the field construction and arbitrary arrays explicit. An inequality between Q and the least alphabet suffices. The obstruction is written. We retain the quantum application as a corollary because its proof depends on the same pair-recovery property. The abstract and discussion of exact sizes were redrafted in light of the report.

The request SHA-256 was `536c71e84c9a6143fb5c418941a9be6c133a1104c65b79fb032b07267b9357ed`. The GitHub archive for the round was artifact 16668559884, with SHA-256 `5505eac822d6fc855f527a233740b4355b48fa20c89ec8a392f3e876d685cc91`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of e5062b49

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e5062b49604c0ff69170c0f6523645a67adb8201/notes/arrays.tex), its claim records and diagnostic code in [run 49100121156](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49100121156). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **Completion.** Fable proposed the classical one-column completion proof and the examples at 22 and 70 columns. We checked the attribution against Bruck's 1963 paper, which credits the deficiency-two result to Shrikhande and describes the first as folklore. Codex implemented deficiency-one completion in Lean, wrote out a graph proof for deficiency two and deduced an infinite family with minimum n+1 using the progression of powers of 23. The 21-column consequence is an equivalence with a projective-plane existence question.
* **Experiments.** The suggested deletion check recovers the missing fibers without consulting the hidden entries until the comparison. We checked 45 single deletions and 124 double deletions. The minimum over all arrays is separate from the prime-power search.
* **Definitions.** We explicitly impose the nondegenerate alphabet size in discussing the Lean predicate. The column obstruction and the conclusion about the minimum are written results. The proof at 7/6 using Dusart is independent of the separate source-composition build.

The request SHA-256 was `136957c2b0f3f6ea8b623f7ea89c3954aa9903921a3780e809e94becc135d6ed`. The GitHub archive for the round was artifact 16670143814, with SHA-256 `f825a257465da2b5060f75ee34409cf159dcb4c28185f6454ea8e72777f78ba3`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 97467f32

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/97467f32854d3d02dabe38e0ba8945ef99315a26/notes/arrays.tex), its claim records and diagnostic code in [run 49106299944](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49106299944). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable suggested the cyclic order-four test, the congruence classes of densities 1/9 and 1/147, and using a density-zero result for sums of squares. We added both finite tests and a short elementary argument with reciprocal primes to give lower densities 1/2 and 1/4. The proof makes no claim that these are the exact densities. We also made the assumptions on the coherent-state application explicit.

The report suggested adding a second formal input from Dusart so the constant factors could be obtained independently of the large external source projects. Codex instead developed a direct Chebyshev–Sylvester proof using one periodic floor sum, two step corrections, six iterations, and a list of 96 intermediate prime powers. The coefficients were selected by numerical linear optimization, then checked by integer arithmetic and Lean. The optimization has no evidentiary role. The decreasing estimate still has a separate upstream dependency.

Codex also replaced the written determinant proof with a formal character-sum argument. The new proof starts at the bijections and covers the general first-power obstruction, the sharp case at 7 and both of Fable’s examples at 22 and 70.

The request SHA-256 was `ec33c4c258bd8ae05611603c0089b3725fa26ebc9ba9ae15f16020aa208433e8`. The GitHub archive for the round was artifact 16673723874, with SHA-256 `507063c6654aa0d6bb9baae481f98780541f66a9a506324f721a4e67d7d7a02e`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 140d2bbd

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/140d2bbdcd6ed364b6e24dac92031f036273a681/notes/arrays.tex), its claim records and diagnostic code in [run 49117956805](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49117956805). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable recommended a sharper distinction between the elementary construction and the route through the Schoenfeld estimate. The supplied record was used to compare the function, strict inequality, threshold and direction of implication. The separately compiled proof links the precise input to the guarantee. The main constant factors have an independent portable proof. Reconstruction of this reading matched the request hash.

* Fable proposed the gap dichotomy, including the examples at 69 and 77. We checked the proof, linked its density to the existing argument and added it. Its two-column step is a separate completion argument.
* Extending the reviewer's short list of possible exceptional sizes, we reduced the supremum for all arrays after excluding seven columns to four alternatives. The reduction uses [Bruck’s completion result](https://doi.org/10.2140/pjm.1963.13.421) at deficiency three and [order-ten nonexistence](https://arxiv.org/abs/2012.04715). This does not claim to resolve the outstanding plane cases.
* The requested test on a non-Desarguesian example now includes a direct certificate of a failure of Desargues' theorem in a twisted array over nine symbols. All ten single deletions and 45 pairs recovered the missing fibers. The computation does not establish a general completion theorem.
* We moved the coherent-state application to the [tensor companion](../notes/coherent.tex), made the first-power restriction explicit and retained Dusart only where we need the sharper asymptotic cutoff.

The request SHA-256 was `20183b73aff3cdbf894c732ad06d15f42d3cefb4ace30e7dfe69c8e8951439b0`. The GitHub archive for the round was artifact 16678888635, with SHA-256 `f5f8964a770f990aa90a99a5556fe1580cef2347e17c1d9592d38faa3bb39afd`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
