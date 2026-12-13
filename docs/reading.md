# Public reading list

The [literature workflow](../.github/workflows/literature.yml) runs when its public queries or implementation change and on manual dispatch. The artifact `reading-candidates` contains Markdown and JSON, including one status per provider and query. Searches send only [configured public phrases](../research/queries.json), use no API keys, and make serial requests with pauses. On error the provider is set aside for the rest of the run. A partial result is labeled incomplete.

For a fresh local search use `python3 tools/literature.py --topic all --days 540`. The current digest is replaced in `build/literature`. Search matches are untrusted metadata. Equivalent URLs, DOIs or normalized titles are grouped with all known links retained. This can both miss duplicates and conflate identically titled papers. Review the linked abstracts. arXiv covers its own corpus, Crossref is filtered on title words, and OpenAlex can retrieve works whose titles do not mention the phrase.

## Questions that guided the first readings

| Work | What we use or compare |
|:--|:--|
| [Yamasaki, Soeda and Murao](https://arxiv.org/abs/1705.00006), 2017 | Fixed-tree exact and finite-length bounds. Compare the fidelity conventions before inferring an improvement. |
| [Nitinawarat and Narayan](https://arxiv.org/abs/1008.1079), 2010 | Section III-C poses the one-helper packing question. More helpers require a separate argument. |
| [Pathegama and Bhattacharya](https://arxiv.org/abs/2611.29616), 2026 | Establishes when the partition upper bound is universally tight for secret key capacity. Look separately for integer packings. |
| [Shekhar and Elkouss](https://arxiv.org/abs/2611.37558), 2026 | Provides the all-parties overlap bound. Group terminal-bearing blocks to handle a relay. |
| [Ishihara, Roga and Takeoka](https://arxiv.org/abs/2611.38674), 2026 | Gives the subset upper bound and symmetric single-repeater example. Compare nonuniform capacities and finite costs. |
| [Sun](https://arxiv.org/abs/2611.32886), 2026 | Studies independent GHZ resources on subsets. A multipartite resource shared by three or more parties differs from independent bipartite edges. |
| [Hayashi and colleagues](https://arxiv.org/abs/quant-ph/0206097), 2002 | Error exponents in bipartite concentration provide a baseline for network extensions. |

The initial local run of all three providers found both recent GHZ network preprints. It also exposed a frequency-unit false match in the query for GHZ distillation. A regression test now rejects that example. The monitor is a discovery aid. It has no authority over theorem status, the PDF generator or the reviewer.

## Additional points of comparison

| Source | Question to keep distinct |
|:--|:--|
| [Hörsch and Szigeti](https://arxiv.org/abs/2211.02525) and [Hastrich and Simonov](https://doi.org/10.4230/LIPIcs.STACS.2026.51) | Which vertices are required? Which number is fixed? A bound in terms of the number of optional vertices and a result for a fixed number of terminals use different parameters. |
| [Martin](https://doi.org/10.1016/0167-6377(91)90028-N) and [Lenstra](https://doi.org/10.1287/moor.8.4.538) | The continuous orientation variables certify the component inequalities. Only type counts require integrality. |
| [Bruck](https://doi.org/10.2140/pjm.1963.13.421) | The completion lemmas for nets of deficiency one and two are classical. The sampler paper uses them to transfer exclusions to smaller column counts. |
| [Arithmetic tensor geometry](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026) | Compare the permitted denominator, modulus and error norm. The integer optimum and the arithmetic limit for identity targets have different hypotheses. |
| [Reeb and Wolf](https://arxiv.org/abs/1304.0036), [Sakai and Iwata](https://arxiv.org/abs/1601.07678), [Tomamichel and Tan](https://arxiv.org/abs/1308.6503) | Keep entropy-constrained surprisal, information at a capacity-achieving input and general relative entropy variance separate. The pure-state row also follows from a known power-sum comparison. |
| [Niven](https://doi.org/10.5948/9781614440116.011) and [the explicit logarithm inputs](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean) | Some single-number transcendence claims need only Gelfond–Schneider. Independence of a pair and independence of a whole family require separate arguments. |

The journal checker can resolve an unrelated article with a similar title when the source is software or a research note without a DOI. Check the returned title as well as the status. We identify the repository, module or numbered note directly in the BibTeX metadata for those sources.

## Prescribed limits and algorithmic comparisons

* [Eskin and Oh, Theorem 1.2](https://arxiv.org/abs/math/0409507) allow points from the commensurator. This distinction matters for determinant normalization with an irrational scalar. The application in the matrix paper needs growing degree and qualitative equidistribution.
* [Boche, Schaefer and Poor](https://arxiv.org/abs/2202.12617) study algorithms for input distributions. The new channel law paper works on explicitly given fractions. Its arithmetic comparison uses a different representation of the input.
* [Gantumur](https://arxiv.org/abs/2512.02466) surveys the Chebyshev–Sylvester method including a period-210 example. Compare coefficients, lower and upper recurrences and explicit remainder terms.

The [context supplied for AI readings](../research/review-context.json) lists pinned sources separately from the search results. The source identities and their intended scope can be inspected with `python3 -m tools.editions --papers all --show-context`.
