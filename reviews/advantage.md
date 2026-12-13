# Reading record for When Bell pairs beat private bits

## Exploratory stage

The [companion release](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/07bab8640c21eb9e7e89cc9c2d134754cdb4c585) contained the exact two-helper result. Two tool-free Claude Fable 5.2 sessions on December 13, 2026 considered mathematical briefs before this article was assembled.

* In the first, Fable independently proposed the same six-site graph and classical value. It described a matching packing across four copies. The initial expectation that a stabilizer construction was unlikely was overturned by the explicit circuit in the paper. Codex developed the circuit and checked its amplitudes separately.
* In the second, Fable read the circuit and a draft of the measurement inequality. It checked the argument and proposed the two-parameter simplification of the quantum rate. The general partition and matching classification, exact integer decomposition, separate-link converse and split-helper tradeoffs were subsequently developed by Codex. The two early sessions did not see the complete paper.

The input SHA-256 digests, in order, were `0c2150c25f2693f80f1cd999fc46064a096ddf4a2b1265b43bf1d5a3642841c7` and `88a33def891664cf69292529a5a339d6ae3a5b7ab2412e5739c1c0c05f32f1d7`. These identify the early briefs. Model readings are AI assistance. They do not establish mathematical truth, independent human review or priority.

## Publication reading of 324e1588

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/324e15884e61c1752a0ff58844c5782d298125be/notes/advantage.tex), its claim records and diagnostic code in [run 49142521270](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49142521270). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable rederived the measurement, classical packing, transcript and finite-yield arguments. The revised manuscript incorporates its general two-partition inequality, the quantitative bound on the gap and the distinction between the direct protocol and the computer-assisted integer proof. The internal GHZ routing argument is in an appendix. We checked the two-helper Lean statement at the pinned revision and confirmed that [Pathegama and Bhattacharya, Proposition VI.1](https://arxiv.org/pdf/2611.29616#page=13) uses dependent XORs. The printed theorem index now excludes automatically generated recursion principles while auditing their dependencies. We kept the short title and paraphrased the precise question with a page reference.

### Independent GPT-6.3 Astra reading

Astra received the same public evidence in a separate, local Responses API call. The [GitHub preview](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49142521270) produced artifact 16688215985 with SHA-256 `31de7f27d65808847d015b16c00563cbd3f65c25900341adbd1ed51de5470ce4`. The two completed receipts match that revision and their distinct prompt fingerprints. The common UTF-8 input digest is `781470f85d89ab7aa84d8112ac91f04ffbebe8b53f4ec4a81b0c796fe82a7189`. The Astra request digest is `70b8d1a634f34df5eceb0e9feec072ac651c0cff533af40a63bc3f1d26169b97`.

Astra flagged that entangled ancillary pairs between supposedly separate processors would themselves enable joint operations. We made the separation condition explicit. Its main contributions were the uncrossing and chain allocation for arbitrary helper counts with three terminals, the simplex vertex proof for three helpers, and the explicit matching-deficit coordinate change and residual trees. Codex rechecked the algebra on all sixteen basis vectors, implemented the two inverse maps and rigidity in Lean, and added the coherent omniscience argument. This removes reliance on the enumeration for the rates. The integer assertion still uses a finite calculation. Neither reading is a substitute for checking the proofs.

### Independent checks

Following Fable's replication suggestion, Codex generated both cones independently from all three-color labelings and constructed comparison trees from Prüfer words. [Normaliz 3.11.1](https://github.com/Normaliz/Normaliz/releases/tag/v3.11.1) in dual, arbitrary-precision mode matched all 225 and 219 Hilbert generators. The downloaded Windows64 archive matched the publisher's SHA-256 `22bf4417bb4f123d8dcd651f87f8ff1234228351b18432384448bc106d4b02a3`. The [standalone test](../tools/normaliz_check.py) is optional. Astra's unequal-budget test passed with thirteen perfect key bits in both cases and thirteen versus twelve GHZ bits.

The Fable request SHA-256 was `b408857aacf23e2901db100b2ea25005924e31ba4a80bac8b7b4a4e76c00e5f5`. The GitHub archive for the round was artifact 16688816534, with SHA-256 `66caadb68fdfacf7860bf323966279c81e69db7a2e2c523285d84b96658d86ae`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 41e93750

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/41e93750ab12ae37103ab1f1deda8f628a81ce2d/notes/advantage.tex), its claim records and diagnostic code in [run 49144946092](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49144946092). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Both models read the analytic replacement for the rate proof, before the sharp grid theorem was developed. They questioned whether the pure-link extension depended on the integer appendix. The revised proof fixes a rational block plan before concentration and uses the linear protocol in the classical-rate case. Fable proposed a stronger converse allowing the first stage to be an arbitrary network transformation to independent ideal pair resources. We specify that a subsequent merger may not retain other private side information. Astra observed that the same reconstruction works for arbitrarily many helper components of size at most three if one keeps the residual terminal-pair paths separate. Both arguments were checked before use.

We checked the [three-terminal rounding and graph construction](https://arxiv.org/pdf/cs/0205051) at Theorems 4.3 and 5.1, the [PIN program](https://arxiv.org/pdf/1007.3518) at Proposition 3.1, the conference-key question and the earlier helper examples. The next input includes the actual two-helper Lean module. The software version link is separated from the algorithm paper because a bibliographic search had matched the release to an older book chapter.

### Simultaneous GPT-6.3 Astra reading

The confirmed GPT-6.3 Astra request digest was `5016fe301b1c7e8607650a3edca11926272a99b67862afb0b5f8fb4ea78313aa`. The [paired workflow](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49144946092) recorded the common digest `d4a161e75e9a16af5be1db832af43b9dceaf1a24c46cfe2f16292ebc01d95065` in artifact 16689680203, SHA-256 `9aa0ed05998416c0b35770c643a0364ca4424b108de7641fb735c729035e7dc6`. The two completed receipts match the respective request fingerprints.

### Subsequent work

Codex derived the discrete rounding probabilities, binary face interpolation, stabilizer protocol and continuous simplex certificate after these inputs were frozen. Neither of the two reports above evaluated that construction. The protocol is a proof claim supported by explicit finite checks, separate from the earlier six-site classification.

The Fable request SHA-256 was `4f785429bfb812f486b8dfec2a14d84741882f5a981dd53ea500507f9b0e2cd3`. The GitHub archive for the round was artifact 16689756733, with SHA-256 `86833838ffd16b1fa31b807667af40bd0a563a83d9e745bf9b386761858c38d0`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of e88f330f

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e88f330f1c2a31fd1a3715d0bb3b9b7ef845b3f4/notes/advantage.tex), its claim records and diagnostic code in [run 49148502268](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49148502268). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable and Astra each rederived the finite rounding, relation-plane construction, corner budgets and continuous simplex witness. They found no fatal flaw. Neither could check the execution reports directly. We highlighted the dependence of the continuous optimum on [Pebody's Theorem 4](https://arxiv.org/pdf/1608.05740#page=3), checked against the statement, and separated that dependence from the supremum argument. We also verified the boundary capacities in [Karger and coauthors](https://arxiv.org/pdf/cs/0205051#page=26) by counting the paths on each boundary segment.

Fable proposed bounding the lattice denominator by a zero-one determinant and a test that removes one pair. Codex refined the determinant argument using the three coordinate groups, obtaining the 16/15 bound through six helpers. Direct enumeration for the two suggested small grids found 27 and 83 minimum three-way cuts, covering all 18 and 30 edges. The narrow reading path now goes through the three-recipient result before the longer six-site and split-helper appendices.

### Independent GPT-6.3 Astra reading

Astra's completed request had SHA-256 `1e885ec1b31af227316e6ff8c1d9ac4477638e0286d2005cc0fd83d5130cc824`. The [paired workflow](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49148502268) recorded the common digest `b5c3271b31417f1bb63065032e76b62dc99a043aed6c5712ad8d66fe75839084` in artifact 16690533299, SHA-256 `fb9f342f340fd5b829fc43e52556417c3cae2880a99c0e33ef0951527d719b36`. Both receipts matched their source and prompt fingerprints. Its proposed independent 90-triple coupling for denominator 14 passed the exact test, as did the 723-pair network.

### Additions after that reading

Codex developed a reverse-measurement proof of necessity for local commutation forms. Astra independently proposed necessity via stabilizer Choi vectors and contributed the argument from intersection codimension to an exact fidelity formula. Codex reworked the shortening argument one hyperplane at a time and implemented both algebraic steps in Lean. The local restriction lemma for perfect keys, the crossed seven-site example and its strict stabilizer bound were developed by Codex. The newly added arguments were outside the two inputs in this round.

The Fable request SHA-256 was `5bcffa93d66100d39a625e2a4558a0cf831f06a53d39e042cdf24a5c5d93084e`. The GitHub archive for the round was artifact 16691476082, with SHA-256 `e9578af63f7a661c4e3601fcfdbd197effa0304ab3c7ec427c21efd7334d68dd`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 46076d8a

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/46076d8a5777b2e0bcf186c04b7e6888372fb83d/notes/advantage.tex), its claim records and diagnostic code in [run 49151452588](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49151452588). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Both models read the exact stabilizer test, the seven-site perfect-output obstruction and the preliminary stabilizer upper bound 55/14. Each found the principal proof sound on the supplied evidence. We specified that the heralding flag is public, made the whole-bit inference explicit after a deletion, and supplied the imported two-helper claim in later input packets. The lattice denominator bounds for seven, eight and nine helpers follow from the three column groups and Claude's refinement. They do not assert sharpness at these helper counts.

### Independent GPT-6.3 Astra reading

Astra's completed request had SHA-256 `7efb0de9667d8350098d16e34bd6af3af3632cb560a2dbaa5c6482a47cafc755`. The [paired workflow](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49151452588) recorded the common digest `cf3e3f3a12815721e963f67ed92fd067248f8d16808151bac3afeb43fb18d9e4` in artifact 16691663230, SHA-256 `3ff43bf1ad766164ef802189abb78370c9422675625d103bf31a53828cd792bf`. The two receipts matched. Astra introduced physical symplectic ports and a Lagrangian extension of the logical checks. This gave a proposed stronger 31/8 bound. Astra also suggested varying the lower bridge and testing the case one Bell pair short of full teleportation.

### Subsequent sharpening

Codex represented each physical bundle with minimal rank, tracked the projected support of lost checks across two cuts together, and found the additional joint dimension inequality. The new upper bound is attained by separating the inventory into four-copy tree plans and whole coherent blocks. For the original crossing this gives 23/6 exactly within the stabilizer class. The revised manuscript gives an integer formula at every bridge budget. The two reports above predate this last calculation.

The Fable request SHA-256 was `e3614dd79994cf829945927a857c7949c66416e9e4b30bc3d2f1e01780c132f9`. The GitHub archive for the round was artifact 16692745858, with SHA-256 `3199c50b9912c12abd419e9791d175439d14f784fe3622d602bdeddbc508cc4b`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

### Additional arguments prepared for another reading

Codex added the unrestricted logarithmic loss after working on the crossing proof. This uses a polynomial in a reduced state and an operator-norm estimate on a different flattening. A random phase comparison originally used in the key converse led to a general helper erasure protocol. [Sun, Lemma 3](https://arxiv.org/pdf/2611.32886#page=11) supplies the all-recipient erasure and exact all-recipient equivalence. The additional protocol deals with nonrecipients, and the tetrahedral example tests the full-size distinction. These extensions were outside the earlier inputs.

## Publication reading of f89457df

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f89457df7a9a647e84e9cdb4eb7225277d6f99e2/notes/advantage.tex), its claim records and diagnostic code in [run 49156467015](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49156467015). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

GPT-6.3 Astra read the same public material separately. Its request SHA-256 was `54e6f23201773aca7543fb3066dfb65002b35e63868a2183d221d61dacb9b7e4`. The common input digest was `d2985ecd973f2a03bd1f58ae1c24f15b92a1c23d93d03653cfb1ad4955f9fe66`, recorded in paired artifact 16694296023 with SHA-256 `f2daf5e109be963e0e2ce526f856451241bf8e3db5a251df2a0385c33c45261f`. The two receipts matched. Neither model had the other report.

### What the reports covered

The inputs included the 23/6 construction and converse, the unrestricted logarithmic loss, the tetrahedral obstruction and a helper protocol using fourth-root phases. Neither reading found a defect in these arguments. Both emphasized that the asymptotic unrestricted rate of the seven-site crossing remains open. The submitted material allowed mathematical inspection of source and recorded results, with no tool access. It did not supply the optional simulator, Normaliz or NumPy experiments.

### What changed after the readings

Fable proposed Haar bras, the residue formulas for the grid, a separate second part, the threshold at which the finite-block bound becomes informative, and a test at a saturating inventory. The revised proof fixes a finite tuple of orthonormal measurement bases by averaging. At six copies with bridge size twelve, the constructed protocol has just one extension and the intermediate dimensions agree with Fable's predictions. Shortening it allowed 42 further extension choices. Both the placement and the dependency statement for the classical comparison are now explicit.

Astra proposed exact conversion with a polylogarithmic loss in alphabet size using a sign measurement. This gives equality of the two zero-error rates as well. The argument, checked and incorporated after the readings, uses a fourth-moment bound for a separating quadratic polynomial. Astra also proposed a complex saturation test and flagged the need to keep zero-probability branches with positive weight on the replacement input. The test passes, and dropping the transpose fails on that input.

Codex added the new proofs and tests including partial Lean coverage of the sign estimate, self-duality, the partial radical and the single-port step. The revised erasure constants and zero-error assertion postdate the submitted revision. They have written proofs and should be checked independently.

The Fable request SHA-256 was `59ae13877cf5b8f7a8eaaf8e889bba50711f67bb32cad40dd6a0ebab72fca28e`. The GitHub archive for the round was artifact 16693709879, with SHA-256 `18aa4b6d52c149284e19496adf03bbded4537c5ab23c8e5238bde3b89f44471e`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
