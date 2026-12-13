# Reading record for extremal information variance

## Publication reading of cb0b7471

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/cb0b747105afd1d92123d13785fc58aab59ad4ea/notes/dispersion.tex), its claim records and diagnostic code in [run 49098112694](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49098112694). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **An exact next coefficient.** Fable identified the explicit finite bound inside the proof and expanded the symmetric-signal example. It obtained a lower coefficient of 4(1−a*) and an upper coefficient of five. We checked the division and developed the net-information weighting and row loss estimate that yield a matching upper coefficient. The matching proof first appeared after this reading and requires its own check.
* **Replication.** We adopt the proposed near-extremal grid under each alphabet bound. The scaled correction at the largest grid point is 0.81424 against a limit of 0.81275. We separately test the new row inequality and the identity on 81 products with asymmetric channels, with nonuniform optimal priors.
* **Formal scope.** The finite portable output bound is distinguished from the input version, the harmonic-mean improvement, the optimizer asymptotics and the quantum projection proof. The latter are written arguments. The numerical evidence does not optimize the global objective.

The request SHA-256 was `ce44c2dac099abc8180f83c5753c6446ca186cfce730116cd451f77a5d558acb`. The GitHub archive for the round was artifact 16669875675, with SHA-256 `639c987a8ce6aef3285ac228b65ca3bfbc7644b97ed124f53f098236bd94d1e1`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 98e9d9c2

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/98e9d9c2cde9d65135b7ede4eaf6958b535bc42b/notes/dispersion.tex), its claim records and diagnostic code in [run 49103545114](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49103545114). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **Challenge.** Fable found no counterexample to the fixed-capacity upper expansion, and suggested erasure dilution to obtain monotonicity after reducing the support of an optimal law. It left the regime of capacity tending to zero open. We adopted the dilution argument. The new row proof preserves the linear terms in the divergence, removing the inverse-capacity loss without dilution. This extends the estimate down to arbitrarily small positive capacity with both alphabets bounded. The expansion at higher fixed fractions is a further new argument.
* **Scope and checks.** We expanded the combination of the two error estimates, explicitly included the ratio loss in the quantum proof and changed the notation for the net mass. We retain the logarithmic mean inequality in the output case as an upper inequality. It is the linear majorant that sums to zero there. We added low-capacity row and transition checks, including above the optimizing fraction. The uniform estimates remain written proofs.

The request SHA-256 was `328de508111c0c23649f0365a31f832fd2de8f79e309888b68e45dfc06eefd31`. The GitHub archive for the round was artifact 16671823302, with SHA-256 `4edfecb28edeca83afb71505b681f73b905ce8de445ae360e78304eb28a6a3e3`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 97467f32

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/97467f32854d3d02dabe38e0ba8945ef99315a26/notes/dispersion.tex), its claim records and diagnostic code in [run 49106299944](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49106299944). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable supplied a scalar bound on A and a resulting explicit finite correction, and proposed a cyclic signal with two groups of wrong symbols. We added the finite bound and 3,185 numerical comparisons. Codex obtained a second finite bound with the sharp leading coefficient by proving global curvature and a derivative bound on the increasing part of f.

The Lean proofs now cover the tilted-moment argument for either alphabet as well as Fable’s scalar estimate. Endpoint comparisons and the distinction between the range of the upper bound and the matching construction are explicit. The analytic asymptotics, the localization proof and the noncommuting projection estimate remain written. We kept the four models together because the separation between them is the subject of the article.

The request SHA-256 was `0552d43ef642c68678f42d7756fa76c6a0a36a7faf976909d29769884ff79f02`. The GitHub archive for the round was artifact 16673723874, with SHA-256 `507063c6654aa0d6bb9baae481f98780541f66a9a506324f721a4e67d7d7a02e`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
