# Complete Ports and merged-library replay

The archive is the unchanged GitHub Actions artifact from [run 49161015537](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49161015537), at the public source commit recorded in receipt.json. It preserves the compiler, kernel, axiom, numerical and exact-input records after the online artifact expires. Its SHA-256 is recorded in receipt.json. The strict build and full fresh kernel replay succeeded. Later registry/release checks required the documented metadata repair; they were not proof failures. No venue or human-review conclusion is implied.

To check a checkout against the archived proof inventory, extract this archive into build/ and run `python tools/evidence.py --update`. The validator compares every Lean/build input and refuses changed proof sources. Regenerate manuscripts with `tools/papers.py` only after that comparison succeeds.
