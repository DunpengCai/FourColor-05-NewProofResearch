# FourColor-05-NewProofResearch — PARTIAL

A Lean 4 checker exhaustively compares finite boundary-extension sets. A successful comparison justifies replacing the smaller piece inside an arbitrary graph with a specified seam while retaining the exterior colouring. A second part proves two local deletion rules, one for degree at most three and one for open twins, and derives necessary conditions for deletion-minimal counterexamples.

The Kempe follow-up verifies a two-colour cut condition, its equivalence to non-reachability for a marked pair, and an explicit square antiprism restoration example.

The project uses pinned Mathlib and a sourced geometric specification. The global goal is declared in `FullGoal` and is open here. Use `scripts/verify.ps1` with the exact source SHA and a new output directory. The script builds the declared goals and checks their complete private transitive declaration graph. `scripts/build-paper.ps1` compiles and renders the article. The separate Python fixture checks exact integer segments and is supplementary evidence.


