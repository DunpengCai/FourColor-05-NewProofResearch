# Research record

Candidate L1 deletes a vertex of degree at most three. Its colour set is an image of the neighbour set, and its cardinality leaves a free colour. A slightly stronger form also applies whenever a supplied colouring only uses three neighbour colours.

Candidate L2 folds one twin onto the other. The two-by-four complete bipartite graph supplies a degree-four use of L2 beyond L1 at the folded vertex. The square antiprism supplies a graph for which neither degree at most three nor the existence of a twin pair is guaranteed. Those properties are verified in Lean. Run scripts/planar_examples.py with Python 3.12 for separate exact integer straight-line checks of the two chosen embeddings.

No covering argument is known in this project. The scope of the antiprism example is obstruction to those two local structural criteria. It is itself colourable and is not a counterexample to the global theorem. Consider larger boundary replacements only after obtaining a verifiable covering or progress measure.

scripts/verify.ps1 outputs full signatures, proof dependency graph and the axiom whitelist results. The private declaration graph scans referenced constant types and bodies and rejects missing nodes, forbidden module provenance, and axiom disagreements. Supplemental leanchecker replays named project modules and trusts prior imports.

