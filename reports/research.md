# Research record

Candidate L1 deletes a vertex of degree at most three. Its colour set is an image of the neighbour set, and its cardinality leaves a free colour. A slightly stronger form also applies whenever a supplied colouring only uses three neighbour colours.

Candidate L2 folds one twin onto the other. The two-by-four complete bipartite graph supplies a degree-four use of L2 beyond L1 at the folded vertex. The square antiprism supplies a graph for which neither degree at most three nor the existence of a twin pair is guaranteed. Those properties are verified in Lean. Run scripts/planar_examples.py with Python 3.12 for separate exact integer straight-line checks of the two chosen embeddings.

Candidate L3 swaps two colours on a set closed in the two-colour induced graph. Lean verifies the cut characterization, restoration for uniquely coloured marked neighbours, and one finite witness. An external enumeration of the square antiprism deletion produces 264 proper assignments, including 96 with all four colours on neighbours of vertex zero. Every one of those 96 has at least one qualifying pair.

No covering argument is known in this project. The scope of the antiprism example is obstruction to those two local structural criteria. It is itself colourable and is not a counterexample to the global theorem. Consider larger boundary replacements only after obtaining a verifiable covering or progress measure.

scripts/verify.ps1 outputs full signatures, proof dependency graph and the axiom whitelist results. The private declaration graph scans referenced constant types and bodies and rejects missing nodes, forbidden module provenance, and axiom disagreements. Supplemental leanchecker replays named project modules and trusts prior imports.



The remaining covering question concerns a nonempty finite plane-embeddable graph with a four-colouring of every one-vertex deletion. Establish a deletion and a colouring of it with a free colour, an open-neighbourhood fold, or a two-colour cut meeting the neighbour conditions of restore_of_kempe_swap. A more general verified replacement or a different global method could also supply the missing step. No theorem asserting this covering condition is in the proof library.
