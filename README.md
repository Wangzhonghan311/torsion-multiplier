# A counterexample to the torsion multiplier conjecture for abelian difference sets

[Zhonghan Wang, preprint v1.0.0](https://doi.org/10.5281/zenodo.25444340) · [Source data and verification programs](https://github.com/Wangzhonghan311/torsion-multiplier/releases/tag/v1.0.0)

The two targets in comparator.json give the numerical existence statement and refute [Conjecture 7.1 in version 2](https://arxiv.org/abs/2612.09665v2). Here the group order and the order of the difference set have gcd 81. The classical coprime case remains open.

Run `lake build Solution` for the proofs and `lake build Challenge` for the independent statements. Challenge imports only Mathlib and contains two intentional statement placeholders. Solution imports the full proof through Counterexample. Its existential theorem uses the explicit set D. Input contains the gap list generated from R.txt in the linked release. Lean checks all required properties of the list, then proves the integer group-ring identity and the obstruction in the cyclic quotient of order 48. Section 6 of the paper describes this finite argument.

Zhonghan Wang led the research, set the research objectives and verification criteria, and checked the construction and all proofs. He takes responsibility for the manuscript. OpenAI Codex assisted with the construction and proofs, computational verification, Lean 4 formalization and drafting.

The Lean sources in this branch use the Apache License 2.0. They adapt the original v1.0.0 sources to Lean modules and add an independent challenge and a theorem exposing the witness existentially.

For independent kernel replay, the proof of the relative difference counts now supplies an explicit integer witness for the multiple of the cyclic modulus. The geometric sums are certified by multiplication. The order-48 projection reduces each shift modulo 48 before packing. These changes affect only auxiliary proofs. The statements, challenge, witness data, and permitted axioms are unchanged.
