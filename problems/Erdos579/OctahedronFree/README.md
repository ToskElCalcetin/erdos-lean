# Erdős problem 579, OctahedronFree

**The statement of Erdős Problem 579 is false, because dense graphs without K_{2,2,2} can have only small independent sets.**

[All results](../../../README.md), [everything on problem 579](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 579? | **Yes** |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos579.OctahedronFree.not_erdos_579` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 194 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A graph is free of K_{2,2,2} if it does not contain the octahedron, that is, three pairs of vertices such that any two vertices from different pairs are adjacent. An independent set is a set of vertices with no edge between them. Problem 579 asks the following. Let δ > 0. Is there a number c > 0, which depends only on δ, such that every large graph with n vertices, at least δn² edges and no K_{2,2,2} has an independent set with at least cn vertices? The theorem says that this is not true for every δ. The proof shows that it already fails for δ = 1/200. For every c > 0 there are infinitely many n for which some graph with n vertices, at least n²/200 edges and no K_{2,2,2} has no independent set with cn vertices.

## What was known before

The answer is not new. [Jordan](https://github.com/grandchallenge/MATHSOLVE/blob/94d0bff64630b5592ae5d10e84b4d3eefa1860ee/evidence/erdos_579_replay_20261119/Main.lean), with OpenAI Codex, disproved the statement first, with δ = 3/2048, in a Lean file. Two sources, erdosproblems.ai and the page of Salvador, say that conjectures.io accepted it on 3 October 2026. We could not open conjectures.io. [Tanmay Patil](https://github.com/TanmayPatil-1/math-research-records/blob/b9f583c3ba90285ac3721f2c5a0bfaa626dab18d/records/erdos-579-octahedron/NOTE.md), with OpenAI Codex, proved it for every δ < 1/16 on 20 December 2026, also in Lean. On the same day [Marcos Martín Salvador](https://github.com/marcosmartinsalvador/conjecture-proofs/pull/50) published a Lean proof with n²/36 edges, found by GPT-6.3 Astra. The theorem of this file, whose proof gives 1/200, follows from either of these two. We did not compile the three files. Erdős, Hajnal, Sós and Szemerédi proved in 1983 that the statement is true for every δ > 1/8, as quoted in the Formal Conjectures file. There is a Lean proof of that part in the [Palomar registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000040). What this file adds is another proof, with the construction of Jordan and a different analytic part.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos579.OctahedronFree.not_erdos_579 : ¬∀ (δ : ℝ),
    0 < δ →
      ∃ c,
        0 < c ∧
          ∀ᶠ (n : ℕ) in atTop,
            ∀ (G : SimpleGraph (Fin n)),
              Erdos579.OctahedronFree.octahedron.Free G → δ * ↑n ^ 2 ≤ ↑G.edgeFinset.card → c * ↑n ≤ ↑G.indepNum
```

To read it:

- `¬` in front of the parenthesis is the negation of the whole statement of the problem.
- `∀ᶠ n in atTop` means for all n from some number on.
- `octahedron.Free G` says that G contains no copy of the octahedron. The copy need not be induced.
- `G.edgeFinset.card` is the number of edges of G, and `G.indepNum` is the size of its largest independent set.
- `↑` turns a natural number into a real number.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos579.OctahedronFree.octahedron`. The graph K_{2,2,2}, on three pairs of vertices, in which two vertices are adjacent exactly when they are in different pairs. It is copied from the Formal Conjectures file.

## How the proof goes

The construction is the one of Jordan. Take the cube {0,1}^h. The lemma `sparse` turns a relation in which every dense set has a related pair into a sparse graph without triangles or squares, in which every independent set is small. It is used first for pairs of points of the cube that are almost opposite, by `cube_near`, and gives a graph Γ. A profile is a point x of the cube with a random label for each vertex of Γ. Its mask is the set of the vertices of Γ that lie in a cap around x and have label 0. Two masks are compatible if no two of their common elements have a common neighbour of Γ in one of them. The lemma `profiles_of` shows that every dense set of profiles has two compatible ones, so `sparse` gives a second graph, on the profiles. Joining each profile to its mask gives many edges between the two graphs, by `cube_cap`, and no K_{2,2,2}, by `glue_free`. The analytic part is in `two_infl` and `pair_of`. Two increasing families without disjoint members share an influential element. The proof is an induction on the number of elements that uses an inequality of Falik and Samorodnitsky. From this, `kernel` finds many families whose members meet only inside a small set.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The smallest δ for which the statement holds. It is not asked in the problem. Between 1/16 and 1/8 nothing is claimed here.

## Credits

- The definition `Erdos579.OctahedronFree.octahedron` comes from [Formal Conjectures, file FormalConjectures/ErdosProblems/579.lean](https://github.com/google-deepmind/formal-conjectures/blob/590af12ac995ed3a4ce9b10f3797838eb476d415/FormalConjectures/ErdosProblems/579.lean). The definition is the same and its comment was removed. The statement of the problem is also the same, with a negation in front. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The first disproof and the construction are by Jordan. His file also has the mask density 1/4, the cap at half a standard deviation with the bound 3/32, the smallness of two almost opposite caps, the choice of a bias through Russo's formula, the growing bounded set of coordinates, the count of common neighbours and the final exclusion of K_{2,2,2}. We had read it before writing this proof. No code was copied. See https://github.com/grandchallenge/MATHSOLVE/blob/94d0bff64630b5592ae5d10e84b4d3eefa1860ee/evidence/erdos_579_replay_20261119/Main.lean
- Tanmay Patil proved the same for every δ < 1/16 before us. His note has an argument like the one of `cube_near`. We saw it after this proof was written. See https://github.com/TanmayPatil-1/math-research-records/blob/b9f583c3ba90285ac3721f2c5a0bfaa626dab18d/records/erdos-579-octahedron/NOTE.md
- Marcos Martín Salvador published a proof with n²/36 edges before us. See https://github.com/marcosmartinsalvador/conjecture-proofs/pull/50
- The inequality in `inf_nash` is, for bias 1/2, inequality (3) of Falik and Samorodnitsky. The lemma `two_infl` follows the method of their Theorem 2.2. See https://arxiv.org/abs/math/0512636
- An earlier theorem that gives an influential coordinate common to two functions is Theorem 3.1 of Dinur, Mossel and Regev. See https://arxiv.org/abs/cs/0504062

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos579.OctahedronFree.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos579.OctahedronFree.not_erdos_579
#print axioms Erdos579.OctahedronFree.not_erdos_579
```

This is the SHA-256 of the file that was checked.

```
26721ec1145933e5ec7fc649033b70ee9914fc60b882606381c2c4d8315b948e  Main.lean
```
