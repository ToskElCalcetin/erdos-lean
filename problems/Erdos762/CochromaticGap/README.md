# Erdős problem 762, CochromaticGap

**For every k ≥ 4 there are arbitrarily large graphs with clique number 4, cochromatic number k and chromatic number k + 3.**

[All results](../../../README.md), [everything on problem 762](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 762? | **Yes** |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos762.CochromaticGap.gap_three` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 133 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

The cochromatic number of a graph G is the least number of classes in a partition of its vertices in which every class is a clique (all its vertices are pairwise adjacent) or an independent set (no two of its vertices are adjacent). The chromatic number is the same with independent sets only. The clique number is the size of the largest clique. The theorem says that for every k ≥ 4 and every M there is a finite graph with at least M vertices whose clique number is 4, whose cochromatic number is k, and whose chromatic number is k + 3. A second theorem in the file, `gap_general`, says that for all n ≥ 5, k ≥ 4 and M there is a finite graph with at least M vertices, clique number n − 1, cochromatic number k and chromatic number k + ⌊3(n − 3)/2⌋. The first theorem is the case n = 5.

## What was known before

The question of the problem was already answered, with no, by [Steiner](https://arxiv.org/abs/2408.02400) in 2024. His Theorem 1.4 gives infinitely many graphs with no clique of 5 vertices, cochromatic number 4 and chromatic number 7. That is the case k = 4 of the theorem here. For k ≥ 5 he asks if such graphs exist, in his Problem 1.5, on page 2 of version 2. The theorem answers it with yes, and is a short consequence of his construction. We found no earlier answer. The case k = 4 also has a [Lean proof](https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos762.lean) by Aristotle, ChatGPT and Alexeev. We did not open the journal version of Steiner's paper (SIAM Journal on Discrete Mathematics, 2025), which could comment on Problem 1.5, or the papers of Erdős, Gimbel and Straight (1990) and of Erdős and Gimbel (1993).

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos762.CochromaticGap.gap_three : ∀ (k M : ℕ),
  4 ≤ k → ∃ m G, M ≤ m ∧ G.cliqueNum = 4 ∧ Erdos762.CochromaticGap.cochromaticNumber G = ↑k ∧ G.chromaticNumber = ↑k + 3
```

To read it:

- `SimpleGraph (Fin m)` is a graph whose vertices are the numbers 0, 1, ..., m − 1. So `M ≤ m` says that it has at least M vertices.
- `cochromaticNumber G` and `G.chromaticNumber` are natural numbers or infinity, and `↑k` is the natural number k seen there. So the equalities also say that they are finite.
- `G.cliqueNum` is a natural number, the size of the largest clique.
- In `gap_general` the numbers n − 1 and n − 3 are subtractions of natural numbers, which are not cut because n ≥ 5, and the division by 2 rounds down.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos762.CochromaticGap.Cocolorable`. Cocolorable G n says that the vertices of G can be put in n classes, some of them maybe empty, so that every class is an independent set or a clique of G
- `Erdos762.CochromaticGap.cochromaticNumber`. cochromaticNumber G is the least n with Cocolorable G n, or infinity if there is none. It is the number ζ(G) of the problem

## How the proof goes

`Rich G p a b N` is a property of a graph G. Split the vertices into cliques and independent sets, with q < N cliques. Then there is a set X of vertices that can be colored with p colors (`PartColorable`), that misses those cliques, that meets at least a − q of the independent classes, and that meets at least b of them if q = 0. `addLayer` adds to G, for every set of vertices that can be colored with p colors, N new vertices joined to that set. The new vertices are not adjacent to each other. The main step is `layer_step`, and `addLayer_rich` states it as Rich G p a b N → Rich (addLayer G p N) p (a + 1) (b + 1) N. It trades the vertices of X one by one for new vertices of the same class, until a new vertex has a class that X does not meet. The start is the graph `steiner` with 11 vertices, two 5-cycles with all the edges between them and one more vertex. `steiner_rich` proves the property for it with p = 3, a = 3 and b = 6, by means of `pentagon_two`, a fact on colorings of the 5-cycle. For larger n, `joined_rich` and `exists_base` join more 5-cycles, and one vertex if n is even. `exists_layers` puts k − 3 layers on top. The lower bounds are `rich_lower` for the cochromatic number and `rich_colorable` for the chromatic number, and the upper bounds come from the construction.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The value of the function f(n) of Erdős, Gimbel and Straight, the largest possible difference between the chromatic and the cochromatic number for graphs other than the complete graph on n − 1 vertices and with no clique of n vertices. It is not known for n ≥ 5, as Steiner says.

## Credits

- The definition `Erdos762.CochromaticGap.Cocolorable` comes from [Formal Conjectures, file FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean). The definition was copied into another namespace. Its comment was removed, and the universe of its vertex type has a name. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos762.CochromaticGap.cochromaticNumber` comes from [Formal Conjectures, file FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean). The definition was copied into another namespace. Its comment was removed, and the universe of its vertex type has a name. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The graph with 11 vertices, the sets that can be colored with 3 colors and show 6 colors, and the new independent vertices joined to every such set are from Steiner, Lemma 3.1, Observation 3.2 and the proof of Theorem 1.4. New here are the colorings with any number of colors, the exchange of vertices that allows more than one layer, and the bound for the cochromatic number. See https://arxiv.org/abs/2408.02400

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos762.CochromaticGap.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos762.CochromaticGap.gap_three
#print axioms Erdos762.CochromaticGap.gap_three
```

This is the SHA-256 of the file that was checked.

```
25c9e20bfebbed2fa65673cfabc0d82b98c0c5e1e1dded1373d8004df65a04b4  Main.lean
```
