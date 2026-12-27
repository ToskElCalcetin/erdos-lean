# Erdős problem 88, InducedSizes

**The exact coefficient of ω for each missing number of edges, and u(G) → ∞ when q(G) < n/(3+ε).**

[All results](../../../README.md), [everything on problem 88](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 88? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos88.InducedSizes.induced_sizes` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 139 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A finite simple graph G omits y if no set of its vertices has exactly y edges inside. α and ω are the sizes of a largest independent set and a largest clique, and t(a) = a(a−1)/2. Part (a) is about the bound |G| ≤ α + kω + C for all G that omit y, with C depending only on y. With k = 0 it holds exactly for y = t(a). With k = 1 it holds exactly when y is a sum of two numbers t(a) and is also t(c) − j with 2j ≤ c. With k = 2 it holds exactly when y is a sum of three numbers t(a). When it holds, C = 2^(15y+27) is enough. Part (b) gives graphs that omit y with any prescribed α = A and ω = W. They have A + W − 1 vertices if y is not some t(a), and A + 2W − 2 vertices if y fails one of the two conditions for k = 1. Part (c) says that if each y ≤ m is a sum of three numbers t(a) and |G| > 3·max(α, ω) + 2^(15m+27), then every number of edges from 0 to m occurs in G. For the sizes 0 to 4, 2·max(α, ω) + 2^87 is enough. For every q ≥ 2 a graph with α = ω = q and 3q − 2 vertices omits 5.

## What was known before

Problem 88 is already solved. Matthew Kwan, Ashwin Sah, Lisa Sauermann and Mehtaab Sawhney proved the conjecture of Erdős and McKay in 2022 ([arXiv 2208.02874](https://arxiv.org/abs/2208.02874)), for graphs with max(α, ω) ≤ C log n. The theorem here is about another range. It gives a partial answer to a question of Alon, Krivelevich and Sudakov, in Induced subgraphs of prescribed size, J. Graph Theory 43 (2003), page 250 of the [printed version](https://people.math.ethz.ch/~sudakovb/aks-induced.pdf), on graphs with max(α, ω) < n/(3+ε). They already noted that 3 cannot be lowered, because of the number 5. For max(α, ω) ≤ n/14 their Theorem 1.2 gives all sizes up to e^(c√log n), which is a better growth than the one proved in this file, under a stronger condition. The coarse structure of the graphs that omit y can be taken from [Lin and Chen](https://arxiv.org/abs/1105.0477), without the constants. The case k = 0 follows from their work. The upper bound with 3 exactly, and the list of the y for the coefficients 1 and 2, are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos88.InducedSizes.induced_sizes : (∀ (y : ℕ),
    ((∃ C, Erdos88.InducedSizes.VertexBound 0 y C) ↔ ∃ a, y = a.choose 2) ∧
      ((∃ C, Erdos88.InducedSizes.VertexBound 1 y C) ↔
          (∃ a b, y = a.choose 2 + b.choose 2) ∧ ∃ a j, 2 * j ≤ a ∧ y + j = a.choose 2) ∧
        ((∃ C, Erdos88.InducedSizes.VertexBound 2 y C) ↔ ∃ a b c, y = a.choose 2 + b.choose 2 + c.choose 2) ∧
          ∀ k ≤ 2,
            (∃ C, Erdos88.InducedSizes.VertexBound k y C) → Erdos88.InducedSizes.VertexBound k y (2 ^ (15 * y + 27))) ∧
  (∀ (y : ℕ),
      (¬∃ a, y = a.choose 2) →
        ∀ (A W : ℕ),
          1 ≤ A →
            1 ≤ W →
              ∃ V x G, Erdos88.InducedSizes.Omits G y ∧ G.indepNum = A ∧ G.cliqueNum = W ∧ Fintype.card V + 1 = A + W) ∧
    (∀ (y : ℕ),
        ¬((∃ a b, y = a.choose 2 + b.choose 2) ∧ ∃ a j, 2 * j ≤ a ∧ y + j = a.choose 2) →
          ∀ (A W : ℕ),
            2 ≤ A →
              1 ≤ W →
                ∃ V x G,
                  Erdos88.InducedSizes.Omits G y ∧ G.indepNum = A ∧ G.cliqueNum = W ∧ Fintype.card V + 2 = A + 2 * W) ∧
      (∀ (m : ℕ),
          (∀ y ≤ m, ∃ a b c, y = a.choose 2 + b.choose 2 + c.choose 2) →
            ∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V),
              3 * max G.indepNum G.cliqueNum + 2 ^ (15 * m + 27) < Fintype.card V →
                ∀ y ≤ m, ∃ S, Erdos88.InducedSizes.edgesIn G S = y) ∧
        (∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V),
            2 * max G.indepNum G.cliqueNum + 2 ^ 87 < Fintype.card V →
              ∀ y ≤ 4, ∃ S, Erdos88.InducedSizes.edgesIn G S = y) ∧
          ∀ (q : ℕ),
            2 ≤ q →
              ∃ V x G, G.indepNum = q ∧ G.cliqueNum = q ∧ Fintype.card V + 2 = 3 * q ∧ Erdos88.InducedSizes.Omits G 5
```

To read it:

- `VertexBound k y C` is the bound |G| ≤ α + kω + C for all finite graphs G that omit y, with `SimpleGraph.indepNum` for α and `SimpleGraph.cliqueNum` for ω.
- t(a) is written `a.choose 2`. The equation y = t(c) − j is written `y + j = c.choose 2`, so no subtraction is cut at 0.
- The number of vertices A + W − 1 is written `Fintype.card V + 1 = A + W`, and A + 2W − 2 is written `Fintype.card V + 2 = A + 2 * W`.
- In (c) the condition that each y ≤ m is a sum of three numbers t(a) always holds, by a theorem of Gauss that is not in Mathlib. The file does not prove it and does not assume it. The third equivalence in (a), for all y, implies it.
- No graph omits 0, because the empty set has 0 edges. For y = 0 the three equivalences hold with both sides true.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos88.InducedSizes.edgesIn`. The number of edges of the subgraph of G induced by the finite set S of vertices.
- `Erdos88.InducedSizes.Omits`. No finite set of vertices of G has exactly y edges inside.
- `Erdos88.InducedSizes.VertexBound`. Every finite graph that omits y has at most α + kω + C vertices, where α is the size of a largest independent set and ω the size of a largest clique.

## How the proof goes

Let I be a largest independent set and R the other vertices. The lemma `indep_outside` shows that R has no independent set of size y, so by `ramsey` every large part of R contains a large clique. By `no_split` no vertex has many neighbours and many non-neighbours in a clique, so each vertex is near or far from each large clique. The vertices near one clique have few missing pairs each (`few_missing`). The lemmas `excess_or_half` and `matching_or_clique` find a small set with exactly j missing pairs, or a clique with at least half or almost all of the vertices. With y = t(b) − j, or y = t(b) − j + t(c) for two cliques far apart (`number_three`), this bounds each block by 2ω or by ω (`block_two`, `block_one`). Three cliques far apart would give every sum of three numbers t(a). The examples are in `cliques_and_points` and `pairs_and_points`.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The growth rate of u(G), the largest u such that all sizes from 0 to u occur, when max(α, ω) < n/(3+ε). The theorem gives a lower bound of order log n. A better one, e^(c√log n), follows by hand with the results of the 2003 paper and is not in the file.
- The theorem of Kwan, Sah, Sauermann and Sawhney that answers Problem 88. Nothing here is new in its range.
- The best constant C(y).

## Credits

- The question is of Noga Alon, Michael Krivelevich and Benny Sudakov. Also theirs are the lemma on bipartite graphs behind `indep_outside` (Lemma 4.1), the vertex with many neighbours and many non-neighbours in a clique (page 247), the use of cycles of missing pairs and of the independent half of a forest (Lemma 4.2 and the proof of Theorem 1.2), the use of the theorem of Gauss for three cliques, and the example of two cliques with isolated vertices. See https://people.math.ethz.ch/~sudakovb/aks-induced.pdf
- A clique joined to a large set, with a vertex adjacent only to the clique (Lemma 3.6), the three cliques (Lemma 3.7) and the division of the graph into blocks (Theorem 5.2) are in the paper of Bingkai Lin and Yijia Chen. See https://arxiv.org/abs/1105.0477

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos88.InducedSizes.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos88.InducedSizes.induced_sizes
#print axioms Erdos88.InducedSizes.induced_sizes
```

This is the SHA-256 of the file that was checked.

```
0a26b544c96e35b9911e408165572cca70c919ea70da38192572d4738ed9328f  Main.lean
```
