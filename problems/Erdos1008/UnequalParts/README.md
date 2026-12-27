# Erdős problem 1008, UnequalParts

**Order of the largest subgraph without K(s_1,...,s_k) that every k-graph with m edges has, for parts of any sizes from 2 up.**

[All results](../../../README.md), [everything on problem 1008](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1008? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1008.UnequalParts.unequal_parts` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 133 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A k-graph is a finite set of k-element sets, its edges. K(s_1,...,s_k) is the complete k-partite k-graph with parts of sizes s_1, ..., s_k, whose edges are all the sets with one vertex in each part. Let k ≥ 2, let 2 ≤ s_1 ≤ ... ≤ s_k, and let Q = 1 + s_1 + s_1s_2 + ... + s_1s_2⋯s_{k−1}. First, every k-graph with m edges has a subgraph without K(s_1,...,s_k) that keeps at least m^(1−1/Q) / (4^(k+1) · k! · k^k) edges. Second, for every m there is a k-graph with m edges in which every subgraph without K(s_1,...,s_k) has at most 2^(Q−1) (s_1 + s_1s_2 + ... + s_1s_2⋯s_k) m^(1−1/Q) edges. So m^(1−1/Q) is the right order. No theorem is taken for granted.

## What was known before

[Conlon, Fox and Sudakov](https://arxiv.org/abs/1401.6711) solved the problem in 2014. They found the order for graphs, k = 2, and for k-graphs when all parts have the same size. [Spiro and Verstraëte](https://arxiv.org/abs/2009.02416) proved a bound in terms of the maximum degree. It gives the first part here with a loss o(1) in the exponent, and only if each size is large enough in terms of the one before. The exact order for unequal parts with k ≥ 3 is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1008.UnequalParts.unequal_parts : ∀ (k : ℕ),
  2 ≤ k →
    ∀ (s : Fin k → ℕ),
      Monotone s →
        (∀ (i : Fin k), 2 ≤ s i) →
          (∀ (V : Type) [Fintype V] [inst : DecidableEq V] (G : Finset (Finset V)),
              (∀ e ∈ G, e.card = k) →
                ∃ H ⊆ G,
                  ¬Erdos1008.UnequalParts.ContainsComplete s H ∧
                    1 / (4 ^ (k + 1) * ↑k.factorial * ↑k ^ k) * ↑G.card ^ (1 - 1 / ↑(Erdos1008.UnequalParts.expQ s)) ≤
                      ↑H.card) ∧
            ∀ (m : ℕ),
              ∃ V x x G,
                (∀ e ∈ G, e.card = k) ∧
                  G.card = m ∧
                    ∀ H ⊆ G,
                      ¬Erdos1008.UnequalParts.ContainsComplete s H →
                        ↑H.card ≤
                          2 ^ (Erdos1008.UnequalParts.expQ s - 1) * ↑(∑ i, ∏ l ≤ i, s l) *
                            ↑m ^ (1 - 1 / ↑(Erdos1008.UnequalParts.expQ s))
```

To read it:

- The sizes are numbered from 0 in Lean, as `s 0`, ..., `s (k − 1)`. `Monotone s` says that they do not decrease.
- `∑ i, ∏ l ∈ Finset.Iic i, s l` is s_1 + s_1s_2 + ... + s_1s_2⋯s_k.
- The divisions and the powers with exponent 1 − 1/Q are of real numbers. In `2 ^ (expQ s - 1)` the exponent is a natural number, and Q is at least 3.
- In the first part m is `G.card`, the number of edges of G. V is any finite set of vertices.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1008.UnequalParts.ContainsComplete`. `ContainsComplete s G` says that G contains a copy of K(s_1,...,s_k), not necessarily induced. There are disjoint sets U_1, ..., U_k of vertices with |U_i| = s_i such that every choice of one vertex in each of them is an edge of G.
- `Erdos1008.UnequalParts.expQ`. `expQ s` is Q = 1 + s_1 + s_1s_2 + ... + s_1s_2⋯s_{k−1}. It is the sum over i of the product of the sizes before s_i. For the sizes 2, 3, 3 it is 9.

## How the proof goes

For the lower bound, `partite` colors the vertices so that many edges get all k colors, and `exists_level` picks a set J of colors such that many edges have few edges that differ from them only inside J, and many inside every smaller set. `count_boxes` counts the copies of the part of K that lies in J, through sequences of edges that determine them, and `expo` is the inequality between exponents. `deletion` keeps edges at random and removes one from each copy that is left, `core` puts this together, and `not_contains` shows that no copy of K remains. For the upper bound, `box` finds a copy of K in every large subgraph of a complete k-partite k-graph whose parts have sizes N, N^(s_1), N^(s_1s_2), and so on.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- A separate statement for 4-cycles. The case k = 2 with sizes 2 and 2 is the statement of the problem, which Conlon, Fox and Sudakov proved in 2014, and it also has Lean proofs by others.
- The question of Spiro and Verstraëte, whether the o(1) in their bound by the maximum degree can be removed. This theorem is about the number of edges and does not answer it.
- The best constants.

## Credits

- The function f(m, K), the case of equal parts, random deletion, and counting copies through a few edges that determine them are of Conlon, Fox and Sudakov. The count of the upper bound is known too. They trace it to a paper of Erdős from 1964, which we did not open. See https://arxiv.org/abs/1401.6711
- Spiro and Verstraëte separate the edges that lie over sets of large degree, one level at a time, in Section 4.2, and use hosts with parts of very different sizes in Lemma 4.1. See https://arxiv.org/abs/2009.02416

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1008.UnequalParts.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1008.UnequalParts.unequal_parts
#print axioms Erdos1008.UnequalParts.unequal_parts
```

This is the SHA-256 of the file that was checked.

```
902ecb9281673b9a3d9be88e506fb38248b4f0c73991eb963fb2e310f63cede5  Main.lean
```
