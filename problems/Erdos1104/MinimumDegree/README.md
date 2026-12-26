# Erdős problem 1104, MinimumDegree

**Triangle-free graphs with n vertices and minimum degree d below n/3 can need on the order of (n/d) · log n / log(n/d) colors.**

[All results](../../../README.md), [everything on problem 1104](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1104? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [Lovász (1978)](https://arxiv.org/abs/1007.1670), [Kim (1995)](https://arxiv.org/abs/2107.12288) |
| Theorem in Lean | `Erdos1104.MinimumDegree.minimum_degree` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 25 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 289 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [m9xk42](https://erdosproblemaday.com/submission/m9xk42) |

## In words

Take a real number δ with 0 < δ ≤ 1. Then for every large enough n, and every whole number d with √(n log n) ≤ d and (3 + δ)d ≤ n, there is a graph G on n vertices with three properties. It has no triangle, every vertex has at least d neighbours, and every proper coloring of G uses at least (δ/128) · (n/d) · log n / log(n/d) colors. Here log is the natural logarithm, and how large n must be depends only on δ. The proof takes two known theorems for granted, one of Lovász on Kneser graphs, as the hypothesis `lovasz`, and one of Kim on triangle-free graphs, as the hypothesis `kim`.

## What was known before

[Cames van Batenburg, de Joannis de Verclos, Kang and Pirot](https://arxiv.org/abs/1808.02512) asked, in their Problem 1.7, how the largest chromatic number of a triangle-free graph with n vertices and minimum degree at least d compares with the minimum of √(n/log n) and n/d. They say that the ratio is unbounded when d is linear in n and below (1/3 − ε)n, and that it is always O(log n). [Hajnal's graphs](https://arxiv.org/abs/1007.1670) have minimum degree close to n/3 and large chromatic number, and [Li and Li](https://arxiv.org/abs/2609.24097) use them very close to n/3. We found no statement of a growth rate for this range of d. The theorem here is a short consequence of Hajnal's construction and of the theorems of Lovász and Kim. It is a partial answer to Problem 1.7.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1104.MinimumDegree.minimum_degree : (∀ (N m k : ℕ),
    1 ≤ m → 2 * m ≤ N → (Erdos1104.MinimumDegree.Kneser N m).Colorable k → N + 2 ≤ k + 2 * m) →
  (∀ (ε : ℝ),
      0 < ε →
        ∃ n₀,
          ∀ (n : ℕ), n₀ ≤ n → ∃ G, G.CliqueFree 3 ∧ ∀ (k : ℕ), G.Colorable k → (1 / 9 - ε) * √(↑n / Real.log ↑n) ≤ ↑k) →
    ∀ (δ : ℝ),
      0 < δ →
        δ ≤ 1 →
          ∃ n₀,
            ∀ (n d : ℕ),
              n₀ ≤ n →
                √(↑n * Real.log ↑n) ≤ ↑d →
                  (3 + δ) * ↑d ≤ ↑n →
                    ∃ G,
                      G.CliqueFree 3 ∧
                        (∀ (v : Fin n), d ≤ (G.neighborSet v).ncard) ∧
                          ∀ (k : ℕ), G.Colorable k → δ / 128 * (↑n / ↑d) * (Real.log ↑n / Real.log (↑n / ↑d)) ≤ ↑k
```

To read it:

- The two parentheses before the variable δ are the hypotheses `lovasz` and `kim`. The statement does not show their names.
- The arrows ↑ turn whole numbers into real numbers, so `↑n / ↑d` is the exact quotient n/d and `1 / 9` is one ninth.
- `G.CliqueFree 3` says that G has no triangle. `(G.neighborSet v).ncard` is the number of neighbours of the vertex v.
- `G.Colorable k` says that G has a proper coloring with k colors. The last line says that every such k is at least the bound, so the chromatic number is at least the bound.
- The vertices of G are `Fin n`, the numbers from 0 to n − 1. The first `G` belongs to the hypothesis `kim`, and the second one is the graph of the theorem.

The statement uses these definitions from the file. `1 ≤ m → 2 * m ≤ N → (Erdos1104.MinimumDegree.Kneser N m).Colorable k → N + 2 ≤ k + 2 * m` and `∀ (n : ℕ), n₀ ≤ n → ∃ G, G.CliqueFree 3 ∧ ∀ (k : ℕ), G.Colorable k → (1 / 9 - ε) * √(↑n / Real.log ↑n) ≤ ↑k` are explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos1104.MinimumDegree.Kneser`. `Kneser N m` is the Kneser graph. Its vertices are the subsets of {0, …, N − 1} with exactly m elements, and two different subsets are adjacent when they have no element in common. For N = 5 and m = 2 it is the Petersen graph.

## How the proof goes

The lemma `glue_exists` is Hajnal's construction with a general triangle-free graph H. If each vertex of H has a set of indices, and adjacent vertices have disjoint sets, new vertices can be added so that every degree is at least d and no triangle appears. The lemma `pair_not_colorable` says that the product of a graph F and a triangle-free graph R is triangle-free and needs as many colors as F, when R needs more colors than a bound that depends on F. If n/d is at least n^(1/64) (`case_large`), H is a part of a graph given by `kim`, and the index of a vertex is its color. If n/d is smaller (`case_small`), F is a Kneser graph, R is a graph given by `kim`, H is their product, and the set of indices of a vertex is the set that names it in the Kneser graph.

## What it takes for granted

- `1 ≤ m → 2 * m ≤ N → (Erdos1104.MinimumDegree.Kneser N m).Colorable k → N + 2 ≤ k + 2 * m`. This is the hypothesis `lovasz`. If m ≥ 1 and N ≥ 2m, every proper coloring of the Kneser graph of the m-element subsets of an N-element set uses at least N − 2m + 2 colors. This is Lovász's theorem. We did not open his paper, and we took the statement from Łuczak and Thomassé, arXiv 1007.1670, Section 2. This is a theorem of [Lovász (1978)](https://arxiv.org/abs/1007.1670). It was published in Journal of Combinatorial Theory, Series A. It is not proved here.
- `∀ (n : ℕ), n₀ ≤ n → ∃ G, G.CliqueFree 3 ∧ ∀ (k : ℕ), G.Colorable k → (1 / 9 - ε) * √(↑n / Real.log ↑n) ≤ ↑k`. This is the hypothesis `kim`. For every ε > 0 and every large enough n there is a triangle-free graph on n vertices whose chromatic number is at least (1/9 − ε)√(n/log n). This is a theorem of Kim. We did not open his paper, and we took the statement from Davies and Illingworth, arXiv 2107.12288, page 2. This is a theorem of [Kim (1995)](https://arxiv.org/abs/2107.12288). It was published in Random Structures and Algorithms. It is not proved here.

## What is not proved here

- The theorem of Lovász on Kneser graphs and the theorem of Kim on triangle-free graphs. They are hypotheses here.
- The question of the problem, which has no condition on the degrees. The theorem says nothing new about it.
- The two consequences in the submission. One is that, for fixed γ below 1/3 and minimum degree at least γn, the largest chromatic number has order log n. The other is that the ratio of Problem 1.7 is unbounded when d is n^(1 − o(1)) and stays below n/(3 + δ).
- An upper bound of the same order. When d is smaller than linear in n, a factor of order log(n/d) remains open.

## Credits

- The construction in the lemma `glue_exists` is Hajnal's. He used it with a Kneser graph. We read it in Łuczak and Thomassé. See https://arxiv.org/abs/1007.1670
- The question of how the largest chromatic number depends on n and d is Problem 1.7 of Cames van Batenburg, de Joannis de Verclos, Kang and Pirot. See https://arxiv.org/abs/1808.02512
- Replacing the core of Hajnal's construction by a graph that maps to it, has the same chromatic number and has no short cycles is known. It is in Section 8 of Łuczak and Thomassé, and in Theorem 12 and Definition 13 of Allen, Böttcher, Griffiths, Kohayakawa and Morris. See https://arxiv.org/abs/1108.1746
- Mohar and Wu bound the size of such a graph and apply it to Kneser graphs, in Theorem 13 and Corollary 17. The lemma `pair_not_colorable` is another proof of a step of this kind. See https://arxiv.org/abs/1808.01605

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1104.MinimumDegree.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1104.MinimumDegree.minimum_degree
#print axioms Erdos1104.MinimumDegree.minimum_degree
```

This is the SHA-256 of the file that was checked.

```
3c37bf0c4f4d3066d5fb3b92f6845a543488995d89d45f083d60c5541acd0df0  Main.lean
```
