# Erdős problem 905, BoundedBook

**The exact least number of triangles with ⌊n²/4⌋ + 1 edges when every edge is in at most b triangles, for b at least half of ⌊n/2⌋ + 1.**

[All results](../../../README.md), [everything on problem 905](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 905? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos905.BoundedBook.triangles_of_bounded_book` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 126 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let h = ⌊n/2⌋. First part. If 0 ≤ b ≤ h, and a graph with n vertices has at least ⌊n²/4⌋ + 1 edges and no edge in more than b triangles, then it has at least b(h + 1 − b) triangles. Second part. If n ≥ 6 and (h + 1)/2 ≤ b ≤ h, there is a graph with n vertices and exactly ⌊n²/4⌋ + 1 edges in which no edge is in more than b triangles, some edge is in exactly b, and there are exactly b(h + 1 − b) triangles. No theorem is taken for granted.

## What was known before

[Mubayi](https://arxiv.org/abs/1002.1492) proved in 2010 that for fixed α in (1/2, 1) and large n, a graph with at least ⌊n²/4⌋ + 1 edges and every edge in fewer than αn/2 triangles has more than (α(1 − α) − ε)n²/4 triangles, and gave the construction of the second part for n even. He asked how the count changes near α = 1 and α = 1/2. Lemma 2.1 of [Conlon, Fox and Sudakov](https://arxiv.org/abs/1905.05312) and a short count give the first part for b ≥ 2h/3. With b = h it is Rademacher's theorem. We found no earlier statement of the exact value. We did not open Lovász and Simonovits (1983) or the journal version of Mubayi's paper.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos905.BoundedBook.triangles_of_bounded_book : ∀ (n : ℕ),
  (∀ (G : SimpleGraph (Fin n)),
      ∀ b ≤ n / 2,
        n ^ 2 / 4 + 1 ≤ G.edgeFinset.card →
          (∀ (u v : Fin n), G.Adj u v → {T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T}.card ≤ b) →
            b * (n / 2 + 1 - b) ≤ (G.cliqueFinset 3).card) ∧
    (6 ≤ n →
      ∀ (b : ℕ),
        n / 2 + 1 ≤ 2 * b →
          b ≤ n / 2 →
            ∃ G,
              G.edgeFinset.card = n ^ 2 / 4 + 1 ∧
                (∀ (u v : Fin n), G.Adj u v → {T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T}.card ≤ b) ∧
                  (∃ u v, G.Adj u v ∧ {T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T}.card = b) ∧
                    (G.cliqueFinset 3).card = b * (n / 2 + 1 - b))
```

To read it:

- `n / 2` and `n ^ 2 / 4` are divisions of natural numbers, so they round down.
- The subtraction in `n / 2 + 1 - b` is of natural numbers. It is never cut off, because b ≤ n / 2 in both parts.
- `n / 2 + 1 ≤ 2 * b` says that b is at least (h + 1)/2.
- `G.cliqueFinset 3` is the set of triangles of G, each as a set of 3 vertices. The triangles T with u ∈ T and v ∈ T are those with the edge uv.
- The graphs have the vertex set `Fin n`. Every graph with n vertices is a copy of one of them.
- For b below (h + 1)/2 the first part is true and is not claimed to be the best bound.

## How the proof goes

The plan is Mubayi's. Take a cut with the fewest edges inside its two sides, and compare them with the missing pairs across it. `pay` counts the triangles with one inside edge, `few_inner` ends the case of at most b inside edges, and `average` with `many_inner` is the lemma of Conlon, Fox and Sudakov. `loaded` and `rest_le` show that one missing pair meets almost all inside edges, `ends_count` counts the triangles at both ends of that pair, and `two_ends` closes the inequality. `lower` is the first part and `sharp` is the second.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The statement of the problem, an edge in at least n/6 triangles. It was proved by Edwards and by Khadžiivanov and Nikiforov, and it also has a Lean proof by others.
- The least number of triangles for b below (h + 1)/2.

## Credits

- The question, the construction of the second part and the plan of the proof are of Mubayi, in his Theorems 1 and 5 and his Section 4. See https://arxiv.org/abs/1002.1492
- `average` and `many_inner` follow Lemma 2.1 of Conlon, Fox and Sudakov. See https://arxiv.org/abs/1905.05312
- Li, Feng and Peng prove the same lemma as their Theorem 3.5, credit it to Balogh, Bushaw, Collares, Liu, Morris and Sharifzadeh, and use it in place of the triangle removal lemma. See https://arxiv.org/abs/2408.01709

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos905.BoundedBook.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos905.BoundedBook.triangles_of_bounded_book
#print axioms Erdos905.BoundedBook.triangles_of_bounded_book
```

This is the SHA-256 of the file that was checked.

```
1464ddede701c2ad8cc9c805a5f58d1c675215b6a380e3cfe6dd5fe333a1f1f6  Main.lean
```
