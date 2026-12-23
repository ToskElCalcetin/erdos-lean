# Erdős problem 766, SixSevenUpperBound

**There is a constant C such that f(n; 6, 7) ≤ n^(3/2)/√3 + C n^(11/8) for every n.**

[All results](../../../README.md), [everything on problem 766](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 766? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos766B2.upper_bound` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 67 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a graph G, ex(n; G) is the largest number of edges of a graph with n vertices that contains no copy of G. The number f(n; 6, 7) is the smallest value of ex(n; G) over all graphs G with 6 vertices and 7 edges. The theorem gives one constant C that works for every n, with f(n; 6, 7) ≤ n^(3/2)/√3 + C n^(11/8). The bound comes from the graph B₂, two 4-cycles that share exactly one edge, and the theorem states the same bound for ex(n; B₂). The file proves it with C = 26.

## What was known before

The best published bound that we found for ex(n; B₂) has the constant 2/√11, which is more than 0.603, in the place of 1/√3, which is less than 0.5774. It is by [Zhao, Cheng, Chi, Győri, Tompkins and Wang](https://arxiv.org/abs/2604.11366). As far as we could find, the bound with 1/√3 is new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos766B2.upper_bound : ∃ C,
  ∀ (n : ℕ),
    ↑(extremalNumber n Erdos766B2.B₂) ≤ ↑n ^ (3 / 2) / √3 + C * ↑n ^ (11 / 8) ∧
      Erdos766B2.minExtremalNumber n 6 7 ≠ ⊤ ∧
        ↑(Erdos766B2.minExtremalNumber n 6 7).toNat ≤ ↑n ^ (3 / 2) / √3 + C * ↑n ^ (11 / 8)
```

To read it:

- The exponents `3 / 2` and `11 / 8` are real numbers. The file writes them as `(3 / 2 : ℝ)` and `(11 / 8 : ℝ)`, and Lean does not print the type.
- `↑` turns a natural number into a real number, or into an extended natural number, which may be ⊤.
- `.toNat` turns an extended natural number into a natural number. It turns ⊤ into 0, so the part `≠ ⊤` is needed.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos766B2.minExtremalNumber`. `minExtremalNumber n k l` is f(n; k, l), the smallest value of Mathlib's `extremalNumber n G` over the graphs G on k vertices with l edges. Its value is an extended natural number, and it is ⊤ when there is no such graph. The theorem also states that it is not ⊤ for (6, 7), so the bound is about a true minimum.
- `Erdos766B2.B₂`. The graph with vertices 0 to 5 and the seven edges 01, 12, 23, 30, 14, 45, 50. Its 4-cycles 0, 1, 2, 3 and 0, 1, 4, 5 share only the edge 01.

## How the proof goes

Take a graph with no B₂, and let A be its adjacency matrix. The inequality `main_ineq` bounds the length of the vector A y for every vector y with no negative entries. It is used twice. With all entries equal to 1, it bounds the sum of the squares of the degrees (`sum_sq_degree`), so the vertices of large degree can be removed at a small cost (`edges_le`). With an eigenvector of the largest eigenvalue (`exists_eigen`), it bounds that eigenvalue, and so the number of edges (`bounded`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The equality f(n; 6, 7) = ex(n; B₂) for large n. We prove it in words, with a theorem of Füredi on the complete bipartite graph with sides 2 and 3. It is not in Lean.
- A bound of the form n^(3/2)/√6 + O(n^(11/8)) for bipartite graphs with n vertices and no B₂. We prove it in words. It is not in Lean.
- Any lower bound. The best constant for ex(n; B₂) is still open. It is between about 0.518, by [Zhao, Cheng, Chi, Győri, Tompkins and Wang](https://arxiv.org/abs/2604.11366), and 1/√3.
- Any pair (k, l) other than (6, 7).
- The second question of the problem, whether f(n; k, l) is strictly increasing in l.
- The same questions for another function in a paper of Erdős from 1964, the least number of edges that forces some graph with k vertices and l edges.

## Credits

- The definition `Erdos766B2.minExtremalNumber` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/766.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/766.lean). Its comments were removed, and some names are written in a shorter form. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The facts about pairs of vertices with many common neighbours (`base_disjoint`, `card_O`, `double_le`), and most of the facts on common neighbours behind `E_row`, are in the paper of Zhao, Cheng, Chi, Győri, Tompkins and Wang. As far as we could find, `main_ineq` and its use with an eigenvector are ours. See https://arxiv.org/abs/2604.11366
- Bounding the largest eigenvalue instead of the average degree is a method of Nikiforov for a forbidden complete bipartite graph. See https://arxiv.org/abs/0903.5350

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos766.SixSevenUpperBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos766B2.upper_bound
#print axioms Erdos766B2.upper_bound
```

This is the SHA-256 of the file that was checked.

```
a6c0cc360ab2d942509f2badaa26251c3d1aa56059429f4cf3a4fd5c95544679  Main.lean
```
