# Erdős problem 766, SevenTenUpperBound

**There is a constant C such that f(n; 7, 10) ≤ (√3/2) n^(3/2) + C n for every n.**

[All results](../../../README.md), [everything on problem 766](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 766? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos766.upper_bound` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 58 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [zhsgxe](https://erdosproblemaday.com/submission/zhsgxe) |

## In words

For a graph G, ex(n; G) is the largest number of edges of a graph with n vertices that contains no copy of G. The number f(n; 7, 10) is the smallest value of ex(n; G) over all graphs G with 7 vertices and 10 edges. The theorem gives one constant C that works for every n, with f(n; 7, 10) ≤ (√3/2) n^(3/2) + C n. The bound comes from one graph with 7 vertices and 10 edges, called W, and the theorem states the same bound for ex(n; W). The file proves it with C = 13/2.

## What was known before

The order n^(3/2) was known. The best constant that we found in print in the place of √3/2, which is about 0.866, was 1. It comes from a theorem of Füredi that we read in [the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), for the complete bipartite graph with sides 2 and 5. As far as we could find, the bound with √3/2 is new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos766.upper_bound : ∃ C,
  ∀ (n : ℕ),
    ↑(extremalNumber n Erdos766.W) ≤ √3 / 2 * ↑n ^ (3 / 2) + C * ↑n ∧
      Erdos766.minExtremalNumber n 7 10 ≠ ⊤ ∧
        ↑(Erdos766.minExtremalNumber n 7 10).toNat ≤ √3 / 2 * ↑n ^ (3 / 2) + C * ↑n
```

To read it:

- The exponent `3 / 2` is a real number, 1.5. The file writes it as `(3 / 2 : ℝ)`, and Lean does not print the type.
- `↑` turns a natural number into a real number, or into an extended natural number, which may be ⊤.
- `.toNat` turns an extended natural number into a natural number. It turns ⊤ into 0, so the part `≠ ⊤` is needed.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos766.minExtremalNumber`. `minExtremalNumber n k l` is f(n; k, l), the smallest value of Mathlib's `extremalNumber n G` over the graphs G on k vertices with l edges. Its value is an extended natural number, and it is ⊤ when there is no such graph. The theorem also states that it is not ⊤ for (7, 10), so the bound is about a true minimum.
- `Erdos766.W`. The graph with vertices 0 to 6 and the ten edges 02, 03, 04, 05, 12, 13, 14, 15, 62, 63. It is the complete bipartite graph with sides {0, 1} and {2, 3, 4, 5}, plus the vertex 6 joined to 2 and 3.

## How the proof goes

Take a graph with no W, and for each pair p of vertices let s(p) be its number of common neighbours. If s(p) is 4 or more, there are at least s(p) − 3 pairs of common neighbours of p that have no common neighbours except the two vertices of p. Each of those pairs is used by only one p (`N_eq`, `pair_le`). A few pairs p are exceptions, and `card_exceptional_le` bounds how many. So a pair has at most 3 common neighbours on average, up to a small error (`count`). Counting the paths with two edges then bounds the number of edges (`edges_le`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The matching lower bound f(n; 7, 10) ≥ (√3/2 + o(1)) n^(3/2). The submission takes it from our earlier submission [sydgyu](https://erdosproblemaday.com/submission/sydgyu), which uses two theorems from [the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167). It is not in Lean.
- Theorem 2 of the submission, the same upper constant for a second graph with 7 vertices and 10 edges, the complete bipartite graph with sides 3 and 4 minus two disjoint edges. It is not in Lean.
- Any pair (k, l) other than (7, 10).
- The second question of the problem, whether f(n; k, l) is strictly increasing in l.
- The same questions for another function in a paper of Erdős from 1964, the least number of edges that forces some graph with k vertices and l edges.

## Credits

- The definition `Erdos766.minExtremalNumber` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/766.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/766.lean). Its comments were removed, and some names are written in a shorter form. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos766.SevenTenUpperBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos766.upper_bound
#print axioms Erdos766.upper_bound
```

This is the SHA-256 of the file that was checked.

```
7b2a1b74560eaa9f47a06d208a01660f54175d1dcb347848dbaadc0ecbc9440a  Main.lean
```
