# Erdős problem 917, FourBelowFive

**For large n a 4-critical graph has fewer edges than some 5-critical graph with as many vertices, with explicit constants for 4 and 5 colours.**

[All results](../../../README.md), [everything on problem 917](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 917? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos917.FourBelowFive.four_below_five` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 274 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A graph is k-critical if it needs exactly k colours and every proper subgraph can be coloured with fewer than k. Let f(k, n) be the largest number of edges of a k-critical graph with n vertices. For every ε > 0 and all large n, f(4, n) is between (1/14 − ε)n² and (1/7 + ε)n², and f(5, n) is at least (2/13 − ε)n². Moreover f(4, n) < f(5, n) for all large n. No theorem is taken for granted.

## What was known before

Toft (1970) proved that k-critical graphs can have at least a constant times n² edges for each k ≥ 4. His constants are 1/16 for k = 4 and 4/31 for k = 5, as we read in [Pegden](https://arxiv.org/abs/1101.4417) and in [Luo, Ma and Yang](https://arxiv.org/abs/2301.01656), who know of no better ones. We did not open the paper of Toft. Luo, Ma and Yang prove f(4, n) < 0.164n² for large n, and write that it is not even known if f(4, n) < f(5, n) for all large n. The constants 1/14 and 2/13 and the inequality f(4, n) < f(5, n) are new as far as we could find. The bound 1/7 follows in half a page from an [earlier submission](https://erdosproblemaday.com/submission/9b435q) by the same model.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos917.FourBelowFive.four_below_five : (∀ (ε : ℝ),
    0 < ε →
      ∃ N,
        ∀ (n : ℕ),
          N ≤ n →
            (1 / 14 - ε) * ↑n ^ 2 ≤ ↑(Erdos917.FourBelowFive.f 4 n) ∧
              ↑(Erdos917.FourBelowFive.f 4 n) ≤ (1 / 7 + ε) * ↑n ^ 2 ∧
                (2 / 13 - ε) * ↑n ^ 2 ≤ ↑(Erdos917.FourBelowFive.f 5 n)) ∧
  ∃ N, ∀ (n : ℕ), N ≤ n → Erdos917.FourBelowFive.f 4 n < Erdos917.FourBelowFive.f 5 n
```

To read it:

- `f 4 n` and `f 5 n` are natural numbers. The arrow ↑ in front of them, and in front of n, turns them into real numbers, so the inequalities with ε are between real numbers.
- `1 / 14`, `1 / 7` and `2 / 13` are real numbers, not divisions of natural numbers.
- If no k-critical graph has n vertices, `f k n` is 0. This happens for 4 colours and 5 vertices. For large n it does not happen with 4 or 5 colours, because the lower bounds are then positive.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos917.FourBelowFive.f`. `f k n` is f(k, n), the largest number of edges of a k-critical graph with n vertices. It is written as the supremum of a set of natural numbers. That set is finite, because a graph with n vertices has at most n(n − 1)/2 edges, so the supremum is a maximum when the set is not empty, and 0 when it is empty.
- `Erdos917.FourBelowFive.IsCritical`. It is used in `f`. `IsCritical k G` says that the chromatic number of G is k and that every subgraph of G other than G itself has a smaller chromatic number. The subgraphs include those that leave out vertices, so for k ≥ 2 a critical graph has no isolated vertex.

## How the proof goes

Upper bound for 4 colours. Fix a vertex l. The triangle removal lemma of Mathlib, applied to an auxiliary graph with 3 parts, gives for each neighbour v of l a small set of exceptions such that any 2 other neighbours of v have a common neighbour next to l, different from v (`uno`). So after a few neighbours are left out, the neighbourhood of v is an independent set A, and each vertex of A has a neighbour that sees nothing else in A (`dos`). This bounds the vertices with 2 or more neighbours in A by n − 2|A|. A count around a vertex of largest degree gives n²/7 (`cuatro`, `upper`). Lower bounds. Blocks of m² vertices are controlled by O(m) others. Gadgets force that in every colouring some pair of joined blocks has a vertex of the forbidden colour on each side, so the graph cannot be coloured, while after removing any one edge between blocks it can (`clauses`, `tres`). The patterns of blocks for 4 and 5 colours are in `pat4` and `pat5`. Every critical subgraph keeps all these edges (`has_extract`). To reach every n, an edge is replaced by a small gadget that adds 3 or 5 vertices for 4 colours, and 4 or 7 for 5 colours, which is the construction of Hajós (`hajos`, `pad4`, `pad5`). The theorems `low4` and `low5` do the count.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question about 6 colours, f(6, n) ~ n²/4, and everything for 6 colours or more.
- The exact constants for 4 and 5 colours.
- The remarks of the submission on what was known and on the submission 9b435q. They are only in words.
- The numbers of vertices of the gadgets in the submission. The gadget in Lean is a path with lists of colours instead of an odd cycle and uses more vertices, which changes only an error term. In the submission the number of blocks grows with m, and in Lean it is fixed first, for each ε.

## Credits

- The definition `Erdos917.FourBelowFive.f` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/917.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/917.lean). The definition has the same form as theirs. The property of being critical is another one, `IsCritical`, which asks that every subgraph other than the graph itself has a smaller chromatic number. Its two arguments are in the other order. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The question if f(4, n) < f(5, n) for all large n is stated by Luo, Ma and Yang. Their Lemma 2.1 has, for the common neighbours of 2 vertices, the independent set and the different witnesses used in `dos`. See https://arxiv.org/abs/2301.01656
- The m × m grid controlled by rows and columns comes from a graph of Pegden. See https://arxiv.org/abs/1101.4417
- The colouring of a grid by one special vertex, the rest of its row and everything else is in Gu. See https://hexagonmath.org/abs/2612.00037
- Davis has the clique that names the colours, the same colouring of a grid, selectors that force 2 grids at a time, and a critical subgraph that keeps all the edges between grids. See https://github.com/1337isnot1337/solved-conjectures/issues/1372
- Davis used triangle removal on an auxiliary graph of this kind before. See https://github.com/1337isnot1337/solved-conjectures/issues/1387
- The triangle removal lemma and the auxiliary graph with 3 parts, `TripartiteFromTriangles`, are in Mathlib. The lemma is of Ruzsa and Szemerédi (1978), whose paper we did not open. See https://github.com/leanprover-community/mathlib4

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos917.FourBelowFive.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos917.FourBelowFive.four_below_five
#print axioms Erdos917.FourBelowFive.four_below_five
```

This is the SHA-256 of the file that was checked.

```
d965169f31a219577bff2fe03b705089fe21a72067dcc16d94c8279e641db74a  Main.lean
```
