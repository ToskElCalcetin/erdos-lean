# Erdős problem 753, ExactOrder

**The least sum of the list chromatic numbers of a graph with n vertices and of its complement is between 2√n and 512√n.**

[All results](../../../README.md), [everything on problem 753](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 753? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos753.ExactOrder.listChromaticNumber_add_compl` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 151 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

The list chromatic number of a graph is the least k such that, however each vertex is given a list of k colours, the graph has a proper colouring that takes the colour of each vertex from its list. For every n ≥ 1 there is a graph G with n vertices for which the list chromatic numbers of G and of its complement add up to at most 512√n. For every graph G with n vertices they add up to at least 2√n.

## What was known before

[Alon](https://web.math.princeton.edu/~nalon/PDFS/choice.pdf) proved in 1992 that some graph with n vertices has a sum of at most a constant times √(n log n), and this answered the problem. The lower bound is the argument of Nordhaus and Gaddum. We found no earlier statement of an upper bound of order √n. We did not open Erdős, Rubin and Taylor (1979) or Dantas, Gravier and Maffray (2004).

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos753.ExactOrder.listChromaticNumber_add_compl : ∀ (n : ℕ),
  1 ≤ n →
    (∃ G, ↑(Erdos753.ExactOrder.listChromaticNumber G) + ↑(Erdos753.ExactOrder.listChromaticNumber Gᶜ) ≤ 512 * √↑n) ∧
      ∀ (G : SimpleGraph (Fin n)),
        2 * √↑n ≤ ↑(Erdos753.ExactOrder.listChromaticNumber G) + ↑(Erdos753.ExactOrder.listChromaticNumber Gᶜ)
```

To read it:

- `Gᶜ` is the complement of G, and `√n` is the real square root of n. The list chromatic numbers are natural numbers, and they are added as real numbers.
- The graphs have the vertex set `Fin n`. Every graph with n vertices is a copy of one of them.
- `IsKChoosable G k` speaks of lists with exactly k colours, and the colours are natural numbers.
- `listChromaticNumber G` is the infimum of a set of natural numbers. For a finite graph the set is not empty, which is `isKChoosable_card`, so the infimum is its least element.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos753.ExactOrder.IsKChoosable`. IsKChoosable G k says that, for every assignment of a list of k colours to each vertex of G, there is a proper colouring of G in which every vertex has a colour of its list
- `Erdos753.ExactOrder.listChromaticNumber`. listChromaticNumber G is the least k for which G is k-choosable, the number χ_L(G) of the problem

## How the proof goes

The file proves the same for the ways to split the edges of the complete graph into k graphs, in `exists_decomposition` and `le_sum_of_isDecomposition`, and the theorem is the case k = 2. `exists_split` is Alon's random split of the colours between two groups of lists, with its error written out. `double` takes two copies of the k graphs and puts all the edges between the copies in one of them. `one_round` does this once for each of the k graphs, and `build` repeats the round. `size_cond` shows that the errors are small enough.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The best constant. It is between 2 and 512.
- The answer to the problem as a separate statement. Alon proved it, and it also has a Lean proof by others.

## Credits

- The definition `Erdos753.ExactOrder.IsKChoosable` comes from [Formal Conjectures, file FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean). The definition was copied into another namespace. Its comment was removed, and the universe of its vertex type has a name. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos753.ExactOrder.listChromaticNumber` comes from [Formal Conjectures, file FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean). The definition was copied into another namespace. Its comment was removed, and the universe of its vertex type has a name. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The random split of the colours between two halves of a graph, and its repetition with a total loss of a constant factor, are in Case 2 of Alon's Proposition 2.1. The bound √(n log n) is his Corollary 1.2. See https://web.math.princeton.edu/~nalon/PDFS/choice.pdf
- Füredi, Kostochka, Škrekovski, Stiebitz and West define the least sum over the decompositions into k graphs, and give the lower bound for the chromatic number, extending the argument of Nordhaus and Gaddum. See https://kostochk.web.illinois.edu/docs/2008/jgt05fssw.pdf

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos753.ExactOrder.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos753.ExactOrder.listChromaticNumber_add_compl
#print axioms Erdos753.ExactOrder.listChromaticNumber_add_compl
```

This is the SHA-256 of the file that was checked.

```
c4f7f677c52293755d0713ff8877a352135652264b92a5504e8e9843caf57f69  Main.lean
```
