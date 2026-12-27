# Erdős problem 1092, ConstantBudgets

**For r ≥ 3 the nondecreasing edge budgets that force chromatic number at most r + 1 are found exactly, and all of them are at most 2.**

[All results](../../../README.md), [everything on problem 1092](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1092? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1092.ConstantBudgets.constant_budgets` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 110 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [ukt2up](https://erdosproblemaday.com/submission/ukt2up) |

## In words

All graphs are simple, and r is a whole number. The theorem has four parts. The first one is about any r ≥ 1, t ≥ 0 and N ≥ 2t. Let m(r, t) be the least number m ≥ 1 of boxes such that r objects can be put into m boxes with at most t pairs of objects sharing a box. Take a graph, finite or infinite, in which every set of at most N vertices can be coloured with r colours, and which can be coloured with r colours after deleting at most t edges. Then its chromatic number is at most 2r − m(r, t), and some graph with r·r·(N + 1) vertices has exactly this chromatic number. The other three parts are about budgets. A function g from the natural numbers to the natural numbers is admissible for r if every finite graph G with the following property has chromatic number at most r + 1. Every subgraph of G, with n vertices say, can be coloured with r colours after deleting at most g(n) of its edges. The second part says that for r ≥ 4 a nondecreasing g is admissible for r exactly when g(n) ≤ 1 for all n. The third part says that a nondecreasing g is admissible for 3 exactly when g(n) ≤ 1 for all n, or g(4) = 0 and g(n) ≤ 2 for all n. The fourth part says that for r ≥ 3 no function that tends to infinity is admissible, monotone or not.

## What was known before

The problem was already solved. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/60862c8e7d10b723cfacb867d4ecd480026c3a72/FormalConjectures/ErdosProblems/1092.lean) quotes Rödl (Nearly bipartite graphs with large chromatic number, Combinatorica 2 (1982), 377 to 383), who showed that the maximal admissible function for r is o(n) for every fixed r ≥ 2. We did not open that paper. [Wang060919](https://github.com/Wang060919/erdos1092-lean) has a Lean proof that no admissible function grows at least linearly. For r = 2 there are admissible functions that tend to infinity, by Theorem 2 of [Adamczewski and Bloom](https://arxiv.org/abs/2609.25050), whose proof is by GPT-6 Astra. [A pull request of lean-genius](https://github.com/rjwalters/lean-genius/pull/43572) shows that, with one constant budget for all the subgraphs of a graph on n vertices, the largest budget that forces r + 1 colours is 1 for r ≥ 2 and n ≥ r + 2. The lower bound here is a short consequence of two lemmas of [Schmerl](https://doi.org/10.4153/CJM-1980-062-7) of 1980. That the admissible functions are bounded for r ≥ 3 follows in a few lines from his construction, and for r ≥ 4 also from joining two long odd cycles and a clique. An [anonymous paper](https://zenodo.org/records/25091168) of 11 December 2026 proves the upper bound for r = 2 with the same argument. The exact number 2r − m(r, t) for r ≥ 3 and the exact answer for r = 3 are new as far as we could find. We did not open the paper of Erdős, Hajnal and Szemerédi of 1982 where the question comes from.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1092.ConstantBudgets.constant_budgets : (∀ (r t N : ℕ),
    1 ≤ r →
      2 * t ≤ N →
        (∀ (V : Type u) (G : SimpleGraph V),
            Erdos1092.ConstantBudgets.ColorableUpTo r N G →
              Erdos1092.ConstantBudgets.ColorableAfterDeleting r t G →
                G.chromaticNumber ≤ ↑(2 * r - Erdos1092.ConstantBudgets.leastParts r t)) ∧
          ∃ G,
            Erdos1092.ConstantBudgets.ColorableUpTo r N G ∧
              Erdos1092.ConstantBudgets.ColorableAfterDeleting r t G ∧
                G.chromaticNumber = ↑(2 * r - Erdos1092.ConstantBudgets.leastParts r t)) ∧
  (∀ (r : ℕ) (g : ℕ → ℕ), 4 ≤ r → Monotone g → (Erdos1092.ConstantBudgets.IsAdmissible r g ↔ ∀ (n : ℕ), g n ≤ 1)) ∧
    (∀ (g : ℕ → ℕ),
        Monotone g →
          (Erdos1092.ConstantBudgets.IsAdmissible 3 g ↔ (∀ (n : ℕ), g n ≤ 1) ∨ g 4 = 0 ∧ ∀ (n : ℕ), g n ≤ 2)) ∧
      ∀ (r : ℕ) (g : ℕ → ℕ),
        3 ≤ r → Filter.Tendsto g Filter.atTop Filter.atTop → ¬Erdos1092.ConstantBudgets.IsAdmissible r g
```

To read it:

- `↑(2 * r - leastParts r t)` is a natural number seen as an element of `ℕ∞`, where chromatic numbers live. The subtraction does not get cut at 0, because leastParts r t is at most r when r ≥ 1.
- `Fin r × Fin r × Fin (N + 1)` is the set of vertices of the graph that attains the bound. It has r·r·(N + 1) elements.
- `Tendsto g atTop atTop` means that g(n) tends to infinity.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1092.ConstantBudgets.IsAdmissible`. `IsAdmissible r g` says that every graph G on a finite set of vertices has chromatic number at most r + 1 if each of its subgraphs H has a set E of at most g(n) edges of H, where n is the number of vertices of H, such that H without E has chromatic number at most r. It is the definition of Formal Conjectures.
- `Erdos1092.ConstantBudgets.ColorableUpTo`. `ColorableUpTo r N G` says that every set of at most N vertices of G induces a graph that can be coloured with r colours.
- `Erdos1092.ConstantBudgets.ColorableAfterDeleting`. `ColorableAfterDeleting r t G` says that there is a set F of at most t pairs of vertices such that G without the edges in F can be coloured with r colours. Pairs in F that are not edges of G change nothing.
- `Erdos1092.ConstantBudgets.leastParts`. `leastParts r t` is m(r, t), the least number m ≥ 1 for which there is a map κ from r objects to m boxes with at most t pairs of objects in the same box.
- `Erdos1092.ConstantBudgets.pairsTogether`. It is used in `leastParts`. `pairsTogether κ` is the number of pairs p < q of objects that the map κ puts in the same box.

## How the proof goes

For the upper bound, `greedy_parts` gives an independent set in a graph on the r colours, as in the greedy proof of Turán's theorem, and `exists_independent` says that it has at least m(r, t) elements. Then `colorable_of_budget` recolours the ends of the deleted edges with r − m(r, t) new colours. For the lower bound, `layered` is a graph with N + 1 layers, each one an r × r grid in which two cells are joined if they differ in row and in column. With at most 2r − 2 colours, in each layer every row repeats a colour or every column does (`rows_or_columns`), and this cannot change from rows to columns in the next layer (`rows_and_columns`). The extra edges in the first and in the last layer force different types there (`layered_not_colorable`). If N vertices are taken, some layer is missed and r colours are enough (`layered_colorableUpTo`). The parts about budgets use this graph (`not_isAdmissible_of_leastParts`), one more graph for r = 3 (`not_isAdmissible_three`), the upper bound (`isAdmissible_three`) and the easy case of budget 1 (`isAdmissible_of_le_one`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The case r = 2 of the question, which is the first one it asks. For r = 2 the first part only says that a constant budget gives at most 3 colours.
- Rödl's theorem, that the maximal admissible function for r is o(n) for every r ≥ 2. For r ≥ 3 the parts about budgets say more, but only for budgets that are nondecreasing or tend to infinity.
- Budgets that are not monotone, except in the fourth part.
- Whether, for r ≥ 3, some budget that tends to infinity forces at most 2r − 1 colours.

## Credits

- The definition `Erdos1092.ConstantBudgets.IsAdmissible` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/1092.lean](https://github.com/google-deepmind/formal-conjectures/blob/60862c8e7d10b723cfacb867d4ecd480026c3a72/FormalConjectures/ErdosProblems/1092.lean). The definition was copied into another namespace. Its comment was removed. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The core of the lower bound. The lemmas `rows_or_columns` and `rows_and_columns` are Lemmas 2.1 and 2.2 of Schmerl, Recursive colorings of graphs, up to exchanging rows and columns in every second copy, and `layered` is his construction on a path, with extra edges in the two end layers. See https://doi.org/10.4153/CJM-1980-062-7
- Bogdanov has graphs with 2r − 1 colours made of layers with a clique at each end. For m(r, t) = 1 the graph `layered` is much like his. See https://arxiv.org/abs/1311.2844
- The argument for budget 1 in `isAdmissible_of_le_one`, which gives a new colour to one end of the deleted edge, is also in the pull request 43572 of lean-genius. No code was copied. See https://github.com/rjwalters/lean-genius/pull/43572
- Joining a clique, as in `withEdge`, is how Przemek Chojecki passes from r = 2 to every r, according to the credits in the repository of Wang060919. We did not open his comment. No code was copied. See https://github.com/Wang060919/erdos1092-lean

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1092.ConstantBudgets.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1092.ConstantBudgets.constant_budgets
#print axioms Erdos1092.ConstantBudgets.constant_budgets
```

This is the SHA-256 of the file that was checked.

```
d080168c9cdfea8ddaf5cd9dc03c3bca5d0a459d1ee780743b8fec7684c387f1  Main.lean
```
