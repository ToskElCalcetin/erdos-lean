# Erdős problem 914, EquitableUpToOne

**Every graph of maximum degree at most Δ with nonnegative vertex weights has a k-coloring balanced up to one vertex, for all k ≥ 2Δ.**

[All results](../../../README.md), [everything on problem 914](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 914? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos914.EquitableUpToOne.equitable_up_to_one` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 127 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a finite graph in which every degree is at most Δ, with a real weight w(v) ≥ 0 on each vertex, and let k ≥ 1 with k ≥ 2Δ. Then G has a proper coloring with k colors such that, for any two colors i and j, if some vertex has color i, then the vertices of color i without a suitable one of them weigh at most as much as the vertices of color j. No theorem is taken for granted.

## What was known before

[Barman and Viswanathan](https://arxiv.org/abs/2605.09320) defined these colorings, called EQ1, and asked for a constant c such that one exists for all k ≥ cΔ. [Haviv](https://arxiv.org/abs/2607.01059) proved it for k ≥ 3Δ − 1, and for k ≥ 2Δ if the strong colorability conjecture is true. By his method, bounds of Haxell (2008) and of [Peng and Wu](https://zenodo.org/records/25139413), a preprint without peer review, give (11/4 + ε)Δ and 249Δ/100 for very large Δ. We found no earlier proof of 2Δ for all graphs. We did not open the papers of Haxell.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos914.EquitableUpToOne.equitable_up_to_one : ∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] (w : V → ℝ),
  (∀ (v : V), 0 ≤ w v) →
    ∀ (Δ k : ℕ),
      (∀ (v : V), G.degree v ≤ Δ) →
        1 ≤ k →
          2 * Δ ≤ k →
            ∃ C, ∀ (i j : Fin k), (∃ v, C v = i) → ∃ v, C v = i ∧ ∑ u with C u = i, w u - w v ≤ ∑ u with C u = j, w u
```

To read it:

- `C : G.Coloring (Fin k)` is a proper coloring with the k colors 0, ..., k − 1. A color may have no vertices, and then its weight is 0.
- `∑ u with C u = i, w u` is the total weight of the vertices of color i. It is a real number, and so is the difference.
- `∃ v, C v = i` says that color i is used. The vertex v taken out may depend on j.
- `1 ≤ k` matters only when Δ = 0.

## How the proof goes

Among all colorings take one whose lightest class is as heavy as possible, then with the fewest lightest classes, then with the fewest vertices in classes that break the condition (`exists_best`). If the condition fails for a class, `push` moves a vertex into a lightest class and sends its neighbors there to other classes, and `no_gain` says that this never helps. `swap_gain` allows a first move of a vertex x of the bad class. So each vertex in any class without neighbors of x weighs at most as much as its neighbors in the lightest class. `sum_near` adds this up, and `no_bad_class` reaches the contradiction.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The statement of the problem, disjoint copies of a complete graph, which is the case of equal weights with Δ + 1 colors or more. It was proved by Hajnal and Szemerédi in 1970, and it also has Lean proofs by others.
- The best constant. Barman and Viswanathan show that no constant below 3/2 works, and that is not in this file.
- A polynomial algorithm, and weights of mixed sign.

## Credits

- The question and the definition of EQ1 are of Barman and Viswanathan. See https://arxiv.org/abs/2605.09320
- Haviv gave the first constant, and 2Δ under the strong colorability conjecture. See https://arxiv.org/abs/2607.01059
- Switching a vertex with its neighbor in another class, and counting edges between classes, are in the proof of the Hajnal and Szemerédi theorem in Section 2 of Kierstead, Kostochka and Xiang. See https://arxiv.org/abs/2504.14711
- DeBiasio proves the Hajnal and Szemerédi theorem with a cut that maximizes a potential function, and credits Lovász and Catlin for the method. See https://arxiv.org/abs/2612.15724
- Kim and Xiang choose a coloring that maximizes one quantity and then minimizes another. See https://arxiv.org/abs/2612.29071

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos914.EquitableUpToOne.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos914.EquitableUpToOne.equitable_up_to_one
#print axioms Erdos914.EquitableUpToOne.equitable_up_to_one
```

This is the SHA-256 of the file that was checked.

```
29769ce72fda5e140892f54679a1098a368d314b57ae4e08f3d73e87f2ce952e  Main.lean
```
