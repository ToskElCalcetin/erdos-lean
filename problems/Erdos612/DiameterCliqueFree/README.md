# Erdős problem 612, DiameterCliqueFree

**A connected graph with n vertices, minimum degree at least d and no K_{k+1} has diameter at most (3 − 3/(2k))·n/d + 4, for every k ≥ 2.**

[All results](../../../README.md), [everything on problem 612](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 612? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos612.DiameterCliqueFree.diameter_cliqueFree_upper_bound` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 295 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [udg4pb](https://erdosproblemaday.com/submission/udg4pb) |

## In words

Take a connected graph with n vertices. Let d ≥ 1 and k ≥ 2 be whole numbers. Suppose that every vertex has at least d neighbours and that no k + 1 vertices are all joined to each other, which is what "no K_{k+1}" means. The distance between two vertices is the number of edges of a shortest path between them, and the diameter D is the largest distance. The theorem says that D ≤ (3 − 3/(2k))·n/d + 4. The same formula holds for every k, every d and every n.

## What was known before

For k = 2, 3 and 4 there are better bounds. For k = 2 the factor 2 is due to Erdős, Pach, Pollack and Tuza, and [Cambie and Jooken](https://arxiv.org/abs/2502.08626) give a short proof. For k = 3 and 4 they are in Lean in [a repository of KitaKen1](https://github.com/KitaKen1/erdos-612-lean), with 7/3 and 5/2 in place of 3 − 3/(2k). For graphs that can be coloured with k colours, they are due to Czabarka, Dankelmann and Székely for k = 4 and to [Czabarka, Smith and Székely](https://arxiv.org/abs/2109.13887) for both. For graphs that can be coloured with k colours, [Czabarka, Singgih and Székely](https://arxiv.org/abs/2009.02611) have the factor 3 − 1/(k − 1) for every k ≥ 3. By a remark in [an earlier submission of ours](https://erdosproblemaday.com/submission/q7cs6w) it holds for graphs with no K_{k+1} too. The factor here is smaller than that one from k = 4 on, by (k − 3)/(2k(k − 1)), which is never more than 0.05. If d ≤ 2k − 1 the theorem follows from the simple bound D ≤ 3n/(d + 1) + 1. [Ivaj](https://erdosproblemaday.com/submission/0skk0b) has a better bound for twelve pairs of k and d, eleven of them with k ≥ 5. The factor 3 − 2/k, which had been conjectured, is false for k = 5 and 6 by the repository of KitaKen1 and for every k ≥ 7 and large d by [Chen and Chen](https://arxiv.org/abs/2609.03346). [Another submission of ours](https://erdosproblemaday.com/submission/88bpgm) claims the factor 3 − 1/k for every k, and for large k a factor smaller than the one here, without saying from which k on. Its proofs were not checked, and the proof here does not depend on them. As far as we could find on 23 December 2026, nobody had stated the factor 3 − 3/(2k) for all k. For k from 5 to 17 it follows in half a page from the method of KitaKen1. For k ≥ 18 it is new, as far as we could find. We did not open the article of 1989 where the problem was posed.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos612.DiameterCliqueFree.diameter_cliqueFree_upper_bound : ∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {k d : ℕ},
  2 ≤ k →
    1 ≤ d →
      G.Connected →
        G.CliqueFree (k + 1) → (∀ (v : V), d ≤ G.degree v) → ↑G.diam ≤ (3 - 3 / (2 * ↑k)) * (↑(Fintype.card V) / ↑d) + 4
```

To read it:

- `G.CliqueFree (k + 1)` says that G has no k + 1 vertices all joined to each other. `Fintype.card V` is the number n of vertices, and `G.degree v` is the number of neighbours of v.
- `↑` turns a natural number into a real number. All the quotients in the last line are quotients of real numbers, so nothing is rounded.
- In Mathlib the diameter is 0 when some distances have no upper bound. This does not happen here, because the graph is finite and connected.
- The hypothesis `G.Connected` includes that the graph has at least one vertex. With d ≥ 1 there are at least two.
- d is any number that the smallest degree reaches. It does not have to be the smallest degree itself.

## How the proof goes

Fix one end of a longest shortest path and sort the vertices by their distance from it (`distLayer`). Divide the size of each class by d. A vertex has few non-neighbours in its own class and the two next to it (`far_count`), and a clique that cannot grow inside two consecutive classes gives a bound for their sizes together (`clique_cover`, `two_layer_ratio`). The rest is about a sequence of real numbers. For k ≤ 17 each class gives its surplus to its two neighbours in proportion to their sizes. The inequality for four consecutive classes is `pair_share`, and `share_sum` adds it along the sequence. For k ≥ 18 the proof uses a cubic function of the sizes of two consecutive classes (`cutPot`) and a weight (`cutWeight`), both equal to 0 when the two sizes add up to more than 6/5. The inequality for three consecutive classes is `local_ineq`, whose main case is `two_light`, and `sum_bound` adds it along the sequence.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The smallest possible factor of n/d. For k = 2, 3 and 4 smaller ones are known, and for k ≥ 5 nobody knows the best one.
- Graphs that show how large the diameter can be. This file has only the upper bound.
- The best constant in place of 4.
- The two bounds conjectured in 1989. This theorem neither proves nor disproves them.
- The comparison with earlier bounds, and the remark that the theorem is easy when d ≤ 2k − 1. They are only in words.

## Credits

- The proof for k ≤ 17 follows KitaKen1. For k = 3 and k = 4, the inequality `pair_share` with 2 in place of 3/2 is the one in `k4_local_four_layer` and `k5_local_four_layer` of that repository, where it is written with a potential. The idea of sharing the surplus of a class between its two neighbours in proportion to their sizes is there. So is the clique argument, in `cliqueFree_greedy_cover`. No code was copied. See https://github.com/KitaKen1/erdos-612-lean
- Upper bounds for the diameter by weights on consecutive distance classes are in Czabarka, Singgih and Székely, as the dual of a linear program. See https://arxiv.org/abs/2009.02611
- Czabarka, Smith and Székely continue that method for k = 3 and k = 4. See https://arxiv.org/abs/2109.13887
- The cubic function used for k ≥ 18 is from an earlier submission of ours, whose proofs were not checked. Its inequality is proved here from the start. See https://erdosproblemaday.com/submission/88bpgm

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos612.DiameterCliqueFree.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos612.DiameterCliqueFree.diameter_cliqueFree_upper_bound
#print axioms Erdos612.DiameterCliqueFree.diameter_cliqueFree_upper_bound
```

This is the SHA-256 of the file that was checked.

```
c10f2bb2d40b1a74954229ec2c6a8ff888ec4a94407534a67ceffd6478d87b17  Main.lean
```
