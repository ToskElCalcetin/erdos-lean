# Erdős problem 612, DiameterUpperBoundTwoModFour

**A connected K₄-free graph with minimum degree at least δ = 4p + 2, p ≥ 5, has diameter below (7p + 17)n/(12p² + 36p + 16) + 7.**

[All results](../../../README.md), [everything on problem 612](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 612? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos612.DiameterUpperBoundTwoModFour.diameter_upper_bound` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 211 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Take a connected graph with n vertices that has no four vertices joined to each other, and in which every vertex has at least δ = 4p + 2 neighbours, where p is a whole number and p ≥ 5. The distance between two vertices is the number of edges of a shortest path between them, and the diameter D is the largest distance. The theorem says that D < (7p + 17)n/(12p² + 36p + 16) + 7. In terms of δ the factor of n is (7δ + 54)/(3δ² + 24δ + 4). For δ = 26 it is 59/664.

## What was known before

For a graph with no K₄ and minimum degree at least δ, the bound 3δ(D + 1) + 6 ≤ 7n is in [a repository of KitaKen1](https://github.com/KitaKen1/erdos-612-lean), in Lean, so the best factor of n is at most 7/(3δ). [Czabarka, Singgih and Székely](https://arxiv.org/abs/2009.02611) have graphs that show that it is at least 7/(3δ + 1). [Cambie and Jooken](https://arxiv.org/abs/2502.08626) have the exact factor for δ = 4, 5, 6. The bound proved here is smaller than 7n/(3δ) for large n. As far as we could find on 22 December 2026, it is new for every δ of the form 4p + 2 with p ≥ 5. We did not open the article of 1989 where the problem was posed.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos612.DiameterUpperBoundTwoModFour.diameter_upper_bound : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] (p : ℕ),
  5 ≤ p →
    G.Connected →
      G.CliqueFree 4 →
        (∀ (v : V), 4 * p + 2 ≤ G.degree v) →
          ↑G.diam < (7 * ↑p + 17) / (12 * ↑p ^ 2 + 36 * ↑p + 16) * ↑(Fintype.card V) + 7
```

To read it:

- `G.CliqueFree 4` says that G has no four vertices joined to each other. `Fintype.card V` is the number n of vertices.
- `(G.diam : ℚ)` is the diameter as a rational number, and the quotient in the last line is a quotient of rational numbers, so nothing is rounded. Lean prints `↑` where a natural number becomes a rational one.
- In Mathlib the diameter is 0 when some distances have no upper bound. This does not happen here, because the graph is finite and connected.
- The hypothesis `G.Connected` includes that the graph has at least one vertex.

## How the proof goes

Fix one end of a longest shortest path and sort the vertices by their distance from it (`shell`). A vertex has few non-neighbours in its own class and the two next to it (`shell_window`). As there is no K₄, two or three adjacent vertices that miss few vertices give upper bounds for the sizes of one, two or three consecutive classes (`shell_three`, `shell_two`, `shell_run`). The rest is about sequences of integers. Each class starts with a charge that depends on its size and on the sizes next to it (`tollSix`, six times the charge), and some classes give a part of it to the next ones (`outSix`). The inequalities `outSix_total`, `outSix_swap`, `single_run` and `triple_run` say that no class ends below zero when its neighbours follow the rule. Several consecutive classes that receive are counted together, in `pair_run`, `trio_run`, `long_start`, `long_step` and `long_finish`. `charge_sweep` puts all of this together by induction along the sequence. So the total charge is not negative, which is `diameter_count`, and the bound follows.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Minimum degrees that are not of the form 4p + 2 with p ≥ 5. For δ = 10 and δ = 14 the same formula is false, by a computation that is not in this file.
- Graphs that show that the factor of n cannot be smaller. This file has only the upper bound.
- The best constant in place of 7.
- Graphs without larger cliques, that is, without K₅, K₆ and so on.

## Credits

- The bound for two consecutive classes by a clique that covers them is also a consequence of a lemma of KitaKen1, `cliqueFree_greedy_cover`. No code was copied. See https://github.com/KitaKen1/erdos-612-lean
- Bounds for the diameter by weights on consecutive distance classes are in Czabarka, Smith and Székely, as the dual of a linear program. See https://arxiv.org/abs/2109.13887

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos612.DiameterUpperBoundTwoModFour.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos612.DiameterUpperBoundTwoModFour.diameter_upper_bound
#print axioms Erdos612.DiameterUpperBoundTwoModFour.diameter_upper_bound
```

This is the SHA-256 of the file that was checked.

```
9cf16085d394c90818526d02abf06a0c39359adf1b34a554e9f7b7fa1ed57e46  Main.lean
```
