# Erdős problem 558, EvenColours

**For odd t and even k ≥ tj² + 2j + 1 with j ≥ 1, the k-colour Ramsey number of K_{2,t+1} is at most tk² + k + 1 − j.**

[All results](../../../README.md), [everything on problem 558](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 558? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos558.EvenColours.even_colours` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 25 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 140 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

K_{2,t+1} is the graph in which two vertices are both joined to t+1 other vertices, and there are no other edges. The k-colour Ramsey number of a graph is the least N such that, however the edges of the complete graph on N vertices are coloured with k colours, some colour contains a copy of the graph. Let t be odd, let k be even, and let j ≥ 1 be a whole number with tj² + 2j + 1 ≤ k. Then the k-colour Ramsey number of K_{2,t+1} is at most tk² + k + 1 − j.

## What was known before

[Chung and Graham](https://mathweb.ucsd.edu/~ronspubs/75_05_multicolor.pdf) proved the bound tk² + k + 2 in 1975, and the [survey of Radziszowski](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1) gives it as the general upper bound. [A public Lean proof](https://github.com/theslyprofessor/erdos558-k2t-lean4) of December 2026 has tk² + k + 1, which is the case j = 0. We read its description and did not compile it. For t = 1, where the graph is the cycle with four vertices, [a public proof](https://github.com/nik190799/math-proofs/blob/main/erdos-555/proof-quadrilaterals-even-two-thirds.md) gives a stronger bound for even k ≥ 404. For odd t ≥ 3 the theorem is new as far as we could find. It is a short consequence of known methods.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos558.EvenColours.even_colours : ∀ (t k j : ℕ),
  Odd t →
    Even k →
      1 ≤ j →
        t * j ^ 2 + 2 * j + 1 ≤ k →
          Erdos558.EvenColours.ramseyNumber k (completeBipartiteGraph (Fin 2) (Fin (t + 1))) + j ≤ t * k ^ 2 + k + 1
```

To read it:

- All the numbers are natural numbers. The bound is written with j added on the left side, so there is no subtraction in the statement.
- `completeBipartiteGraph (Fin 2) (Fin (t + 1))` is K_{2,t+1}.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos558.EvenColours.colourGraph`. `colourGraph c i` is the graph of the edges that have colour i in the colouring c of the complete graph on N vertices. Two vertices are joined when they are different and their pair has colour i.
- `Erdos558.EvenColours.ramseyNumber`. `ramseyNumber k H` is the least N such that every colouring of the edges of the complete graph on N vertices with k colours has a copy of H in one colour. Lean gives 0 when no such N exists. That does not happen here, because the proof shows that the bound itself is such an N.

## How the proof goes

Suppose that there is a colouring without such a copy. Then in every colour two vertices have at most t common neighbours, and some colour has degrees whose sum of tk + 1 − d(v) is at most j(tk+1) (`even_colours`). In that colour, a vertex of odd degree has a neighbour with fewer than t common neighbours with it (`two_path_lt`), because a graph with all degrees t odd has an even number of vertices (`even_sum`). Adding this over the vertices of degree at least tk + 1 gives many vertices of low degree (`step_two`). Counting the pairs of the other vertices with their common neighbours shows that there are few (`step_three`). The two do not fit together (`extremal`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The value of the Ramsey number, which is what the problem asks. The theorem is an upper bound in the case s = 2.
- Any lower bound, and any bound for t even or for an odd number of colours.

## Credits

- Counting tk + 1 − d(v) over the neighbours of a vertex is, for t = 1, in Ma and Yang. See https://arxiv.org/abs/2107.11601
- The parity step is, for t = 1 and j = 1, in Firke, Kosek, Nash and Williford. See https://arxiv.org/abs/1201.4912

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos558.EvenColours.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos558.EvenColours.even_colours
#print axioms Erdos558.EvenColours.even_colours
```

This is the SHA-256 of the file that was checked.

```
bb39bcfce7986d4d2456226073a4973ccd4b30e3129aae6fc51956acb4e0b25d  Main.lean
```
