# Erdős problem 811, LongCycle

**A long cycle with all colours different appears in every balanced colouring that has at least three more colours than the cycle has edges.**

[All results](../../../README.md), [everything on problem 811](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 811? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos811.LongCycle.long_cycle` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 25 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 254 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Colour every edge of the complete graph on n vertices with one of m colours. The colouring is balanced if every vertex has the same number t of edges of each colour, so n = mt + 1. A copy of a graph in it is rainbow if its edges all have different colours. The first part says that if k ≥ 1200, m ≥ k + 3 and t ≥ m²k², every balanced colouring with m colours contains a rainbow cycle of length k. The second part is about a finite graph H that has exactly one cycle, of length at least 1200, and at least 3 edges that are not on the cycle. Let m be the number of edges of H. Then every balanced colouring with m colours of a large enough complete graph contains a rainbow copy of H.

## What was known before

[6l5uar](https://github.com/6l5uar/erdos-811/blob/main/paper/erdos811.tex) proved the first part for m ≥ 2k − 6 and every k ≥ 7, and for about m ≥ 1.385k when k is large, and asked if 1.385 can go down toward 1. The first part here answers yes. The step from the cycle to the graph H is also in that paper. For cycles of length 6 and exactly 6 colours there are proofs by [Fraser](https://github.com/samsonmaximus/c6-proof) and by [OurGoldbachProofs](https://github.com/OurGoldbachProofs/erdos-811-rainbow-cycle). The two parts are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos811.LongCycle.long_cycle : (∀ (k m t : ℕ),
    1200 ≤ k →
      k + 3 ≤ m →
        m ^ 2 * k ^ 2 ≤ t →
          ∀ (c : Sym2 (Fin (m * t + 1)) → Fin m),
            Erdos811.LongCycle.BalancedColouring c t → Erdos811.LongCycle.RainbowCopy (SimpleGraph.cycleGraph k) c) ∧
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (v : W) (p : H.Walk v v),
    p.IsCycle →
      1200 ≤ p.length →
        p.length + 3 ≤ H.edgeSet.ncard →
          (∀ (w : W) (q : H.Walk w w), q.IsCycle → ∀ e ∈ q.edges, e ∈ p.edges) → Erdos811.LongCycle.RainbowProperty H
```

To read it:

- `c : Sym2 (Fin n) → Fin m` gives a colour to every unordered pair of the n vertices. It also gives a colour to the pairs {v, v}, which are not edges. The definitions never look at those colours.
- `H.edgeSet.ncard` is the number of edges of H.
- `p` is the cycle of H, and `p.length` is its length. The last condition of the second part says that every cycle of H uses only edges of p, so H has no other cycle.
- In `(n - 1) / H.edgeSet.ncard` the division is of natural numbers. It is exact, because n leaves remainder 1 when divided by the number of edges.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos811.LongCycle.BalancedColouring`. `BalancedColouring c t` says that for every vertex v and every colour a there are exactly t vertices w, different from v, such that the edge vw has colour a.
- `Erdos811.LongCycle.RainbowCopy`. `RainbowCopy H c` says that the vertices of H can be placed on different vertices of the complete graph in such a way that different edges of H get different colours.
- `Erdos811.LongCycle.RainbowProperty`. `RainbowProperty H` is the property of the problem. Let m be the number of edges of H. For all large n that leave remainder 1 when divided by m, every balanced colouring with m colours of the complete graph on n vertices contains a rainbow copy of H.

## How the proof goes

For a word w of colours, `W c t u w y` is the number of walks from y to u with the colours of w, divided by t to the length of w. The lemma `W_bad` bounds the walks that repeat a vertex, so `cycle_of_W` gets a rainbow cycle from a word of k different colours with enough closed walks. The main tool is `pool`. It goes through p new colours, chosen one by one, and adds up the words that skip exactly 1 or exactly 2 of them. The next colour is always one with few collisions, and the sum of all the colour matrices shows that such a colour exists. The results are `pool_two` and `pool_one`. In `few_colors`, for k + 3 ≤ m ≤ 2k − 3, one end of the cycle skips 2 colours and the other skips 1, and `overlap` shows that both ends meet. The case m ≥ 2k − 2 is `many_colors`, a direct count with three free colours. The lemma `extend` adds the other vertices of H one by one.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, which asks for all graphs with this property. The theorem gives it for graphs with one long cycle and at least 3 other edges.
- Graphs with one long cycle and 0, 1 or 2 other edges.
- Cycles shorter than 1200. The number 1200 was not optimised.

## Credits

- The question if the slope 1.385 can go down toward 1, the use of the colour matrices divided by t, and the lemma that adds vertices of degree at most 1 are in Paper I of 6l5uar. The range m ≥ 2k − 2 of the first part is also proved there, in another way. The proofs in this file were written for this result. See https://github.com/6l5uar/erdos-811/blob/main/paper/erdos811.tex

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos811.LongCycle.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos811.LongCycle.long_cycle
#print axioms Erdos811.LongCycle.long_cycle
```

This is the SHA-256 of the file that was checked.

```
7191b59e974f911800e94a82317fab335e016d2487c0e74cb21cb47cc508e6a5  Main.lean
```
