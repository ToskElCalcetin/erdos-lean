# Erdős problem 751, BoundedDegreeLinear

**Maximum degree at most D, at most k vertices of degree below 3 and at least 500Dk vertices force two cycles whose lengths differ by 1 or 2.**

[All results](../../../README.md), [everything on problem 751](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 751? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [Bondy and Vince (1998), as stated in Theorem D of Chiba, Ota and Yamashita](https://arxiv.org/abs/2008.09783) |
| Theorem in Lean | `Erdos751.BoundedDegreeLinear.exists_close_cycles_of_bounded_degree` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 98 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let D ≥ 3 and k ≥ 1. Let G be a finite graph without loops or repeated edges in which every vertex has at most D neighbours, at most k vertices have fewer than 3 neighbours, and there are at least 500·D·k vertices. Then G has two cycles whose lengths differ by 1 or 2. The proof takes a theorem of Bondy and Vince from 1998 for granted, as the hypothesis `bondy_vince`.

## What was known before

Bondy and Vince (J. Graph Theory 27 (1998), 11-15) proved that at most 2 vertices of degree below 3 and at least 3 vertices are enough. We did not open that paper and use its statement as [Chiba, Ota and Yamashita](https://arxiv.org/abs/2008.09783) and [Gao and Ma](https://arxiv.org/abs/1902.05701) give it. Gao and Ma proved that at most k such vertices and at least 5k² vertices are enough, for any degree, and wrote that k² can perhaps be improved to a linear bound. This theorem gives a linear bound when the maximum degree is bounded. It is better than 5k² only when k is larger than 100·D. As far as we could find it is new. A 2026 paper in European J. Combin. that cites Gao and Ma could not be opened.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos751.BoundedDegreeLinear.exists_close_cycles_of_bounded_degree : (∀ (W : Type u) [inst : Fintype W]
    (H : SimpleGraph W) [inst_1 : DecidableRel H.Adj],
    3 ≤ Fintype.card W → {w | H.degree w < 3}.card ≤ 2 → Erdos751.BoundedDegreeLinear.HasCloseCycles H) →
  ∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (D k : ℕ),
    3 ≤ D →
      1 ≤ k →
        (∀ (v : V), G.degree v ≤ D) →
          {v | G.degree v < 3}.card ≤ k → 500 * D * k ≤ Fintype.card V → Erdos751.BoundedDegreeLinear.HasCloseCycles G
```

To read it:

- The part in parentheses at the start, before the arrow, is the hypothesis `bondy_vince`. The statement does not show its name. It speaks of all finite graphs W with at least 3 vertices.
- `Fintype.card V` is the number of vertices, and `{v | G.degree v < 3}.card` is the number of vertices with fewer than 3 neighbours.
- `500 * D * k` is a product of natural numbers. The number 500 is not the best possible.
- `W` and `V` live in the same universe, so the hypothesis covers every subgraph of G.

The statement uses these definitions from the file. `3 ≤ Fintype.card W → {w | H.degree w < 3}.card ≤ 2 → Erdos751.BoundedDegreeLinear.HasCloseCycles H` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos751.BoundedDegreeLinear.HasCloseCycles`. `HasCloseCycles G` says that G has two cycles p and q such that the length of q is the length of p plus 1 or plus 2.

## How the proof goes

Take a set J of vertices that is connected, contains all vertices of degree below 3 and is as small as possible. By `forest`, which uses the theorem of Bondy and Vince, the rest F has no cycle. Take a spanning tree S of J. By `tree_part` and `exists_line`, outside a small set U each vertex of J is the centre of a long path of S without branches. By `exch`, `near` and `far`, a short walk through F between two vertices of J cannot be shorter than the way along that path, because swapping them would make J smaller. By `heavy`, a vertex of F next to J outside U has only one neighbour in J. By `four`, F has no 4 vertices in a row that all have neighbours in J, because two of 6 explicit cycles would have lengths that differ by 1 or 2. The lemma `forest_part` counts the vertices, and `bound` adds up the components.

## What it takes for granted

- `3 ≤ Fintype.card W → {w | H.degree w < 3}.card ≤ 2 → Erdos751.BoundedDegreeLinear.HasCloseCycles H`. Every finite graph with at least 3 vertices, at most 2 of them with fewer than 3 neighbours, has two cycles whose lengths differ by 1 or 2 This is a theorem of [Bondy and Vince (1998), as stated in Theorem D of Chiba, Ota and Yamashita](https://arxiv.org/abs/2008.09783). It was published in J. Graph Theory 27 (1998), 11-15. It is not proved here.

## What is not proved here

- A proof of the theorem of Bondy and Vince, which is a hypothesis here.
- The question of Gao and Ma for graphs without a bound on the degree. This theorem does not decide it.
- The example with 6k − 10 vertices, which shows that the order in k cannot be lowered. It is only on paper.

## Credits

- The bound with 5k² vertices and the question of a linear bound are of Gao and Ma. The step that closes two arcs of a cycle by a path outside it is in their Claim 3. See https://arxiv.org/abs/1902.05701
- The choice of a largest connected set that leaves a cycle outside, in `forest`, is close to a lemma of Bondy and Vince on induced cycles with a largest bridge, which Gao and Ma quote and trace to Thomassen and Toft. See https://arxiv.org/abs/1902.05701

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos751.BoundedDegreeLinear.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos751.BoundedDegreeLinear.exists_close_cycles_of_bounded_degree
#print axioms Erdos751.BoundedDegreeLinear.exists_close_cycles_of_bounded_degree
```

This is the SHA-256 of the file that was checked.

```
2c9ff414ec2509dd7b77151c1da6d3f3adbbd1fbbf742ebb270392ddfde86790  Main.lean
```
