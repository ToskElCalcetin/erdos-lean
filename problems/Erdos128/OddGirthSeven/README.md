# Erdős problem 128, OddGirthSeven

**A graph on n vertices without triangles or pentagons has a half with at most n²/85 edges, and at most n²/98 if some vertex has degree at least 2n/7.**

[All results](../../../README.md), [everything on problem 128](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 128? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos128.OddGirthSeven.sparse_halves` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 260 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a finite graph with n vertices that has no triangle and no cycle of length 5. A half is a set S of n/2 vertices, rounded down, and we count the edges of G with both ends in S. The theorem has two parts. First, if some vertex of G has at least 2n/7 neighbours, then there is a half with at most n²/98 edges. Second, with no further condition, there is a half with at most n²/85 edges. No other theorem is taken for granted.

## What was known before

[Bedenknecht, Mota, Reiher and Schacht](https://arxiv.org/abs/1609.05712) asked whether every graph without odd cycles of length at most 2k − 1 has a half with at most n²/(2(2k+1)²) edges. For k = 3 this is n²/98 for graphs without triangles or pentagons. They proved it for graphs homomorphic to a generalised Andrásfai graph, and for k = 3 when the minimum degree is above n/5. Balanced blow-ups of the cycle of length 7 show that 98 cannot be improved. [Razborov](https://arxiv.org/abs/2104.09406) proved the bound n²/50 for triangle-free graphs with one vertex of degree at least 2n/5 (Corollary 3.7). The first part here is the twin of that corollary and uses his method. Both parts are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos128.OddGirthSeven.sparse_halves : ∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj],
  G.CliqueFree 3 →
    (SimpleGraph.cycleGraph 5).Free G →
      ((∃ v, 2 * Fintype.card V ≤ 7 * G.degree v) →
          ∃ S, S.card = Fintype.card V / 2 ∧ 98 * (SimpleGraph.induce (↑S) G).edgeSet.ncard ≤ Fintype.card V ^ 2) ∧
        ∃ S, S.card = Fintype.card V / 2 ∧ 85 * (SimpleGraph.induce (↑S) G).edgeSet.ncard ≤ Fintype.card V ^ 2
```

To read it:

- `G.CliqueFree 3` says that G has no triangle, and `(SimpleGraph.cycleGraph 5).Free G` says that G has no cycle of length 5, induced or not.
- `Fintype.card V` is n, the number of vertices. In `Fintype.card V / 2` the division is of natural numbers, so it is rounded down.
- `2 * Fintype.card V ≤ 7 * G.degree v` says that v has degree at least 2n/7.
- `(G.induce ↑S).edgeSet.ncard` is the number of edges of G with both ends in S. The bounds are multiplied out, so `98 * e ≤ n ^ 2` says that e is at most n²/98.

## How the proof goes

Take a vertex v of maximum degree. Its neighbours form an independent set A. The set B with v and the vertices at distance 2 is also independent, because there are no pentagons. Let C be the rest. The lemma `halves` builds two weighted halves, one with A and a share of C, the other with B and the complementary share of C. If the first one is bad, the second one is good. The lemma `thin` finds the share of C for the first part. It takes the neighbourhood of a vertex w of C chosen by averaging, and changes the weight there. `frac_large` puts this together with Mantel's theorem, proved as `mantel`, and gets n²/98. For the second part, `frac_all` goes by induction on the number of vertices and applies the result to C, with one inequality in two variables, `key_two`. The lemma `round` turns weights into a set of vertices, and `two_mul_edges` counts its edges.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem 128 itself, for triangle-free graphs that contain pentagons.
- The bound n²/98 for graphs without triangles or pentagons in which every degree is below 2n/7.
- That 98 is best possible, which is a remark of Bedenknecht, Mota, Reiher and Schacht.

## Credits

- The question answered in the first part, the constant 98 and the remark that it is best possible are of Bedenknecht, Mota, Reiher and Schacht. See https://arxiv.org/abs/1609.05712
- The method is of Razborov, who takes part of it from Krivelevich. Weighted halves are in his Section 2, two halves with complementary shares are in his Section 4.2, and the use of one vertex of large degree with an average over the neighbourhood of a second vertex is in the proof of his Theorem 3.6. We did not open the paper of Krivelevich. See https://arxiv.org/abs/2104.09406
- The passage from weights to a set of vertices, the lemma `round`, is also Lemma 2.1 of Norin and Yepremyan. See https://arxiv.org/abs/1311.5818

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos128.OddGirthSeven.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos128.OddGirthSeven.sparse_halves
#print axioms Erdos128.OddGirthSeven.sparse_halves
```

This is the SHA-256 of the file that was checked.

```
ac561902ead0a553427c95759003629699558df09f3211f2927352ebc735b67f  Main.lean
```
