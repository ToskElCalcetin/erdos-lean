# Erdős problem 583, DominatingVertex

**If a vertex is joined to all others and n ≥ 449(D + 1), the graph splits into exactly ⌊n/2⌋ paths, where D is the maximum degree of the rest.**

[All results](../../../README.md), [everything on problem 583](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 583? | No, a part of it |
| What it takes for granted | [Lovász (1968)](https://arxiv.org/abs/2510.12806) |
| Theorem in Lean | `Erdos583.DominatingVertex.path_number` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 194 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a graph with n vertices. A path here has at least one edge and visits no vertex twice. The number p(G) is the smallest number of paths such that every edge of G is in exactly one of them. Suppose that some vertex u is joined to every other vertex of G. Remove u, and let D be the largest number of neighbours that a vertex has in the graph that is left. If n is at least 449(D + 1), then p(G) = ⌊n/2⌋, which is n/2 rounded down. Nothing else is asked of the graph that is left. The proof takes a theorem of Lovász from 1968 for granted, as the hypothesis `lovasz`.

## What was known before

The upper bound ⌈n/2⌉ for every connected graph is Gallai's conjecture, which is open. [Notes of 1337isnot1337](https://github.com/1337isnot1337/solved-conjectures) show p(G) = ⌊n/2⌋ for a graph with a vertex u joined to all others if no component of G without u has more than (n − 1)/2 vertices, rounded up, for any D. So this theorem is new only when G without u has a larger component, for example when it is connected. The theorem of Lovász gives the result if every vertex of G without u has even degree. Theorems of Pyber and Fan, which we read in [Botler and Sambinelli](https://arxiv.org/abs/1911.04546), and one of Zhang, Liu and Hong on 3-degenerate graphs, which we read in [another text of theirs](https://arxiv.org/abs/2611.21673), cover other special cases. A method of [Russell](https://github.com/AlexxRussell/gallai-path-decomposition-5-8) gives ⌊n/2⌋ plus a term that grows with the number of vertices of odd degree. For D up to 51, other instances of the model that wrote this file derived the theorem from the one of Lovász in about a page. Chu, Fan and Zhou (Discrete Math. 349 (2026) 114725) have a bound for graphs with a vertex joined to all others, which we could not open, so we cannot compare it. As far as we could find, no earlier result gives the exact number for an arbitrary sparse graph plus one vertex joined to all of it.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos583.DominatingVertex.path_number : (∀ (W : Type) [inst : Fintype W] (H : SimpleGraph W),
    {v | Even (H.degree v)}.card ≤ 1 → ∃ k ≤ Fintype.card W / 2, Erdos583.DominatingVertex.Splits H k) →
  ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V) (u : V),
    (∀ (v : V), v ≠ u → G.Adj u v) →
      449 * ((induce {v | v ≠ u} G).maxDegree + 1) ≤ Fintype.card V → Erdos583.DominatingVertex.p G = Fintype.card V / 2
```

To read it:

- `Fintype.card V` is n, the number of vertices. `H.degree v` is the number of neighbours of v in H.
- `{v | Even (H.degree v)}.card` is the number of vertices of H with an even number of neighbours. A vertex without neighbours counts, because 0 is even.
- `SimpleGraph.induce {v | v ≠ u} G` is the graph G without the vertex u, and its `maxDegree` is D. If u were the only vertex, D would be 0, but then n = 1 and the condition on n fails.
- `Fintype.card V / 2` and `Fintype.card W / 2` are divisions of natural numbers, which round down.
- The part in parentheses at the start, before the arrow, is the hypothesis `lovasz`. The statement does not show its name.

The statement uses these definitions from the file. `{v | Even (H.degree v)}.card ≤ 1 → ∃ k ≤ Fintype.card W / 2, Erdos583.DominatingVertex.Splits H k` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos583.DominatingVertex.p`. `p G` is p(G), the smallest k for which `Splits G k` holds. Such a k always exists for a finite graph, because each edge alone is a path. The lemma `splits_edges` in the file proves it.
- `Erdos583.DominatingVertex.Splits`. It is used in `p` and in the hypothesis. `Splits G k` says that there are k walks in G such that each one repeats no vertex and has at least one edge, and every edge of G is in exactly one of them. It is the same definition as in the results FewLowDegreeVertices and SublinearUniversalVertices.

## How the proof goes

Paths are handled as lists of vertices. Let J be G without u. The lower bound is a count at u, because a path uses at most 2 edges there (`below`). For the upper bound, the edges of J and some edges at u are first split into paths with the theorem of Lovász (`lov`). Then the pieces are put in pairs without a common vertex, and each pair is joined through u (`glue`). For this every piece needs one of its ends as its start, all different. The lemma `starts` finds them with Hall's theorem, from the fact that no vertex is an end of more than 2 pieces. The lemma `avoid`, again Hall's theorem, pairs the pieces if each one meets few of the others. There are 3 cases. If many vertices of J have odd degree, `propA` cuts the long paths at a vertex. If not, take pairs of adjacent vertices of even degree, all disjoint, as many as possible. If there are many pairs, `propB` leaves their edges out at the start and cuts each long path with 2 of those edges (`pb_cut`). If there are few, then few vertices touch every edge of J. In that case `propC` leaves out pairs of edges with a common end, applies the theorem of Lovász and puts them back (`insertion`). The lemma `rot` adds many edges at one vertex without changing the number of paths. The submission does that step one edge at a time, by following chains of paths. The file does it at once, with a form of Hall's theorem with weights (`whall`) and a second matching lemma (`both`). The theorem `path_number` puts the 3 cases together.

## What it takes for granted

- `{v | Even (H.degree v)}.card ≤ 1 → ∃ k ≤ Fintype.card W / 2, Erdos583.DominatingVertex.Splits H k`. This is the theorem of Lovász, called `lovasz` in the file. A graph H with any number of vertices, connected or not, in which at most one vertex has an even number of neighbours, splits into at most half as many paths as it has vertices, rounded down. We did not open the original and read the statement as Theorem 1.2 of arXiv 2510.12806. It also has a proof in Lean by Toru Tanaka, `lovasz_at_most_single_even` in https://github.com/truth-mines/gallai-path-decomposition. That statement is a little stronger, and this one follows from it at once. We compared the two statements by reading and did not compile that file. This is a theorem of [Lovász (1968)](https://arxiv.org/abs/2510.12806). It was published in On covering of graphs, in Theory of Graphs (Proc. Colloq., Tihany, 1966), Academic Press, New York, 1968, pages 231 to 236. It is not proved here.

## What is not proved here

- The theorem of Lovász. It is a hypothesis here.
- The question for all connected graphs, which is Gallai's conjecture. The theorem says nothing about a graph without a vertex joined to all the others, or with n below 449(D + 1).
- The remarks of the submission on the constant 449, on the complete graphs and on which cases were known. They are only in words.
- The remark that a graph with a vertex joined to all the others is connected, so that the problem is about these graphs too. The theorem in Lean does not mention it.

## Credits

- The theorem `lovasz` is of Lovász (1968). We read its statement in Chu and Wang. See https://arxiv.org/abs/2510.12806
- A proof in Lean of that theorem is by Toru Tanaka. Nothing of it was copied here. See https://github.com/truth-mines/gallai-path-decomposition
- Joining pieces in pairs through u, with a different start for each piece, is in the notes of 1337isnot1337. See https://github.com/1337isnot1337/solved-conjectures
- Adding many edges at one vertex without changing the number of paths goes back to Lovász and Fan, and Russell has it in the form that the submission uses. See https://github.com/AlexxRussell/gallai-path-decomposition-5-8

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos583.DominatingVertex.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos583.DominatingVertex.path_number
#print axioms Erdos583.DominatingVertex.path_number
```

This is the SHA-256 of the file that was checked.

```
c95a14f0b231b418c4cf8c26172e3591e9017078def3b2455e82d5afa70d3644  Main.lean
```
