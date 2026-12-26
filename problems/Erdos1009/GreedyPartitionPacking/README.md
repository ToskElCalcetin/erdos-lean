# Erdős problem 1009, GreedyPartitionPacking

**A graph without K₄ that has n vertices, e edges and a greedy partition into r cliques has a fractional triangle packing of value at least e − r(n − r).**

[All results](../../../README.md), [everything on problem 1009](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1009? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1009.GreedyPartitionPacking.fractional_packing` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 270 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

G is a finite graph with n vertices and e edges, and no four of its vertices are all joined to each other. Its vertices are split into r cliques in a greedy way. This means that for every l ≥ 1 the cliques with at most l vertices, taken together, contain no clique with l + 1 vertices. A fractional triangle packing gives each triangle a weight that is not negative, so that the triangles on any one edge have total weight at most 1. The theorem gives a fractional triangle packing with total weight at least e − r(n − r). No other theorem is taken for granted. The file has two corollaries. By `triangle_free_subgraph`, every triangle-free subgraph of G has at most r(n − r) edges. By `edge_disjoint_triangles`, if the theorem of Haxell and Rödl for triangles is assumed, G has at least e − r(n − r) − εn² triangles with no common edge once n is large enough for ε.

## What was known before

The bound for whole triangles is a part of Conjecture 2 of [Győri and Keszegh](https://arxiv.org/abs/1506.03306), who proved e − ⌊n²/4⌋. [He, Ma, Wang and Zu](https://arxiv.org/abs/2509.12100) showed that the other part, about the number of triangles, is false, and asked if this part holds. It is still open. [Jialin He](https://github.com/jeffreyhe2048/edge-disjoint-clique-packings) proved a bound for whole triangles that depends only on n and e, and says that the one with the partition remains open. [He and Ma](https://arxiv.org/abs/2611.41062) proved e − ⌊n²/4⌋ for fractional packings of graphs without K₄. The bound here is larger than that one when n and 2r differ by at least 2. We found no earlier statement of it.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos1009.GreedyPartitionPacking.fractional_packing : ∀ {V : Type u} [inst : Fintype V] [inst_1 : DecidableEq V]
  (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
  G.CliqueFree 4 →
    ∀ (P : Finpartition univ),
      Erdos1009.GreedyPartitionPacking.IsGreedyPartition G P →
        ∃ w,
          Erdos1009.GreedyPartitionPacking.IsFractionalPacking G w ∧
            ↑G.edgeFinset.card - ↑P.parts.card * (↑(Fintype.card V) - ↑P.parts.card) ≤ ∑ T ∈ G.cliqueFinset 3, w T
```

To read it:

- `Finpartition univ` is a partition of the whole vertex set into nonempty parts, and `P.parts.card` is r.
- `G.CliqueFree 4` says that G has no four vertices joined to each other, and `G.cliqueFinset 3` is the set of its triangles, each one a set of three vertices.
- The subtraction e − r(n − r) is between real numbers, so it is not cut at 0.
- w is defined on every finite set of vertices, but only its values on triangles of G are used.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1009.GreedyPartitionPacking.IsGreedyPartition`. `IsGreedyPartition G P` says that every part of P is a clique of G and that, for every l ≥ 1, the union of the parts with at most l vertices contains no clique of G with l + 1 vertices. It is Definition 3 of Győri and Keszegh
- `Erdos1009.GreedyPartitionPacking.IsFractionalPacking`. `IsFractionalPacking G w` says that w is not negative on the triangles of G and that, for every edge ab, the sum of w over the triangles that contain a and b is at most 1

## How the proof goes

By duality (`packing_of_cover`, proved with a separating hyperplane) and `cover_bound`, it is enough to bound by r(n − r) the sum of a function z on the edges, with values in [0,1] and sum at most 2 on each triangle (`greedy_bound`). Parts with one vertex are handled with the greedy condition. For the others, `exists_best` picks the partition into cliques of the same sizes with the largest sum of z inside the parts. `pair_bound` shows that between two parts P and Q the sum is at most |P| + |Q| − 2. If it were larger, `exists_pair` finds x in P and y in Q, not adjacent, each joined to the rest of the other part. Two uses of `star_bound` and the exchange of x and y (`innerSum_swap`) then give the bound.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of He, Ma, Wang and Zu for whole triangles, without the error εn².
- The statement of problem 1009, which is about all graphs and was proved by Győri in 1988. This file does not prove it again.

## Credits

- The conjecture, the greedy partitions, and counting the edges between two cliques of the partition through the pairs that are not adjacent (Lemma 6 and Claims 11 and 12) are of Ervin Győri and Balázs Keszegh. See https://arxiv.org/abs/1506.03306
- The open question is of Jialin He, Jie Ma, Yan Wang and Chunlei Zu. See https://arxiv.org/abs/2509.12100
- The theorem that is a hypothesis of the second corollary is of Haxell and Rödl (Combinatorica, 2001). It was read as Theorem 1.7 of Balogh and Wigal. See https://arxiv.org/abs/2502.16683
- Jialin He and Fuhong Ma use fractional covers and duality for bounds of this kind. See https://arxiv.org/abs/2611.41062

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1009.GreedyPartitionPacking.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1009.GreedyPartitionPacking.fractional_packing
#print axioms Erdos1009.GreedyPartitionPacking.fractional_packing
```

This is the SHA-256 of the file that was checked.

```
6e849c72dbd79474b712ba2bdb43d5ff5b727d8c0220da2bef87b965ffe38979  Main.lean
```
