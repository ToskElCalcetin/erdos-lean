# Erdős problem 1017, CliquePartitionUpToConstant

**For large n and n²/4 ≤ k ≤ (1/4 + c)n², the number f(n, k) is between an explicit maximum W(n, k) and W(n, k) + C.**

[All results](../../../README.md), [everything on problem 1017](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1017? | No, a part of it |
| What it takes for granted | [Peter Keevash, Counting designs (2018)](https://arxiv.org/abs/1504.02909), [D. K. Ray-Chaudhuri and R. M. Wilson, Solution of Kirkman's schoolgirl problem (1971)](https://doi.org/10.1090/pspum/019/9959) |
| Theorem in Lean | `Erdos1017.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 936 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A clique partition of a graph G is a family of complete subgraphs such that each edge of G is in exactly one of them. Single edges are allowed as members. The number cp(G) is the smallest size of such a family, and f(n, k) is the largest value of cp(G) over the graphs G with n vertices and k edges. For whole numbers u, D ≥ 0 put e(u, D) = n²/4 + nu/2 − u²/4 − u/2 − D²/4 and j(u, D) = u²/18 − u/3 − (D − 2u/3)²/2. The number W(n, k) is n²/2 − k plus the largest value of j(u, D) − max(e(u, D) − k, 0)/3 over the pairs (u, D) where u and D are at most n/100 and D has the same parity as n − u. The theorem gives constants c > 0, C and n₀ such that W(n, k) ≤ f(n, k) ≤ W(n, k) + C for every n ≥ n₀ and every k with n²/4 ≤ k ≤ (1/4 + c)n². So f(n, k) is known up to a constant in this range.

## What was known before

[Plasma AI](https://github.com/plasma-ai/erdos-1017) proved in 2026 that f(n, k) = n²B(k/n²) + o(n²) for an explicit function B, with no bound on the speed. They ask for the order of the error, and whether their families of graphs give f(n, k) up to O(n). They also quote a theorem of Győri, with f(n, k) = ⌊n²/4⌋ − m when k = ⌊n²/4⌋ + m and m is at most about 3n/2 for even n, or 2n for odd n. We did not open the papers of Győri. An earlier result of ours, sent to [erdosproblemaday.com](https://erdosproblemaday.com/problem/1017), has an error that stays bounded only when m is at most of order n. As far as we could find, a bounded error in the whole range n²/4 ≤ k ≤ (1/4 + c)n² is new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1017.main_theorem : Erdos1017.KeevashTriangleDecomposition →
  Erdos1017.KirkmanTripleSystems →
    ∃ c,
      0 < c ∧
        ∃ C n₀,
          ∀ n ≥ n₀,
            ∀ (k : ℕ),
              ↑n ^ 2 / 4 ≤ ↑k →
                ↑k ≤ (1 / 4 + c) * ↑n ^ 2 →
                  Erdos1017.W n k ≤ ↑(Erdos1017.maxCliquePartition n k) ∧
                    ↑(Erdos1017.maxCliquePartition n k) ≤ Erdos1017.W n k + C
```

To read it:

- `1 / 4` is a real number, 0.25, and Lean does not print the type.
- `↑` turns a natural number into a real number. The numbers `c` and `C` are real, and `n₀`, `n` and `k` are natural numbers.
- `KeevashTriangleDecomposition` and `KirkmanTripleSystems` are statements defined in the file. They stand before an arrow, so the theorem takes them for granted.
- The largest values are written as suprema. In Lean the supremum of the empty set, or of a set with no upper bound, is 0. The file proves that the set in `W` is finite (`W_set_finite`). The set in `maxCliquePartition` is empty only when no graph has n vertices and k edges, and this does not happen in the range of the theorem when n is large.
- The difference `n - u` in `Admissible` is a difference of natural numbers. It is the usual one, because u is at most n/100. The quotient `(N - 1) / 2` in `KirkmanTripleSystems` is exact, because N is odd there.

The statement uses these definitions from the file. `Erdos1017.KeevashTriangleDecomposition` and `Erdos1017.KirkmanTripleSystems` are explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos1017.maxCliquePartition`. `maxCliquePartition n k` is f(n, k), the largest value of `cp G` over the graphs G on n vertices with k edges.
- `Erdos1017.cp`. `cp G` is the smallest number of members in a clique partition of G. There is always one, because the single edges form a clique partition.
- `Erdos1017.IsCliquePartition`. `IsCliquePartition G P` says that P is a finite family of sets of vertices, that each member is a clique of G with at least 2 vertices, and that the two ends of each edge of G are together in exactly one member.
- `Erdos1017.W`. `W n k` is n²/2 − k plus the largest value of `j u D - max (e n u D - k) 0 / 3` over the pairs (u, D) with `Admissible n u D`.
- `Erdos1017.Admissible`. `Admissible n u D` says that 100u ≤ n, 100D ≤ n, and D has the same parity as n − u.
- `Erdos1017.e`. `e n u D` is n²/4 + nu/2 − u²/4 − u/2 − D²/4. It is the number of edges of a graph made of a clique with u vertices and two independent sets whose sizes differ by D, with all edges between different parts.
- `Erdos1017.j`. `j u D` is u²/18 − u/3 − (D − 2u/3)²/2.

## How the proof goes

The lower bound (`lower_bound`) uses two independent sets joined to each other and to a clique with u vertices, with some edges added or deleted, and weights on the edges that sum to at most 1 on each clique. The upper bound takes a graph with cp(G) close to W(n, k). Such a graph is almost complete bipartite, outside a small set S of vertices (`structure_theorem`). The edges inside S are grouped in cliques, and each group is joined to vertices outside S, so that most cliques use an edge between the two sides (`packing_bound`, `five`). The problem then depends only on how a small dense graph splits into cliques when each vertex must be in a given number of them. `lemma_A` does this with triangles and single edges, with the theorem of Keevash, after it builds a graph with given degrees (`prescribed_degrees`). `lemma_B` treats the other cases with Kirkman triple systems and with blocks of four points. `near_end` and `far_end` compare the result with W(n, k).

## What it takes for granted

- `Erdos1017.KeevashTriangleDecomposition`. There are c₀ > 0 and n₀ such that a graph with n ≥ n₀ vertices splits into triangles, with each edge in exactly one, when four things hold. All degrees are even. The number of edges is a multiple of 3. The density d is more than n^(−1/10⁷). For some c ≤ c₀ d^(10⁶), each vertex has (1 ± c)dn neighbours and each pair of vertices has (1 ± 2c)d²n common neighbours. The paper asks for (1 ± c) for pairs. This is the same statement with another c₀. It is Theorem 2.1 of the paper, and there is a Lean proof of this exact form in the Palomar registry, PALOMAR-2026-11-14-000022, version 2, `KeevashTri.theorem_2_1_ctyp`. This is a theorem of [Peter Keevash, Counting designs (2018)](https://arxiv.org/abs/1504.02909). It was published in the Journal of the European Mathematical Society, volume 20, issue 4 (2018), pages 903 to 927. It is not proved here.
- `Erdos1017.KirkmanTripleSystems`. If N leaves remainder 3 when divided by 6, there are (N − 1)/2 classes of triples of N points such that each class splits the N points, and each pair of points is in exactly one triple of exactly one class. We did not open the original paper. We read the statement in [a paper of Milici and Tuza](https://arxiv.org/abs/1312.2113), which quotes it as known. This is a theorem of [D. K. Ray-Chaudhuri and R. M. Wilson, Solution of Kirkman's schoolgirl problem (1971)](https://doi.org/10.1090/pspum/019/9959). It was published in Combinatorics, Proceedings of Symposia in Pure Mathematics, volume 19 (1971), pages 187 to 203. It is not proved here.

## What is not proved here

- The two theorems that it takes for granted, one of Keevash and one of Ray-Chaudhuri and Wilson.
- Any k above (1/4 + c)n². The number c is not explicit and is small.
- Explicit values of c, C and n₀.
- The exact value of f(n, k).
- The comparison with the formula of Plasma AI. We prove in words, with their theorem, that the error of n²B(k/n²) has order m/n when k = ⌊n²/4⌋ + m, m/n is large and k is in this range. It is not in Lean.

## Credits

- The definition `Erdos1017.density` comes from [keevash-triangle-decompositions, KeevashTriChallenge.lean](https://github.com/jtraverso/keevash-triangle-decompositions/blob/274272da83ddb513437e4394bb79995c215954ee/KeevashTriChallenge.lean). Its comments were removed, and the number n is declared inside the definition. Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE. Authors: Juan Pablo Traverso Gianini Apache License, Version 2.0.
- The definition `Erdos1017.commonNbhd` comes from [keevash-triangle-decompositions, KeevashTriChallenge.lean](https://github.com/jtraverso/keevash-triangle-decompositions/blob/274272da83ddb513437e4394bb79995c215954ee/KeevashTriChallenge.lean). Its comments were removed, and the number n is declared inside the definition. Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE. Authors: Juan Pablo Traverso Gianini Apache License, Version 2.0.
- The definition `Erdos1017.IsCHTypical` comes from [keevash-triangle-decompositions, KeevashTriChallenge.lean](https://github.com/jtraverso/keevash-triangle-decompositions/blob/274272da83ddb513437e4394bb79995c215954ee/KeevashTriChallenge.lean). Its comments were removed, and the number n is declared inside the definition. Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE. Authors: Juan Pablo Traverso Gianini Apache License, Version 2.0.
- The definition `Erdos1017.cover` comes from [keevash-triangle-decompositions, KeevashTriChallenge.lean](https://github.com/jtraverso/keevash-triangle-decompositions/blob/274272da83ddb513437e4394bb79995c215954ee/KeevashTriChallenge.lean). Its comments were removed. Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE. Authors: Juan Pablo Traverso Gianini Apache License, Version 2.0.
- The definition `Erdos1017.KeevashTriangleDecomposition` comes from [keevash-triangle-decompositions, KeevashTriChallenge.lean, the statement of theorem_2_1_ctyp](https://github.com/jtraverso/keevash-triangle-decompositions/blob/274272da83ddb513437e4394bb79995c215954ee/KeevashTriChallenge.lean). Its comments were removed, and the statement of the theorem was turned into a definition with a new name. Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE. Authors: Juan Pablo Traverso Gianini Apache License, Version 2.0.
- The function B, the graphs of the lower bound and the weights on their edges are of Plasma AI. The theorem of Plasma AI is not used in the proof. See https://github.com/plasma-ai/erdos-1017
- The way to reduce the upper bound to a small set of vertices, and to close it with triangles and cliques on edges between the two sides, comes mainly from W. Zhang. See https://arxiv.org/abs/2608.25233
- Yu gives the exact value of cp(G) when G is a complete bipartite graph with sides a ≥ b, joined completely to a graph H with t ≥ 2 vertices, and b is at least 2(t − 1) + ⌊t/2⌋. The value is ab + t(a − b) − σ. Here σ is the largest sum of |Q| − 1 over families of cliques Q of H with at least 2 vertices, with no common edge and with each vertex in at most a − b of them. So the reduction to families of cliques is Yu's when all vertices have the same limit and the join is complete. The graphs of our lower bound without added or deleted edges are of this kind. Yu's proof extends blocks of H and closes with matchings from Hall's theorem, and our proof does the same in one step. See https://doi.org/10.5281/zenodo.24729751
- Bai, He, Ma and Yan have close relatives of three of the steps, for triangle packings in this range. See https://arxiv.org/abs/2610.41371
- The argument that a graph with few disjoint triangles and many edges is almost bipartite is a variant of one of Füredi. See https://arxiv.org/abs/1501.03129
- Joining the classes of a design to independent vertices is in Chen, Erdős and Ordman, Clique partitions of split graphs (1994). We have no public link to that paper. Rees (1987) treats complete graphs split into classes of pairs and classes of triples. So we count one case of `lemma_A` as known, the case where the graph is complete, its number of vertices u is a multiple of 6, and all vertices must be in the same number of cliques. We did not open the paper of Rees. We know it from the paper of Milici and Tuza linked here. See https://arxiv.org/abs/1312.2113

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1017.CliquePartitionUpToConstant.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1017.main_theorem
#print axioms Erdos1017.main_theorem
```

This is the SHA-256 of the file that was checked.

```
cb18bfa93bb63603b038dcb22f53e24dc7991f658b4eca6359f443d2208ae5f0  Main.lean
```
