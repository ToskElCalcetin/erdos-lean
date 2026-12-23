# Erdős problem 1017, CliquePartitionExactValue

**For large n and ⌊n²/4⌋ ≤ k ≤ (1/4 + c)n², the number f(n, k) is an explicit maximum W(n, k), rounded up.**

[All results](../../../README.md), [everything on problem 1017](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1017? | No, a part of it |
| What it takes for granted | [Thomas P. Kirkman, On a problem in combinations (1847)](https://arxiv.org/abs/2201.04554) |
| Theorem in Lean | `Erdos1017.CliquePartitionExactValue.exact_value` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 533 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A clique partition of a graph G is a family of complete subgraphs such that each edge of G is in exactly one of them. Single edges are allowed as members. The number cp(G) is the smallest size of such a family, and f(n, k) is the largest value of cp(G) over the graphs G with n vertices and k edges. For whole numbers u, D ≥ 0 put e(u, D) = n²/4 + nu/2 − u²/4 − u/2 − D²/4 and j(u, D) = u²/18 − u/3 − (D − 2u/3)²/2. The number W(n, k) is n²/2 − k plus the largest value of j(u, D) − max(e(u, D) − k, 0)/3 over the pairs (u, D) where u and D are at most n/100 and D has the same parity as n − u. The theorem gives constants c > 0 and n₀ such that f(n, k) is the least whole number that is at least W(n, k), for every n ≥ n₀ and every k with ⌊n²/4⌋ ≤ k ≤ (1/4 + c)n². So f(n, k) is known exactly in this range, once n is large.

## What was known before

[Plasma AI](https://github.com/plasma-ai/erdos-1017) proved in 2026 that f(n, k) = n²B(k/n²) + o(n²) for an explicit function B, with no bound on the speed. They ask if their graphs give f(n, k) exactly for large n. They also quote a theorem of Győri, with f(n, k) = ⌊n²/4⌋ − m when k = ⌊n²/4⌋ + m and m is at most about 3n/2 for even n, or 2n for odd n. We did not open the papers of Győri. [Henriksson](https://zenodo.org/records/24974618) has an estimate for all k with an error of order n² log log n/log n. An earlier result in this repository, `CliquePartitionUpToConstant`, has W(n, k) ≤ f(n, k) ≤ W(n, k) + C for n²/4 ≤ k ≤ (1/4 + c)n², with a constant C that is not computed. The graphs and the function W are already there. As far as we could find, the exact value of f(n, k) in this whole range is new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1017.CliquePartitionExactValue.exact_value : Erdos1017.CliquePartitionExactValue.SteinerTripleSystems →
  ∃ c,
    0 < c ∧
      ∃ n₀,
        ∀ n ≥ n₀,
          ∀ (k : ℕ),
            n ^ 2 / 4 ≤ k →
              ↑k ≤ (1 / 4 + c) * ↑n ^ 2 →
                ↑(Erdos1017.CliquePartitionExactValue.maxCliquePartition n k) =
                  ⌈Erdos1017.CliquePartitionExactValue.W n k⌉
```

To read it:

- In `n ^ 2 / 4 ≤ k` all numbers are natural numbers, so the quotient is rounded down. The line says ⌊n²/4⌋ ≤ k. In `(1 / 4 + c) * ↑n ^ 2` the quotient `1 / 4` is a real number, 0.25. Lean does not print the types.
- `↑` turns a natural number into a real number, or into an integer in the last line. The number `c` is real, and `n₀`, `n` and `k` are natural numbers. `⌈x⌉` is the least integer that is at least x, so the last line is an equality of integers.
- `SteinerTripleSystems` is a statement defined in the file. It stands before an arrow, so the theorem takes it for granted.
- The largest and smallest values are written as suprema and infima. In Lean the supremum of the empty set, or of a set with no upper bound, is 0, and so is the infimum of the empty set of natural numbers. The file proves that this does not happen here. `cp_set_ok` is for `cp`. `max_set_bddAbove` and `max_set_nonempty` are for `maxCliquePartition`, when k is at most the number of pairs of vertices, which holds in the range of the theorem. `W_set_ok` is for `W`, when n is at least 100.
- The difference `n - u` in `Admissible` is a difference of natural numbers. It is the usual one, because u is at most n/100.

The statement uses these definitions from the file. `Erdos1017.CliquePartitionExactValue.SteinerTripleSystems` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos1017.CliquePartitionExactValue.maxCliquePartition`. `maxCliquePartition n k` is f(n, k), the largest value of `cp G` over the graphs G on n vertices with k edges.
- `Erdos1017.CliquePartitionExactValue.cp`. `cp G` is the smallest number of members in a clique partition of G. There is always one, because the single edges form a clique partition.
- `Erdos1017.CliquePartitionExactValue.IsCliquePartition`. `IsCliquePartition G P` says that P is a finite family of sets of vertices, that each member is a clique of G with at least 2 vertices, and that the two ends of each edge of G are together in exactly one member.
- `Erdos1017.CliquePartitionExactValue.W`. `W n k` is n²/2 − k plus the largest value of `j u D - max (e n u D - k) 0 / 3` over the pairs (u, D) with `Admissible n u D`.
- `Erdos1017.CliquePartitionExactValue.Admissible`. `Admissible n u D` says that 100u ≤ n, 100D ≤ n, and D has the same parity as n − u.
- `Erdos1017.CliquePartitionExactValue.e`. `e n u D` is n²/4 + nu/2 − u²/4 − u/2 − D²/4. It is the number of edges of a graph made of a clique with u vertices and two independent sets whose sizes differ by D, with all edges between different parts.
- `Erdos1017.CliquePartitionExactValue.j`. `j u D` is u²/18 − u/3 − (D − 2u/3)²/2.

## How the proof goes

The lower bound (`lower_bound`) uses two independent sets joined to each other and to a clique with u vertices, with some edges added or deleted, and weights on the edges that sum to at most 1 on each clique. For the upper bound, a graph with cp(G) close to W(n, k) is almost complete bipartite, outside a small set of vertices (`structure_theorem`). The problem then depends only on how a small dense graph with u vertices, the core, splits into cliques when each vertex must be in a given number of them (`five`, `resumen`). The new step finds triangle packings of the core with prescribed degrees. `cambio` moves one triangle from a vertex to another one, also when the core has missing edges. `grados` gives any almost constant degrees in a complete graph, and `faltantes` and `cerca` give the packing in a core with missing edges. `lejos1`, `lejos2` and `lejos3` are families for the cores that are far from the best shape. For 3 ≤ u ≤ 95 the numerical conditions are a finite list, and the kernel of Lean computes it (`tabla`, `chico`). For u ≥ 96 they are inequalities (`cerca1`, `cerca2`, `lejos_a`, `lejos_b`). `cerca_fin`, `lejos_fin` and `chico_fin` compare the result with W(n, k), and in each case cp(G) < W(n, k) + 1.

## What it takes for granted

- `Erdos1017.CliquePartitionExactValue.SteinerTripleSystems`. If N leaves remainder 1 or 3 when divided by 6, there is a family of triples of N points such that each pair of points is in exactly one triple. We did not open the original paper. We read the statement and the reference in [a paper of Kwan, Sah, Sawhney and Simkin](https://arxiv.org/abs/2201.04554), which quotes it as a theorem of Kirkman. This is a theorem of [Thomas P. Kirkman, On a problem in combinations (1847)](https://arxiv.org/abs/2201.04554). It was published in the Cambridge and Dublin Mathematical Journal, volume 2 (1847), pages 191 to 204. It is not proved here.

## What is not proved here

- The theorem that it takes for granted, that Steiner triple systems exist.
- Any k above (1/4 + c)n². The number c is not explicit and is small.
- Explicit values of c and n₀.
- The first value of k where f(n, k) is larger than 2⌊n²/4⌋ − k. We prove in words, from this theorem, that it is k = ⌊n²/4⌋ + (7n − 44)/2 for large even n and k = ⌊n²/4⌋ + (7n − 41)/2 for large odd n. It is not in Lean.

## Credits

- The graphs of the lower bound and the weights on their edges are of Plasma AI. The theorem of Plasma AI is not used in the proof. See https://github.com/plasma-ai/erdos-1017
- The way to reduce the upper bound to a small set of vertices, and to close it with triangles and cliques on edges between the two sides, comes mainly from W. Zhang. See https://arxiv.org/abs/2608.25233
- Yu gives cp(G) by families of cliques of H when G is a large complete bipartite graph joined completely to a small graph H. So the reduction to families of cliques is Yu's when all vertices of the core have the same limit and the join is complete. See https://doi.org/10.5281/zenodo.24729751
- Bai, He, Ma and Yan have close relatives of some of the steps of the reduction, for triangle packings in this range. See https://arxiv.org/abs/2610.41371
- The argument that a graph with few disjoint triangles and many edges is almost bipartite is a variant of one of Füredi. See https://arxiv.org/abs/1501.03129
- The sizes of the largest triangle packings of a complete graph are a theorem of Schönheim (1966). We read them in Table 1 of a paper of Bailey and Burgess. The file does not assume them. For v ≡ 4 and 5 (mod 6), up to v = 47, it builds packings of these sizes with a construction of a known kind (`cinco`, `S_cinco`). See https://arxiv.org/abs/1107.4120
- Joining the classes of a design to independent vertices is in Chen, Erdős and Ordman, Clique partitions of split graphs (1994). See https://ordman.net/MathResearch/CEOClique_Parts.pdf

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1017.CliquePartitionExactValue.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1017.CliquePartitionExactValue.exact_value
#print axioms Erdos1017.CliquePartitionExactValue.exact_value
```

This is the SHA-256 of the file that was checked.

```
f9f040e2bdbcaa5f0cea919378bde051023658bce3fa527200d2b93a7cfd42f7  Main.lean
```
