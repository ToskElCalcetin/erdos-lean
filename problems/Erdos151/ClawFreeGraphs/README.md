# Erdős problem 151, ClawFreeGraphs

**In every claw-free graph with n vertices, some set of at most 3n/5 vertices meets every maximal clique with at least two vertices, and 3n/5 is sharp.**

[All results](../../../README.md), [everything on problem 151](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 151? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos151.ClawFreeGraphs.clique_transversal_claw_free` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 163 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Take a finite graph G with n vertices. It is claw-free if no vertex has three neighbours that are pairwise not joined. A maximal clique is a set of vertices joined two by two that cannot be made larger. Let τ(G) be the least number of vertices that meet every maximal clique with at least two vertices. If G is claw-free, then 5τ(G) ≤ 3n, and also τ(G) ≤ n − H(n), where H(n) is the largest k such that every graph with n vertices and no triangle has k vertices that are pairwise not joined. For every n there is a claw-free graph with n vertices and τ(G) equal to 3n/5 rounded down. The second inequality answers Problem 151 for claw-free graphs, and only for them.

## What was known before

Every graph with n vertices has a colouring with O(√(n/log n)) colours in which no maximal clique with at least two vertices has one colour ([Joret, Micek, Reed and Smid](https://arxiv.org/abs/2006.11353), Corollary 2). So τ(G) ≤ n − c√(n log n) for n ≥ 2, with a constant c > 0. Before that, Erdős, Gallai and Tuza (1992) proved τ(G) ≤ n − √(2n) + 3/2 for every graph, as quoted by [Liang, Shan and Guan](https://www.ort.shu.edu.cn/EN/abstract/abstract183.shtml). Andreae, Schughart and Tuza (1991) proved τ(G) ≤ n/2 for connected line graphs other than odd cycles, as quoted in the same paper. Line graphs are claw-free. [Liang, Shan and Guan](https://www.ort.shu.edu.cn/EN/abstract/abstract183.shtml) proved n/2 for three other classes of claw-free graphs in 2013, and asked if it holds for every connected claw-free graph that is not an odd cycle. We do not know of an answer. The bound n/2 is also known, odd cycles excepted, for connected claw-free graphs with independence number 2 or with no induced odd cycle longer than 3 (Bacsó, Gravier, Gyárfás, Preissmann and Sebő, 2004, as quoted by the papers linked here), with maximum degree at most 7 ([Liang, Shan and Kang](https://doi.org/10.1007/s00373-015-1657-8)), without a K₅ minor ([Shan, Sun and Kang](https://arxiv.org/abs/1408.3935)) and without a K₃,₃ minor ([Omoomi and Taleb](https://arxiv.org/abs/1801.02186)). [Bacsó, Ryjáček and Tuza](https://real.mtak.hu/74266/1/92.pdf) note in the proof of their Theorem 20 that 3n/5 holds for line graphs. We did not open the papers of 1991, 1992 and 2004, and we read only the abstract of Liang, Shan and Kang. We searched the web, arXiv, DataCite and GitHub and did not find the theorem stated. The searches do not prove that nobody had it.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos151.ClawFreeGraphs.clique_transversal_claw_free : (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Erdos151.ClawFreeGraphs.IsClawFree G →
      5 * Erdos151.ClawFreeGraphs.cliqueTransversalNumber G ≤ 3 * n ∧
        Erdos151.ClawFreeGraphs.cliqueTransversalNumber G ≤ n - Erdos151.ClawFreeGraphs.H n) ∧
  ∀ (n : ℕ), ∃ G, Erdos151.ClawFreeGraphs.IsClawFree G ∧ Erdos151.ClawFreeGraphs.cliqueTransversalNumber G = 3 * n / 5
```

To read it:

- In `3 * n / 5` the division is of natural numbers, so it is 3n/5 rounded down.
- `n - H n` is a difference of natural numbers. As H n ≤ n, it is the usual difference.
- The graphs have vertex set `Fin n`, the numbers from 0 to n − 1. Every finite graph has a copy of this kind.
- `G.CliqueFree 3` says that G has no triangle, and `G.IsNIndepSet k s` that s is a set of k vertices, no two of them joined.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos151.ClawFreeGraphs.IsClawFree`. `IsClawFree G` says that among any three different neighbours of a vertex, two are joined.
- `Erdos151.ClawFreeGraphs.IsBigMaximalClique`. `IsBigMaximalClique G s` says that s is a maximal clique of G with at least two vertices.
- `Erdos151.ClawFreeGraphs.IsCliqueTransversal`. `IsCliqueTransversal G T` says that T contains a vertex of every maximal clique of G with at least two vertices.
- `Erdos151.ClawFreeGraphs.cliqueTransversalNumber`. `cliqueTransversalNumber G` is τ(G), the least size of a set T with that property.
- `Erdos151.ClawFreeGraphs.H`. `H n` is the largest k such that every graph with n vertices and no triangle has k vertices that are pairwise not joined.

## How the proof goes

Take a largest independent set I, with k vertices. In a claw-free graph every other vertex has one or two neighbours in I (`label_le_two`). The vertices with two neighbours in I are the edges of a multigraph on I, and I can be chosen so that this multigraph is connected (`exists_base`). Colour I with two colours. The vertices whose two neighbours in I have different colours, together with at least half of the vertices with one neighbour in I (`half_all`), form a set that contains no maximal clique with two or more vertices (`good_union`). So a cut of the multigraph with many edges gives a large set of this kind. The cut lemma is `rigid`. A connected multigraph with d edges either has a cut with more than d/2 + (k − 1)/4 edges, or the largest cut has exactly that many. In the second case no edge is repeated, 2d − 3(k − 1) is a multiple of 8, and any two vertices are on the same side of some largest cut. The proof removes a star so that the rest stays connected (`peel`), and uses induction. In the case of equality one more vertex, taken from I, can be added to the set (`good_insert`), or the count modulo 8 gives a contradiction. This gives 5(n − τ(G)) ≥ 2n for connected graphs (`connected_case`) and then for all (`good_exists`). Disjoint 5-cycles and one path with fewer than five vertices show that the bound is attained (`cyc_tau`). A 5-cycle with each vertex replaced by an independent set gives 5H(n) ≤ 2n + 4 (`H_le`), and the second inequality follows.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem 151 for graphs that have a claw. The problem asks for τ(G) ≤ n − H(n) in every graph.
- The question of Liang, Shan and Guan, whether τ(G) ≤ n/2 for connected claw-free graphs other than odd cycles.
- The remark of the submission on connected graphs, τ(G) ≤ n/2 + (α(G) + 1)/4, where α(G) is the independence number.

## Credits

- The definition `Erdos151.ClawFreeGraphs.cliqueTransversalNumber` comes from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean). The definitions IsBigMaximalClique, IsCliqueTransversal and cliqueTransversalNumber were copied into another namespace. Their comments were removed. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos151.ClawFreeGraphs.H` comes from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/151.lean). The definition H was copied into another namespace. Its comment was removed. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definitions of τ and H are those of the statement of Problem 151 in Formal Conjectures, by its authors, under the Apache License 2.0. See https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/151.lean
- The lower bound for the largest cut of a connected graph is due to Edwards (1973) and, with repeated edges, to Poljak and Turzík (1986). The paper linked here quotes both. We did not open the papers of Edwards or of Poljak and Turzík. See https://arxiv.org/abs/2407.01071

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos151.ClawFreeGraphs.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos151.ClawFreeGraphs.clique_transversal_claw_free
#print axioms Erdos151.ClawFreeGraphs.clique_transversal_claw_free
```

This is the SHA-256 of the file that was checked.

```
66e2e063c51b2f47eab479045acfdc1b882d1b2bc3d3da7fbdcb93c592582849  Main.lean
```
