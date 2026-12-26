# Erdős problem 743, SmallClique

**A graph of chromatic number at least k with no clique above (2 − 2/√3)k contains edge-disjoint copies of any trees T_2, …, T_k, where T_i has i vertices.**

[All results](../../../README.md), [everything on problem 743](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 743? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos743.SmallClique.trees_pack` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 111 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [tdxqe9](https://erdosproblemaday.com/submission/tdxqe9) |

## In words

Take a natural number k and a finite graph G that cannot be coloured with fewer than k colours, where two joined vertices always get different colours. Suppose that the largest clique of G, that is, the largest set of vertices joined two by two, has at most (2 − 2/√3)k vertices, which is about 0.845k. For each i from 2 to k take any tree T_i with i vertices. Then G contains a copy of each of these trees, and no two of the copies share an edge. The theorem says nothing about the complete graph on k vertices, which is the only graph in Problem 743.

## What was known before

Gyárfás asked in 1976 whether T_2, …, T_k can always be packed into the complete graph on k vertices. This is the tree packing conjecture, and it is open. [Gerbner, Keszegh and Palmer](https://arxiv.org/abs/1104.0642) conjecture the same for every graph of chromatic number k (Conjecture 2), and prove it when at most three of the trees are not stars. They also remark that the Erdős–Sós conjecture gives the packing in graphs with at least 2k vertices and average degree at least k − 1, by removing the trees one by one. Gyárfás proved in 2014, as [Bialostocki and Gyárfás](https://arxiv.org/abs/1506.04495) report, that trees that can be packed into the complete graph on k vertices can be packed into every graph of chromatic number k. [Janzer and Montgomery](https://arxiv.org/abs/2403.10515) report that Bollobás packed the trees T_2, …, T_s into the complete graph on n vertices for s up to n/√2 in 1983, from the largest to the smallest, and noted that Erdős–Sós would give s up to (√3/2)n. The constant 2 − 2/√3 comes from that one. Two known bounds are enough for cliques of up to 4k/5 vertices. One is Gallai's (1963) for the edges of a critical graph with few vertices, quoted by [Kostochka and Yancey](https://arxiv.org/abs/1209.1050). The other is that of Chvátal and Hanson (1976) for the edges of a graph with given maximum degree and matching number, quoted by [Ahanjideh, Ekim and Yıldız](https://arxiv.org/abs/2207.02271). [Biró, Füredi and Jahanbekam](https://arxiv.org/abs/1103.3917) find the smallest possible largest clique of a graph whose chromatic number is more than about half the number of its vertices, and [Gyárfás, Sebő and Trotignon](https://arxiv.org/abs/1108.3444) have an equivalent formula. [Chang](https://zenodo.org/records/25312605) packs families of trees with at most n edges each into the complete graph on 2n + 1 vertices, for very large n. We did not check that preprint. Erdős–Sós is now a theorem, as explained by [Wood](https://arxiv.org/abs/2609.17877), who credits the proof to GPT-6 Astra, and by [Riordan and Scott](https://arxiv.org/abs/2609.15893), who simplify it. [Adamczewski](https://github.com/tadamcz/erdos548) published an earlier Lean proof of it, also credited to GPT-6 Astra, which we did not check. The theorem here is a short consequence of Erdős–Sós. We did not open the papers of Bollobás, of Gallai, of Chvátal and Hanson, or the one of Gyárfás from 2014. We searched arXiv, DataCite, GitHub and the web and did not find the theorem stated. The searches do not prove that nobody had it.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos743.SmallClique.trees_pack : ∀ (k : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
  ↑k ≤ G.chromaticNumber →
    G.cliqueNum ≤ k →
      4 * k ^ 2 ≤ 3 * (2 * k - G.cliqueNum) ^ 2 →
        ∀ (T : (i : ℕ) → SimpleGraph (Fin i)),
          (∀ i ∈ Set.Icc 2 k, (T i).IsTree) →
            ∃ f, Pairwise fun i j => Disjoint (f i).toSubgraph.edgeSet (f j).toSubgraph.edgeSet
```

To read it:

- The condition on the clique is written without roots. With w = `G.cliqueNum`, the two conditions w ≤ k and 4k² ≤ 3(2k − w)² say together the same as w ≤ (2 − 2/√3)k.
- The difference 2 * k - G.cliqueNum is between natural numbers. As G.cliqueNum ≤ k, it is the usual difference.
- `Set.Icc 2 k` is the set of the numbers from 2 to k, and `Fin i` is a set with i elements, so T i is a graph with i vertices. T is asked to be a tree only for i from 2 to k.
- `(T i).Copy G` is the type of the injective maps from the vertices of T i to those of G that send edges to edges. `(f i).toSubgraph.edgeSet` is the set of edges of G that such a copy uses.
- There is no condition k ≥ 2. For k = 0 and k = 1 there are no trees and the theorem says nothing.

## How the proof goes

First the file proves the Erdős–Sós theorem (`erdos_sos`), by counting pairs of an ordering of the vertices and a position in it (`hits_bound`). Next, G is replaced by a smallest set of vertices that still needs k colours, so that every degree inside is at least k − 1 (`exists_critical`). Let H be this graph, with k + p vertices, and let F be its complement, where every degree is at most p. The trees are taken out of H from the largest to the smallest, each time by Erdős–Sós (`greedy`), and this works if H misses few edges. The main lemma on matchings (`two_matchings`, `free_structure`) says that if every vertex is left free by some largest matching, then the free vertices of a largest matching have no common neighbours. It gives a bound for the edges of F by its largest matching (`dsum_le`), and a better one when F has no triangle and no large independent set (`dsum_le_of_triangleFree`). Triangles of F are taken out one at a time (`missing_le`). The rest is arithmetic (`count_large`, `count_middle`, `count_small`, `edges_enough`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem 743 itself, which is the case where G is the complete graph on k vertices. Its largest clique has k vertices, so the theorem does not apply.
- Graphs of chromatic number k whose largest clique has more than (2 − 2/√3)k vertices.
- The two remarks on average degree in the text of the result, which are only in words.

## Credits

- The proof of the Erdős–Sós theorem in this file (`erdos_sos`) follows the exposition of Wood, who credits the proof to GPT-6 Astra. See https://arxiv.org/abs/2609.17877
- The conjecture for graphs of chromatic number k, the reduction to a critical graph, and the use of Erdős–Sós for graphs with at least 2k vertices are of Gerbner, Keszegh and Palmer. See https://arxiv.org/abs/1104.0642
- The count that takes the trees one by one from the largest to the smallest (`greedy`), and the constant √3/2, are of Bollobás (1983), as Janzer and Montgomery report. See https://arxiv.org/abs/2403.10515
- The bound in `dsum_le` is a weak form of a theorem of Chvátal and Hanson (1976). It also follows from Vizing's theorem, and `free_structure` follows from Gallai's lemma on factor-critical graphs. The paper linked here quotes the three. We did not open the paper of Chvátal and Hanson. The proofs in the file are other ones. See https://arxiv.org/abs/2207.02271
- Taking disjoint triangles out of the complement and colouring the rest by a matching (`missing_le`) is also done by Biró, Füredi and Jahanbekam (arXiv:1103.3917) and, in the proof of their Theorem 3, by Akmal and Koana, linked here. Neither bounds the number of missing edges. See https://arxiv.org/abs/2509.12347

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos743.SmallClique.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos743.SmallClique.trees_pack
#print axioms Erdos743.SmallClique.trees_pack
```

This is the SHA-256 of the file that was checked.

```
8de8fb8da90a71c4c29db6cb995086b6289dff1d048bb986baf78b3eb15d3f02  Main.lean
```
