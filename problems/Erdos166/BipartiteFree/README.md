# Erdős problem 166, BipartiteFree

**Every K_4-free graph on n vertices has a K_{t,t}-free induced subgraph on more than ½·n^(1/2 − 1/(2t)) vertices.**

[All results](../../../README.md), [everything on problem 166](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 166? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos166.BipartiteFree.bipartite_free_subsets` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 96 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Part 1. Let r ≥ 4 and t ≥ 2, and let F be a graph that contains the complete bipartite graph K_{t,t} and the complete graph K_{r−2}. Every graph G on n ≥ 1 vertices with no K_r has a set S of vertices such that the subgraph induced by S does not contain F and n^(t−1) < (2|S|)^(2t). That is |S| > ½·n^(1/2 − 1/(2t)). Part 2 is the case r = 4 with F = K_{t,t}. Part 3 is the same as a Ramsey number. If G has no K_4 and its number n of vertices satisfies (2k)^(2t) ≤ n^(t−1), then some k vertices of G induce a subgraph with no K_{t,t}.

## What was known before

Problem 166 is already solved. Sam Mattheus and Jacques Verstraëte proved R(4,k) ≫ k³/(log k)⁴ ([arXiv 2306.04007](https://arxiv.org/abs/2306.04007)). This theorem gives nothing new on R(4,k). It is about the largest K_{t,t}-free set that every K_4-free graph on n vertices has. Gishboliner, Janzer and Sudakov ([arXiv 2409.06650](https://arxiv.org/abs/2409.06650), Theorem 1.4) proved the lower bound n^(1/2 − 6/√t), for every graph F of minimum degree t, and asked on page 15 for the correct order of the error in the exponent for K_{t,t}. The upper bound n^(1/2 − 1/(16t−10)) (log n)³ is Theorem 5 of Balogh, Chen and Luo ([arXiv 2406.13780](https://arxiv.org/abs/2406.13780)). With it, the theorem here shows that the error has order 1/t. The lower bound is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos166.BipartiteFree.bipartite_free_subsets : (∀ (r t : ℕ),
    4 ≤ r →
      2 ≤ t →
        ∀ (W : Type w) (F : SimpleGraph W),
          (completeBipartiteGraph (Fin t) (Fin t)).IsContained F →
            (SimpleGraph.completeGraph (Fin (r - 2))).IsContained F →
              ∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V),
                G.CliqueFree r →
                  ∃ S, F.Free (SimpleGraph.induce (↑S) G) ∧ Fintype.card V ^ (t - 1) < (2 * S.card) ^ (2 * t)) ∧
  (∀ (t : ℕ),
      2 ≤ t →
        ∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V),
          G.CliqueFree 4 →
            ∃ S,
              (completeBipartiteGraph (Fin t) (Fin t)).Free (SimpleGraph.induce (↑S) G) ∧
                Fintype.card V ^ (t - 1) < (2 * S.card) ^ (2 * t)) ∧
    ∀ (t k : ℕ),
      2 ≤ t →
        ∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V),
          G.CliqueFree 4 →
            (2 * k) ^ (2 * t) ≤ Fintype.card V ^ (t - 1) →
              ∃ S, S.card = k ∧ (completeBipartiteGraph (Fin t) (Fin t)).Free (SimpleGraph.induce (↑S) G)
```

To read it:

- `A.IsContained B` says that A is a subgraph of B, induced or not. `F.Free H` says that F is not a subgraph of H, induced or not. `G.induce S` is the subgraph of G induced by S.
- `G.CliqueFree r` says that G has no complete subgraph on r vertices.
- The bound is written in natural numbers. The subtractions t − 1 and r − 2 are never cut at 0, because t ≥ 2 and r ≥ 4.
- In part 3 the graph may have no vertices. Then the condition forces k = 0 and the empty set works.

## How the proof goes

Let a be the size of a largest set that induces an F-free graph, and suppose (2a)^(2t) ≤ n^(t−1). The common neighbours of an edge are at most a (`edge_small`), and so is every independent set (`indep_small`), so degrees are at most a(a+1) (`degree_bound`). A tuple of vertices is rich if it has at least 2a common neighbours. Rich tuples are few, because their common neighbourhood contains many edges (`rich_count`). In a copy of K_{t,t} with two poor sides, one cuts a side at its first poor prefix (`first_poor`), and this bounds the number of such copies (`poor_count`). A random set of 2a vertices contains on average fewer than a rich t-tuples and poor copies (`average_count`, `final_arith`). Deleting one vertex from each leaves more than a vertices and no copy of F (`exists_large`), a contradiction.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The lower bound for R(4,k) of Problem 166, which is the theorem of Mattheus and Verstraëte.
- The upper bound n^(1/2 − 1/(16t−10)) (log n)³ of Balogh, Chen and Luo, which with this theorem gives the order 1/t.
- Theorem B of the submission, the bound ½·n^(1/2 − 4/t) for every graph F of minimum degree at least t that contains K_{r−2}, for large n. It is proved only in the text.

## Credits

- The question is of Lior Gishboliner, Oliver Janzer and Benny Sudakov. Also theirs are the bound for the common neighbours of an edge, the count of sets with many common neighbours through an edge, and the random set with deletion (Lemma 2.2 and Theorem 2.3). See https://arxiv.org/abs/2409.06650
- Dhruv Mubayi and Jacques Verstraëte asked first whether the exponent for K_{t,t} tends to 1/2 (Problem 3). See https://arxiv.org/abs/2407.03121

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos166.BipartiteFree.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos166.BipartiteFree.bipartite_free_subsets
#print axioms Erdos166.BipartiteFree.bipartite_free_subsets
```

This is the SHA-256 of the file that was checked.

```
7abc221faae0e361f7457dc547333cbe230a41e95a4ae1a33698879a57d6930f  Main.lean
```
