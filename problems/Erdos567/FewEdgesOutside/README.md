# Erdős problem 567, FewEdgesOutside

**If F has m edges, no isolated vertices, and e edges left after deleting s vertices and an independent set, then r(H₅, F) ≤ C(m + s^{5/2} + e^{5/4}).**

[All results](../../../README.md), [everything on problem 567](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 567? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos567.FewEdgesOutside.few_edges_outside` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 294 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

H₅ is the graph obtained from K₄, the complete graph on four vertices, by placing one new vertex in the middle of one edge. For two graphs H and F, the Ramsey number r(H, F) is the smallest N such that every graph G with N vertices contains a copy of H or its complement contains a copy of F. Copies do not have to be induced. An independent set of F is a set of vertices with no edge between them. The theorem gives one constant C that works for every graph F without isolated vertices, every set S of vertices of F and every independent set I of F. If F has m edges, S has s vertices, and e edges are left after deleting S and I from F, then r(H₅, F) ≤ C(m + s^{5/2} + e^{5/4}), with the right side rounded up. So r(H₅, F) is at most a constant times m whenever s ≤ m^{2/5} and e ≤ m^{4/5}. The proof in the file uses C = 10¹⁶, and we did not try to make it small.

## What was known before

[Bradač, Gishboliner and Sudakov](https://arxiv.org/abs/2202.10388) prove r(H₅, F) = O(m) for every bipartite F, which is the case s = e = 0, and r(H₅, K_n) = O(n^{5/2}). They leave open whether 5/2 can be made smaller, so a smaller exponent of s or of e here would improve their bound. A [note in the repository of 1337isnot1337](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-567-ramsey-subdivision/common-pages.md), not refereed, states O((m/log m)^{5/4}) for every F, which is better than this theorem when e is close to m. A [preprint of Demin](https://doi.org/10.5281/zenodo.25081176) has bounds in terms of the degeneracy of F, which this theorem does not contain. For e = 0 the published arguments combine with little work into C(m + s³), so a linear bound for s ≤ m^{1/3} is not new. For some F with e > 0 the known arguments are also enough, for example when F is the disjoint union of a bipartite graph and a graph with e edges. We found no published bound for r(H₅, F) in terms of s or of e, and as far as we could find the bound for every F is new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos567.FewEdgesOutside.few_edges_outside : ∃ C,
  0 < C ∧
    ∀ (n : ℕ) (F : SimpleGraph (Fin n)) (S I : Finset (Fin n)),
      (∀ (v : Fin n), ∃ w, F.Adj v w) →
        F.IsIndepSet ↑I →
          ∀ (N : ℕ),
            C * (↑F.edgeSet.ncard + ↑S.card ^ (5 / 2) + ↑(induce (↑(S ∪ I))ᶜ F).edgeSet.ncard ^ (5 / 4)) ≤ ↑N →
              ∀ (G : SimpleGraph (Fin N)), Erdos567.FewEdgesOutside.H5.IsContained G ∨ F.IsContained Gᶜ
```

To read it:

- `F.edgeSet.ncard` is m, the number of edges of F, and `#S` is s, the number of vertices in S.
- In `(5 / 2 : ℝ)` and `(5 / 4 : ℝ)` the division is one of real numbers, so the exponents are two and a half and one and a quarter. If S is empty its power is 0, and if no edge is left the other power is 0.
- `F.IsIndepSet ↑I` says that no two vertices of I are joined by an edge of F. S and I may share vertices, and each of them may be empty.
- `F.induce (↑(S ∪ I))ᶜ` is what is left of F after deleting the vertices of S and of I, and `.edgeSet.ncard` is the number of its edges, which is e.
- `H5 ⊑ G` says that G contains a copy of H₅, induced or not. `F ⊑ Gᶜ` says the same for F and the complement of G.
- The Ramsey number is not named in the statement. It says that every graph G with N vertices contains H₅ or has F in its complement, for every natural number N that is at least C(m + s^{5/2} + e^{5/4}). That is the bound on r(H₅, F).
- `Fin n` is the set of numbers from 0 to n − 1. It stands for the vertices of F, and `Fin N` for those of G. Every finite graph can be written this way.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos567.FewEdgesOutside.H5`. The graph H₅ on the vertices 0, 1, 2, 3, 4. It is the cycle 0, 1, 2, 3, 4 with the two extra edges 02 and 13. The vertices 0, 1, 2, 3 form K₄ without the edge 03, and the vertex 4 joins 0 to 3.

## How the proof goes

Let G be a graph without H₅ (`NoH`). Vertices of largest degree are deleted one at a time until half of them are left (`Del`, `exists_del`). The vertices of S come first in a list, followed by the vertices outside S and I by decreasing degree (`exists_lis`). The first vertices of the list get one place each in what is left of G, and the same places serve all steps (`seats`). If the neighbours of a deleted vertex contain few paths with two edges, F is placed in the complement of G directly (`few`). Otherwise each step gives many pairs of vertices with exactly two common neighbours, no pair appears in two steps, and each pair gets the weight 1/D, where D is the largest degree at its step. If a vertex z has many partners with at most two common neighbours, F can also be placed, in one of two ways. The rest of the list goes to neighbours of z and the vertices of I to partners of z (`mode1`), or the other way round (`mode2`). The steps where a vertex z has no good place weigh little (`clsum`, `Glo.bad`), and this is where the two exponents are needed. So the total weight is at most four for each vertex (`up`), which is less than what the steps give (`core`). The file replaces the cube root of the submission by an inequality between a number and its cube, groups the steps by powers of eight and not of two, takes an independent set greedily instead of using Turán's bound, and has other constants.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question for H₅ and every graph F. The theorem gives a linear bound only when deleting at most a constant times m^{2/5} vertices and an independent set leaves at most a constant times m^{4/5} edges.
- The graphs Q₃ and K₃,₃, which the problem also asks about.
- The comparison with earlier bounds, the examples, and the remark that a smaller exponent of s or of e would improve the bound for complete graphs. They are only in words in the submission.
- The value C = 2⁴⁵ that the submission gives. The file proves the theorem with some constant, and the one it uses is larger.

## Credits

- The definition `Erdos567.FewEdgesOutside.H5` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/567.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/567.lean). At most its comments, its spaces and the way some names are shortened. Apart from that the two definitions are the same. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The case s = e = 0, the bound for complete graphs, and most of the tools are due to Bradač, Gishboliner and Sudakov. The tools are the fact that the ends of a path with two edges among the neighbours of a vertex have only two common neighbours, the placement of a bipartite F around a vertex with many partners, and placing the vertices of high degree first. See https://arxiv.org/abs/2202.10388
- Deleting vertices by largest degree and counting each pair once along that order come from a note in the repository of 1337isnot1337. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-567-ramsey-subdivision/common-pages.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos567.FewEdgesOutside.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos567.FewEdgesOutside.few_edges_outside
#print axioms Erdos567.FewEdgesOutside.few_edges_outside
```

This is the SHA-256 of the file that was checked.

```
2771715fbbb7d03d92fd53691c2590cc8d3a73734bb44bf16b4744cd2640afbd  Main.lean
```
