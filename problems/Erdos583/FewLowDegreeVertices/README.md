# Erdős problem 583, FewLowDegreeVertices

**A large graph with few low-degree vertices, compared with its minimum degree, splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges.**

[All results](../../../README.md), [everything on problem 583](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 583? | No, a part of it |
| What it takes for granted | [Peng and Wu (2026)](https://zenodo.org/records/25027084), not in a journal |
| Theorem in Lean | `Erdos583.few_low` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 135 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a graph with n vertices. A path here has at least one edge and visits no vertex twice. The number p(G) is the smallest number of paths such that every edge of G is in exactly one of them. The minimum degree δ is the smallest number of neighbours of a vertex of G. We write ⌊n/2⌋ for n/2 rounded down. For every ε > 0 there are η > 0 and n₀ that work for all graphs G with n ≥ n₀ vertices. If at most ηδ vertices of G have fewer than (1/2 + ε)n neighbours, then p(G) ≤ ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges. A graph with more edges can never split into ⌊n/2⌋ paths, because a path has at most n − 1 edges. If n is even, no graph has more edges than that. If n is odd, the graphs with more edges are the complete graph and the complete graph with fewer than (n − 1)/2 edges removed. The proof takes one theorem of Peng and Wu for granted, as the hypothesis `PengWu`.

## What was known before

[Bonamy and Perrett](https://arxiv.org/abs/1609.06257) asked whether every connected graph with n vertices splits into at most ⌊n/2⌋ paths, unless it is an odd semi-clique, which is a complete graph with n odd from which fewer than (n − 1)/2 edges were removed. This theorem says yes for the large graphs that it covers. Parts of it were known. If no vertex has degree below (1/2 + ε)n, it is in [Peng and Wu](https://zenodo.org/records/25027084) for even n, and for odd n when no vertex is joined to all the others. If the minimum degree is at least a fixed part of n, [Wu and Peng](https://zenodo.org/records/25040529) cover even n with some low-degree vertices too, and odd n follows at once from the theorem of Peng and Wu when a bounded number of path ends at each vertex is enough. [Javadi and Miralaei](https://arxiv.org/abs/2403.17290) cover every graph with n odd that misses exactly (n − 1)/2 edges. [An output of the model gpt-6-astra](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks_arxiv_astra/1609.06257__00/output.md) covers a complete graph with an even number of vertices plus one more vertex. Theorems of Lovász, Pyber and Fan, which we read in Bonamy and Perrett, cover graphs of any size in which the vertices of even degree form a simple enough graph. As far as we could find, two things are new apart from those cases. One is odd n when some vertices must be ends of many paths. The other is low-degree vertices when the minimum degree is small compared with n, for even and odd n.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos583.few_low : Erdos583.PengWu →
  ∀ (ε : ℝ),
    0 < ε →
      ∃ η,
        0 < η ∧
          ∃ n₀,
            ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V),
              n₀ ≤ Fintype.card V →
                ↑(#{v | ↑(G.degree v) < (1 / 2 + ε) * ↑(Fintype.card V)}) ≤ η * ↑G.minDegree →
                  (Erdos583.p G ≤ Fintype.card V / 2 ↔ #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1))
```

To read it:

- `Fintype.card V` is n, the number of vertices. `G.degree v` is the number of neighbours of v, and `G.minDegree` is δ.
- `#` in front of a set is its number of elements, so `#G.edgeFinset` is the number of edges of G.
- In `(1 / 2 + ε)` the number `1 / 2` is a real number, one half.
- `Fintype.card V / 2` is a division of natural numbers, which rounds down. It is ⌊n/2⌋.
- `Fintype.card V - 1` is a subtraction of natural numbers. It would give 0 for a graph with no vertices.
- `↑` turns a natural number into a real number. η is a real number and n₀ is a natural number.
- `Erdos583.PengWu →` at the start means that all the rest is proved from the hypothesis `PengWu`.

The statement uses these definitions from the file. `Erdos583.PengWu` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos583.p`. `p G` is p(G), the smallest k for which `Splits G k` holds. Such a k always exists for a finite graph, because each edge alone is a path. The lemma `p_le` in the file proves that p(G) ≤ k holds exactly when G splits into j paths for some j ≤ k.
- `Erdos583.Splits`. It is used in `p`. `Splits G k` says that there are k walks in G such that each one repeats no vertex and has at least one edge, and every edge of G is in exactly one of them.
- `Erdos583.Robust`. It is used in `PengWu`. `Robust G ν τ` says that G expands well. For every set S with at least τn and at most (1 − τ)n vertices, at least |S| + νn vertices of G have νn or more neighbours in S. Here |S| is the number of vertices in S.

## How the proof goes

The proof first decides how many paths end at each vertex. The lemma `ends` finds at most 3 ends for each vertex, with 2⌊n/2⌋ ends in total. This can fail only if n is odd and at least as many vertices are joined to all the others as miss two or more of them. In that case `many_full` gives the ⌊n/2⌋ paths directly. It holds for every odd n and does not use `PengWu`. It adds the vertices one at a time to a family of pieces of paths, and each time it uses Hall's theorem to choose which pieces to join (`choice`, `step`, `detach`). With the ends chosen, let F be the set of vertices of very low degree. The edges at F are cut into short paths (`items`), these are put into groups (`color`), and each group becomes part of one long path that also passes through every vertex of nearly full degree (`path`, `paths`). This uses up all the edges at F. What is left is a dense graph without F, with the right number of ends at each vertex (`core`). The lemma `expand` shows that it is `Robust`, so `PengWu` splits it into the paths that are still needed (`pw_use`). The theorem `few_low` puts this together and chooses the constants. The submission proves `many_full` in another way, with a theorem of Bahmanian and Rodger. The file does not need that theorem.

## What it takes for granted

- `Erdos583.PengWu`. It says when a dense graph splits into P paths with chosen ends. Take a real number c > 0, a whole number L ≥ 2 and real numbers 0 < ν ≤ τ ≤ c/100. Then there is n₀ that works for all graphs G with n ≥ n₀ vertices in which every vertex has at least cn neighbours and `Robust G ν τ` holds. Take a whole number P ≥ 1 and, for each vertex v, a whole number a(v) from 0 to L. The degree of v and a(v) must be both even or both odd, their sum must be at most 2P, and the numbers a(v) must add up to 2P. Then the edges of G split into exactly P paths, and each vertex v is an end of exactly a(v) of them. The source is a manuscript on Zenodo, version 1.0.0 of 10 December 2026. Another instance of Claude, the AI model that wrote this file, read the whole proof of this theorem and found it correct. That proof uses two published theorems, one of Kühn, Osthus and Treglown and one of Kühn and Osthus. The reader compared their statements and did not read their proofs. No person has checked it for us. This is a theorem of [Peng and Wu (2026)](https://zenodo.org/records/25027084). It is not published in a journal, as far as we could find. It is not proved here.

## What is not proved here

- The theorem of Peng and Wu. It is a hypothesis here.
- The question for all connected graphs, which is Gallai's conjecture. The theorem says nothing about graphs in which many vertices have degree below n/2.
- Small graphs. The file gives no number for n₀, because `PengWu` gives none.
- The words "odd semi-clique". The submission says that p(G) ≤ ⌊n/2⌋ unless G is an odd semi-clique, which is a complete graph with an odd number n of vertices from which fewer than (n − 1)/2 edges, possibly none, were removed. In Lean this is the bound on the number of edges. That the two mean the same is a short count, and the count is not in Lean.
- The remark in the submission that the graphs of the theorem are connected, so that the problem is about them too. The theorem in Lean does not mention it.
- The remark in the submission on why ηδ cannot be replaced by a large multiple of δ without proving much more. It is only in words.

## Credits

- The question whether ⌊n/2⌋ paths are enough for every connected graph that is not an odd semi-clique is Question 1.1 of Bonamy and Perrett. See https://arxiv.org/abs/1609.06257
- The main tool, `PengWu`, is Theorem 1 of Peng and Wu. The result for graphs without low-degree vertices is also theirs when n is even, and when n is odd and no vertex is joined to all the others. See https://zenodo.org/records/25027084
- The method behind `many_full`, which starts from a colouring of the edges of a small part and extends it to paths through all the vertices, goes back to Hilton (1984). We did not open that paper and read about it in Bahmanian and Rodger. See https://arxiv.org/abs/1710.03844

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos583.FewLowDegreeVertices.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos583.few_low
#print axioms Erdos583.few_low
```

This is the SHA-256 of the file that was checked.

```
cfb9725ce99c34cdefdb7fceacd49d7bb500a931bd64a533367f1d45897cf9c0  Main.lean
```
