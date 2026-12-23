# Erdős problem 583, SublinearUniversalVertices

**A graph with at least C(n log n)^(2/3) vertices joined to all the others splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges.**

[All results](../../../README.md), [everything on problem 583](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 583? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos583.universal_vertices` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 1168 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a graph with n vertices. A path here has at least one edge and visits no vertex twice. The number p(G) is the smallest number of paths such that every edge of G is in exactly one of them. A vertex is universal if it is joined to every other vertex of G. We write ⌊n/2⌋ for n/2 rounded down, and log is the natural logarithm. There is a number C > 0 that works for all graphs. If at least C(n log n)^(2/3) vertices of G are universal, then p(G) ≤ ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges. Nothing is asked of the other vertices. When n is very large, the number of universal vertices that the theorem needs is a small part of n. A graph with more edges can never split into ⌊n/2⌋ paths, because a path has at most n − 1 edges. If n is even, no graph has more edges than that. If n is odd, the graphs with more edges are the complete graph and the complete graph with fewer than (n − 1)/2 edges removed. The statement in Lean says that some C exists, and the proof in the file uses C = 10^6, which is 1000000. With that C, a graph with two or more vertices can have enough universal vertices only if n is above 2.4·10^21. The text of the submission proves the theorem on paper with C = 20000.

## What was known before

[Bonamy and Perrett](https://arxiv.org/abs/1609.06257) asked whether every connected graph with n vertices splits into at most ⌊n/2⌋ paths, unless it is an odd semi-clique, which is a complete graph with n odd from which fewer than (n − 1)/2 edges were removed. This theorem says yes for the graphs that it covers. Parts of it were known. If n is even and large and at least (1/2 + δ)n vertices are universal, for a fixed δ > 0, it is in [Peng and Wu](https://zenodo.org/records/25027084). [Wu and Peng](https://zenodo.org/records/25040529) cover any graph on a vertices joined to b > a more vertices that have no edges among them, where b must be at least a + 2 if it is odd. [Javadi and Miralaei](https://arxiv.org/abs/2403.17290) cover every graph with n odd that misses exactly (n − 1)/2 edges. Theorems of Lovász, Pyber and Fan, which we read in Bonamy and Perrett, cover graphs in which the vertices of even degree form a simple enough graph, and for even n some of those have many universal vertices. Other results come close with a weaker conclusion. [Another text of Wu and Peng](https://zenodo.org/records/24990964) splits a large graph with one universal vertex into at most n/2, rounded up, sets of disjoint paths, and each set may have many paths. [Girão, Granet, Kühn and Osthus](https://arxiv.org/abs/1911.05501) use a little more than n/2 paths when every vertex has at least a fixed part of n neighbours. The three texts on Zenodo are preprints. As far as we could find, no earlier result allows the number of universal vertices to be a vanishing part of n and the other vertices to be arbitrary.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos583.universal_vertices : ∃ C,
  0 < C ∧
    ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V),
      C * (↑(Fintype.card V) * Real.log ↑(Fintype.card V)) ^ (2 / 3) ≤ ↑{v | G.degree v + 1 = Fintype.card V}.card →
        (Erdos583.p G ≤ Fintype.card V / 2 ↔ G.edgeFinset.card ≤ Fintype.card V / 2 * (Fintype.card V - 1))
```

To read it:

- `Fintype.card V` is n, the number of vertices. `G.degree v` is the number of neighbours of v.
- `{v | G.degree v + 1 = Fintype.card V}.card` is the number of vertices with n − 1 neighbours, which are the universal vertices.
- `G.edgeFinset.card` is the number of edges of G.
- In `^ (2 / 3)` the number `2 / 3` is a real number, two thirds. C is a real number too.
- `Real.log` is the natural logarithm. Mathlib gives it the value 0 at 0, so for n = 0 and n = 1 the condition holds for every graph, and there both sides of the last line are true.
- `Fintype.card V / 2` is a division of natural numbers, which rounds down. It is ⌊n/2⌋.
- `Fintype.card V - 1` is a subtraction of natural numbers. It would give 0 for a graph with no vertices.
- `↑` turns a natural number into a real number.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos583.p`. `p G` is p(G), the smallest k for which `Splits G k` holds. Such a k always exists for a finite graph, because each edge alone is a path. The lemma `p_le` in the file proves that p(G) ≤ k holds exactly when G splits into j paths for some j ≤ k. It is the same definition as in the result FewLowDegreeVertices.
- `Erdos583.Splits`. It is used in `p`. `Splits G k` says that there are k walks in G such that each one repeats no vertex and has at least one edge, and every edge of G is in exactly one of them. It is the same definition as in the result FewLowDegreeVertices.

## How the proof goes

The proof first decides how many paths end at each vertex. The lemma `ends` finds at most 3 ends for each vertex, with 2⌊n/2⌋ ends in total. This can fail only if n is odd and at least as many vertices are universal as miss two or more of the others. In that case the lemma `main` gives the ⌊n/2⌋ paths directly, for every odd n. It adds the vertices one at a time to a family of pieces of paths, and each time it uses Hall's theorem to choose which pieces to join (`choice`, `step`, `detach`). With the ends chosen, some of the universal vertices are set aside, about 2000(n log n)^(2/3) of them. The edges among all the other vertices are put into groups at random. In each group every vertex gets a random layer, and an edge may go into a group only if its two ends are in neighbouring layers there. The lemma `stage1` chooses the layers, `stage2` chooses a group for each edge, and `sorteo` joins the two. The file proves the bound of Chernoff that they need (`chernoff`). It shows that, for some choice, no vertex gets many more edges than its fair share in any group, either to the layer above or to the layer below. Then `groups` decides how many paths each group will give, and `pack` cuts the edges of each group into that many families of paths. It uses a theorem of Kőnig, which the file proves from Hall's theorem (`perms`). Going from layer to layer always upwards, one never comes back to the same vertex, so what comes out are paths and not cycles (`chains`). Last, `detach` adds the universal vertices that were set aside, one at a time, and they join each family into one path. The lemma `big` chooses the sizes, and there the constant 10^6 appears. The submission adds the universal vertices in another way, with a theorem of Bahmanian and Rodger. The file does not need that theorem.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question for all connected graphs, which is Gallai's conjecture. The theorem says nothing about graphs with fewer universal vertices.
- The constant C = 20000 of the submission. It is proved there on paper, and the file proves the theorem with C = 10^6. So the remark in the submission that its theorem says something only from about n = 1.09·10^16 on is not about the constant in the file.
- Small graphs. With the constant of the file, the theorem says nothing about a graph with at least 2 and at most 2.4·10^21 vertices.
- The words "odd semi-clique". The submission says that p(G) ≤ ⌊n/2⌋ unless G is an odd semi-clique, which is a complete graph with an odd number n of vertices from which fewer than (n − 1)/2 edges, possibly none, were removed. In Lean this is the bound on the number of edges. That the two mean the same is a short count, and the count is not in Lean.
- The remark that a graph with a universal vertex is connected, so that the problem is about these graphs too. The theorem in Lean does not mention it.

## Credits

- The question whether ⌊n/2⌋ paths are enough for every connected graph that is not an odd semi-clique is Question 1.1 of Bonamy and Perrett. See https://arxiv.org/abs/1609.06257
- The method of the proof, which starts from a colouring of the edges of a part of the graph and extends it to paths through all the vertices, goes back to Hilton (1984). We did not open that paper and read about it in Bahmanian and Rodger. See https://arxiv.org/abs/1710.03844
- The relation between the degree of a vertex, the paths that end at it and the paths that skip it is in Peng and Wu, and so is the choice of the ends when n is even. They also put the edges into groups at random, with a bounded number of groups and for graphs that expand well. See https://zenodo.org/records/25027084
- The way in which the lemma `main` handles odd n is close to an output of the model gpt-6-astra, which uses the same count for a complete graph with exactly (n − 1)/2 edges removed that touch at most (n + 1)/2 vertices. See https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks_arxiv_astra/1609.06257__00/output.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos583.SublinearUniversalVertices.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos583.universal_vertices
#print axioms Erdos583.universal_vertices
```

This is the SHA-256 of the file that was checked.

```
0a3e76bdae831c6aaa175d372ef2d4b08ce574df5ff5f79a08e7e4c6891ed48a  Main.lean
```
