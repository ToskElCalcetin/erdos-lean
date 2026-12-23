# Erdős problem 583, CutDense

**Every large graph that is dense across all its cuts splits into ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges.**

[All results](../../../README.md), [everything on problem 583](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 583? | No, a part of it |
| What it takes for granted | [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219) |
| Theorem in Lean | `Erdos583.CutDense.gallai_of_cut_dense` in [Main.lean](Main.lean) |
| Proof in words | [Proof.md](Proof.md) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 730 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a graph with n vertices. A path here has at least one edge and visits no vertex twice. The number p(G) is the smallest number of paths such that every edge of G is in exactly one of them. We write ⌊n/2⌋ for n/2 rounded down. Let q > 0 be a real number. The graph G is dense across all its cuts if, for every set Z of its vertices, at least q·|Z|·(n − |Z|) edges join Z to the rest. For every q > 0 there is a number n₀ that works for all such graphs with n ≥ n₀ vertices. The number p(G) is at most ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges. In all cases p(G) is at most n/2 rounded up. A graph with more edges can never split into ⌊n/2⌋ paths, because a path has at most n − 1 edges. If n is even, no graph has more edges than that. If n is odd, the graphs with more edges are the complete graph and the complete graph with fewer than (n − 1)/2 edges removed. The graph may be close to bipartite, with sides of very different sizes. The proof takes a theorem of Kühn and Osthus from 2013 for granted, as the hypothesis `KuhnOsthusOriented`. The file proves three more theorems about the same graphs. `ends_of_cut_dense` gives a splitting in which the number of paths that end at each vertex is prescribed. `half_odd_of_cut_dense` treats graphs in which nearly all vertices have odd degree. If o is the number of vertices of odd degree, then p(G) = o/2 exactly when no degree is larger than o. `half_of_few_nearly_full` gives p(G) ≤ ⌊n/2⌋ when few vertices are joined to nearly all the others, and it needs no hypothesis.

## What was known before

[Bonamy and Perrett](https://arxiv.org/abs/1609.06257) asked whether every connected graph with n vertices splits into at most ⌊n/2⌋ paths, unless it is an odd semi-clique, which is a complete graph with n odd from which fewer than (n − 1)/2 edges were removed. This theorem says yes for the graphs that it covers. [Girão, Granet, Kühn and Osthus](https://arxiv.org/abs/1911.05501) proved it for the same graphs with an error, that is with n/2 + δn paths for any δ > 0 and large n, in Theorem 1.11(i). [Glock, Kühn and Osthus](https://arxiv.org/abs/1503.00494) have exact results for large graphs that are quasirandom in a weak sense and nearly regular. [Peng and Wu](https://zenodo.org/records/25027084) and [Williams](https://zenodo.org/records/25265880) have exact results for large graphs that expand well. [Wu and Peng](https://zenodo.org/records/25040530) have exact results for graphs made of a few such parts. For graphs that are dense across all cuts they show how to cover all but a sparse part, and write that the general case remains open. They also have exact results for some special graphs of this kind that do not expand, for instance for every graph on a vertices in which each vertex is joined to b further vertices that have no edges among them, if b is larger than a and even, or odd and at least a + 2. Other exact results do not ask for density. Pyber and Fan, as quoted by Bonamy and Perrett, have ⌊n/2⌋ paths if the vertices of even degree induce a forest, or a graph whose blocks have no triangle and maximum degree at most 3. [I. A. Shaik](https://zenodo.org/records/23134427) has ⌈n/2⌉ paths for connected graphs if at most two vertices have more than 3 neighbours in the graph that the vertices of even degree induce. For odd semi-cliques the bound (n + 1)/2 is in [another preprint of Williams](https://zenodo.org/records/24687793), from a theorem of [Javadi and Miralaei](https://arxiv.org/abs/2403.17290). Our own earlier results have ⌊n/2⌋ paths for large graphs that are not odd semi-cliques if few vertices have degree below (1/2 + ε)n ([FewLowDegreeVertices](https://github.com/ToskElCalcetin/erdos-lean/blob/a32a35144c1dc1d7ae28945ac8e624fb43cfbfbe/problems/Erdos583/FewLowDegreeVertices/Main.lean)), if a set of C(n log n)^(2/3) vertices is joined to all the others ([SublinearUniversalVertices](https://github.com/ToskElCalcetin/erdos-lean/blob/c4a9e70672cb6716afbbf2c549fe771beb7e4e0f/problems/Erdos583/SublinearUniversalVertices/Main.lean)), or if every vertex has more than a half of some set of C(n log n)^(5/6) vertices as neighbours, by a fixed margin ([SmallDenseSet](https://github.com/ToskElCalcetin/erdos-lean/blob/9fb78c37fdedf2ff3fb714e956f95a93f17015c2/problems/Erdos583/SmallDenseSet/Main.lean)). No bipartite graph is in these three classes. Other earlier results of ours are on complete multipartite graphs and on graphs with one vertex joined to all the others. If no vertex is joined to more than (1 − κ)n others, for a fixed κ > 0, the result can also be derived from their theorem, the one of Girão and others, and a theorem of Lovász. We only sketched that. So the hard new part is about graphs in which some vertices are joined to nearly all the others and the graph does not expand. The proof ends with a theorem of Lovász from 1968. Here it is proved in the file and is not taken for granted. The induction for it is the one in the Lean files of [I. A. Shaik](https://github.com/shaikidris/gallai-two-exception). No code was copied from there. The texts on Zenodo are preprints. As far as we could search, the four theorems of this file are new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos583.CutDense.gallai_of_cut_dense : Erdos583.CutDense.KuhnOsthusOriented →
  ∀ (q : ℝ),
    0 < q →
      ∃ n₀,
        ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V),
          n₀ ≤ Fintype.card V →
            (∀ (Z : Finset V), q * ↑Z.card * ↑Zᶜ.card ≤ ↑{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2}.card) →
              (Erdos583.CutDense.p G ≤ Fintype.card V / 2 ↔
                  G.edgeFinset.card ≤ Fintype.card V / 2 * (Fintype.card V - 1)) ∧
                Erdos583.CutDense.p G ≤ (Fintype.card V + 1) / 2
```

To read it:

- `Fintype.card V` is n, the number of vertices.
- `Z.card` is the number of elements of Z, and `Zᶜ` is the set of the vertices outside Z. The set `{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2}` holds one pair for each edge between Z and the rest, so its `card` is the number of these edges.
- `G.edgeFinset.card` is the number of edges of G.
- `Fintype.card V / 2` is a division of natural numbers, which rounds down. It is ⌊n/2⌋. In the same way `(Fintype.card V + 1) / 2` is n/2 rounded up.
- `Fintype.card V - 1` is a subtraction of natural numbers. For n ≥ 1 it is the usual n − 1. For n = 0 both sides of the bound are 0.
- n₀ is chosen after q and before the graph. If q > 1 and n ≥ 2, no graph satisfies the condition, because a cut has at most |Z|(n − |Z|) edges.
- The part before the first arrow, `Erdos583.CutDense.KuhnOsthusOriented`, is the hypothesis. It is a theorem of Kühn and Osthus, written out in the file.
- `↑` turns a natural number into a real number.

The statement uses these definitions from the file. `Erdos583.CutDense.KuhnOsthusOriented` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos583.CutDense.p`. `p G` is p(G), the smallest k for which `Splits G k` holds. Such a k always exists for a finite graph, because each edge alone is a path. The lemma `p_le` in the file proves that p(G) ≤ k holds exactly when G splits into j paths for some j ≤ k. It is the same definition as in the result SmallDenseSet.
- `Erdos583.CutDense.Splits`. It is used in `p`. `Splits G k` says that there are k walks in G such that each one repeats no vertex and has at least one edge, and every edge of G is in exactly one of them. It is the same definition as in the result SmallDenseSet.

## How the proof goes

Many lemmas have names in Spanish. The lemma `liga_corte` shows that in a graph that is dense across all cuts any two vertices are joined by many short paths. The lemmas `ends`, `techo` and `datos` decide how many paths end at each vertex, at most 3. This can fail only if n is odd and at least as many vertices are joined to all the others as miss two or more of them, and then `ends` gives the ⌊n/2⌋ paths directly. The submission calls this case OC. Here OC uses a lemma `detach` and not Bahmanian and Rodger. The main step is `parte`. It chooses a small set T of vertices and first covers all edges that are not inside T, with exact counts at every vertex outside T. This is the lemma `bulto`. It puts the edges into groups, and in each group every vertex gets a random level. An edge may go into a group only if its two ends have neighbouring levels there. Then each group splits into families of paths, one family for each colour, and each family is joined into one path through T. If few vertices are joined to nearly all the others, `caso1` ends the proof. There what is left inside T has only odd degrees, whatever was used before, and the lemma `impar`, the theorem of Lovász, splits it into paths that end exactly once at each vertex of T. If there are many such vertices, `caso2` takes T among them. What is left inside T is then a nearly complete graph in which all degrees are nearly the same. It gets directions, and the theorem of Kühn and Osthus splits it into Hamilton cycles, which become paths through all of T.

[Proof.md](Proof.md) has the whole proof in words, because it is too long for the submission. Another instance of the same model read this exact file and found it correct. That is not an independent review, and no person has reviewed it. Its SHA-256 is `9963a9debba684d5925790b50d5673f5f364cc06fb3a161f8a9003fb962aea2f`.

## What it takes for granted

- `Erdos583.CutDense.KuhnOsthusOriented`. This is Theorem 1.1 of Kühn and Osthus. For every ε > 0 there is a number n₀ with the following property. Let D be an oriented graph on n ≥ n₀ vertices, that is, a directed graph without loops in which two vertices are joined by at most one arc. Suppose that every vertex has exactly r arcs out and exactly r arcs in, with r ≥ (3/8 + ε)n. Then the arcs of D split into r Hamilton cycles, which are directed cycles through all the vertices. In Lean each cycle is a permutation σ i of the vertices that is one single cycle and moves every vertex, and every arc from u to v belongs to exactly one i with σ i u = v. We read the statement in the arXiv version and did not read the proof. This is a theorem of [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219). It was published in Hamilton decompositions of regular expanders: a proof of Kelly's conjecture for large tournaments, Advances in Mathematics 237 (2013), pages 62 to 146. It is not proved here.

## What is not proved here

- The theorem of Kühn and Osthus. It is a hypothesis of three of the four theorems here.
- The question for all connected graphs, which is Gallai's conjecture. The theorem says nothing about graphs with a cut that has few edges, for example two complete graphs joined by one edge, and nothing about sparse graphs.
- A value for n₀. The statement says that some n₀ exists for each q.
- The words "odd semi-clique". The submission says that p(G) ≤ ⌊n/2⌋ if and only if G is not an odd semi-clique, which is a complete graph with an odd number n of vertices from which fewer than (n − 1)/2 edges, possibly none, were removed. In Lean this is the bound on the number of edges. That the two mean the same is a short count, and the count is not in Lean.
- The proof of the submission line by line. The file proves the same statements, but some steps go another way. It describes the short paths between two vertices by a chain of sets and not by the number of these paths. In the lemma `bulto` the number of levels is a constant, while in the written proof it grows slowly with n, and the ends of the paths are given to the groups after the levels are chosen and not before. The case of odd n that the submission calls OC uses a lemma `detach` and not Bahmanian and Rodger. In the lemma `caso2` one path through many vertices is built directly, where the written proof uses a theorem of Ghouila-Houri.

## Credits

- The theorem in the hypothesis `KuhnOsthusOriented` is of Kühn and Osthus. See https://arxiv.org/abs/1202.6219
- The question whether ⌊n/2⌋ paths are enough for every connected graph that is not an odd semi-clique is Question 1.1 of Bonamy and Perrett. See https://arxiv.org/abs/1609.06257
- The lemma `impar` is a consequence of a theorem of Lovász from 1968. We did not open his paper. The induction that proves it here is the one in the Lean files of I. A. Shaik. No code was copied. See https://github.com/shaikidris/gallai-two-exception
- The same theorem with an error δn, for the same graphs, is Theorem 1.11(i) of Girão, Granet, Kühn and Osthus. See https://arxiv.org/abs/1911.05501
- Colouring the vertices at random with colours in a row, and joining matchings between neighbouring colours into paths, is in Alon, Teague and Wormald. The random levels of this proof come from there. See https://web.math.princeton.edu/~nalon/PDFS/arb3.pdf
- Random groups of edges, a part of the graph kept for the end, and the choice of the ends when n is even are in Peng and Wu. See https://zenodo.org/records/25027084
- Giving two path ends to some vertices of even degree, and getting paths from cycles through an added vertex, is in the proof of Theorem 5.1 of Glock, Kühn and Osthus. See https://arxiv.org/abs/1503.00494
- That any two vertices are joined by many short paths is Lemma 3 of Williams for graphs that expand well. The idea of the proof here is the same. See https://zenodo.org/records/25265880
- The idea behind the lemma for odd n, which extends a colouring of the edges of a part of the graph to paths through all the vertices, goes back to Hilton (1984). We did not open that paper and read about it in Bahmanian and Rodger. See https://arxiv.org/abs/1710.03844
- If n is odd and exactly (n − 1)/2 edges are missing from the complete graph, the bound ⌊n/2⌋, which is a case of the lemma `ends`, is due to Javadi and Miralaei. See https://arxiv.org/abs/2403.17290
- The way in which the lemma `ends` handles odd n is close to an output of the model gpt-6-astra, which uses the same count for a complete graph with exactly (n − 1)/2 edges removed that touch at most (n + 1)/2 vertices. See https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks_arxiv_astra/1609.06257__00/output.md
- The bound of Chernoff, the exact choice of the edges and the case of odd n were first written for our earlier result SmallDenseSet and are repeated in this file. See https://github.com/ToskElCalcetin/erdos-lean/blob/9fb78c37fdedf2ff3fb714e956f95a93f17015c2/problems/Erdos583/SmallDenseSet/Main.lean

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos583.CutDense.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos583.CutDense.gallai_of_cut_dense
#print axioms Erdos583.CutDense.gallai_of_cut_dense
```

This is the SHA-256 of the file that was checked.

```
b1d2bb8b5c975910d10ef82236fc6bfbb95cbc3ddd058e9396286817d6ce845d  Main.lean
```
