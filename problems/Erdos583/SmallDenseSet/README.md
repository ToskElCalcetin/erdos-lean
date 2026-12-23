# Erdős problem 583, SmallDenseSet

**If every vertex has (1/2 + δ)|A| neighbours in a set A with |A| ≥ C(n log n)^(5/6), then p(G) ≤ ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges.**

[All results](../../../README.md), [everything on problem 583](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 583? | No, a part of it |
| What it takes for granted | [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219) |
| Theorem in Lean | `Erdos583.SmallDenseSet.half_of_small_set` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 374 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a graph with n ≥ 2 vertices. A path here has at least one edge and visits no vertex twice. The number p(G) is the smallest number of paths such that every edge of G is in exactly one of them. We write ⌊n/2⌋ for n/2 rounded down, and log is the natural logarithm. For every real number δ > 0 there is a number C > 0 that works for all graphs. Suppose that A is a set of at least C(n log n)^(5/6) vertices of G, and that every vertex of G, also those in A, has at least (1/2 + δ)|A| neighbours in A. Then p(G) ≤ ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges. Nothing else is asked of G. When n is very large, A can be a small part of the vertices. A graph with more edges can never split into ⌊n/2⌋ paths, because a path has at most n − 1 edges. If n is even, no graph has more edges than that. If n is odd, the graphs with more edges are the complete graph and the complete graph with fewer than (n − 1)/2 edges removed. The proof takes a theorem of Kühn and Osthus from 2013 for granted, as the hypothesis `KuhnOsthus`. The statement says that some C exists for each δ, and gives no value.

## What was known before

[Bonamy and Perrett](https://arxiv.org/abs/1609.06257) asked whether every connected graph with n vertices splits into at most ⌊n/2⌋ paths, unless it is an odd semi-clique, which is a complete graph with n odd from which fewer than (n − 1)/2 edges were removed. This theorem says yes for the graphs that it covers. The case in which A is the set of all vertices is not new. For large n it follows from [Peng and Wu](https://zenodo.org/records/25027084) and from [Williams](https://zenodo.org/records/25265880), except for some graphs with n odd, which are in our result [FewLowDegreeVertices](https://github.com/ToskElCalcetin/erdos-lean/blob/a32a35144c1dc1d7ae28945ac8e624fb43cfbfbe/problems/Erdos583/FewLowDegreeVertices/Main.lean). Those texts ask for a minimum degree that is a fixed part of n. Here the minimum degree can be a vanishing part of n. [Wu and Peng](https://zenodo.org/records/25040529) cover graphs made of a few robust parts, and also any graph on a vertices joined to b > a more vertices that have no edges among them, where b must be at least a + 2 if it is odd. Some of those graphs are covered here too. Theorems of Lovász, Pyber and Fan, which we read in Bonamy and Perrett, cover graphs in which the vertices of even degree form a simple enough graph. [Girão, Granet, Kühn and Osthus](https://arxiv.org/abs/1911.05501) use a little more than n/2 paths when every vertex has at least a fixed part of n neighbours. Our result [SublinearUniversalVertices](https://github.com/ToskElCalcetin/erdos-lean/blob/c4a9e70672cb6716afbbf2c549fe771beb7e4e0f/problems/Erdos583/SublinearUniversalVertices/Main.lean) needs only C(n log n)^(2/3) vertices, but they must be joined to all the others. Neither of the two theorems contains the other. The texts on Zenodo are preprints. As far as we could find, no earlier result covers a set A that is a vanishing part of the vertices and that every vertex sees only in part.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos583.SmallDenseSet.half_of_small_set : Erdos583.SmallDenseSet.KuhnOsthus →
  ∀ (δ : ℝ),
    0 < δ →
      ∃ C,
        0 < C ∧
          ∀ (V : Type) [inst : Fintype V] (G : SimpleGraph V) (A : Finset V),
            2 ≤ Fintype.card V →
              C * (↑(Fintype.card V) * Real.log ↑(Fintype.card V)) ^ (5 / 6) ≤ ↑A.card →
                (∀ (v : V), (1 / 2 + δ) * ↑A.card ≤ ↑{u ∈ A | G.Adj v u}.card) →
                  (Erdos583.SmallDenseSet.p G ≤ Fintype.card V / 2 ↔
                    G.edgeFinset.card ≤ Fintype.card V / 2 * (Fintype.card V - 1))
```

To read it:

- `Fintype.card V` is n, the number of vertices. The condition `2 ≤ Fintype.card V` is n ≥ 2.
- `A.card` is |A|, and `{u ∈ A | G.Adj v u}.card` is the number of neighbours of v in A.
- `G.edgeFinset.card` is the number of edges of G.
- In `^ (5 / 6)` and in `1 / 2 + δ` the divisions are between real numbers, so `5 / 6` is five sixths and `1 / 2` is one half. δ and C are real numbers too.
- `Real.log` is the natural logarithm. For n ≥ 2 it is positive.
- `Fintype.card V / 2` is a division of natural numbers, which rounds down. It is ⌊n/2⌋.
- `Fintype.card V - 1` is a subtraction of natural numbers. It is the usual n − 1 because n ≥ 2.
- C is chosen after δ and before the graph. If δ ≥ 1/2, no set A satisfies the condition, because A is not empty and a vertex of A has at most |A| − 1 neighbours in A. The theorem is then empty.
- The part before the first arrow, `Erdos583.SmallDenseSet.KuhnOsthus`, is the hypothesis. It is a theorem of Kühn and Osthus, written out in the file.
- `↑` turns a natural number into a real number.

The statement uses these definitions from the file. `Erdos583.SmallDenseSet.KuhnOsthus` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos583.SmallDenseSet.p`. `p G` is p(G), the smallest k for which `Splits G k` holds. Such a k always exists for a finite graph, because each edge alone is a path. The lemma `p_le` in the file proves that p(G) ≤ k holds exactly when G splits into j paths for some j ≤ k. It is the same definition as in the result SublinearUniversalVertices.
- `Erdos583.SmallDenseSet.Splits`. It is used in `p`. `Splits G k` says that there are k walks in G such that each one repeats no vertex and has at least one edge, and every edge of G is in exactly one of them. It is the same definition as in the result SublinearUniversalVertices.
- `Erdos583.SmallDenseSet.RobustOut`. It is used only in the hypothesis `KuhnOsthus`. `RobustOut D ν τ` says that the directed graph D on n vertices is a robust (ν, τ)-outexpander. For every set X of vertices with τn ≤ |X| ≤ (1 − τ)n, at least |X| + νn vertices v have at least νn arcs from X to v.

## How the proof goes

Many lemmas have names in Spanish. The lemma `ends` decides how many paths end at each vertex, at most 3, with 2⌊n/2⌋ ends in total. This can fail only if n is odd and at least as many vertices are joined to all the others as miss two or more of them, and then the lemma `main` gives the ⌊n/2⌋ paths directly. The lemma `elige` picks a small random part T of A such that every vertex still sees more than half of T. A few of the paths are kept for the end, and `tramo` builds their parts outside T. They pass through every vertex outside T that has to be on almost all paths. The lemma `medio` builds all the other paths. It puts the edges into groups, and in each group every vertex gets a random level. An edge may go into a group only if its two ends have neighbouring levels there. The lemma `niveles` finds levels for which 16 conditions on counts hold at once, with a bound of Chernoff that the file proves. Then `tokens` deals the ends to the groups, `papeles` shares out the edges inside T, `pesosS` shares out the edges between T and the rest with weights that a theorem of Birkhoff turns into a choice, and `cargas` bounds how many edges each vertex of T gets. In each group `cierre` splits what is there into families of paths, one family for each colour, and joins each family into one path through the vertices of T that have level 0 there. So every edge outside T is used, and what is left inside T is a graph where every vertex has almost the same degree. The lemma `cola` directs its edges so that it becomes a robust outexpander, and the theorem of Kühn and Osthus splits it into Hamilton cycles. They become paths through all of T, and `pegado` joins them to the parts that `tramo` built. The lemma `numeros` chooses all the sizes. The submission goes another way in some steps. It uses theorems of Dirac, Ore and Ghouila-Houri, and it deals the ends to the groups before the levels are chosen. The file uses Hall's theorem and direct arguments there.

## What it takes for granted

- `Erdos583.SmallDenseSet.KuhnOsthus`. This is Theorem 1.2 of Kühn and Osthus. For every α > 0 there is τ > 0 such that for every ν with 0 < ν ≤ τ there is a number n₀ with the following property. Let D be a directed graph on n ≥ n₀ vertices without loops, in which every vertex has exactly r arcs out and exactly r arcs in, with r ≥ αn. Two vertices may be joined by an arc in each direction. If D is a robust (ν, τ)-outexpander, which `RobustOut` defines, then the arcs of D split into r Hamilton cycles, which are directed cycles through all the vertices. In Lean each cycle is a permutation σ i of the vertices that is one single cycle and moves every vertex, and every arc from u to v belongs to exactly one i with σ i u = v. We read the statement and the definition in the arXiv version, with the same order of the quantifiers, and did not read the proof. This is a theorem of [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219). It was published in Hamilton decompositions of regular expanders: a proof of Kelly's conjecture for large tournaments, Advances in Mathematics 237 (2013), pages 62 to 146. It is not proved here.

## What is not proved here

- The theorem of Kühn and Osthus. It is a hypothesis here.
- The question for all connected graphs, which is Gallai's conjecture. The theorem says nothing about a graph without such a set A.
- A value for C. The proof fixes C only through constants that are not computed, and one of them comes from the theorem of Kühn and Osthus. So the file does not say from which n on there are graphs that satisfy the condition.
- The words "odd semi-clique". The submission says that p(G) ≤ ⌊n/2⌋ if and only if G is not an odd semi-clique, which is a complete graph with an odd number n of vertices from which fewer than (n − 1)/2 edges, possibly none, were removed. In Lean this is the bound on the number of edges. That the two mean the same is a short count, and the count is not in Lean.
- The remark that these graphs are connected, so that the problem is about them too. Any two vertices have a common neighbour in A, because each one sees more than half of A. The theorem in Lean does not mention it.
- The proof of the submission line by line. The file proves the same statement, but some steps go another way. The field on the proof says which.

## Credits

- The theorem in the hypothesis `KuhnOsthus` is of Kühn and Osthus. See https://arxiv.org/abs/1202.6219
- The question whether ⌊n/2⌋ paths are enough for every connected graph that is not an odd semi-clique is Question 1.1 of Bonamy and Perrett. See https://arxiv.org/abs/1609.06257
- Colouring the vertices at random with colours in a row, and joining matchings between neighbouring colours into paths, is in Alon, Teague and Wormald. The random levels of this proof come from there. See https://web.math.princeton.edu/~nalon/PDFS/arb3.pdf
- Random groups of edges, a random part of the graph kept for the end, a regular rest that is split with the theorem of Kühn and Osthus, and the choice of the ends when n is even are in Peng and Wu. See https://zenodo.org/records/25027084
- The idea behind the lemma `main` for odd n, which extends a colouring of the edges of a part of the graph to paths through all the vertices, goes back to Hilton (1984). We did not open that paper and read about it in Bahmanian and Rodger. See https://arxiv.org/abs/1710.03844
- The way in which the lemma `main` handles odd n is close to an output of the model gpt-6-astra, which uses the same count for a complete graph with exactly (n − 1)/2 edges removed that touch at most (n + 1)/2 vertices. See https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks_arxiv_astra/1609.06257__00/output.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos583.SmallDenseSet.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos583.SmallDenseSet.half_of_small_set
#print axioms Erdos583.SmallDenseSet.half_of_small_set
```

This is the SHA-256 of the file that was checked.

```
a35cb5108d81ca761f09ac0413a5af70b8b3e879f12170a67dd6440e9d7a3dc8  Main.lean
```
