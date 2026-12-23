# Erdős problem 596, PastedCrowns

**For s ≥ 4 and large n, an exact rule says when K_{s,s} with copies of F_n = K_{n,n} minus a perfect matching glued on its edges in S forms a pair with F_n.**

[All results](../../../README.md), [everything on problem 596](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 596? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos596.PastedCrowns.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 457 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a whole number n let F_n be the graph with vertices a_0, …, a_{n−1} and b_0, …, b_{n−1} in which a_i and b_j are joined exactly when i ≠ j. It is K_{n,n} without a perfect matching, and F_4 is the graph of the cube. Take s ≥ 4 and a set S of edges of the complete bipartite graph K_{s,s}. The graph Y(S) is K_{s,s} together with one new copy of F_n for each edge in S. The new copy has that edge and its two ends in common with K_{s,s}, and all its other vertices are new. Problem 596 asks for which graphs G₁ and G₂ two conditions hold. First, for every number R of colours there is a graph without G₁ in which every colouring of the edges with R colours has a copy of G₂ of a single colour. Second, the edges of every graph without G₁, finite or infinite, can be coloured with countably many colours so that no copy of G₂ has a single colour. We call (G₁, G₂) a pair when both hold. The file decides this for G₁ = Y(S) and G₂ = F_n. Call S forced if the edges of S form no cycle and, for at least one of the two sides of K_{s,s}, the number of edges in S is at most 2 more than the number of vertices of that side that lie on an edge of S. The theorem has two parts. If S is not forced, then (Y(S), F_n) is a pair for every n ≥ 4, and the graph in the first condition can even be taken finite. If S is forced, then it is not a pair when n is large. More exactly, there is a number n₀ that depends only on s, and for every forced S and every n ≥ n₀ there is a number R ≥ 1 of colours with this property. Every graph H, finite or infinite, in which every colouring of the edges with R colours has a copy of F_n of a single colour contains Y(S). A copy of a graph inside another one does not have to be induced.

## What was known before

The problem is due to Erdős and Hajnal. The part of the theorem about countably many colours is their result. [Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830) prove that the first condition holds when G₁ is not contained in a graph that is built by gluing copies of G₂ one after another along nothing, a vertex or an edge (Theorem 1.2). For 4 ≤ n < 2s this gives the first part of our theorem, for every S, because K_{s,s} does not fit in one copy of F_n. The [notes of Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/issues/1085) have the same argument. For n ≥ 2s that theorem says nothing about Y(S), because Y(S) is itself inside such a graph. Their Theorem 1.3 says that for cycles and for complete multipartite graphs with equal parts all those glued graphs are unavoidable when the number of colours is large, and their Theorem 1.4 says that this fails for infinitely many other graphs. An [earlier file of ours](https://github.com/ToskElCalcetin/erdos-lean/blob/c4a9e70672cb6716afbbf2c549fe771beb7e4e0f/problems/Erdos596/CrownGraphPairs/Main.lean) proves that two copies of F_n glued along an edge form a pair with F_n for n ≥ 4. What is new, as far as we could find, is the exact rule for all sets S when n is large. For sets S without cycles, the change happens when S has 3 more edges than vertices on each side.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos596.PastedCrowns.main_theorem : ∀ (s : ℕ),
  4 ≤ s →
    (∀ (S : Finset (Fin s × Fin s)),
        ¬Erdos596.PastedCrowns.Forced S →
          ∀ (n : ℕ),
            4 ≤ n →
              Erdos596.PastedCrowns.FiniteHalf (Erdos596.PastedCrowns.Pasted n S) (Erdos596.PastedCrowns.Crown n) ∧
                Erdos596.PastedCrowns.CountableHalf (Erdos596.PastedCrowns.Pasted n S)
                  (Erdos596.PastedCrowns.Crown n)) ∧
      ∃ n₀,
        ∀ (S : Finset (Fin s × Fin s)),
          Erdos596.PastedCrowns.Forced S →
            ∀ (n : ℕ),
              n₀ ≤ n →
                ∃ R,
                  1 ≤ R ∧
                    ∀ (W : Type u) (H : SimpleGraph W),
                      Erdos596.PastedCrowns.Arrows H (Erdos596.PastedCrowns.Crown n) R →
                        (Erdos596.PastedCrowns.Pasted n S).IsContained H
```

To read it:

- `Fin s × Fin s` is the set of the pairs (i, j) of numbers from 0 to s − 1. Such a pair stands for the edge of K_{s,s} between the vertex i of the first side and the vertex j of the second side, so S is a set of edges of K_{s,s}.
- `¬` means not, `∧` means and, `∨` means or.
- The first part of the theorem is about the sets S that are not `Forced`, and the second part, after `∃ n₀`, is about those that are. As n₀ stands before S and n, it depends only on s.
- `A.Free B` says that B contains no copy of A, and `A.IsContained B` says that it contains one. `SimpleGraph.Copy A B` is the type of the copies, that is, the maps that send different vertices to different vertices and edges to edges.
- `S.card` is the number of elements of S. `S.image Prod.fst` is the set of the vertices of the first side that lie on an edge of S, and `S.image Prod.snd` is the same for the second side.
- `H.edgeSet → Fin R` is a colouring of the edges of H with R colours, and `H.edgeSet → ℕ` is one with countably many colours.
- The only condition that stands before the theorem is 4 ≤ s. The empty set S is forced. Then Y(S) is K_{s,s} alone.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos596.PastedCrowns.Crown`. `Crown n` is F_n. `Sum.inl i` is the vertex a_i and `Sum.inr j` is the vertex b_j, and they are joined when i ≠ j.
- `Erdos596.PastedCrowns.Root`. It is used in `Vertex`. `Root x` says that x is a_0 or b_1. These two vertices are joined in F_n, and theirs is the edge along which a copy of F_n is glued.
- `Erdos596.PastedCrowns.Vertex`. `Vertex n s S` is the set of vertices of Y(S). There are the 2s vertices of K_{s,s}, and for each edge in S the vertices of a copy of F_n other than a_0 and b_1. For s = 4, n = 4 and a set S of 2 edges these are 20 vertices, and Y(S) has 38 edges.
- `Erdos596.PastedCrowns.place`. `place e` says where the vertices of F_n go in the copy that is glued on the edge e of S. The vertex a_0 goes to the end of e in the first side, b_1 goes to the end of e in the second side, and all the others go to the new vertices of that copy.
- `Erdos596.PastedCrowns.Pasted`. `Pasted n S` is the graph Y(S). Its edges are those of K_{s,s} and those of the copies of F_n that `place` puts on the edges in S.
- `Erdos596.PastedCrowns.EdgeGraph`. `EdgeGraph S` is the graph on the 2s vertices of K_{s,s} whose edges are those in S.
- `Erdos596.PastedCrowns.Forced`. `Forced S` says that the edges in S form no cycle, and that the number of edges in S is at most 2 more than the number of vertices of the first side on these edges, or at most 2 more than the number of vertices of the second side on them.
- `Erdos596.PastedCrowns.HasMonoCopy`. `HasMonoCopy F G χ` says that G has a copy of F whose edges all have the same colour in the colouring χ of the edges of G.
- `Erdos596.PastedCrowns.Arrows`. `Arrows H F R` says that every colouring of the edges of H with R colours has a copy of F of a single colour.
- `Erdos596.PastedCrowns.FiniteHalf`. `FiniteHalf G₁ G₂` is the first condition of the problem. For every R ≥ 1 there is a finite graph without G₁ such that every colouring of its edges with R colours has a copy of G₂ of a single colour. The problem does not ask that this graph is finite, so this says a little more.
- `Erdos596.PastedCrowns.CountableHalf`. `CountableHalf G₁ G₂` is the second condition of the problem. The edges of every graph without G₁, with any set of vertices, have a colouring by natural numbers in which no copy of G₂ has a single colour.

## How the proof goes

The first part is `Positive.is_pair`. For each number of colours it builds a finite graph from many copies of F_n with the partite construction of Nešetřil and Rödl (`Positive.partite_construction`). Every edge of F_n is written as positions 0 and 2 of a cell of four points, and the other two points make copies with a common edge meet in more places. There are two choices of cells. In `Positive.side_template` a cell has the ends a_i and b_j, the vertex b_i and one of two extra points. In `Positive.up_template` it has the ends, the vertex that is not joined to the end with the larger index, and one extra point for each i. The construction needs a Ramsey theorem for sets of cells, which is made from the Hales and Jewett theorem of Mathlib (`Positive.cpl_hj`), Ramsey's theorem (`Positive.lemma_ramsey`) and the partite construction itself (`Positive.lemma_omega`, `Positive.lemma_xi`, `Positive.lemma_cleaning`). `Positive.lemma_final` gives the graph. Its most delicate property is that every cube lies in one of the copies that were put in (`Positive.final_cube`). So every copy of F_n, and every K_{s,s} with s ≥ 4, lies in one of those copies (`Positive.closing_copy`). Suppose that Y(S) is in the graph. With the first cells, each glued copy contains one of the extra points or the vertex b_i of its edge, all different, so S has at most 2 edges more than vertices on that side (`Positive.side_free`). With the second cells, S has no cycle, because at the vertex of the cycle with the largest index two glued copies would share a second vertex (`Positive.up_free`). The part about countably many colours is `Positive.countable_half`. The second part is `Negative.not_pair`. Fix an edge of H. A set Z of vertices is called rich if, for every small set X of vertices, some copy of F_n through the edge meets X only inside Z. The lemma `Negative.kernel` gives a set of bounded size that contains a rich part of every copy through the edge. A colouring with a bounded number of colours (`Negative.colouring`) gives each edge a colour different from all other edges inside its bounded set, and it also records where rich points lie in a fixed order of the vertices. In a copy of F_n of a single colour every edge then has a rich set with at most one point (`Negative.mono_facts`). Ramsey's theorem gives a regular part of that copy (`Negative.homogeneous_placed`). There K_{s,s} is placed so that the rich points of the edges in S are different, along the forest S (`Negative.placed_forest`) or with one edge for each vertex of a side and at most two more edges (`Negative.placed_side`). The lemma `Negative.embed` then chooses the glued copies one by one.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The description of all pairs, which is the full question.
- What happens for a forced S when n is smaller than n₀. For 4 ≤ n < 2s the first condition holds by the theorem of Reiher, Rödl and Schacht, and so (Y(S), F_n) is a pair there. For the values of n from 2s to n₀ the file says nothing.
- A value for n₀. The theorem only says that it exists.
- The case s ≤ 3.
- The corollary of the submission that rewrites the rule for sets S without cycles, for example that a path S gives a pair exactly when it has 7 edges or more.
- The structure of the graph of the first part as a statement of its own (Theorem 3 of the submission). The proof here uses a version of it inside `Positive.side_free`.
- Any bound for the number of vertices of the graphs or for the number R of colours.

## Credits

- The question which graphs made of glued copies of F can be avoided is studied by Reiher, Rödl and Schacht. To write an edge as two of the points of a larger cell, so that copies with a common edge share more vertices, is their idea ((5.1), page 21). The method of colouring in the second part, with a bounded set of vertices for each edge, is that of their Lemma 4.2 (page 18). They use there a theorem of de Bruijn and Erdős, which is their Theorem 4.1. We did not open the paper of de Bruijn and Erdős. The file proves what it needs from the selection theorem of Rado in Mathlib. See https://arxiv.org/abs/2502.09830
- The partite construction, which is the method of the first part, was introduced by Nešetřil and Rödl in 1981 (Combinatorica 1, pages 199 to 202). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.1007/BF02579274
- The scheme of `Positive.lemma_xi`, which replaces a point by the set of all its neighbours, and the use of common neighbours against cycles of length 4, come from the work of Nešetřil and Rödl on Steiner systems of 1987 (Transactions of the American Mathematical Society 303, pages 183 to 192). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.2307/2000786
- We follow the account of these methods by Reiher and Rödl. `Positive.cpl_hj` is their Lemma 3.2 (page 22) and `Positive.lemma_cpl` their Corollary 3.5. `Positive.lemma_omega` is their Proposition 3.8 (page 28), and the control of how copies meet extends their Lemmas 3.16 to 3.18 (pages 31 and 32). The scheme of `Positive.lemma_xi` is on their pages 8 to 10 and in their Section 6. None of their theorems is taken for granted. See https://arxiv.org/abs/2308.15589
- The part about countably many colours is a result of Erdős and Hajnal (Acta Mathematica Academiae Scientiarum Hungaricae 17 (1966), page 72, and 18 (1967), page 374). The notes of Cinna Davis linked here state it for every bipartite G₁ and give the same proof. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-countable-edge-ramsey/FOREST-TARGETS.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos596.PastedCrowns.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos596.PastedCrowns.main_theorem
#print axioms Erdos596.PastedCrowns.main_theorem
```

This is the SHA-256 of the file that was checked.

```
41800794ccbeae839eec813a0e1d151fd886ced6a02964bcd051d6ecbf9d6cd6  Main.lean
```
