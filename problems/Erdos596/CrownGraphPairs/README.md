# Erdős problem 596, CrownGraphPairs

**If F is K_{n,n} minus a perfect matching, n ≥ 4, and G₁ is bipartite and contains two copies of F glued along an edge, then (G₁, F) is a pair as in the problem.**

[All results](../../../README.md), [everything on problem 596](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 596? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos596.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 460 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For n ≥ 4 let F_n be the graph with vertices p_1, …, p_n and q_1, …, q_n in which p_i and q_j are joined exactly when i ≠ j. It is called a crown graph, and F_4 is the graph of the cube. Let X_n be two copies of F_n that have one edge and its two ends in common, and nothing else. A copy of a graph inside another one is a subgraph, and it does not have to be induced. The file proves two statements. The first one says that for every number R of colours there is a finite graph G with these properties. Every colouring of the edges of G with R colours has a copy of F_n whose edges all have the same colour. Every copy of F_n in G is induced. Two different copies of F_n in G that share an edge share exactly three vertices, so G does not contain X_n. The vertices of G have labels from 1 to N such that joined vertices have different labels. Here N is any number such that every colouring of the triples of {1, …, N} with R colours has 2n points whose triples all have the same colour. The second statement is about every finite bipartite graph G₁ that contains X_n. For every R there is a finite graph without G₁ in which every colouring of the edges with R colours has a copy of F_n of a single colour. But the edges of every graph without G₁, finite or infinite, can be coloured with countably many colours so that no copy of F_n has a single colour. So (G₁, F_n) is a pair of the kind that the problem asks for.

## What was known before

Pairs in which G₁ is bipartite were known before. The classical pair of the 4-cycle and the 6-cycle, due to Erdős, Hajnal, Nešetřil and Rödl, is of this kind, as [the statement of the problem in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/596.lean) says, and [notes of Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-countable-edge-ramsey/FOREST-TARGETS.md) give infinitely many pairs in which G₂ is a forest. The closest work is by [Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830). They asked for which graphs F every graph that forces a copy of F of a single colour, for enough colours, must contain all the graphs that are built by adding copies of F one after another, each one glued to the earlier ones along nothing, a vertex or an edge. X_n is such a graph for F = F_n. They proved that the answer is yes for cycles and for complete multipartite graphs with equal parts (Theorem 1.3). So the first statement here is false for n = 3 when R is large, because F_3 is the 6-cycle. Their Theorem 1.4 says that the answer is no for infinitely many other graphs F. For each of them and each number of colours they build a graph that forces a copy of F of a single colour, in which all copies of F are induced and two copies that share an edge also share a third vertex. These are the properties that are proved here for F_n. In their Section 5 the graphs F come from triples of vertices such that no two triples share two vertices, with one triple for each edge. The same proof works for some bipartite graphs F. So it was already within reach that some bipartite graph F forms a pair with two copies of F glued along an edge. But F_n is not one of their graphs, because it has too many edges for such triples when n ≥ 3. The part about countably many colours is a theorem of Erdős and Hajnal. What is new, as far as we could find, is the first statement for the graphs F_n with n ≥ 4, the cube among them, and so the pairs (G₁, F_n) in which G₁ is two copies of F_n glued along an edge, or a bipartite graph that contains them.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos596.main_theorem : (∀ (n R : ℕ),
    4 ≤ n →
      1 ≤ R →
        (∃ N, Erdos596.Ramsey 3 (2 * n) R N) ∧
          ∀ (N : ℕ),
            Erdos596.Ramsey 3 (2 * n) R N →
              ∃ V,
                ∃ (_ : Finite V),
                  ∃ G,
                    (∀ (χ : ↑G.edgeSet → Fin R), Erdos596.HasMonoCopy (Erdos596.Crown n) G χ) ∧
                      (∀ (φ : (Erdos596.Crown n).Copy G) (a b : Fin n ⊕ Fin n),
                          G.Adj (φ a) (φ b) → (Erdos596.Crown n).Adj a b) ∧
                        (∀ (H₁ H₂ : G.Subgraph),
                            Nonempty (Erdos596.Crown n ≃g H₁.coe) →
                              Nonempty (Erdos596.Crown n ≃g H₂.coe) →
                                H₁ ≠ H₂ → (∃ a b, H₁.Adj a b ∧ H₂.Adj a b) → (H₁.verts ∩ H₂.verts).ncard = 3) ∧
                          (Erdos596.TwoCrowns n).Free G ∧ ∃ label, ∀ (v w : V), G.Adj v w → label v ≠ label w) ∧
  ∀ (n : ℕ),
    4 ≤ n →
      ∀ (V₁ : Type v) [Finite V₁] (G₁ : SimpleGraph V₁),
        G₁.IsBipartite →
          (Erdos596.TwoCrowns n).IsContained G₁ →
            Erdos596.FinitelyUnavoidable G₁ (Erdos596.Crown n) ∧ Erdos596.CountablyAvoidable G₁ (Erdos596.Crown n)
```

To read it:

- `Fin n ⊕ Fin n` is the set of vertices of F_n, with the points p_i on the left and the points q_j on the right. Lean counts them from 0 to n − 1.
- `(Crown n).Copy G` is the type of the copies of F_n in G, that is, the maps that send different vertices to different vertices and edges to edges. `A.Free B` says that B contains no copy of A, and `A.IsContained B` says that it contains one.
- The line with `G.Adj (φ a) (φ b) → (Crown n).Adj a b` says that every copy of F_n in G is induced.
- `↑G.edgeSet → Fin R` is a colouring of the edges of G with R colours.
- `Crown n ≃g H₁.coe` says that the subgraph H₁ of G is a copy of F_n. `H₁.verts` is its set of vertices.
- `ncard` is the number of elements of a set. It would give 0 for an infinite set, but here V is finite.
- `label` is the labelling of the vertices with N labels.
- The two statements are joined by `∧`. Nothing stands before them as an assumption. The conditions 4 ≤ n, 1 ≤ R, that V₁ is finite, that G₁ is bipartite and that G₁ contains X_n are those of the theorem.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos596.Crown`. `Crown n` is F_n, the complete bipartite graph K_{n,n} without the edges of a perfect matching. The file proves that `Crown 4` has 8 vertices and 12 edges (`crown_four`).
- `Erdos596.TwoCrowns`. `TwoCrowns n` is X_n. Its vertices are pairs of a copy, `false` or `true`, and a vertex of F_n. The two ends of the common edge appear only once, in the copy `false`, and they are joined to their neighbours in both copies. The file proves that `TwoCrowns 4` has 14 vertices and 23 edges (`two_crowns_four`).
- `Erdos596.Root`. It is used in `TwoCrowns`. `Root x` says that x is one of the two ends of the common edge, which are the first point on the left and the second point on the right.
- `Erdos596.HasMonoCopy`. `HasMonoCopy F G χ` says that G has a copy of F whose edges all have the same colour in the colouring χ of the edges of G.
- `Erdos596.Ramsey`. `Ramsey k q r N` says that for every colouring with r colours of the sets of k points of {1, …, N} there are q points such that all the sets of k points among them have the same colour. In Lean χ colours all finite sets, and only its values on sets of k points matter. The theorem uses k = 3, q = 2n and r = R, and it also says that such an N exists.
- `Erdos596.FinitelyUnavoidable`. `FinitelyUnavoidable G₁ G₂` is the first condition of the problem. For every R ≥ 1 there is a finite graph without G₁ such that every colouring of its edges with R colours has a copy of G₂ of a single colour. The problem does not ask that this graph is finite, so this says a little more.
- `Erdos596.CountablyAvoidable`. `CountablyAvoidable G₁ G₂` is the second condition of the problem. The edges of every graph without G₁, with any set of vertices, have a colouring by natural numbers in which no copy of G₂ has a single colour.

## How the proof goes

The edges of F_n are written as the two ends of ordered triples of vertices (`Triples`), so that two copies with a common edge also share the middle vertex. The proof then builds G from many copies of F_n with the partite construction of Nešetřil and Rödl (`partite_construction`), which corrects the picture in steps, one for each kind of triple. Each step needs a Ramsey theorem for a set of triples with one point in each of three classes. That theorem is built in three parts. `lemma_cpl` comes from the Hales and Jewett theorem, which is in Mathlib. `lemma_omega` does the same for ordered patterns, with Ramsey's theorem (`lemma_ramsey`). `lemma_xi` replaces one point of each triple by the set of all the points that occur with it, and `lemma_cleaning` applies the partite construction again to make different copies meet in at most one triple. In the main construction (`lemma_final`) the most delicate property is that every cube in G lies in one of the copies that were put in (`final_cube`). If n ≥ 4, every copy of F_n is covered by cubes that overlap, so it is one of the copies that were put in (`closing_copy`). This is where n ≥ 4 is used. The labels come from the ordered pattern (`theorem1_labels`). The part about countably many colours (`countable_half`) orders the vertices so that each one has finitely many smaller neighbours, and colours an edge by the position of its smaller end among them.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The description of all pairs, which is the full question.
- Which other bipartite graphs G₁ form a pair with F_n. The file says nothing about a graph G₁ that does not contain X_n.
- Graphs G₁ that are not bipartite.
- The case n = 3, where the first statement is false for large R. The file only proves that F_3 is the 6-cycle (`crown_three_hexagon`).
- Any bound for the number of vertices of G.

## Credits

- The question for which graphs F the glued copies can be avoided is from Reiher, Rödl and Schacht (page 3), and their Theorem 1.4 is the model of the first statement, for other graphs F. To write the edges of a graph as the ends of ordered triples, so that copies with a common edge also share the middle vertex, is their idea too ((5.1), page 21). See https://arxiv.org/abs/2502.09830
- The partite construction, which is the method of the whole proof (`partite_construction`), was introduced by Nešetřil and Rödl in 1981 (Combinatorica 1, pages 199 to 202). See https://doi.org/10.1007/BF02579274
- The scheme of `lemma_xi`, which finds a Ramsey theorem for a graph by looking at all the neighbours of a vertex at once, comes from the work of Nešetřil and Rödl on Steiner systems of 1987 (Transactions of the American Mathematical Society 303, pages 183 to 192). So does the idea to first build copies that meet in few points. We know this work only through the article of Reiher and Rödl. See https://doi.org/10.2307/2000786
- We follow the account of these methods by Reiher and Rödl. `lemma_cpl` is their Corollary 3.5 (page 24). The construction in `lemma_omega` is that of their Proposition 3.8 (page 28), and the proof that it controls how copies meet extends their Lemmas 3.16 to 3.18 (pages 31 and 32). The scheme of `lemma_xi` is on their pages 8 and 9 and in their Section 6. To improve such a theorem by applying the construction again, as in `lemma_cleaning`, is also there (Corollary 3.5 and Section 5). None of their theorems is taken for granted. See https://arxiv.org/abs/2308.15589
- The part about countably many colours is a result of Erdős and Hajnal, and the proof is their argument (Acta Mathematica Academiae Scientiarum Hungaricae 17 (1966), pages 70 to 72, and 18 (1967), pages 373 and 374). The notes of Cinna Davis linked here state it for every bipartite G₁ and give the same proof. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-countable-edge-ramsey/FOREST-TARGETS.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos596.CrownGraphPairs.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos596.main_theorem
#print axioms Erdos596.main_theorem
```

This is the SHA-256 of the file that was checked.

```
4d4d838bf620201a47239ad0cc41c3ae7e70b06a0d656778d4a16f7e1659532b  Main.lean
```
