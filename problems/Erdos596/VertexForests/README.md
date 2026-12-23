# Erdős problem 596, VertexForests

**For a bipartite graph F made of chained copies of K_{4,4}, all copies of F glued at single vertices are unavoidable iff a condition on orbits holds.**

[All results](../../../README.md), [everything on problem 596](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 596? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos596.VertexForests.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 119 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

F is a finite bipartite graph, and a copy of a graph inside another one does not have to be induced. A vertex-forest of copies of F is a graph that is a union of k copies of F, where each copy shares at most one vertex with the union of the copies before it. Any vertex of F may be at the common point. A graph T is called unavoidable for F if there is a number R of colours such that every graph H, finite or infinite, contains T if every colouring of its edges with R colours has a copy of F of a single colour. F is called 4-solid if it has a vertex, if each vertex lies in a K_{4,4} contained in F, and if any two such K_{4,4} are joined by a chain of them in which each one shares at least two edges with the next. An orbit of F is the set of the vertices to which the symmetries of F take a given vertex. The orbit condition says that for each orbit O, any two vertices on the same side of F have a common neighbour in O. Let F be 4-solid. Part 1. All vertex-forests of copies of F are unavoidable for F if and only if the orbit condition holds. Part 2. If the orbit condition fails, there is a vertex-forest T of at most five copies of F with two properties. For every number R of colours there is a finite graph H without T in which every colouring of the edges with R colours has a copy of F of a single colour. And the edges of every graph without T, of any size, can be coloured with countably many colours so that no copy of F has a single colour. So (T, F) is one of the pairs of graphs that Problem 596 asks for. Part 3. If the symmetries of F take each vertex to each other vertex, the orbit condition holds if and only if the diameter of F is at most 3. The theorem `unavoidable_half` gives one direction of Part 1 for every finite bipartite F with at least two vertices on each side, without the condition that F is 4-solid.

## What was known before

The problem is due to Erdős and Hajnal, and the condition about countably many colours for a bipartite graph T and a graph F with a cycle is their result. [Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830) study forests of copies of F, which may be glued along vertices and along edges. They show that a graph which is in no forest of copies of F can be avoided (Theorem 1.2), that all forests of copies are unavoidable if F is a cycle or a balanced complete multipartite graph with at least two edges (Theorem 1.3), and that this fails for infinitely many F (Theorem 1.4), by copies that share an edge. They ask for which F it holds (page 3). The theorem here answers this question for gluing at vertices only and for bipartite 4-solid F. [Reiher and Rödl](https://arxiv.org/abs/2308.15589) say on page 3, without proof, that for every F all forests of copies are in all Ramsey graphs of F for enough colours. Theorem 1.4 of Reiher, Rödl and Schacht refutes this for gluing along edges, and Part 2 here refutes it for gluing at vertices only. [Diskin, Hoshen, Krivelevich and Zhukovskii](https://arxiv.org/abs/2211.13966) prove the statement for colourings of vertices in place of edges, for every F (Theorem 1.2). The frame of our proof that a vertex-forest is unavoidable is already in their proof of that theorem. It has a largest family of copies that share only one vertex, a colouring in which this vertex differs from the bounded set of the other vertices of these copies, and an induction on the number of copies. Our ranks do this induction in one step. For an edge in place of a vertex see Lemma 4.2 and the proof of Theorem 1.3 of Reiher, Rödl and Schacht. That the colour of an edge also records the places of its ends in the order of a bounded set is in Step 3 of our [earlier text DressedCopies](https://github.com/ToskElCalcetin/erdos-lean/blob/8fc3292f7ea2956481e063b150cf78ebf0630e06/problems/Erdos596/DressedCopies/Main.lean). The tool for Part 2 is the theorem `Cell.cell_theorem`, which was already in our [earlier file CellRamsey](https://github.com/ToskElCalcetin/erdos-lean/blob/dc69620f1db67e2c8e0ec719e497f33a58a2f841/problems/Erdos596/CellRamsey/Main.lean) and is copied here with its proof. Its first properties are known in substance from Theorem 2.19 of [Hubička and Nešetřil](https://arxiv.org/abs/1606.07979). That theorem allows functions, so there too a vertex can determine others, as a lower vertex does here. For every bipartite 4-solid F that is not a K_{n,n} and whose K_{4,4} are chained by 4 common vertices, CellRamsey already gives some pair, with copies glued along one edge. If no symmetry of F exchanges its sides, Part 2 is not new in substance. It follows from the girth Ramsey theorem of Reiher and Rödl with fixed sides, as stated by [Bourneuf, Kiladjian and Thomassé](https://arxiv.org/abs/2609.16359) (Theorem 15). What is new, as far as we could find, is the orbit condition, the proof that all vertex-forests are unavoidable for the graphs F that are not in Theorem 1.3 of Reiher, Rödl and Schacht, where the first and the last vertex of one side have a common neighbour in the orbit, and Part 2 when some symmetry of F exchanges the sides.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos596.VertexForests.main_theorem : ∀ {V : Type} [Finite V] (F : SimpleGraph V) (C : F.Coloring Bool),
  Erdos596.VertexForests.Solid F →
    ((∀ (U : Type) (T : SimpleGraph U) (k : ℕ),
          Nonempty (Erdos596.VertexForests.VertexForest T F k) → Erdos596.VertexForests.Unavoidable T F) ↔
        Erdos596.VertexForests.OrbitCondition F C) ∧
      (¬Erdos596.VertexForests.OrbitCondition F C →
          ∃ k ≤ 5,
            ∃ U T,
              Nonempty (Erdos596.VertexForests.VertexForest T F k) ∧
                Erdos596.VertexForests.FiniteHalf T F ∧ Erdos596.VertexForests.CountableHalf T F) ∧
        ((∀ (a b : V), ∃ α, α a = b) → (Erdos596.VertexForests.OrbitCondition F C ↔ F.ediam ≤ 3))
```

To read it:

- `¬` means not, `∧` means and, `→` means implies and `↔` means if and only if. `F ≃g F` is the type of the symmetries of F.
- `C : F.Coloring Bool` is a colouring of the vertices of F with the two colours true and false in which joined vertices have different colours. So F is bipartite, and `C a = C b` says that a and b are on the same side. A 4-solid graph is connected, so it has only one pair of sides, and it does not matter which C is taken.
- `Nonempty (VertexForest T F k)` says that T is a vertex-forest of k copies of F.
- `∃ k ≤ 5` says that there is a number k which is at most 5.
- `F.ediam` is the diameter of F, and it is infinite if F is not connected.
- The number R in `Unavoidable` is given before the graph H, so it does not depend on H.
- The orbit condition is also asked for two equal vertices a = b, and then it says that each vertex has a neighbour in each orbit. If each side of F has at least two vertices, as in a 4-solid graph, this follows from the condition for two different vertices.
- With k = 0 the graph T has no vertices, and then it is unavoidable for a trivial reason.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos596.VertexForests.HasMonoCopy`. `HasMonoCopy F G χ` says that G has a copy of F whose edges all have the same colour in the colouring χ of the edges of G.
- `Erdos596.VertexForests.Arrows`. `Arrows H F R` says that every colouring of the edges of H with R colours has a copy of F of a single colour.
- `Erdos596.VertexForests.FiniteHalf`. `FiniteHalf G₁ G₂` is the first condition of the problem. For every R ≥ 1 there is a finite graph without G₁ such that every colouring of its edges with R colours has a copy of G₂ of a single colour.
- `Erdos596.VertexForests.CountableHalf`. `CountableHalf G₁ G₂` is the second condition of the problem. The edges of every graph without G₁, with any set of vertices, have a colouring by natural numbers in which no copy of G₂ has a single colour.
- `Erdos596.VertexForests.Unavoidable`. `Unavoidable T F` says that for some R ≥ 1 every graph H, with any set of vertices, contains T if every colouring of its edges with R colours has a copy of F of a single colour.
- `Erdos596.VertexForests.VertexForest`. `VertexForest T F k` is a way to write T as a vertex-forest of k copies of F. The copies are numbered from 0 to k − 1. `verts` and `edges` say that they cover all vertices and all edges of T, and `glue` says that each copy has at most one vertex in common with all the earlier copies together. For example the path with two edges is a vertex-forest of two copies of a single edge.
- `Erdos596.VertexForests.OrbitCondition`. `OrbitCondition F C` says that for each vertex f and any two vertices a and b on the same side there is a vertex x joined to both to which some symmetry of F takes f. For example K_{4,4} has this property and K_{4,5} does not.
- `Erdos596.VertexForests.Biclique`. `Biclique F P` says that P is a pair of sets of 4 vertices of F and that every vertex of the first set is joined to every vertex of the second one. So P is a K_{4,4} contained in F.
- `Erdos596.VertexForests.Crosses`. `Crosses P e` says that the pair e has one end in the first set of P and the other end in the second one. So e is an edge of the K_{4,4} given by P.
- `Erdos596.VertexForests.Solid`. `Solid F` says that F is 4-solid. It has a vertex, every vertex lies in a K_{4,4} contained in F, and any two such K_{4,4} are joined by a chain of them in which each one shares two different edges with the next. For example K_{4,4} and K_{4,5} are 4-solid.

## How the proof goes

For the first direction, `unavoidable_half`, let H be a graph without T. A vertex of H is 0-rich always, and it is (i+1)-rich if it is i-rich and, for each vertex f of F, there are copies of F with f at this vertex and with i-rich vertices only that avoid any given set of bounded size elsewhere (`Rich`). `plant` shows that a vertex which is rich enough gives T, by placing the copies one after another. So each vertex v of H has a rank i and a set of bounded size that meets all copies of F at v, for some place f and with i-rich vertices only. `fan_colouring` colours the vertices of H so that v differs from the points of its set. The colour of an edge records the rank, the place and the colour of both ends, and how each end lies in the order of H with respect to the points of the set of the other end. `no_mono` shows that no copy of F has a single colour. The first and the last vertex of one side of this copy have a common neighbour x in the right orbit, the set of x has a point on that side, and this point is before both or after both, which is impossible. For Part 2, `Tool.avoid`, let u and u' be two vertices of one side without a common neighbour in the orbit O. Each vertex x of the other side gets two more points. The first one is u, or a new point if x is joined to u, and the second one is u', or another new point if x is joined to u' (`Tool.wing`). With them each edge of F has a cell of four points (`Tool.dressed`, `Tool.dress_order`, `Tool.dress_single`, `Tool.dress_small`), and `Cell.cell_theorem` gives a finite graph G made of copies of F. In `Tool.host` each vertex of the lower side of G is split according to the two points that its cell obliges it to have. The new graph H has the same edges as G and no new K_{4,4}, so each copy of F in H is one of the copies that were put in, moved by a symmetry of F. If a symmetry exchanges the sides of F, T is a copy of F with two more copies glued at a vertex p of O and two more at a vertex q of O on the other side (`Tool.star`). In H one of p and q would be a lower vertex, with three copies of F through it. Two of these copies would have the same extra point, and so they would share a second vertex, which is impossible. If no symmetry exchanges the sides, T is made of two copies that share a vertex which is on different sides in them. The condition about countably many colours is `Cell.countable_half`, and Part 3 is `Tool.diameter`.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The description of all pairs of graphs, which is the full question.
- Bipartite graphs F that are not 4-solid and for which the orbit condition fails. For the cycle of length 8 all vertex-forests are unavoidable by a theorem of Reiher, Rödl and Schacht, so 4-solid cannot just be left out.
- Part 3 for graphs F that are not 4-solid. The submission proves it for every connected F whose symmetries take each vertex to each other vertex, with at least two vertices on each side.
- The examples of the submission, which are the cycles of length 6 and 8 with each vertex replaced by 4 vertices.
- Which vertex-forests are unavoidable when the orbit condition fails, and whether five copies are needed.

## Credits

- The frame of `unavoidable_half` is in the proof of Theorem 1.2 of Diskin, Hoshen, Krivelevich and Zhukovskii, for colourings of vertices. It has a largest family of copies that share only one vertex, a colouring in which this vertex differs from the bounded set of their other vertices, and an induction on the number of copies. The definition of a vertex-forest is that of their forests, with whole copies of F. See https://arxiv.org/abs/2211.13966
- The question which graphs made of glued copies of F are unavoidable is asked by Reiher, Rödl and Schacht. Their Lemma 4.2 and their proof of Theorem 1.3 have the same frame for an edge in place of a vertex. A cell that carries other vertices of F along is the idea of their Section 5. The colouring that separates a point from a bounded set is a theorem of de Bruijn and Erdős, which is their Theorem 4.1. We did not open the paper of de Bruijn and Erdős. See https://arxiv.org/abs/2502.09830
- Our earlier file DressedCopies has the colours that record the places of the ends of an edge in the order of a bounded set, and the colouring lemma that is here `fan_colouring`. The proofs of `fan_colouring`, `Cell.cell_theorem` and `Cell.countable_half` are copied from that file. See https://github.com/ToskElCalcetin/erdos-lean/blob/8fc3292f7ea2956481e063b150cf78ebf0630e06/problems/Erdos596/DressedCopies/Main.lean
- The theorem `Cell.cell_theorem` comes from our earlier file CellRamsey. See https://github.com/ToskElCalcetin/erdos-lean/blob/dc69620f1db67e2c8e0ec719e497f33a58a2f841/problems/Erdos596/CellRamsey/Main.lean
- In the proof of `Cell.cell_theorem` we follow the account of the partite construction by Reiher and Rödl. `Cell.cpl_hj` is their Lemma 3.2 (page 22) and `Cell.lemma_cpl` their Corollary 3.5. `Cell.lemma_omega` is their Proposition 3.8 (page 28), and the control of how copies meet extends their Lemmas 3.16 to 3.18 (pages 31 and 32). None of their theorems is taken for granted. See https://arxiv.org/abs/2308.15589
- The partite construction, which is the method of `Cell.cell_theorem`, was introduced by Nešetřil and Rödl in 1981 (Combinatorica 1, pages 199 to 202). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.1007/BF02579274
- The scheme of `Cell.lemma_xi`, which replaces a point by the set of all its neighbours, comes from the work of Nešetřil and Rödl on Steiner systems of 1987 (Transactions of the American Mathematical Society 303, pages 183 to 192). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.2307/2000786
- The first properties of the graph of `Cell.cell_theorem` are known in substance from Theorem 2.19 of Hubička and Nešetřil. That theorem allows functions, so that a vertex can determine others, as in the splitting of vertices in `Tool.host`. See https://arxiv.org/abs/1606.07979
- The case of Part 2 in which no symmetry of F exchanges the sides follows in substance from the girth Ramsey theorem of Reiher and Rödl with fixed sides, which Bourneuf, Kiladjian and Thomassé state as their Theorem 15. See https://arxiv.org/abs/2609.16359
- Splitting each vertex in a lower and an upper one is in the proof of Theorem 4 of our earlier submission x5pv6r. See https://erdosproblemaday.com/submission/x5pv6r
- The part about countably many colours is a result of Erdős and Hajnal (Acta Mathematica Academiae Scientiarum Hungaricae 17 (1966), Corollary 5.6, and 18 (1967), proof of Theorem 10). The notes of Cinna Davis linked here state it for every bipartite G₁ and give the same proof. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-countable-edge-ramsey/FOREST-TARGETS.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos596.VertexForests.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos596.VertexForests.main_theorem
#print axioms Erdos596.VertexForests.main_theorem
```

This is the SHA-256 of the file that was checked.

```
32ac3627e81e8f28102f157c0dda1d9aff8cf28953cc988d2496a9dc351321f1  Main.lean
```
