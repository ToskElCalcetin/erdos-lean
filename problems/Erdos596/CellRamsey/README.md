# Erdős problem 596, CellRamsey

**If F is solid and not balanced complete multipartite, some two to four copies of F glued along one edge can be avoided in Ramsey graphs of F.**

[All results](../../../README.md), [everything on problem 596](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 596? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos596.CellRamsey.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 118 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

All graphs here are finite unless we say otherwise, and a copy of a graph inside another one does not have to be induced. A graph F is called solid if it has a vertex, every vertex of F lies in a complete bipartite graph K_{4,4} contained in F, and any two such K_{4,4} are joined by a chain of K_{4,4} contained in F in which each one shares at least 4 vertices with the next. A graph is balanced complete multipartite if its vertices are split into parts of the same size and two vertices are joined exactly when they lie in different parts. Let F be a solid graph that is not balanced complete multipartite. The theorem gives a number k from 2 to 4 and k edges of F, each one with a first end and a second end, and the same edge may appear more than once. Take k copies of F and glue them along these edges, so that all first ends become one vertex and all second ends become another vertex, and nothing else is identified. Call this graph Y. Then for every number R of colours there is a finite graph H that does not contain Y and in which every colouring of the edges with R colours has a copy of F whose edges all have the same colour. If F is also bipartite, then the edges of every graph without Y, finite or infinite, can be coloured with countably many colours so that no copy of F has a single colour. So in the bipartite case (Y, F) is one of the pairs of graphs that Problem 596 asks for. The file also proves the tool behind this, `cell_theorem`, which is Theorem A of the submission. It is a Ramsey theorem in which every edge of a graph carries a set of points, its cell, and copies that share an edge must share its whole cell.

## What was known before

The problem is due to Erdős and Hajnal. The part of the theorem about countably many colours is their result. A forest of copies of F is a graph made by gluing copies of F one after another along nothing, a vertex or an edge. [Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830) prove that for cycles and for balanced complete multipartite graphs every forest of copies is contained in every graph that has the Ramsey property for F with enough colours (Theorem 1.3), that this fails for infinitely many graphs F (Theorem 1.4), and they ask for which graphs F it holds (page 3). With their Theorem 1.3, the theorem here answers the question for solid graphs. For solid graphs in which not all vertices look the same, that is, graphs that are not vertex-transitive, it follows in a few lines from their Corollary 3.2. For a part of the vertex-transitive ones it follows from their Theorem 3.1. These are the graphs F with an edge uv for which the following can be done. For each edge f that some symmetry of F takes uv to, one chooses a vertex z_f that is joined to neither end of f, and any two of the sets f ∪ {z_f} have at most one vertex in common. What is new, as far as we could find, is the case of the other vertex-transitive solid graphs. One example is the complement of two disjoint cycles of length 4, which has 8 vertices. There, for any choice, some two of these sets have two vertices in common. An [earlier file of ours](https://github.com/ToskElCalcetin/erdos-lean/blob/c4a9e70672cb6716afbbf2c549fe771beb7e4e0f/problems/Erdos596/CrownGraphPairs/Main.lean) proves that two copies of K_{n,n} minus a perfect matching, glued along an edge, form a pair with this graph for n ≥ 4. In `cell_theorem` the first six properties of the graph are known in substance, because they can be derived from the Ramsey theorem of [Hubička and Nešetřil](https://arxiv.org/abs/1606.07979) for structures with relations and partial functions (Theorem 2.19). What is new there, as far as we could find, is the last property, that a large enough K_{p,p} lies inside one of the copies.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos596.CellRamsey.main_theorem : ∀ {V : Type} [Finite V] [inst : DecidableEq V] (F : SimpleGraph V),
  Erdos596.CellRamsey.Solid F →
    (¬∃ r t, Nonempty (F ≃g SimpleGraph.completeEquipartiteGraph r t)) →
      ∃ k e,
        2 ≤ k ∧
          k ≤ 4 ∧
            (∀ (l : Fin k), F.Adj (e l).1 (e l).2) ∧
              Erdos596.CellRamsey.FiniteHalf (Erdos596.CellRamsey.Glued F e) F ∧
                (F.IsBipartite → Erdos596.CellRamsey.CountableHalf (Erdos596.CellRamsey.Glued F e) F)
```

To read it:

- `¬` means not, `∧` means and, and `→` means implies. `F ≃g K` is the type of the isomorphisms between the graphs F and K, so `¬∃ r t, Nonempty (F ≃g SimpleGraph.completeEquipartiteGraph r t)` says that F is not balanced complete multipartite.
- `SimpleGraph.completeEquipartiteGraph r t` is the complete multipartite graph with r parts of t vertices each.
- `e : Fin k → V × V` is a list of k ordered pairs of vertices of F. `(e l).1` and `(e l).2` are the first and the second vertex of pair number l, and the theorem says that they are joined in F.
- The numbers k and the list e do not depend on the number of colours, because they stand before `FiniteHalf`, which has the words for every R inside.
- `A.Free B` says that B contains no copy of A. `SimpleGraph.Copy A B` is the type of the copies, that is, the maps that send different vertices to different vertices and edges to edges.
- `H.edgeSet → Fin R` is a colouring of the edges of H with R colours, and `H.edgeSet → ℕ` is one with countably many colours.
- `P.1.card = 4` says that the set P.1 has 4 elements, `∪` is union and `∩` is intersection.
- `Relation.ReflTransGen` says that two things are joined by a chain of zero or more steps of a relation.
- The statement holds for every finite type V of vertices. An empty V is not solid, by the first condition of `Solid`.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos596.CellRamsey.HasMonoCopy`. `HasMonoCopy F G χ` says that G has a copy of F whose edges all have the same colour in the colouring χ of the edges of G.
- `Erdos596.CellRamsey.Arrows`. `Arrows H F R` says that every colouring of the edges of H with R colours has a copy of F of a single colour.
- `Erdos596.CellRamsey.FiniteHalf`. `FiniteHalf G₁ G₂` is the first condition of the problem. For every R ≥ 1 there is a finite graph without G₁ such that every colouring of its edges with R colours has a copy of G₂ of a single colour.
- `Erdos596.CellRamsey.CountableHalf`. `CountableHalf G₁ G₂` is the second condition of the problem. The edges of every graph without G₁, with any set of vertices, have a colouring by natural numbers in which no copy of G₂ has a single colour.
- `Erdos596.CellRamsey.Biclique`. `Biclique F P` says that P is a pair of sets of 4 vertices of F and that every vertex of the first set is joined to every vertex of the second one. So P is a K_{4,4} contained in F.
- `Erdos596.CellRamsey.Solid`. `Solid F` says that F has a vertex, that every vertex lies in a K_{4,4} contained in F, and that any two K_{4,4} contained in F are joined by a chain of them in which each one shares at least 4 vertices with the next. For example K_{4,5} is solid.
- `Erdos596.CellRamsey.GluedVertex`. `GluedVertex e` is the set of vertices of the glued graph. There are two common vertices, and for each number l the vertices of copy number l of F other than the ends of its edge. For a path with 3 vertices and 2 copies these are 4 vertices.
- `Erdos596.CellRamsey.place`. `place e l` says where the vertices of F go in copy number l. The first end of the edge `e l` goes to the first common vertex, the second end goes to the second one, and all the others go to the new vertices of that copy.
- `Erdos596.CellRamsey.Glued`. `Glued F e` is the glued graph Y. Its edges are those of the k copies of F that `place` puts in it.

## How the proof goes

The main step is `cell_theorem`. Its graph is built with the partite construction of Nešetřil and Rödl (`Tool.partite_construction`), from the Hales and Jewett theorem of Mathlib (`Tool.cpl_hj`) and Ramsey's theorem (`Tool.lemma_ramsey`). `Tool.lemma_omega` gives a first system of copies in which two ends determine their cell. The difficulty is to avoid cycles of length 4 that no copy explains. `Tool.lemma_xi` does this for cells with any number of points, and `Tool.lemma_cleaning` makes the copies meet in one cell only. `Tool.lemma_final` gives the graph, and `Tool.final_p5` is the property about K_{p,p}. In `Tool.lemma_cleaning` and `Tool.lemma_final` the cells used in each step are first completed with new points, so that points that are pairwise together lie in one cell (`Tool.filled_good`). For the main theorem, `Tool.sol_copy` shows that every copy of a solid graph F in the graph of `cell_theorem` is one of the copies that were put in, moved by a symmetry of F. If some edge of F has ends with different numbers of neighbours, two copies glued along this edge in opposite directions are avoided (`Tool.half_degree`). The cells are then the edges of F, with the end of smaller degree first. If not, and some edge uv has a vertex z that is joined to neither u nor v, four copies glued along uv are avoided (`Tool.half_far`). There each edge gets a cell of five points, with the two ends and three places for a third vertex like z, before, between or after the ends. Two of the four copies use the same place, so they would share a third vertex. If neither case happens, F is balanced complete multipartite (`Tool.equipartite_of`). The part about countably many colours is `Tool.countable_half`.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The description of all pairs of graphs, which is the full question.
- The other direction of Theorem B of the submission. For a balanced complete multipartite F every forest of copies of F is unavoidable. This is Theorem 1.3 of Reiher, Rödl and Schacht, and the file does not contain it.
- Graphs F that are not solid.
- The remark of the submission that every graph with N vertices and minimum degree at least 4(N + 1)/5 is solid.
- Any bound for the number of vertices of the graph H.

## Credits

- The question of which forests of copies of F can be avoided is studied by Reiher, Rödl and Schacht, who ask it for every graph F. To give each edge a third vertex, so that copies with a common edge share this vertex too, is their idea for their Theorem 1.4 (Section 5). See https://arxiv.org/abs/2502.09830
- The partite construction, which is the method of `cell_theorem`, was introduced by Nešetřil and Rödl in 1981 (Combinatorica 1, pages 199 to 202). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.1007/BF02579274
- The scheme of `Tool.lemma_xi`, which replaces a point by the set of all its neighbours, comes from the work of Nešetřil and Rödl on Steiner systems of 1987 (Transactions of the American Mathematical Society 303, pages 183 to 192). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.2307/2000786
- We follow the account of these methods by Reiher and Rödl. `Tool.cpl_hj` is their Lemma 3.2 (page 22) and `Tool.lemma_cpl` their Corollary 3.5. `Tool.lemma_omega` is their Proposition 3.8 (page 28), and the control of how copies meet extends their Lemmas 3.16 to 3.18 (pages 31 and 32). None of their theorems is taken for granted. See https://arxiv.org/abs/2308.15589
- The part about countably many colours is a result of Erdős and Hajnal (Acta Mathematica Academiae Scientiarum Hungaricae 17 (1966), page 72, and 18 (1967), page 374). The notes of Cinna Davis linked here state it for every bipartite G₁ and give the same proof. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-countable-edge-ramsey/FOREST-TARGETS.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos596.CellRamsey.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos596.CellRamsey.main_theorem
#print axioms Erdos596.CellRamsey.main_theorem
```

This is the SHA-256 of the file that was checked.

```
d38d593db107efe1201fc008b0933ad64dc806f73494a795b3c9cd990be70321  Main.lean
```
