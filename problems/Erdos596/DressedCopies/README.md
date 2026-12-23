# Erdős problem 596, DressedCopies

**A graph made of dense blocks glued along edges occurs in all Ramsey graphs of F for some number of colours exactly when it fits in finitely many patterns.**

[All results](../../../README.md), [everything on problem 596](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 596? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos596.DressedCopies.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 208 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

F is a finite graph with at least one edge, and a copy of a graph inside another one does not have to be induced. We ask which graphs G₁ must occur in every graph that has the Ramsey property for F with enough colours. G₁ is a tree of k blocks. This means that it is a union of k graphs without isolated vertices, called blocks, and that each block after the first one shares an edge and its two ends with one of the earlier blocks, and no other vertex with any earlier block. A dressing D of F is a pattern. It puts the vertices of F in a finite ordered set Z, which may have more points, and it gives to each edge of F a cell, which is an increasing list of points of Z. The list has the two ends of the edge at two places that are the same for all edges, and no cell contains both ends of another edge. We say that G₁ fits in D if k copies of Z can be put together so that two copies with a common edge share the whole cell of this edge, place by place, and G₁ can be put there with block number j inside copy number j. Part 1. If G₁ fits in every dressing of F with cells of at most N = 2·v·m^(2k) points and with at most v + m·n points in total, where F has v vertices and m edges and the cells have n points, then there is a number R of colours such that every graph H, finite or infinite, contains G₁ if every colouring of its edges with R colours has a copy of F of a single colour. Part 2. A block is called p-solid if it has a vertex, if each vertex lies in a K_{p,p} contained in the block, and if any two such K_{p,p} are joined by a chain of them in which each one shares at least two edges with the next. Let all blocks be p-solid, and let D be a dressing of F in which any points of one cell with a common neighbour in F are fewer than p. If G₁ does not fit in D, then for every number R of colours there is a finite graph H without G₁ in which every colouring of the edges with R colours has a copy of F of a single colour. Part 3. Let all blocks be p-solid, and let every set A of vertices of F have fewer than p elements if it has a common neighbour and if some edge uv is the only edge of F inside A ∪ {u, v}. Then such graphs H exist for every R if and only if G₁ does not fit in one of the finitely many dressings of Part 1. If moreover G₁ is bipartite and F has a cycle, then (G₁, F) is one of the pairs of graphs that Problem 596 asks for if and only if G₁ does not fit in one of these dressings.

## What was known before

The problem is due to Erdős and Hajnal, and the condition about countably many colours for a bipartite G₁ and a graph F with a cycle is their result. [Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830) study forests of copies of F, which are graphs made by gluing copies of F one after another along nothing, a vertex or an edge. They show that a graph G₁ which is in no forest of copies of F can be avoided (Theorem 1.2), that every forest of copies is unavoidable if F is a cycle or a balanced complete multipartite graph with at least two edges (Theorem 1.3), and that this fails for infinitely many F (Theorem 1.4). They ask for which F it holds (page 3). They do not ask which forests are unavoidable for the other graphs F, and this is what the theorem here answers for graphs made of solid blocks. For a balanced complete multipartite F with at least two edges their Theorems 1.2 and 1.3 already decide the first condition of the problem for every G₁. The idea of Part 1 comes from their Lemma 4.2, which treats the case where every vertex of F is joined to an end of each edge, so that a cell has no other vertex of F. The lemma about rich partial maps in Part 1 (`Tool.rich_maps`) is known in essence. Such a map is the core of a flower, see Definition 2 and Lemma 2 of [Fafianie and Kratsch](https://arxiv.org/abs/1504.08235), who credit the lemma to Håstad, Jukna and Pudlák (Computational Complexity 5, 1995). The proof is the same induction. We did not open the paper of 1995. Part 2 follows in about ten lines from `Cell.cell_theorem`. If any two cells of the dressing share at most one point, Part 2 also follows from Theorem 3.1 of Reiher, Rödl and Schacht, by the argument of their Section 5. The theorem `Cell.cell_theorem` was already in our [earlier file CellRamsey](https://github.com/ToskElCalcetin/erdos-lean/blob/dc69620f1db67e2c8e0ec719e497f33a58a2f841/problems/Erdos596/CellRamsey/Main.lean), and it is copied here with its proof. What is new, as far as we could find, is the notion of a dressing as an exact criterion, Part 1 for every F and all blocks, and the equivalence in Part 3.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos596.DressedCopies.main_theorem : ∀ {U V : Type} [Finite U] [Finite V] (G₁ : SimpleGraph U) (F : SimpleGraph V),
  F ≠ ⊥ →
    ∀ {k : ℕ} (S : Erdos596.DressedCopies.BlockTree G₁ k),
      (Erdos596.DressedCopies.FitsAll S F →
          ∃ R, 1 ≤ R ∧ ∀ (W : Type u) (H : SimpleGraph W), Erdos596.DressedCopies.Arrows H F R → G₁.IsContained H) ∧
        (∀ (J Z : Type) [Finite J] [inst : LinearOrder J] [Finite Z] [inst_2 : LinearOrder Z]
            (D : Erdos596.DressedCopies.Dressing F J Z) (p : ℕ),
            (∀ c ∈ D.cells,
                ∀ (A : Finset V),
                  (∀ a ∈ A, D.point a ∈ Set.range c) → Erdos596.DressedCopies.CommonNeighbour F A → A.card < p) →
              (∀ (j : Fin k), Erdos596.DressedCopies.Solid p (S.block j)) →
                ¬Erdos596.DressedCopies.Fits S D → Erdos596.DressedCopies.FiniteHalf G₁ F) ∧
          ∀ (p : ℕ),
            (∀ (A : Finset V),
                Erdos596.DressedCopies.CommonNeighbour F A → Erdos596.DressedCopies.BesideEdge F A → A.card < p) →
              (∀ (j : Fin k), Erdos596.DressedCopies.Solid p (S.block j)) →
                (Erdos596.DressedCopies.FiniteHalf G₁ F ↔ ¬Erdos596.DressedCopies.FitsAll S F) ∧
                  (G₁.IsBipartite →
                    ¬F.IsAcyclic →
                      (Erdos596.DressedCopies.FiniteHalf G₁ F ∧ Erdos596.DressedCopies.CountableHalf G₁ F ↔
                        ¬Erdos596.DressedCopies.FitsAll S F))
```

To read it:

- `¬` means not, `∧` means and, `→` means implies and `↔` means if and only if. `F ≠ ⊥` says that F has an edge.
- `Fin n` is the set of the numbers from 0 to n − 1. The blocks are numbered from 0 to k − 1, and `S.block j` is block number j.
- `G.Subgraph` is the type of the graphs contained in G, `B.verts` is the set of vertices of B and `B.Adj x y` says that x and y are joined in B.
- `G₁.IsContained H` says that H contains a copy of G₁, and `G₁.Free H` says that it does not.
- `F.map point` is the graph F with its vertices renamed by the map `point`, and `Set.range c` is the set of values of c.
- `F.edgeSet.ncard` is the number of edges of F, and `Nat.card V` is the number of vertices.
- `s(x, y)` is the pair of x and y without an order.
- In `FitsAll` the ordered sets are `Fin n` and `Fin z`. Every finite ordered set is one of these up to a change of names.
- The number R of the first part is given before the graph H, so it does not depend on H. The proof shows more than the statement says, because R is computed from G₁ and its blocks only.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos596.DressedCopies.HasMonoCopy`. `HasMonoCopy F G χ` says that G has a copy of F whose edges all have the same colour in the colouring χ of the edges of G.
- `Erdos596.DressedCopies.Arrows`. `Arrows H F R` says that every colouring of the edges of H with R colours has a copy of F of a single colour.
- `Erdos596.DressedCopies.FiniteHalf`. `FiniteHalf G₁ G₂` is the first condition of the problem. For every R ≥ 1 there is a finite graph without G₁ such that every colouring of its edges with R colours has a copy of G₂ of a single colour.
- `Erdos596.DressedCopies.CountableHalf`. `CountableHalf G₁ G₂` is the second condition of the problem. The edges of every graph without G₁, with any set of vertices, have a colouring by natural numbers in which no copy of G₂ has a single colour.
- `Erdos596.DressedCopies.CellGraph`. `CellGraph o o' T` is the graph on Z whose edges join `c o` and `c o'` for each c in T. So each cell c gives one edge, whose ends are at the places o and o'.
- `Erdos596.DressedCopies.Dressing`. `Dressing F J Z` is a dressing of F with places in J and points in Z. It has the two places `lower` and `upper` of the ends, the points `point v` of the vertices of F, and the set `cells` of the cells. The field `edges` says that the cells give the edges of F and no others, and `single` says that a cell contains both ends of no other cell.
- `Erdos596.DressedCopies.BlockTree`. `BlockTree G k` is a way to write G as a tree of k blocks. The blocks cover G, they have no isolated vertices, and `glue` says that each later block shares an edge with one earlier block and only the two ends of this edge with all the earlier ones.
- `Erdos596.DressedCopies.Fits`. `Fits S D` says that G fits in the dressing D. There are a set P, injective maps `h j` from Z to P, one for each block, and an injective map ψ from the vertices of G to P. If two of the copies of Z have the same edge, their cells there agree place by place, and ψ sends each edge of block number j to an edge of F in copy number j.
- `Erdos596.DressedCopies.Biclique`. `Biclique p B P` says that P is a pair of sets of p vertices and that every vertex of the first set is joined in B to every vertex of the second one. So P is a K_{p,p} contained in B.
- `Erdos596.DressedCopies.Crosses`. `Crosses P e` says that the pair e has one end in the first set of P and the other end in the second one. So e is an edge of the K_{p,p} given by P.
- `Erdos596.DressedCopies.Solid`. `Solid p B` says that B has a vertex, that every vertex of B lies in a K_{p,p} contained in B, and that any two such K_{p,p} are joined by a chain of them in which each one shares two different edges with the next. For example the cycle of length 4 is 2-solid.
- `Erdos596.DressedCopies.CommonNeighbour`. `CommonNeighbour F A` says that some vertex of F is joined to all vertices of A.
- `Erdos596.DressedCopies.BesideEdge`. `BesideEdge F A` says that F has an edge uv such that uv is the only edge of F with both ends in A ∪ {u, v}.
- `Erdos596.DressedCopies.bound`. `bound F k` is the number N = 2·v·m^(2k), where F has v vertices and m edges.
- `Erdos596.DressedCopies.FitsAll`. `FitsAll S F` says that G fits in every dressing of F with n ≤ N places and z ≤ v + m·n points.

## How the proof goes

Part 1 is `Tool.half_a`. For block number j let T_j be the union of this block and of all the blocks that hang from it. `Tool.hang` shows that the parts that hang from the same block meet that block, and each other, only in the edges where they are glued. A partial map from T_j to H is called rich if it can be extended to a copy of T_j in H whose new points avoid any given set of bounded size. `Tool.rich_maps` shows that a set of bounded size contains the values of a rich part of each copy of T_j on a given edge. The cell of an edge of H consists of its ends and of these sets for all j. The colour of an edge records a colouring in which an edge differs from the other edges inside its cell (`Tool.colouring`), the places of its ends in the cell, and the list of all rich partial maps written with places instead of points. So a copy of F of a single colour, with its cells, is a dressing of F. `Tool.dressing_exists` keeps only the places that are needed, and `Tool.level_bound` counts them, which gives N. By hypothesis G₁ fits in this dressing. `Tool.reading` goes from the last block to the first one and shows that some of the vertices of T_j that lie in the cell of its edge form a rich partial map. The step from the blocks that hang from j to block j is `Tool.extend`. It extends the rich maps one after another and avoids all points used before. Points of Z that lie in two cells make no problem, because G₁ is put in the pattern by an injective map. At the first block this gives G₁ inside H. Part 2 is `Tool.half_b`. The finite graph H is the one of `Cell.cell_theorem`, which is built from copies of the dressing. Each K_{p,p} of H lies in one of these copies, and two different copies share at most one edge, so each solid block of G₁ lies in one copy. So if H contained G₁, then G₁ would fit in the dressing. Part 3 joins the two parts, with `Tool.beside` for the condition about p and `Cell.countable_half` for countably many colours.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The description of all pairs of graphs, which is the full question.
- The converse of Part 1 for blocks that are not solid. It is false in general.
- Blocks that are glued along a single vertex.
- The corollaries of the submission about K_{n,n} minus a sparse graph, complements of cycles and the band graph.
- The statement that the number R of Part 1 depends only on G₁. The proof shows it, but the theorem does not say it.
- The other description of the word fits in the submission, where the copies of Z are glued freely one after another.

## Credits

- The question which graphs made of glued copies of F can be avoided is studied by Reiher, Rödl and Schacht. A bounded set of vertices for each edge together with a colouring that separates an edge from the others inside this set is the method of their Lemma 4.2. They use there a theorem of de Bruijn and Erdős, which is their Theorem 4.1. We did not open the paper of de Bruijn and Erdős. To give each edge a third vertex, so that copies with a common edge share this vertex too, is their idea for their Theorem 1.4 (Section 5). See https://arxiv.org/abs/2502.09830
- Our earlier file PastedCrowns already has the colouring lemma `Tool.colouring`, and a simpler form of `Tool.rich_maps` for sets instead of maps. See https://github.com/ToskElCalcetin/erdos-lean/blob/a697347d3bb408de0145f89fd3ec1e64de584b40/problems/Erdos596/PastedCrowns/Main.lean
- The partite construction, which is the method of `Cell.cell_theorem`, was introduced by Nešetřil and Rödl in 1981 (Combinatorica 1, pages 199 to 202). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.1007/BF02579274
- The scheme of `Cell.lemma_xi`, which replaces a point by the set of all its neighbours, comes from the work of Nešetřil and Rödl on Steiner systems of 1987 (Transactions of the American Mathematical Society 303, pages 183 to 192). We did not open this paper and know it through the article of Reiher and Rödl. See https://doi.org/10.2307/2000786
- In the proof of `Cell.cell_theorem` we follow the account of these methods by Reiher and Rödl. `Cell.cpl_hj` is their Lemma 3.2 (page 22) and `Cell.lemma_cpl` their Corollary 3.5. `Cell.lemma_omega` is their Proposition 3.8 (page 28), and the control of how copies meet extends their Lemmas 3.16 to 3.18 (pages 31 and 32). None of their theorems is taken for granted. See https://arxiv.org/abs/2308.15589
- The part about countably many colours is a result of Erdős and Hajnal (Acta Mathematica Academiae Scientiarum Hungaricae 17 (1966), page 72, and 18 (1967), page 374). The notes of Cinna Davis linked here state it for every bipartite G₁ and give the same proof. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-countable-edge-ramsey/FOREST-TARGETS.md

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos596.DressedCopies.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos596.DressedCopies.main_theorem
#print axioms Erdos596.DressedCopies.main_theorem
```

This is the SHA-256 of the file that was checked.

```
0246bfe956da58411e8829ac5c951ebf59a70725cd510f6a7d35f0848a94c09f  Main.lean
```
