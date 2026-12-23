# Erdős problem 167, FourColorableStability

**One constant c > 0 gives τ(G) ≤ 2ν(G) − c(ν(G) − κ(G)) whenever χ(G) ≤ 4, given a theorem from a PhD thesis.**

[All results](../../../README.md), [everything on problem 167](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 167? | No, a part of it |
| What it takes for granted | [Szestopalow, Matchings and Covers in Hypergraphs, PhD thesis, University of Waterloo (2016)](https://uwspace.uwaterloo.ca/handle/10012/10497), not in a journal |
| Theorem in Lean | `Erdos167.main` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 747 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a graph G, ν(G) is the largest number of triangles of G such that no two share an edge, and τ(G) is the least number of edges whose removal leaves no triangle. The number κ(G) is the largest number of copies of K₄, the complete graph on four vertices, such that no two share an edge. The theorem gives one constant c > 0 with τ(G) ≤ 2ν(G) − c(ν(G) − κ(G)) for every finite graph G whose vertices can be coloured with four colours so that neighbours differ. The same c works for every finite graph whose edges can be coloured with three colours so that every triangle gets all three. So if τ(G) is close to 2ν(G), then G contains almost ν(G) copies of K₄ with no common edges. If G contains no K₄, then τ(G) ≤ (2 − c)ν(G). The file also proves a statement about hypergraphs from which this follows. The constant c is extremely small, and we did not try to improve it.

## What was known before

Tuza asked whether τ(G) ≤ 2ν(G) for every graph. If the vertices can be coloured with four colours the answer is yes, by Aparna Lakshmanan, Bujtás and Tuza (Graphs and Combinatorics, 2012), a paper that we know from [the thesis of Szestopalow](https://uwspace.uwaterloo.ca/handle/10012/10497) and did not open. If three colours are enough, then G contains no K₄, and better bounds are known. Haxell and Kohayakawa (Graphs and Combinatorics, 1998) prove τ(G) ≤ 1.956ν(G), which we also know only from the thesis, and Theorem 4.1.5 of the thesis gives τ(G) ≤ (28/15)ν(G). [Haxell, Narins and Szabó](https://arxiv.org/abs/1401.0171) describe the hypergraphs of this kind with τ = 2ν. For graphs whose hypergraph of triangles is of this kind, [a text by AI Math Experiments](https://zenodo.org/records/23774236) states that τ = 2ν gives ν copies of K₄ with no common edges, and that if τ = 2ν − 1 then exactly one component of triangles is not a K₄. For all graphs, [Haxell, Kostochka and Thomassé](https://kostochk.web.illinois.edu/docs/accepted/frac-ht.pdf) prove a result of this type for the fractional version of τ. As far as we could find, a bound for every value of 2ν(G) − τ(G) is new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos167.main : Erdos167.SzestopalowTheorem322 → Erdos167.Theorem1 ∧ Erdos167.Theorem2
```

To read it:

- The arrow `→` means that the theorem needs `Erdos167.SzestopalowTheorem322`. That statement is not proved in the file.
- `Erdos167.Theorem1` and `Erdos167.Theorem2` are names for two statements. The list of definitions below says what each of them states.
- In both statements the numbers are turned into real numbers before they are subtracted, so a difference may be negative.
- The largest and least values are written with `sSup` and `sInf`, on sets of natural numbers. These sets are never empty, and those under `sSup` are bounded, because graphs and hypergraphs are finite. So the values are true maxima and minima.

The statement uses these definitions from the file. `Erdos167.SzestopalowTheorem322` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos167.Theorem1`. The statement about graphs. There is a real number c > 0 such that, for every finite graph G that can be coloured with four colours or satisfies `RainbowTriangles`, `triangleCover G` ≤ 2 · `trianglePacking G` − c · (`trianglePacking G` − `k4Packing G`).
- `Erdos167.Theorem2`. The statement about hypergraphs. There is a real number C such that every finite set H of triples with `PropertyL` and `PropertyX` satisfies `matchingNumber H` − `packingNumberF H` ≤ C · (2 · `matchingNumber H` − `coverNumber H`).
- `Erdos167.trianglePacking`. ν(G), the largest size of a set of triangles with `IsTrianglePacking`. For K₄ it is 1 (`k4_triangle_packing`).
- `Erdos167.IsTrianglePacking`. A set of triangles of G such that no two of them have two common vertices, that is, a common edge.
- `Erdos167.triangleCover`. τ(G), the least size of a set of edges of G whose removal leaves no triangle. For K₄ it is 2 (`k4_triangle_cover`).
- `Erdos167.k4Packing`. κ(G), the largest size of a set of copies of K₄ with `IsK4Packing`. For K₄ it is 1 (`k4_k4_packing`).
- `Erdos167.IsK4Packing`. A set of copies of K₄ in G such that no two of them have a common edge.
- `Erdos167.RainbowTriangles`. The edges of G can be coloured with three colours so that the three edges of every triangle get different colours.
- `Erdos167.Disj`. Two triples have no common vertex. The three classes of vertices are three types A, B and C, and a hyperedge is an element of A × B × C.
- `Erdos167.IsMatching`. A set of triples such that no two of them have a common vertex.
- `Erdos167.matchingNumber`. ν(H), the largest number of triples of H such that no two have a common vertex.
- `Erdos167.IsCover`. A set of vertices that contains at least one vertex of every triple of H.
- `Erdos167.coverNumber`. τ(H), the least number of vertices that meet every triple of H.
- `Erdos167.PropertyL`. Two different triples of H have at most one common vertex.
- `Erdos167.PropertyX`. If three triples of H meet pairwise in three different vertices, then their three other vertices form a triple of H.
- `Erdos167.IsF`. The four triples (a, b, c′), (a, b′, c), (a′, b, c) and (a′, b′, c′), with a ≠ a′, b ≠ b′ and c ≠ c′. In the hypergraph of the triangles of a graph this is a K₄.
- `Erdos167.packingNumberF`. κ(H), the largest number of sets of four triples of H as in `IsF` such that no two of these sets have a common vertex. For one such set, ν = 1, τ = 2 and κ = 1 (`F0_matching`, `F0_cover`, `F0_packing`).

## How the proof goes

Take the edges of G as vertices of a hypergraph H and the triangles of G as its hyperedges (`TH`). In H two hyperedges share at most one vertex (`TH_L`), and three triangles that meet pairwise in three different edges lie in a K₄, whose fourth triangle is also in H (`TH_X`). The values of ν, κ and τ for H bound those for G (`nu_le`, `kappa_le`, `tau_le`), so the statement about hypergraphs is enough. The theorem of the thesis gives two matchings whose union consists of paths and cycles. After one hyperedge is removed from each path with an odd number of them, this family has at least 2(τ − ν) hyperedges. Among all families of this kind with at least that many hyperedges, we take one with as many paths as possible (`exists_sys`). A matching becomes larger when some of its hyperedges can be exchanged for a greater number of others. After removing a set of vertices whose size is at most a constant times 2ν − τ, no such exchange with few hyperedges is left (`exists_ctx`). This forces the shape of the hyperedges around a path (`Ctx.lemA`, `Ctx.lemB`). Counting with König's theorem, which the file proves (`konig`), shows that all but a few paths have two hyperedges and lie in a K₄ (`Env.c43`, `Env.c5`). The paths and cycles that remain are bounded in `Env.s63`, `Env.s64`, `Env.s71` and `Env.s84`, and `central` joins the counts.

## What it takes for granted

- `Erdos167.SzestopalowTheorem322`. Every finite hypergraph whose hyperedges are triples with one vertex in each of three classes contains two disjoint matchings M₁ and M₂ such that |M₁| + |M₂| is at least the least number of vertices that meet every hyperedge, and every vertex of the first class lies in at most one hyperedge of M₁ and M₂ together. This is Theorem 3.2.2 of the thesis with parts (a) and (b) of its Definition 3.2.1 written out. Part (c) is not needed, so the file assumes less than the thesis proves. The file checks the conclusion for one hypergraph with four hyperedges (`F0_szestopalow`). This is a theorem of [Szestopalow, Matchings and Covers in Hypergraphs, PhD thesis, University of Waterloo (2016)](https://uwspace.uwaterloo.ca/handle/10012/10497). It is not published in a journal, as far as we could find. It is not proved here.

## What is not proved here

- Theorem 3.2.2 of Szestopalow's thesis. The file takes it as a hypothesis.
- Tuza's question for graphs that need five or more colours, except those with an edge colouring as above.
- A useful value of c. The file only states that some c > 0 works. The wheel with five spokes has ν = 2, τ = 3 and κ = 0, so c cannot be larger than 1/2. That example is not in Lean.

## Credits

- The plan of the proof follows Chapter 3 of Szestopalow's thesis, which treats the case τ = 2ν. That chapter has the paths and cycles, the choice with as many paths as possible, and models for several of the exchanges. The counts for τ below 2ν are ours, as far as we could find. See https://uwspace.uwaterloo.ca/handle/10012/10497
- The description of the hypergraphs with τ = 2ν, which the thesis proves again, is due to Haxell, Narins and Szabó. See https://arxiv.org/abs/1401.0171

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos167.FourColorableStability.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos167.main
#print axioms Erdos167.main
```

This is the SHA-256 of the file that was checked.

```
65c875df3c1332cb0561e4145d6c82b0b223c731acff2ebc1c01dff0fbf336e1  Main.lean
```
