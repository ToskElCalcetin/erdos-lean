# Erdős problem 167, WeightedFourColorableStability

**One constant c > 0 gives τ_w ≤ 2ν_w − c(ν_w − κ_w) for every weighted graph with χ ≤ 4, from a theorem about 3-partite hypergraphs.**

[All results](../../../README.md), [everything on problem 167](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 167? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos167.WeightedFourColorableStability.main` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 399 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Give every edge e of a finite graph G a weight w(e) in {0, 1, 2, …}. Choose triangles of G, the same triangle more than once if you like, so that every edge e lies in at most w(e) of them. The largest number of triangles in such a choice is ν_w. The number κ_w is defined in the same way with copies of K₄, the complete graph on four vertices. The number τ_w is the least total weight of a set of edges that contains an edge of every triangle whose three edges have positive weight. Theorem 1 gives one constant c > 0 with τ_w ≤ 2ν_w − c(ν_w − κ_w) for all weights on every finite graph whose vertices can be coloured with four colours so that neighbours differ. The same c works if the edges can be coloured with three colours so that every triangle gets all three. So if τ_w is close to 2ν_w, then almost ν_w copies of K₄ can be chosen. If all weights are 1, these are the usual numbers for triangles and copies of K₄ with no common edges. Theorem 1 follows from Theorem 2, which is about hypergraphs. Let H be a finite set of triples with one vertex in each of three classes. Let ν be the largest number of triples of H with no common vertex, and τ the least number of vertices that meet all triples of H. A loose 3-cycle is a set of three triples that meet pairwise in three different vertices. Let κ be the largest number of loose 3-cycles in H with no common vertex. Suppose that the three other vertices of every loose 3-cycle in H form a triple of H. Then ν − κ ≤ C(2ν − τ), with one constant C for all H. Corollary 3 says that τ ≤ (2 − c)ν, with one constant c > 0, if H has no loose 3-cycle. The constants are far from the best possible, and we did not try to improve them.

## What was known before

Tuza asked whether τ ≤ 2ν for every graph, with all weights equal to 1. [Chapuy, DeVos, McDonald, Mohar and Scheide](https://arxiv.org/abs/1012.0372) study the question with weights. For 3-partite hypergraphs τ ≤ 2ν is a theorem of Aharoni (Combinatorica, 2001), and for graphs whose vertices can be coloured with four colours the bound is due to Aparna Lakshmanan, Bujtás and Tuza (Graphs and Combinatorics, 2012). We did not open these two papers and know them from [the thesis of Szestopalow](https://uwspace.uwaterloo.ca/handle/10012/10497). [Haxell, Narins and Szabó](https://arxiv.org/abs/1401.0171) describe the 3-partite hypergraphs with τ = 2ν, and [a text by AI Math Experiments](https://zenodo.org/records/23774236) states that they have ν loose 3-cycles with no common vertex. The thesis asks in its Chapter 7 for a stable version of that description. [Haxell and Narins](https://arxiv.org/abs/1701.06451) prove one under conditions on the degrees. [Haxell, Kostochka and Thomassé](https://kostochk.web.illinois.edu/docs/accepted/frac-ht.pdf) prove a result of this type for all graphs and the fractional version of τ. Some cases of Corollary 3 were known, with better constants. They are tripartite graphs (Theorem 4.1.5 of the thesis), planar graphs without K₄ ([Haxell, Kostochka and Thomassé](https://kostochk.web.illinois.edu/docs/accepted/plan-ht.pdf)) and hypergraphs made of the pairs in a 3-partite hypergraph ([Aharoni and Zerbib](https://arxiv.org/abs/1611.07497)). Our result `FourColorableStability`, in this repository, has Theorem 1 with all weights equal to 1, and Theorem 2 for hypergraphs in which two triples share at most one vertex. As far as we could find, the three theorems of this file are new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos167.WeightedFourColorableStability.main : Erdos167.WeightedFourColorableStability.Theorem1 ∧
  Erdos167.WeightedFourColorableStability.Theorem2 ∧ Erdos167.WeightedFourColorableStability.Corollary3
```

To read it:

- `Theorem1`, `Theorem2` and `Corollary3` are names for three statements. The list of definitions below says what each of them states.
- In the three statements the numbers are turned into real numbers before they are subtracted, so a difference may be negative.
- The largest and least values are written with `sSup` and `sInf`, on sets of natural numbers. These sets are never empty, and those under `sSup` are bounded, because graphs and hypergraphs are finite. So the values are true maxima and minima.
- The weight is a function on all pairs of vertices. Its values on pairs that are not edges of G play no role.
- The theorem has no hypothesis. `SzestopalowTheorem322` states a theorem of Szestopalow, and the file proves it as `szestopalow`.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos167.WeightedFourColorableStability.Theorem1`. The statement about graphs. There is a real number c > 0 such that, for every finite graph G and every weight w with values in the natural numbers, if G can be coloured with four colours or satisfies `RainbowTriangles`, then `weightedTriangleCover G w` ≤ 2 · `weightedCliquePacking G w 3` − c · (`weightedCliquePacking G w 3` − `weightedCliquePacking G w 4`).
- `Erdos167.WeightedFourColorableStability.Theorem2`. The statement about hypergraphs. There is a real number C such that every finite set H of triples with `PropertyX` satisfies `matchingNumber H` − `packingNumberR H` ≤ C · (2 · `matchingNumber H` − `coverNumber H`).
- `Erdos167.WeightedFourColorableStability.Corollary3`. There is a real number c > 0 such that every finite set H of triples that contains no loose 3-cycle satisfies `coverNumber H` ≤ (2 − c) · `matchingNumber H`.
- `Erdos167.WeightedFourColorableStability.weightedCliquePacking`. The largest number of cliques with k vertices in a choice with `IsWeightedCliquePacking`, counted with repetition. It is ν_w for k = 3 and κ_w for k = 4. For K₄ with all weights equal to 2, ν_w = 4 and κ_w = 2 (`k4_triangle_packing`, `k4_k4_packing`).
- `Erdos167.WeightedFourColorableStability.IsWeightedCliquePacking`. A list of cliques of G with k vertices, in which a clique may appear several times, such that every edge e of G lies in at most w(e) of them.
- `Erdos167.WeightedFourColorableStability.weightedTriangleCover`. τ_w, the least total weight of a set of edges with `IsWeightedTriangleCover`. For K₄ with all weights equal to 2 it is 4 (`k4_triangle_cover`). If all weights are 0, then τ_w = ν_w = 0 (`zero_weight`).
- `Erdos167.WeightedFourColorableStability.IsWeightedTriangleCover`. A set of edges of G that contains an edge of every triangle whose three edges have positive weight.
- `Erdos167.WeightedFourColorableStability.RainbowTriangles`. The edges of G can be coloured with three colours so that the three edges of every triangle get different colours.
- `Erdos167.WeightedFourColorableStability.Disj`. Two triples have no common vertex. The three classes of vertices are three types A, B and C, and a triple is an element of A × B × C.
- `Erdos167.WeightedFourColorableStability.IsMatching`. A set of triples such that no two of them have a common vertex.
- `Erdos167.WeightedFourColorableStability.matchingNumber`. ν(H), the largest number of triples of H such that no two have a common vertex.
- `Erdos167.WeightedFourColorableStability.IsCover`. A set of vertices that contains at least one vertex of every triple of H.
- `Erdos167.WeightedFourColorableStability.coverNumber`. τ(H), the least number of vertices that meet every triple of H.
- `Erdos167.WeightedFourColorableStability.IsR`. A loose 3-cycle, the three triples (a, b, c′), (a, b′, c) and (a′, b, c) with a ≠ a′, b ≠ b′ and c ≠ c′. Any two of them have exactly one common vertex, and these three common vertices are different.
- `Erdos167.WeightedFourColorableStability.PropertyX`. If H contains the three triples of a loose 3-cycle as in `IsR`, then it also contains (a′, b′, c′), the triple of their three other vertices.
- `Erdos167.WeightedFourColorableStability.packingNumberR`. κ(H), the largest number of loose 3-cycles in H such that no two of them have a common vertex. For a loose 3-cycle together with its fourth triple, ν = 1, τ = 2 and κ = 1 (`F0_matching`, `F0_cover`, `F0_packing`).
- `Erdos167.WeightedFourColorableStability.SzestopalowTheorem322`. The statement of Theorem 3.2.2 of the thesis of Szestopalow, with its Definition 3.2.1 written out. Every H contains two disjoint matchings M₁ and M₂ with |M₁| + |M₂| at least τ(H), such that every vertex of the first class lies in at most one triple of M₁ and M₂ together, and so does every pair of vertices from the other two classes. The file proves it (`szestopalow`).

## How the proof goes

For Theorem 1, replace every edge e by w(e) copies. Take the copies as vertices of a hypergraph and all copies of triangles as its triples (`TW`). Three triangles that meet pairwise in three different edges lie in a K₄, whose fourth triangle is also there, and this gives the condition of Theorem 2 (`TH_X`, `TW_X`). The numbers of the hypergraph bound those of the graph (`nu_le`, `kappa_le`, `tau_le`). For Theorem 2, the theorem of Szestopalow gives two matchings whose union consists of paths and cycles. After one triple is removed from each path with an odd number of them, this family still has at least 2(τ − ν) triples. Among all families of this kind with at least that many triples, we take one with as many paths as possible (`exists_sys`). A matching becomes larger when some of its triples can be exchanged for a greater number of others. After removing a set of vertices whose size is at most a constant times 2ν − τ, no such exchange with few triples is left (`exists_ctx`). This forces the shape of the triples around a path (`Ctx.lemA`, `Ctx.lemA'`, `Ctx.lemB`). Counting with König's theorem, which the file proves (`konig`), shows that all but a few paths have two triples and give a loose 3-cycle (`Env.c43`, `Env.c5`). Some paths allow no exchange at all, and the count pays for them (`Env.exc_sp`, `Env.link`). The paths and cycles that remain are bounded in `Env.s63`, `Env.s64`, `Env.s71` and `Env.s84`, and `central` joins the counts. The first part of the file proves the theorem of Szestopalow (`Szestopalow322.theorem322`). His thesis uses the topology of the complex of independent sets of a graph. The file uses homology with coefficients modulo 2, written out by hand (`deleteOrExplode`, `twin_acy`, `fullyColoured`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Tuza's question for graphs that need five or more colours, except those with an edge colouring as above.
- A useful value of c. The file only states that some c > 0 works. The wheel with five spokes has ν = 2, τ = 3 and κ = 0, so c cannot be larger than 1/2. That example is not in Lean.
- Theorem 2 without the condition `PropertyX`. We do not know if it holds.

## Credits

- The first part of the file, `Szestopalow322`, proves Theorem 3.2.2 of Michael Szestopalow, Matchings and Covers in Hypergraphs, PhD thesis, University of Waterloo, 2016. The theorem is his, and so is the graph with two copies of every triple (`twin`) that the proof uses. See https://uwspace.uwaterloo.ca/handle/10012/10497
- The plan of the proof of Theorem 2 follows Chapter 3 of the same thesis, which treats the case τ = 2ν. That chapter has the paths and cycles, the choice with as many paths as possible, and models for several of the exchanges. The counts for τ below 2ν are ours, as far as we could find. See https://uwspace.uwaterloo.ca/handle/10012/10497
- The two topological theorems behind Theorem 3.2.2 are Theorems 1.6 and 6.1 of Haxell, Narins and Szabó. The file proves versions of them with homology. For the first one such a version is due to Meshulam (Domination numbers and homology, J. Combin. Theory Ser. A, 2003), a paper that we did not open and know from the one linked here. See https://arxiv.org/abs/1401.0169
- The description of the hypergraphs with τ = 2ν, which the thesis proves again, is due to Haxell, Narins and Szabó. See https://arxiv.org/abs/1401.0171
- Replacing every edge by copies, to pass from weights to a hypergraph without weights, is in Chapuy, DeVos, McDonald, Mohar and Scheide. See https://arxiv.org/abs/1012.0372
- The colouring of the edges of a graph with four vertex colours, so that every triangle gets three colours, is in Lemma 4.2 of a text by AI Math Experiments. See https://zenodo.org/records/23774236

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos167.WeightedFourColorableStability.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos167.WeightedFourColorableStability.main
#print axioms Erdos167.WeightedFourColorableStability.main
```

This is the SHA-256 of the file that was checked.

```
85955c36b3cfd0d06331df0ed43a014b06cda410c02cafd4368ef3a7d6c8e5c1  Main.lean
```
