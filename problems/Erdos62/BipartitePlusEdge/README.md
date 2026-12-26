# Erdős problem 62, BipartitePlusEdge

**One graph with chromatic number ℵ₁ omits, for every g, a 3-chromatic bipartite graph plus one edge, of girth at least g and bounded degree.**

[All results](../../../README.md), [everything on problem 62](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 62? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos62.BipartitePlusEdge.omits_bipartite_plus_edge` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 24 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 205 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

There are a graph G with chromatic number exactly ℵ₁ and a number D with the following property. For every number g there are a finite bipartite graph B and two vertices u and v of B such that the graph B + uv, which is B with the edge uv added, has chromatic number 3, girth at least g and maximum degree at most D, and G does not contain B + uv. To contain a graph means to have a copy of it, which is an injective map that sends edges to edges. The copy does not have to be induced. The girth is the length of a shortest cycle. The graph G and the number D are chosen before g.

## What was known before

The theorem is new, as far as we could find. The comparison with a paper of Hajnal and Komjáth of 1984, which we could not open and know only through other papers, is the weakest point of that claim. According to [the notes of Juan Rusakiewicz](https://github.com/jrusakie/erdos62-partial-results/blob/main/RESEARCH.md), page 48 of that paper has a conjecture on obligatory families. We have not read it, and it could be the very question answered here. Erdős and Hajnal proved in 1966 that a finite graph is contained in every graph of uncountable chromatic number if and only if it is bipartite, as quoted in [the survey of Reiher](https://arxiv.org/abs/2403.13571), Corollary 3.18. So one added edge is the least possible. Erdős wrote in 1987 that every graph with chromatic number ℵ₁ probably contains all graphs with chromatic number 4 and sufficiently large girth. We know this from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/62.lean). His next sentence, which we saw only as copied in those notes, is "An old result of Hajnal, Shelah and myself shows this for three-chromatic graphs." It can be read in two ways. If it is about the critical graphs with chromatic number 3, which are the odd cycles, it is true. That every graph of uncountable chromatic number contains all long odd cycles is what the survey of Reiher (Theorem 3.19) and a survey of Komjáth (Discrete Math. 311 (2011), p. 1449) credit to those three authors. If it is about all finite graphs with chromatic number 3 and large girth, it is false by this theorem. We do not know which he meant, and we do not claim to refute a published result. On 17 December 2026 [Scott Brown](https://github.com/Presencis-com/erdos-62-large-girth-disproof) refuted the prediction about chromatic number 4 in Lean, with one graph with chromatic number ℵ₁ that omits, for every g, some finite graph with chromatic number 4 and girth at least g. His graph contains every finite graph that can be coloured with 3 colours, so it does not give this theorem. On 18 December 2026 [Lean4Human](https://github.com/lean4human/L4H-20261216-021734-DBF6-FiniteFourChromaticSubgraphsOfLargeGirth), in its pull request 2, gave the same refutation in Lean with another graph. With three parts in place of four, its argument also omits some finite graph with chromatic number 3 and girth at least g, for every g. So the number 3 alone is not new. Nor is the bounded degree, since the constructions in both of those proofs already cap the degrees by a constant that does not depend on g, though neither theorem states it. What is new, as far as we could find, is that one edge added to a bipartite graph is enough. The graph of Lean4Human contains all the graphs B + uv of this theorem that have girth at least 5, so it does not give this theorem either.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos62.BipartitePlusEdge.omits_bipartite_plus_edge : ∃ V G,
  Erdos62.BipartitePlusEdge.chromaticCardinal G = aleph 1 ∧
    ∃ D,
      ∀ (g : ℕ),
        ∃ n B u v,
          B.IsBipartite ∧
            (B ⊔ edge u v).chromaticNumber = 3 ∧
              g ≤ (B ⊔ edge u v).girth ∧ (B ⊔ edge u v).maxDegree ≤ D ∧ ¬(B ⊔ edge u v).IsContained G
```

To read it:

- `¬B ⊔ edge u v ⊑ G` means that G does not contain B ⊔ edge u v. The union is read first, then `⊑`, and the negation applies to all of it.
- `H ⊑ G` means that there is an injective map from the vertices of H to those of G that sends edges to edges. The copy need not be induced.
- `edge u v` is the graph whose only edge is uv, and it has no edge when u = v. If u = v, or if uv is already an edge of B, then B ⊔ edge u v is B. That cannot happen here, because B has chromatic number at most 2 and the union has chromatic number 3.
- In Mathlib the `girth` of a graph with no cycle is 0. That cannot happen here either, because a graph with no cycle can be coloured with 2 colours.
- `ℵ_ 1` is the cardinal ℵ₁. The types of V, G, n, B, u and v are not printed. V is a type in the lowest universe, B is a graph on the vertices 0, ..., n − 1, and D and n are natural numbers.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos62.BipartitePlusEdge.chromaticCardinal`. The chromatic number of G as a cardinal, which is the least cardinality of a set of colours with which G has a proper colouring. The number `chromaticNumber` of Mathlib does not tell infinite cardinals apart.

## How the proof goes

The vertices of G are the ordered pairs of distinct functions x, y from a well-ordered set of size 2^ℵ₀ to a set K of size ℵ₁. The tag of (x, y) is the value of x at the first place where x and y differ. Two pairs are adjacent if the end of one is the start of the other and their tags differ (`host`). The tags colour G with ℵ₁ colours. A recursion on the well-order (`diagonal`) shows that countably many colours are not enough (`host_no_nat`). A copy of a graph H in G gives two maps a and d on the vertices of H with a(w) ≠ d(w), with distinct pairs (a(w), d(w)), and with d(w) = a(w') or d(w') = a(w) for each edge ww' (`ArcRep`). The graph B has large girth, bounded degree and an edge between any two large sets on opposite sides (`exists_base`). In such a graph the values of d on one side and of a on the other are mostly equal to one point x (`dominant`). The exceptions form a small set in which every vertex has at most one neighbour outside the set (`no_rep_of_dominant`). The union of all small sets of that kind is again small (`closed_slight` and `exists_largest`), and it does not depend on the copy. If u and v are on the same side and outside that union, the edge uv cannot be represented (`no_rep`). They can also be chosen far apart, which keeps the girth large (`exists_pair`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Both questions of the problem. The theorem is about the finite subgraphs of one graph, and the problem asks for a common subgraph of two graphs.
- The value of D. The statement says only that some D exists. The proof in this file uses 11985409. The smaller value 86401 in the submission is not in Lean.
- The remarks of the submission, on the graphs of Scott Brown and of Lean4Human, on how the theorem of Scott Brown follows from this one, and on larger cardinals.

## Credits

- The definition `Erdos62.BipartitePlusEdge.ScottBrown.construct` comes from [erdos-62-large-girth-disproof, PresencisProofs/Erdos62LargeGirth.lean, by Scott Brown (Presencis Ltd)](https://github.com/Presencis-com/erdos-62-large-girth-disproof/blob/49bf5c0e320d6b2c9448c1fc641db7c1556da615/PresencisProofs/Erdos62LargeGirth.lean). This covers every definition and lemma in the namespace Erdos62.BipartitePlusEdge.ScottBrown from Full to construct, which is the greedy construction of a graph with large girth. Its comments were removed. The set of parts was Fin 4 and is now any type. The lemma construct now also states the bound on the degrees. Some definitions are marked noncomputable, two names of lemmas of Lean were updated, and two lemmas no longer assume that the graph is finite. License: Apache-2.0 — Scott Brown (Presencis Ltd), as its README says. The file itself has no copyright line. Apache License, Version 2.0.
- The definition `Erdos62.BipartitePlusEdge.ScottBrown.split` comes from [erdos-62-large-girth-disproof, PresencisProofs/Erdos62LargeGirth.lean, by Scott Brown (Presencis Ltd)](https://github.com/Presencis-com/erdos-62-large-girth-disproof/blob/49bf5c0e320d6b2c9448c1fc641db7c1556da615/PresencisProofs/Erdos62LargeGirth.lean). This is his lemma split_eq. The constants 4 and 4 became 3 and 2, the conclusion is now a choice between a common value and two sets with no common value, and the cases of the proof were put in another order. License: Apache-2.0 — Scott Brown (Presencis Ltd), as its README says. The file itself has no copyright line. Apache License, Version 2.0.
- The definition `Erdos62.BipartitePlusEdge.ScottBrown.chromaticCardinal_eq` comes from [erdos-62-large-girth-disproof, PresencisProofs/Erdos62LargeGirth.lean, by Scott Brown (Presencis Ltd)](https://github.com/Presencis-com/erdos-62-large-girth-disproof/blob/49bf5c0e320d6b2c9448c1fc641db7c1556da615/PresencisProofs/Erdos62LargeGirth.lean). This is his lemma host_chromatic, stated for any graph that has a colouring with ℵ₁ colours and none with countably many. License: Apache-2.0 — Scott Brown (Presencis Ltd), as its README says. The file itself has no copyright line. Apache License, Version 2.0.
- The definition `Erdos62.BipartitePlusEdge.ScottBrown.girth_of_clean` comes from [erdos-62-large-girth-disproof, PresencisProofs/Erdos62LargeGirth.lean, by Scott Brown (Presencis Ltd)](https://github.com/Presencis-com/erdos-62-large-girth-disproof/blob/49bf5c0e320d6b2c9448c1fc641db7c1556da615/PresencisProofs/Erdos62LargeGirth.lean). This is his lemma clean_girth, with 2 colours instead of 3. It uses a theorem of Mathlib on graphs without cycles instead of his lemma forest_color. License: Apache-2.0 — Scott Brown (Presencis Ltd), as its README says. The file itself has no copyright line. Apache License, Version 2.0.
- The graph G is a variant of the graph of Scott Brown, whose vertices are ordered pairs of distinct points with a free tag. Here the tag is a function of the pair. Three more ideas are his: the set of the colours of the pairs that start at a point (his `host_no_nat`), an edge between any two large sets in different parts (his `Full`), and the plan of turning a copy into two maps a and d and using the same obstruction for the chromatic number (his `no_arcs`). See https://github.com/Presencis-com/erdos-62-large-girth-disproof
- Lean4Human refuted the same sentence of Erdős with another graph, whose vertices are increasing pairs with a free tag. Nothing here is taken from it. See https://github.com/lean4human/L4H-20261216-021734-DBF6-FiniteFourChromaticSubgraphsOfLargeGirth
- The definition of `chromaticCardinal` follows the one in Formal Conjectures. See https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos62.BipartitePlusEdge.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos62.BipartitePlusEdge.omits_bipartite_plus_edge
#print axioms Erdos62.BipartitePlusEdge.omits_bipartite_plus_edge
```

This is the SHA-256 of the file that was checked.

```
2e6035dd4e9f6b493ebf6e8d601351558be27076c95951bae0ae1b495a22d3dd  Main.lean
```
