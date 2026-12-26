# Erdős problem 65, LargeGirth

**For fixed α > 1, graphs with at least α|V| edges and girth g have a sum of reciprocals of cycle lengths that grows linearly in g.**

[All results](../../../README.md), [everything on problem 65](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 65? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos65.LargeGirth.large_girth` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 147 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a finite graph G, let s(G) be the sum of 1/ℓ over the numbers ℓ that are the length of some cycle of G, where each length counts once. The girth is the length of the shortest cycle. Fix a real number α > 1, let K be 1/(α − 1) rounded up, and let f*(g, α) be the infimum of s(G) over the graphs with more than α|V| edges and girth more than g. The theorem has four parts. First, if g is at least 1602K², every graph with at least one vertex, at least α|V| edges and girth at least g has s(G) at least g/(40000K³). Second, for every real B there is g₀ such that s(G) is at least B for every graph with at least α|V| edges and girth at least g₀. Third, if g is at least 1602K², then f*(g, α) is between g/(40000K³) and g·ln(⌈4α⌉ + 1). Fourth, f*(g, α) tends to infinity with g. No other theorem is taken for granted.

## What was known before

[Voigt](https://mat.univie.ac.at/~slc/opapers/sc06voigt.pdf), reporting in 1982 on joint work with Gyárfás and Prömel, defined f*(g, α) and asked on page 111 whether it is bounded as g tends to infinity, for fixed α > 1. [Psykovsky](https://zenodo.org/records/25189121) proved in his Theorem 7.1 a lower bound for the sum when the minimum degree is at least 4 and the girth is large, and that bound does not grow with the girth. When α is above a constant that is not computed, linear growth follows from Theorem 2.7 of [Liu and Montgomery](https://arxiv.org/abs/2010.15802), though they do not state it. We found no answer for α near 1. We did not open the paper of Gyárfás, Prömel, Szemerédi and Voigt in Combinatorica (1985) or the survey of Verstraëte (2016), so we do not know if one of them answers the question.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos65.LargeGirth.large_girth : ∀ {α : ℝ},
  1 < α →
    (∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V) (g : ℕ),
        1602 * ⌈1 / (α - 1)⌉₊ ^ 2 ≤ g →
          α * ↑(Fintype.card V) ≤ ↑G.edgeSet.ncard →
            ↑g ≤ G.egirth → ↑g / (40000 * ↑⌈1 / (α - 1)⌉₊ ^ 3) ≤ Erdos65.LargeGirth.reciprocalSum G) ∧
      (∀ (B : ℝ),
          ∃ g₀,
            ∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V),
              α * ↑(Fintype.card V) ≤ ↑G.edgeSet.ncard → ↑g₀ ≤ G.egirth → B ≤ Erdos65.LargeGirth.reciprocalSum G) ∧
        (∀ (g : ℕ),
            1602 * ⌈1 / (α - 1)⌉₊ ^ 2 ≤ g →
              ↑(↑g / (40000 * ↑⌈1 / (α - 1)⌉₊ ^ 3)) ≤ Erdos65.LargeGirth.fStar α g ∧
                Erdos65.LargeGirth.fStar α g ≤ ↑(↑g * Real.log (↑⌈4 * α⌉₊ + 1))) ∧
          Filter.Tendsto (Erdos65.LargeGirth.fStar α) Filter.atTop (nhds ⊤)
```

To read it:

- `⌈1 / (α - 1)⌉₊` is K, the real number 1/(α − 1) rounded up to a natural number. The other divisions are also of real numbers.
- `G.egirth` is the girth. It is infinite when G has no cycles, but a graph with at least α|V| edges always has one.
- `G.edgeSet.ncard` is the number of edges and `Fintype.card V` is the number of vertices.
- `fStar α g` is an extended real number, and `⊤` is plus infinity. The last line says that f*(g, α) tends to infinity with g.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos65.LargeGirth.cycleLengths`. `cycleLengths G` is the set of the numbers that are the length of some cycle of G. For a triangle it is {3}.
- `Erdos65.LargeGirth.reciprocalSum`. `reciprocalSum G` is the sum of 1/ℓ over the elements ℓ of `cycleLengths G`. For a triangle it is 1/3.
- `Erdos65.LargeGirth.fStar`. `fStar α g` is the infimum of `reciprocalSum G` over the graphs G on the vertices 0, …, n − 1, for all n, with more than α·n edges and girth more than g. The case n = 0 never counts, because 0 edges are not more than 0. It is Voigt's f*(g, α).

## How the proof goes

Take a smallest induced subgraph with at least α|V| edges. Its degrees are at least 2 and every path with K vertices has a vertex of degree at least 3 (`minimal_case`). A random walk goes to a neighbour other than the one it came from, and `Mv G h` is the largest probability that its first h steps are a path to a given vertex. The lemma `lemma_R` bounds `Mv G h` by smaller cases when h is not close to half of a cycle length. It compares pairs of paths with the same ends, with `claim_one` and `pair_geom` for how they can meet. If the sum were small, `decay` would give exponential decay of `Mv G h`, and by `survive` and `alive` the walk would never repeat a vertex, which is impossible in a finite graph. The lemma `core` puts this together. The upper bound, `fStar_le`, uses a graph with the most edges among those with bounded degrees and no short cycles (`exists_dense`). That is a classical argument, usually credited to Erdős and Sachs, whose paper we did not open.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The second part of Problem 65, on whether a complete bipartite graph minimises the sum. The theorem says nothing about it.
- The best dependence on α. The lower and the upper bound in the third part differ by a factor that depends on α.

## Credits

- The question and the function f* are of Voigt, on joint work with Gyárfás and Prömel. See https://mat.univie.ac.at/~slc/opapers/sc06voigt.pdf
- The method comes from the proof of Theorem 7.1 of Psykovsky. The walk without immediate reversal, the quantity `Mv`, the function `Un`, the count of pairs of paths by their meetings, the use of the short geodesic, the comparison function `ph` and the survival argument are his. The blocks of steps, the classes along the geodesic, the larger set of exceptional lengths and the growth with the girth are ours. See https://zenodo.org/records/25189121

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos65.LargeGirth.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos65.LargeGirth.large_girth
#print axioms Erdos65.LargeGirth.large_girth
```

This is the SHA-256 of the file that was checked.

```
ec1c0850eafb1a405b8e8cf25349438c2ae4282b034d932a14613f13d26f5506  Main.lean
```
