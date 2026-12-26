# Erdős problem 760, CochromaticHalf

**Every graph with chromatic number m has a subgraph with cochromatic number at least m/(2 log₂ m + 6√(log₂ m) + 16).**

[All results](../../../README.md), [everything on problem 760](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 760? | **Yes** |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos760.CochromaticHalf.cochromatic_half` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 146 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

The cochromatic number of a graph H is the least number of classes in a partition of its vertices in which every class is a clique (all its vertices are pairwise adjacent) or an independent set (no two of its vertices are adjacent). Let G be a finite graph with chromatic number m ≥ 2. Then some of the edges of G can be deleted so that the graph H that is left has cochromatic number at least m/(2 log₂ m + 6√(log₂ m) + 16). For large m this is close to m/(2 log₂ m). A second theorem in the file, `cochromatic_half_asymptotic`, says it with a limit. For every ε > 0 and every large enough m, some H has cochromatic number at least (1/2 − ε)·m/log₂ m.

## What was known before

The question of the problem was already answered, with yes, by Alon, Krivelevich and Sudakov ([Subgraphs with a large cochromatic number](https://web.math.princeton.edu/~nalon/PDFS/cochrom2.pdf), J. Graph Theory 25 (1997), 295–297), with the constant 1/4 + o(1) in front of m/log₂ m. The theorem here is a short consequence of their paper. It changes the constant to 1/2 − o(1), and we found no earlier statement of that. [Gimbel, Kündgen and Molloy](https://arxiv.org/abs/1906.05504) have a fractional version, also with 1/4. Del Vecchio and Aristotle have a [Lean proof](https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos760.lean) with another constant. We did not open the survey of Gimbel, Some of my favorite coloring problems for graphs and digraphs (2016), which cites the 1997 paper.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos760.CochromaticHalf.cochromatic_half : ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (m : ℕ),
  2 ≤ m →
    G.chromaticNumber = ↑m →
      ∃ H ≤ G, ↑m / (2 * Real.logb 2 ↑m + 6 * √(Real.logb 2 ↑m) + 16) ≤ ↑(Erdos760.CochromaticHalf.cochromaticNumber H)
```

To read it:

- `H ≤ G` means that H has the same vertices as G and that every edge of H is an edge of G. So H is a subgraph with all the vertices.
- `G.chromaticNumber = ↑m` says that the chromatic number is finite and equal to the natural number m.
- The division, the square root and the inequality are of real numbers. `Real.logb 2 ↑m` is the logarithm of m in base 2.
- `cochromaticNumber H` is the infimum of a set of natural numbers. The set is not empty because the graph is finite, so the infimum is its least element.
- For m ≤ 40 the lower bound is below 1 and says nothing.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos760.CochromaticHalf.Cocolorable`. Cocolorable H k says that the vertices of H can be put in k classes, some of them maybe empty, so that every class is a clique or an independent set of H
- `Erdos760.CochromaticHalf.cochromaticNumber`. cochromaticNumber H is the least k with Cocolorable H k, the number ζ(H) of the problem

## How the proof goes

Suppose that every H ≤ G has a partition into z classes, with z too small. The lemma `round` deletes edges at random so that, inside a given set W of vertices, the cliques that are left are small and every set that becomes independent needed few colors in G. Its probability part is `bad_lt`, a count over functions from the pairs of vertices to `Fin Q`, which uses `count` and `edges_card`. The coloring part is `col_of_sparse`. The lemma `split` takes a partition of H into z classes, pays for the independent ones with few colors, and keeps only the cliques, which cover few vertices. `core` does this three times. First nothing is deleted, and at most m²/4 vertices are left. Then each edge is deleted with the small probability 2^(−t), where t is about √(log₂ m), and m^(1+o(1)) vertices are left. Last, each edge is deleted with probability 1/2, and now cliques and independent sets both cost about 2 log₂ m colors. The sum is less than m, a contradiction. `cochromatic_half` chooses the numbers.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The Observation of the submission, limsup f(m) log₂ m/m = limsup (log₂ R(k,k))/k, where f(m) is the largest cochromatic number over the graphs with m vertices and R(k,k) is the diagonal Ramsey number. It is proved there only in words.
- The best constant in front of m/log₂ m. It is not known, and it lies between 1/2 and 2.

## Credits

- The first and the last of the three rounds are Lemma 2.1 and Lemma 2.2 of Alon, Krivelevich and Sudakov. The first keeps only the cliques of a partition. The second deletes each edge with probability 1/2 and bounds the independent sets through subgraphs of large minimum degree. The round in the middle uses the same two ideas with a small probability. See https://web.math.princeton.edu/~nalon/PDFS/cochrom2.pdf
- Bukh, Krivelevich and Narayanan, in their Proposition 3.1, already use the argument for independent sets with any probability p. See https://arxiv.org/abs/2312.08340

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos760.CochromaticHalf.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos760.CochromaticHalf.cochromatic_half
#print axioms Erdos760.CochromaticHalf.cochromatic_half
```

This is the SHA-256 of the file that was checked.

```
9dd7386d99a38fb87ee6b229abecf349fa796c9993e6010245b180daac147a52  Main.lean
```
