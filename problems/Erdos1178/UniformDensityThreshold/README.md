# Erdős problem 1178, UniformDensityThreshold

**For k ≥ 7, a linear triple system on n points with no k triples on k + 3 points has at most (8k − 30)/(9(9k − 31)) n² + 7kn triples.**

[All results](../../../README.md), [everything on problem 1178](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1178? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1178.UniformDensityThreshold.card_le_of_not_hasConfiguration` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 172 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [vt2nuy](https://erdosproblemaday.com/submission/vt2nuy) |

## In words

Take n points and a family H of sets of three points, called triples, in which two different triples share at most one point. Let k ≥ 7 be a whole number. Suppose that no k triples of H together cover at most k + 3 points. Then H has at most a_k n² + 7kn triples, where a_k = (8k − 30)/(9(9k − 31)). The number a_k is less than 8/81 for every k ≥ 7. A family of this kind can never have more than n(n − 1)/6 triples, so for large n the theorem says that a share of 6a_k of that maximum already forces k triples on k + 3 points, up to a term that tends to 0. The share 6a_k is less than 16/27 for every k ≥ 7. The theorem holds for every n and assumes no theorem from a paper.

## What was known before

Brown, Erdős and Sós conjectured that for each k ≥ 3 every such family has o(n²) triples, also when two triples may share two points. Ruzsa and Szemerédi proved it for k = 3. We quote both papers from Santos and Tyomkyn and did not open them. The conjecture is open for every k ≥ 4, and there the known results give a constant in front of n². [Gishboliner and Solymosi](https://arxiv.org/abs/2606.25931) proved the bound (k − 2)/(9(k − 1)) n² + n/3 for k ≥ 3 and n ≥ k − 1. [Wu and Peng](https://doi.org/10.5281/zenodo.25067086) proved the constant (r² − 2r + 2)/(9(r² − r + 2)) with r = k − 1 for k ≥ 7, and 4/43 for k = 8. Theirs also holds for families in which two triples may share two points. Both constants tend to 1/9 as k grows. [Santos and Tyomkyn](https://arxiv.org/abs/2508.09841) proved that, for every k ≥ 4 and large n, any fixed share above 4/5 of the maximum is enough. For k = 7 the constant a_k = 13/144 is already that of Wu and Peng. For every k ≥ 8 it is smaller than all of these, but only for families in which two triples share at most one point. As far as we could find, it is new for k ≥ 8, and so is a single constant below 1/9 that works for every k ≥ 7.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos1178.UniformDensityThreshold.card_le_of_not_hasConfiguration : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] (H : Finset (Finset V)) (k : ℕ),
  7 ≤ k →
    Erdos1178.UniformDensityThreshold.IsLinearTripleSystem H →
      ¬Erdos1178.UniformDensityThreshold.HasConfiguration H k →
        ↑H.card ≤ (8 * ↑k - 30) / (9 * (9 * ↑k - 31)) * ↑(Fintype.card V) ^ 2 + 7 * ↑k * ↑(Fintype.card V)
```

To read it:

- `Fintype.card V` is n, the number of points, and `H.card` is the number of triples.
- `↑` turns a natural number into a real number. The quotient, the differences and the products on the right side are between real numbers. As k ≥ 7, the denominator is positive.
- `¬` means not. The hypothesis says that `HasConfiguration H k` is false.
- When n = 0 there are no points and no triples. The theorem covers that case too.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1178.UniformDensityThreshold.IsLinearTripleSystem`. `IsLinearTripleSystem H` says that every member of H has exactly three points and that two different members share at most one point.
- `Erdos1178.UniformDensityThreshold.HasConfiguration`. `HasConfiguration H k` says that some k different triples of H together cover at most k + 3 points.

## How the proof goes

The proof takes a smallest set of points on which the theorem fails, so every point there is in many triples. Then j triples with 2 ≤ j < k always cover at least j + 3 points (`sparse`). Otherwise a simple count on graphs (`few_edges`) adds k − j more triples and gives k triples on k + 3 points. Next, look at the ordered pairs of triples that share a point. Three triples that meet two by two in three different points are called a triangle. A block is a smallest nonempty set of pairs that is closed under swapping a pair and under changing one triple of a pair for the third triple of a triangle. A block is built by adding one triple at a time, and each new triple brings exactly one new point (`grow`). The lemma `step` follows a weighted count while a triple is added. The lemma `three_le` bounds how often a point is joined to all three points of a triple, and `two_deg` finds at least five points that are in two or more triples of a block with five or more triples. Together they bound the number of pairs in a block (`block`). Different blocks do not overlap, so the bounds add up (`all_blocks`). The Cauchy and Schwarz inequality for the number of triples at each point ends the proof (`finish`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The conjecture of Brown, Erdős and Sós, which asks for o(n²) triples. The theorem gives a constant in front of n² and does not show that it can be replaced by 0 for any k.
- The values k = 3, 4, 5 and 6.
- Families in which two triples may share two points, and families of sets with more than three points.
- The step from the number of triples to the share 6a_k of the maximum, and the inequality a_k < 8/81. Both are short computations and are only in words.
- Any lower bound. We do not know whether a_k is the best possible constant, and nothing here suggests that it is.

## Credits

- Looking at the triples that meet a fixed triple, as pairs of points outside it, and bounding the pieces of that graph is the method of Gishboliner and Solymosi. So is the use of the Cauchy and Schwarz inequality at the end. The lemma `few_edges` is a weak case of their Lemma 2.1, with another proof. See https://arxiv.org/abs/2606.25931
- The graph on pairs of triples that meet, in which two pairs are joined when they lie in a triangle, is the bow-tie graph of Shapira and Tyomkyn. The blocks of the proof are its connected pieces. Building a piece one triple at a time, with at most one new point each time, is their Lemma 2.3 and Definition 4.1. They also count the pairs and triangles that each new triple adds, in the proof of their Lemma 4.2, and they complete a family that is too dense with triples from elsewhere. See https://arxiv.org/abs/1910.13546
- Adding over the connected pieces of the bow-tie graph to get one share that works for every k is already in Santos and Tyomkyn, who asked for a share lower than 4/5. See https://arxiv.org/abs/2508.09841
- Adding over all triples, and the fact that a large piece at one triple of a closed family forces a loss at other triples of it, are already in Section 4 of Wu and Peng. The constant 13/144 for k = 7 is theirs. See https://doi.org/10.5281/zenodo.25067086

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1178.UniformDensityThreshold.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1178.UniformDensityThreshold.card_le_of_not_hasConfiguration
#print axioms Erdos1178.UniformDensityThreshold.card_le_of_not_hasConfiguration
```

This is the SHA-256 of the file that was checked.

```
cbd91bfa17a92f724173535b5e0196245a3e710a2b181e369cb6d6a7c28da202  Main.lean
```
