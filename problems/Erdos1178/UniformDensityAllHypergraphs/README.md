# Erdős problem 1178, UniformDensityAllHypergraphs

**For r, k ≥ 3, a family of r-point sets on n points with no k sets on (r − 2)k + 3 points has at most (2r + 2)/(r²(2r² − 2r − 3)) n² + (10k²/r)n sets.**

[All results](../../../README.md), [everything on problem 1178](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1178? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1178.UniformDensityAllHypergraphs.card_le_of_not_hasSparseConfiguration` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 125 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [j76uya](https://erdosproblemaday.com/submission/j76uya) |

## In words

Take n points and a family H of sets of r points, where r ≥ 3. Two different sets of H may share any number of points. Let k ≥ 3 be a whole number, and suppose that no k sets of H together cover at most (r − 2)k + 3 points. Let m be the number of sets in H. Then r²m ≤ θ n² + 10rk² n, where θ = (2r + 2)/(2r² − 2r − 3). The number θ depends on r and not on k. For r = 3 it says that m is at most (8/81)n² + (10k²/3)n. The theorem holds for every n and assumes no theorem from a paper. The same file proves a second theorem, `choose_mul_card_le_of_all_exponents`, for the other exponents. There the sets have s + j points, with s ≥ 3 and j ≥ 0, no k sets of H together cover at most (s − 2)k + j + 3 points, and the bound is s² C(s + j, j) m ≤ C(n, j)(θ n² + 10sk² n), where θ is taken with s in place of r and C(a, b) is the number of ways to choose b things out of a.

## What was known before

Brown, Erdős and Sós conjectured that for all r, k ≥ 3 every such family has o(n²) sets. The conjecture is open for k ≥ 4, and there the known results give a constant in front of n². For families in which two sets share at most one point, [Gishboliner and Solymosi](https://arxiv.org/abs/2606.25931) proved the constant (k − 2)/(r²((r − 2)(k − 2) + 1)), which grows with k and tends to 1/(r²(r − 2)). For k ≤ 2r + 4 it is at least as good as ours. For r = 3 and all families, [Wu and Peng](https://doi.org/10.5281/zenodo.25067086) proved, for k ≥ 7, the constant (q² − 2q + 2)/(9(q² − q + 2)) with q = k − 1, and better ones for some small k. It tends to 1/9, and ours, 8/81, is smaller from k = 11 on. [Chao, Huang and Liu](https://arxiv.org/abs/2609.38115) found the exact constant when k sets may not lie on (r − 2)k + 2 points, which is one point less. As a family without k sets on (r − 2)k + 3 points also has none there, their constant is a bound for our question too. For r ≥ 4 it is 1/(r² − r) for even k and 1/(r² − r − 1) for odd k, and ours is smaller. [Keevash and Long](https://arxiv.org/abs/2007.14824) proved, for families in which two sets share at most one point, that any fixed share of the maximum is enough when r is large, without giving numbers. For r = 3 and families in which two triples share at most one point, our earlier result UniformDensityThreshold gives a slightly smaller constant for k ≥ 7. The method of Gishboliner and Solymosi seems to work for all families too, so we claim nothing new for k ≤ 2r + 4. Bounds that hold for all families and for every k ≥ 4 with one constant were known: 1/9 for r = 3 follows from Wu and Peng, and 1/(r² − r − 1) for r ≥ 4 from Chao, Huang and Liu. What is new, as far as we could find, is that our constant is smaller than those of other authors for k ≥ 2r + 5. The second theorem follows from the first by a known average, which Keevash and Long use for families in which two sets do not share t points, where t = j + 2. The same average carries the earlier bounds over. For s = 3 the bound of Wu and Peng gives in this way a share of at most 2/3 of the largest possible number of sets, for every k ≥ 4. For k ≤ j + 3, [Ge and Shangguan](https://arxiv.org/abs/1706.03306) proved in their Theorem 1.3 the conjectured bound for these exponents, o(n^(j + 2)) sets, which is stronger than ours for large n. So we claim the second theorem as new only when both k ≥ 2s + 5 and k ≥ j + 4. The searches do not prove that nobody had these bounds.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos1178.UniformDensityAllHypergraphs.card_le_of_not_hasSparseConfiguration : ∀ {V : Type u_1} [inst : Fintype V]
  [inst_1 : DecidableEq V] (H : Finset (Finset V)) (r k : ℕ),
  3 ≤ r →
    3 ≤ k →
      Erdos1178.UniformDensityAllHypergraphs.IsUniformFamily H r →
        ¬Erdos1178.UniformDensityAllHypergraphs.HasSparseConfiguration H r k →
          ↑r ^ 2 * ↑H.card ≤
            (2 * ↑r + 2) / (2 * ↑r ^ 2 - 2 * ↑r - 3) * ↑(Fintype.card V) ^ 2 + 10 * ↑r * ↑k ^ 2 * ↑(Fintype.card V)
```

To read it:

- `Fintype.card V` is n, the number of points, and `H.card` is m, the number of sets.
- `↑` turns a natural number into a real number. The quotient, the differences and the products on the right side are between real numbers. As r ≥ 3, the denominator is at least 9.
- `¬` means not. The hypothesis says that `HasSparseConfiguration H r k` is false.
- In the definition of `HasSparseConfiguration` the difference r − 2 is between natural numbers. As r ≥ 3, it is the usual difference.
- When n = 0 there are no points and no sets. The theorem covers that case too.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1178.UniformDensityAllHypergraphs.IsUniformFamily`. `IsUniformFamily H r` says that every member of H has exactly r points.
- `Erdos1178.UniformDensityAllHypergraphs.HasSparseConfiguration`. `HasSparseConfiguration H r k` says that some k different sets of H together cover at most (r − 2)k + 3 points.

## How the proof goes

Join two sets of H when they share at least two points. The classes that this gives are called clumps (`exists_clumps`). A clump that shares two points of one of its sets with a small family can be added to it one set at a time, and the family stays below k sets all along (`fill`). Next, look at pairs of clumps that share exactly one point, and join two pairs when they lie in one triangle of clumps. The connected pieces are called blocks. A block is built by adding one clump at a time (`grow_block`), and it has fewer than k sets. The blocks that are too dense and contain a given clump of one set have together fewer than k sets (`absorb`, `dense_le`). In the other blocks, a count that never goes down while a clump is added (`pot_step`, `pot_nonneg`) bounds the number of pairs of single sets that meet. Each clump gives its points a weight that is a bit larger than the number of its sets there. With these weights the clumps with two or more sets pay for the extra pairs that they cause (`val_ge`, `pay_block`), and each block satisfies one inequality (`block_good`, `block_big`). A bound for the number of sets that touch a clump (`near_le`) lets the blocks be added up, and the Cauchy and Schwarz inequality for the total weight at each point ends the proof (`main_bound`). For the second theorem, fix j points, take the sets of H that contain them, remove those points, apply the first theorem and add over all choices of the j points.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The conjecture of Brown, Erdős and Sós, which asks for o(n²) sets. The theorem gives a constant in front of n² and does not show that it can be replaced by 0 for any r and k.
- The step from the two bounds to shares of the largest possible number of sets, such as 16/27, 5/14 and 48/185 for s = 3, 4 and 5. It is a short computation and is only in words.
- The comparison with the constants of other authors, which is only in words.
- Any lower bound. We do not know whether the constant is the best possible, and nothing here suggests that it is.

## Credits

- Looking at the sets that meet a fixed set, as sets of points outside it, bounding the pieces of that system, and averaging with the Cauchy and Schwarz inequality is the method of Gishboliner and Solymosi. Our bound for the number of sets that touch a clump (`near_le`) is close to their Lemma 2.1. See https://arxiv.org/abs/2606.25931
- The graph on pairs of sets that meet, in which two pairs are joined when they lie in a triangle, is the bow-tie graph of Shapira and Tyomkyn, for families in which two sets share at most one point. Our blocks are its connected pieces, with clumps in place of sets. Growing a piece one set at a time is also theirs. Putting together dense pieces one after the other until there are k sets on few points, as in `dense_le`, is the idea of their Section 4. See https://arxiv.org/abs/1910.13546
- Grouping the sets that share two points into clumps is not ours. The clumps are the tight components of Glock, Joos, Kim, Kühn, Lichev and Pikhurko, who group sets in this way for k = 4 and one point less, and compare the number of sets with the number of pairs of points that they cover. See https://arxiv.org/abs/2209.14177
- Wang and Zeng use the same clumps for larger k, in their Section 3.2, with one point less. They also show that a clump can be built one set at a time and has fewer than k sets. They give weights to pairs of points. We give weights to points. See https://arxiv.org/abs/2603.19345
- Chao, Huang and Liu use the same clumps, for sets that share t points, in their Section 2.1, in the proof of their Theorem 2.4, again with one point less. They count the points of a clump, bound its number of sets by k − 1 and order its sets as in our first step. See https://arxiv.org/abs/2609.38115
- Counting apart the pieces with a cycle, where two parallel edges count as a cycle, and adding over all sets of the family as the fixed set, are already in Section 4 of Wu and Peng, for sets of three points. See https://doi.org/10.5281/zenodo.25067086
- Adding over the connected pieces of the bow-tie graph to get one share that works for every k is already in Santos and Tyomkyn, for triples of which two share at most one point. See https://arxiv.org/abs/2508.09841
- Going from the other exponents to the first one by fixing some points and taking an average is a known reduction. Keevash and Long do it in their Section 3, for families in which two sets do not share t points. Growing a connected piece one set at a time, and putting together dense pieces one after the other, are also in their Sections 2.2 to 2.4. See https://arxiv.org/abs/2007.14824

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1178.UniformDensityAllHypergraphs.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1178.UniformDensityAllHypergraphs.card_le_of_not_hasSparseConfiguration
#print axioms Erdos1178.UniformDensityAllHypergraphs.card_le_of_not_hasSparseConfiguration
```

This is the SHA-256 of the file that was checked.

```
9c62bef4ce21fbee80f4984d4833cb026350359ad8f96d84a5b8486b5e6b4b9d  Main.lean
```
