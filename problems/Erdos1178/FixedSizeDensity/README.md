# Erdős problem 1178, FixedSizeDensity

**Sets of r points on n points with no k on (r − 2)k + 3 points number at most ((k − 3)(3r − 5)/(2r²(r − 1)²(r − 2)) + o(1))n², for r ≥ 3 and k ≥ 4.**

[All results](../../../README.md), [everything on problem 1178](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1178? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1178.FixedSizeDensity.eventually_card_le_of_not_hasSparseConfiguration` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 234 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [hmex77](https://erdosproblemaday.com/submission/hmex77) |

## In words

Take n points and a family H of sets of r points, where r ≥ 3. Two different sets of H may share any number of points. Let k ≥ 4 be a whole number, and suppose that no k sets of H together cover at most (r − 2)k + 3 points. Let m be the number of sets in H. Then for every ε > 0 there is a number n₀, which depends only on r, k and ε, such that m ≤ (c + ε)n² whenever n ≥ n₀, where c = (k − 3)(3r − 5)/(2r²(r − 1)²(r − 2)). In words, when n is large, H has at most a share of about (k − 3)(3r − 5)/(2r(r − 1)(r − 2)) of n²/(r(r − 1)), which is about the largest number of sets of r points such that no two sets share two points. For fixed k and large r this share is about 3(k − 3)/(2r²). For r = 3 and k = 4 it is 1/3, and for r = 4 and k = 4 it is 7/48. The theorem assumes no theorem from a paper.

## What was known before

Brown, Erdős and Sós conjectured that for all r, k ≥ 3 every such family has o(n²) sets. This is known for k = 3, by Ruzsa and Szemerédi for r = 3 and by Erdős, Frankl and Rödl for all r, and it is open for k ≥ 4. We did not open those papers. For k ≥ 4 the known results give a constant in front of n². For families in which two sets share at most one point, [Gishboliner and Solymosi](https://arxiv.org/abs/2606.25931) proved the constant (k − 2)/(r²((r − 2)(k − 2) + 1)) for all r and k. As a share of the largest possible number of sets it is of order 1/r for fixed k, and ours is of order 1/r². For k = 4 the two shares are 0.3 and about 0.146 when r = 4, and about 0.106 and 0.017 when r = 10. For r = 3 and all families, [Wu and Peng](https://doi.org/10.5281/zenodo.25067086) already have our bound for k = 4 and better ones for k ≥ 5. [Keevash and Long](https://arxiv.org/abs/2007.14824) proved, for families in which two sets share at most one point, that the share tends to 0 as r grows, for all k at once and without numbers. [Chao, Huang and Liu](https://arxiv.org/abs/2609.38115) found the exact constant when the k sets may not lie on (r − 2)k + 2 points, which is one point less, except for r = 3 with k even. Their constant is a bound for our question too, and ours is smaller where we claim something new. Our earlier result UniformDensityAllHypergraphs has one constant for every k, and it is better than this one when k is large. So this theorem is new, as far as we could find, only for r ≥ 4 and k small against r: for k = 4 and 5, and for k up to about 2r/3. It gives nothing new for r = 3 or for k large against r. The method of Gishboliner and Solymosi seems to work for all families too, so what we claim as new is the order in r. The searches do not prove that nobody had this bound.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1178.FixedSizeDensity.eventually_card_le_of_not_hasSparseConfiguration : ∀ (r k : ℕ),
  3 ≤ r →
    4 ≤ k →
      ∀ (ε : ℝ),
        0 < ε →
          ∃ n₀,
            ∀ (n : ℕ),
              n₀ ≤ n →
                ∀ (H : Finset (Finset (Fin n))),
                  Erdos1178.FixedSizeDensity.IsUniformFamily H r →
                    ¬Erdos1178.FixedSizeDensity.HasSparseConfiguration H r k →
                      ↑H.card ≤ ((↑k - 3) * (3 * ↑r - 5) / (2 * ↑r ^ 2 * (↑r - 1) ^ 2 * (↑r - 2)) + ε) * ↑n ^ 2
```

To read it:

- The points are the elements of `Fin n`, the numbers from 0 to n − 1, and `H.card` is m, the number of sets.
- `↑` turns a natural number into a real number. The quotient, the differences and the products on the right side are between real numbers. As r ≥ 3, the denominator is positive.
- `¬` means not. The hypothesis says that `HasSparseConfiguration H r k` is false.
- In the definition of `HasSparseConfiguration` the difference r − 2 is between natural numbers. As r ≥ 3, it is the usual difference.
- The number n₀ is chosen after r, k and ε, and before n and H. The theorem does not say how large it is. The one in the proof is enormous.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1178.FixedSizeDensity.IsUniformFamily`. `IsUniformFamily H r` says that every member of H has exactly r points.
- `Erdos1178.FixedSizeDensity.HasSparseConfiguration`. `HasSparseConfiguration H r k` says that some k different sets of H together cover at most (r − 2)k + 3 points.

## How the proof goes

Let B(x, y) be the number of sets of H that contain both x and y (`pdeg` in the file). As no k sets lie on few points, B is at most k − 1 (`pdeg_le`). Take two sets f and g of H through a point c. Apart from a bounded number of g for each f, the sum of B(a, b) over the other points a of f and b of g is at most k − 3 (`cross_le_of_not`, `cross_le`, `clash_sum_le`). Added over all c, f and g, this bounds the number of triangles, counted with B (`trace_le`). Next, write the matrix B as W + E₁ + E₂ with its eigenvalues, where the points fall into a bounded number of groups with nearly equal rows of W, and the errors E₁ and E₂ are small, the second one even against the number of groups (`spectral_decomposition`). The main step takes a point c, a set f through c and another point x of f, and adds W(x, y) over the points y of f other than c and x. For almost all choices the sum is at most (k − 3)/2 plus a small number. This is shown for the points x of one group (`group_le`), and the groups are added up with the Cauchy and Schwarz inequality (`bad_le`). It gives a bound for the sum of the squares of W (`weighted_le`). Last, for each set e of H and each point z, take the square of the sum of W(x, z) over x in e minus a constant. The total of these squares is not negative (`quad_nonneg`), and with the other bounds this gives the theorem (`master`, `final_arith`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The conjecture of Brown, Erdős and Sós, which asks for o(n²) sets. The theorem gives a constant in front of n² and does not show that it can be replaced by 0 for any r and k.
- The version for the other exponents, where no k sets lie on (r − t)k + t + 1 points and the bound is of order n^t. The text of the result deduces it from this theorem, and it is only in words.
- The comparison with the constants of other authors, which is only in words.
- An explicit value for n₀.
- Any lower bound. We do not know whether the constant is the best possible, and nothing here suggests that it is.

## Credits

- The idea of the main step (`group_le`, `bad_le`) is Lemma 1 of Wu and Peng. For sets of three points, of which two share at most one, and for k = 4, they compare sets through c whose first points have close rows in a graph limit, and add over c. In their Section 5.3, for k = 5, they also add over the groups of a finite partition, with an error chosen after the number of groups. For r = 3 and k = 4 their Lemma 1 gives our `weighted_le`, and the constant is the same. See https://doi.org/10.5281/zenodo.25067086
- When two sets of H share at most one point, the bound k − 3 in `cross_le_of_not` is not ours, for any r and k. It follows from Lemma 8 of Keevash and Long. What we add is the case in which sets may share more points. See https://arxiv.org/abs/2007.14824
- The graph on pairs of sets that meet, which Lemma 8 of Keevash and Long uses, is the bow-tie graph of Shapira and Tyomkyn. Their Proposition 2.1 counts triangles as in `trace_le`. See https://arxiv.org/abs/1910.13546
- The plan to bound the triangles by pairs of sets through a point, and to compare them with the squares of the degrees by an inequality of Goodman type, is in Santos and Tyomkyn, for sets of three points of which two share at most one. Wu and Peng do it too, in their Proposition 1. They close with their inequality (5), which they take from Goodman. Our `quad_nonneg` plays the same part, and for r = 3 and k = 4 both ways end in the same inequality. See https://arxiv.org/abs/2508.09841
- Splitting a symmetric matrix by the size of its eigenvalues, as in `spectral_decomposition`, is the spectral proof of the regularity lemma, as written by Tao. He calls it essentially due to Frieze and Kannan, and names related lemmas of Szegedy. We did not open their papers. See https://terrytao.wordpress.com/2012/12/03/the-spectral-proof-of-the-szemeredi-regularity-lemma/

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1178.FixedSizeDensity.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1178.FixedSizeDensity.eventually_card_le_of_not_hasSparseConfiguration
#print axioms Erdos1178.FixedSizeDensity.eventually_card_le_of_not_hasSparseConfiguration
```

This is the SHA-256 of the file that was checked.

```
a843896ef95b2cc8bc5803033938d5917a6d8f8fab396d2e7f5a579953d3da7f  Main.lean
```
