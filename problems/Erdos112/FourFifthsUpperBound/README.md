# Erdős problem 112, FourFifthsUpperBound

**Every digraph with (4/5)(n-1)² + (36/5)(n-1) + 1 vertices has n independent vertices or a transitive triangle, so k(n,3) is at most that.**

[All results](../../../README.md), [everything on problem 112](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 112? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos112.FourFifthsUpperBound.upper_bounds` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 128 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let k(n,m) be the least number k such that every directed graph with k vertices has n vertices with no arc between them or contains a transitive tournament with m vertices. For every n ≥ 2 the theorem proves four upper bounds. First, k(n,3) is at most (4/5)(n-1)² + (36/5)(n-1) + 1, which is less than n² - n + 1 when n ≥ 33. Second, for every whole number K ≥ 1, k(n,3) is at most 1 + (n-1)(1 + (4(n-1) + M^K/2)/K), where M is the square root of 125/16. Third, k(n,3) is at most 7n² divided by the logarithm of n in base 2. Fourth, for every m ≥ 3 there is an explicit bound for k(n,m) with binomial coefficients. No other theorem is taken for granted.

## What was known before

[Ihringer, Rajendraprasad and Weinert](https://arxiv.org/abs/1707.09556) proved k(n,3) ≤ n² - n + 3, k(n,3) ≤ 508n²/log₂ n and a formula for all m. [Shmalo](https://doi.org/10.5281/zenodo.24729867) proved n² - n + 2 for n ≥ 6, and [Orden](https://doi.org/10.5281/zenodo.25437083) n² - n + 1 for n ≥ 6 under two finite statements obtained by computer. Theorem 4 of [Davies](https://arxiv.org/abs/2609.04654) gives, by substitution, a bound below n² - n + 1 from n = 101 on. The first bound here is smaller than that one for n from 7 to 344. The four bounds are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos112.FourFifthsUpperBound.upper_bounds : ∀ (n : ℕ),
  2 ≤ n →
    Erdos112.FourFifthsUpperBound.Arrows n 3 (Erdos112.FourFifthsUpperBound.k n 3) ∧
      ↑(Erdos112.FourFifthsUpperBound.k n 3) ≤ 4 / 5 * (↑n - 1) ^ 2 + 36 / 5 * (↑n - 1) + 1 ∧
        (33 ≤ n → ↑(Erdos112.FourFifthsUpperBound.k n 3) < ↑n ^ 2 - ↑n + 1) ∧
          (∀ (K : ℕ),
              1 ≤ K →
                ↑(Erdos112.FourFifthsUpperBound.k n 3) ≤
                  1 + (↑n - 1) * (1 + (4 * (↑n - 1) + √(125 / 16) ^ K / 2) / ↑K)) ∧
            ↑(Erdos112.FourFifthsUpperBound.k n 3) ≤ 7 * ↑n ^ 2 / Real.logb 2 ↑n ∧
              ∀ (m : ℕ),
                3 ≤ m →
                  Erdos112.FourFifthsUpperBound.Arrows n m (Erdos112.FourFifthsUpperBound.k n m) ∧
                    2 * ↑(Erdos112.FourFifthsUpperBound.k n m) - 1 ≤
                      2 ^ (m - 3) * (16 / 5 * ↑((n + m - 3).choose (m - 1)) + 64 / 5 * ↑((n + m - 4).choose (m - 2))) +
                        ∑ j ∈ Finset.range (m - 2), 2 ^ j * ↑((n + j - 2).choose j)
```

To read it:

- `Arrows n m N` allows loops and pairs of opposite arcs. This does not change k(n,m), because loops are ignored and one arc of each opposite pair can be deleted.
- `k n m` is the infimum of the set of numbers N with `Arrows n m N`, and Lean gives 0 to the infimum of an empty set. The theorem also proves `Arrows n m (k n m)`, so the set is not empty and the infimum is its least element.
- The divisions `4 / 5`, `36 / 5`, `125 / 16`, `16 / 5` and `64 / 5` are of real numbers.
- `(a).choose b` is a binomial coefficient of natural numbers. The subtractions inside it, as `n + m - 4`, never go below 0, because n ≥ 2 and m ≥ 3.
- `Real.logb 2 n` is the logarithm of n in base 2, and it is at least 1 because n ≥ 2.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos112.FourFifthsUpperBound.Arrows`. Arrows n m N says that every directed graph with N vertices has n vertices with no arc between two different ones, or m different vertices in an order where each one has an arc to all the later ones
- `Erdos112.FourFifthsUpperBound.k`. k n m is the least N with Arrows n m N, the number k(n,m) of the problem

## How the proof goes

The neighbours of a vertex form two independent sets. The lemma `local_five` counts the independent sets of a graph made of two independent sets, by their part in one side, and gets 5i - 2s ≤ 31, where i is their number and s the sum of their sizes. The lemma `local_K` does the same with any K in the place of 5. The lemma `global_bound` averages over all independent sets of the digraph, grouped by their part outside a vertex and its neighbours. `triangle_bound` and `family_bound` are the first two bounds. `log_bound` chooses K to get the third one. `general_bound` removes one vertex and goes by induction, with Pascal's rule in `R_rec`, to get the last one.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The values of k(n,m), which is what the problem asks for.
- The comparison with the bound that follows from the theorem of Davies, and the comparison of the last bound with the published formula. Both were done with numbers outside Lean.

## Credits

- The method of taking a random independent set, fixing it outside a vertex and its neighbours, and bounding a weighted sum is the proof of Proposition 2.1 of Alon (1996), who takes the technique from Shearer (1995). We did not open the paper of Shearer. See https://web.math.princeton.edu/~nalon/PDFS/indrams1.pdf
- The inequality with two weights at each vertex has the form of the local occupancy of Davies, Kang, Pirot and Sereni. See https://arxiv.org/abs/2003.14361
- That the two neighbourhoods of a vertex are independent, and the recursion that removes one vertex, are Corollary 2.2 and Lemma 2.3 of Ihringer, Rajendraprasad and Weinert. See https://arxiv.org/abs/1707.09556

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos112.FourFifthsUpperBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos112.FourFifthsUpperBound.upper_bounds
#print axioms Erdos112.FourFifthsUpperBound.upper_bounds
```

This is the SHA-256 of the file that was checked.

```
60019f0de894e4cb458840055a24f8cdc956b5fd895ab433fb99d4db9a9e1385  Main.lean
```
