# Erdős problem 119, MostIndices

**For any sequence of points on the unit circle and 0 < c < 1/2, the n with M_n > n^c have lower density at least 1 − 2c, with a count in every long window.**

[All results](../../../README.md), [everything on problem 119](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 119? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos119.MostIndices.most_indices` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 200 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [pndt7y](https://erdosproblemaday.com/submission/pndt7y) |

## In words

Take any infinite sequence z of points on the unit circle in the complex plane. Points may repeat. M_n is the largest value, for w on the circle, of the product of the distances from w to the first n points, and M_0 = 1. The theorem has three parts. First, take whole numbers a and h and a real number T ≥ 1, and let G be the number of n with a ≤ n < a + h and M_n ≤ T. Then the factorial of G + 1 is at most T^(2(h+1)) · 4^(h+1−G). So M_n cannot be small for many n. Second, let 0 < c < 1/2 and ε > 0. If h is at least e^(5/ε), then for every a at least (1 − 2c − ε)·h of the numbers n with a ≤ n < a + h have M_n > h^c. The size that h needs depends only on ε. Third, for 0 < c < 1/2 the numbers n with M_n > n^c have lower density at least 1 − 2c. This means that, for large N, their share among 0, …, N − 1 is in the limit at least 1 − 2c.

## What was known before

The three questions of the problem were already answered. According to [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean), Wagner (1980) proved that M_n is unbounded, Beck (1991) proved that the maximum of M_n for n ≤ N is above N^c for some c > 0, and GPT 5.6 and Korsky (2026) answered the question on the sum. On the page of his paper, Korsky says that he solved that question in May 2026 with only minimal AI assistance. We did not open the papers of Wagner and Beck. [Korsky](https://hexagonmath.org/abs/2611.01443) then proved that the product of M_n² for n from 1 to N is at least (N+1)!, so M_n > √n for infinitely many n. That does not say how many n. Korsky, and [Schubr](https://zenodo.org/records/25640094) with a better bound, built sequences where M_n is at most n^(1/2+o(1)), so nothing like this holds for c > 1/2. For the discrepancy of a sequence, a count in every window was proved by Tijdeman and Wagner in 1980, as [Spiegelhofer](https://arxiv.org/abs/1710.01560) quotes it. We did not open their paper. The count for M_n is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos119.MostIndices.most_indices : ∀ (z : ℕ → ℂ),
  (∀ (i : ℕ), ‖z i‖ = 1) →
    (∀ (a h : ℕ) (T : ℝ),
        1 ≤ T →
          ↑({n ∈ Ico a (a + h) | Erdos119.MostIndices.M z n ≤ T}.card + 1).factorial ≤
            T ^ (2 * (h + 1)) * 4 ^ (h + 1 - {n ∈ Ico a (a + h) | Erdos119.MostIndices.M z n ≤ T}.card)) ∧
      (∀ (c ε : ℝ),
          0 < c →
            c < 1 / 2 →
              0 < ε →
                ∀ (a h : ℕ),
                  Real.exp (5 / ε) ≤ ↑h →
                    (1 - 2 * c - ε) * ↑h ≤ ↑{n ∈ Ico a (a + h) | ↑h ^ c < Erdos119.MostIndices.M z n}.card) ∧
        ∀ (c : ℝ),
          0 < c →
            c < 1 / 2 →
              1 - 2 * c ≤
                Filter.liminf (fun N => ↑{n ∈ range N | ↑n ^ c < Erdos119.MostIndices.M z n}.card / ↑N) Filter.atTop
```

To read it:

- In `1 / 2` and `5 / ε` the division is of real numbers, and `Real.exp` is the exponential function.
- `#({n ∈ Ico a (a + h) | …})` is the number of n with a ≤ n < a + h and the property after the bar. The arrow `↑` turns a whole number into a real number.
- `h + 1 - #(…)` is a subtraction of natural numbers. It is never cut at 0, because the set has at most h elements.
- `(#(…) + 1).factorial` is the factorial of the count plus 1.
- `↑h ^ c` and `↑n ^ c` are powers with a real exponent.
- The last part is the lower density. `Filter.liminf … Filter.atTop` is the lower limit as N goes to infinity of the share of the n < N that have the property. For N = 0 the share is 0 / 0, which is 0 in Lean, and this does not change the limit.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos119.MostIndices.p`. It is used in the definition of `M`. `p z n w` is the product of w − z_i for i = 0, …, n − 1. For n = 0 it is 1. The points are counted from 0, as in Formal Conjectures.
- `Erdos119.MostIndices.M`. `M z n` is the supremum of |p z n w| over the complex numbers w with |w| = 1. The circle is compact, so it is a maximum. For example, `M z 0` is 1, and if the first two points are 1 and −1, then `M z 2` is 2.

## How the proof goes

The proof changes some columns in the determinant of Korsky. Call n good if M_n ≤ T. For each degree from a to a + h there is one polynomial, and the matrix has their coefficients of degrees a to a + h. For a good n the polynomial is p_n times an average of powers that is 1 at z_n (`good_column`), and its norm is small. This is Korsky's column. For the other n it is p_g times w^(n−g) − z_g^(n−g), where g is the last index before n with M_g ≤ T (`bad_column`), and its norm squared is at most 4T². The lemma `span_later` shows that the change in a good column is a combination of later columns, so the determinant is 1 (`det_eq_one`). Hadamard's inequality (`hadamard`), proved in the file from the Gram–Schmidt process, gives the first part (`few_small`). The second part (`window`) follows with T = h^c, because h^(G+1) is at most e^h times the factorial of G + 1. The third part (`density`) is the second one with a = 0.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- That 1 − 2c is the best constant. We do not claim it, and we know no sequence that reaches it.
- Any statement for c ≥ 1/2.
- The constructions of Korsky and of Schubr that show that 1/2 is the limit for c.
- The remark in the submission that Korsky's inequality alone does not give a positive proportion of the n.

## Credits

- The definition `Erdos119.MostIndices.p` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/119.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean). Its documentation comment was removed. It is in another namespace. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos119.MostIndices.M` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/119.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean). Its documentation comment was removed. It is in another namespace. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The matrix of determinant 1, the columns of `good_column` and the use of Hadamard's inequality are from Korsky's proof of his Theorem 1.1. The page of that paper says that GPT-Astra 6.2 derived the bound. The Lean proof was written for this result. See https://hexagonmath.org/abs/2611.01443
- The definitions `p` and `M` are the ones of Formal Conjectures for this problem. See https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos119.MostIndices.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos119.MostIndices.most_indices
#print axioms Erdos119.MostIndices.most_indices
```

This is the SHA-256 of the file that was checked.

```
168e7b3198d137fc79314912a0e055a4242f5721fd5e89723431bf9cd8975cb9  Main.lean
```
