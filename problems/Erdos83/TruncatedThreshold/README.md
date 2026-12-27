# Erdős problem 83, TruncatedThreshold

**Among sets of size at most k, the last Frankl family is not a largest t-intersecting family for k up to (n+t)/2 + c√(n log n), c < 1/2.**

[All results](../../../README.md), [everything on problem 83](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 83? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos83.TruncatedThreshold.truncated_threshold` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 120 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [m8w3gs](https://erdosproblemaday.com/submission/m8w3gs) |

## In words

Let t ≥ 2 be a whole number and let c be a real number with 0 < c < 1/2. A family of sets is t-intersecting if any two of its members, equal or not, share at least t elements. Let q be (n − t)/2 rounded down, and let S_q be the family of the subsets of {0, …, n−1} that have at least t + q of the first t + 2q elements. The theorem says that there is n₀ such that, for every n ≥ n₀ and every whole number k with t ≤ k ≤ (n + t)/2 + c√(n log n), there is a t-intersecting family F of subsets of {0, …, n−1}, all with at most k elements, that has more members than S_q has with at most k elements. So S_q, cut at size k, is not a largest such family.

## What was known before

[Ahlswede, Bey, Engel and Khachatrian](https://doi.org/10.1006/eujc.2002.0590) asked in 2002 for which k the family S_q, cut at size k, is a largest one (Problem 6). For fixed t and n large they proved that it is not for k ≤ (n + t)/2 + c√n, with any fixed c (Theorem 7), and that it is for k ≥ (n + t)/2 + √(n log n) (Theorem 8). [Gu and Wu](https://arxiv.org/abs/2611.25346) repeated both bounds in November 2026 and called narrowing the gap an interesting and challenging problem. The theorem here is a short consequence of the method of 2002. As far as we could find, it had not been stated. With Theorem 8 it gives the order √(n log n) of the threshold. That order also follows from the proof of 2002 counted with more care, though it is not stated there. What the new choice of r adds is every constant below 1/2.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos83.TruncatedThreshold.truncated_threshold : ∀ (t : ℕ),
  2 ≤ t →
    ∀ (c : ℝ),
      0 < c →
        c < 1 / 2 →
          ∃ n₀,
            ∀ (n : ℕ),
              n₀ ≤ n →
                ∀ (k : ℕ),
                  t ≤ k →
                    ↑k ≤ (↑n + ↑t) / 2 + c * √(↑n * Real.log ↑n) →
                      ∃ F,
                        (∀ A ∈ F, A.card ≤ k) ∧
                          Erdos83.TruncatedThreshold.PairwiseMeet t F ∧
                            (Erdos83.TruncatedThreshold.upTo k
                                  (Erdos83.TruncatedThreshold.franklFamily n t ((n - t) / 2))).card <
                              F.card
```

To read it:

- In `(n - t) / 2` inside `franklFamily` the subtraction and the division are of natural numbers, so it is (n − t)/2 rounded down. For n < t the subtraction would give 0, but the theorem cannot hold there, so n₀ is at least t.
- In `(↑n + ↑t) / 2 + c * √(↑n * Real.log ↑n)` everything is real, and `Real.log` is the natural logarithm.
- `Fin n` is the set {0, …, n−1}, and it stands for [n].

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos83.TruncatedThreshold.PairwiseMeet`. `PairwiseMeet t F` says that any two members of F share at least t elements, also when the two are the same set. So every member has at least t elements.
- `Erdos83.TruncatedThreshold.franklFamily`. `franklFamily n t r` is the family S_r. Its members are the subsets of {0, …, n−1} with at least t + r elements among 0, …, t + 2r − 1.
- `Erdos83.TruncatedThreshold.upTo`. `upTo k F` is the family of the members of F with at most k elements.

## How the proof goes

The family F is S_r, cut at size k, for a smaller r. Every set with more than k elements is in S_q, so S_r wins if the sets with more than k elements outside S_r are more than |S_q| − |S_r| (`compare`). The complement map gives |S_q| ≤ 2^(n−1) and shows that S_r has almost 2^(n−1) members (`half_identity`, `strip_upper`). The sets outside S_r are counted separately inside and outside the first t + 2r elements (`card_split`). Both counts use the same estimate for binomial coefficients near the middle (`ratio`). This gives an inequality with finite numbers (`criterion`). The choice r = L² + L with L = ⌊n^β⌋ and 2c² < β < 1/2 satisfies it for n large (`growth`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem #83 itself, which Ahlswede and Khachatrian solved in 1997. The theorem is about a related question, where the sets may have any size up to k.
- The other side of the threshold. That S_q is a largest family for k ≥ (n + t)/2 + √(n log n) and n large is Theorem 8 of the 2002 paper, and it is not in Lean.
- The observation of the submission on that side, with any c > 1/√2 in place of 1. It is on paper only.
- The exact value of the threshold, and the constant of √(n log n).

## Credits

- The question, the comparison of S_q with a smaller S_r, and the two earlier bounds are of Ahlswede, Bey, Engel and Khachatrian (2002). No code was taken from others. See https://doi.org/10.1006/eujc.2002.0590
- Gu and Wu named the threshold k_*(n,t) and stated again the gap that this theorem narrows. See https://arxiv.org/abs/2611.25346

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos83.TruncatedThreshold.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos83.TruncatedThreshold.truncated_threshold
#print axioms Erdos83.TruncatedThreshold.truncated_threshold
```

This is the SHA-256 of the file that was checked.

```
07fe5aad9eee4a5bac724ba873ca229a8d6fd66e56558b23632bad4cd5d756a1  Main.lean
```
