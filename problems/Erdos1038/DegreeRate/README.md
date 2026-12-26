# Erdős problem 1038, DegreeRate

**Every degree n ≥ 2 comes within a constant times (log n)/n of the infimum in Problem 1038.**

[All results](../../../README.md), [everything on problem 1038](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1038? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1038.DegreeRate.degree_rate` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 197 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [wj7kx7](https://erdosproblemaday.com/submission/wj7kx7) |

## In words

Take real polynomials with leading coefficient 1 whose roots, counted with multiplicity, are all real and lie between −1 and 1. For such a polynomial f, measure the set of real x with |f(x)| < 1. Let D be the infimum of these measures over all degrees n ≥ 1. There is one constant C > 0 such that for every n ≥ 2 some polynomial of degree exactly n has measure at least D and at most D + C·(log n)/n. The value of D is not used and not given. The theorem has no hypotheses.

## What was known before

[Cristian Budala](https://github.com/CristianBudala/erdos-1038-proof) gives, in Theorem 8.1 of a preprint of August 2026, an explicit sequence of polynomials of degree n with measure D + O(log n/√n). [Theodore A. Kinsella](https://erdosproblemaday.com/submission/2e9665) found the exact minimum for each degree n ≤ 6. We found no earlier rate better than log n/√n. We did not open the manuscript of Darvas, Peng and Tao, so we do not know if it contains a rate. This theorem can be seen as a short consequence of Budala's method with a better classical lemma, and the proof here does not use his extremal measure or the value of D.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1038.DegreeRate.degree_rate : ∃ C,
  0 < C ∧
    ∀ (n : ℕ),
      2 ≤ n →
        ∃ f,
          Erdos1038.DegreeRate.Admissible n f ∧
            Erdos1038.DegreeRate.leastMeasure ≤ volume (Erdos1038.DegreeRate.smallSet f) ∧
              volume (Erdos1038.DegreeRate.smallSet f) ≤
                Erdos1038.DegreeRate.leastMeasure + ENNReal.ofReal (C * Real.log ↑n / ↑n)
```

To read it:

- The measures and `leastMeasure` are values in [0, ∞], and `ENNReal.ofReal` turns a real number into such a value. The lemma `five` in the same file proves that `leastMeasure` is at most 48/25, so it is finite.
- `Real.log` is the natural logarithm, and C * Real.log n / n is a division of real numbers.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1038.DegreeRate.Admissible`. Admissible n f says that f has leading coefficient 1 and degree n, that it has n real roots counted with multiplicity, and that all of them lie in [−1, 1]
- `Erdos1038.DegreeRate.smallSet`. smallSet f is the set of real x with |f(x)| < 1
- `Erdos1038.DegreeRate.leastMeasure`. leastMeasure is the infimum of the Lebesgue measure of smallSet f over all admissible f of all degrees n ≥ 1, the number D

## How the proof goes

`degree_transfer` passes from one polynomial to every large degree. Its roots are repeated q times, cut into q blocks and replaced by the block averages (`out_all`, `in_one`), and k extra roots are put at −1. The lemmas `left_edge` and `growth` control the points below −1. If some nearly optimal polynomials stay at most 1 in absolute value on a fixed interval [0, d], this gives the theorem (`caseA`). If not, their roots concentrate at −1 and 1 (`defect`), a limit with two atoms has measure at most D (`vol_liminf`), and polynomials (x+1)^r (x−1)^(n−r) follow it up to 4/n (`two_point`, `caseB`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The value of the infimum D, which is the question of the problem, or any new bound for it.
- A lower bound for the excess over D. So (log n)/n is not claimed to be the exact order.
- An explicit constant C or an explicit sequence of polynomials.

## Credits

- Cristian Budala, in (8.5) of his preprint, puts in extra roots at −1, in a number that depends on n, to pay for the discretization on the right, and gets a rate. See https://github.com/CristianBudala/erdos-1038-proof
- Shouqiao Wang uses extra mass at −1 as a buffer before passing to polynomials. His version of July 14, 2026 has it before Budala's preprint. See https://github.com/ShouqiaoW/erdos
- The bound |f| ≤ 1 on [−1, 0], the replacement of the mass on an interval by its barycenter, and the semicontinuity behind `vol_liminf` are in the note of Terence Tao, who adapts Erdős, Herzog and Piranian for the first one. See https://terrytao.wordpress.com/wp-content/uploads/2025/12/erdos-1038-1.pdf

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1038.DegreeRate.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1038.DegreeRate.degree_rate
#print axioms Erdos1038.DegreeRate.degree_rate
```

This is the SHA-256 of the file that was checked.

```
3c34b6f200216e367a548e20d6064da940c695d57d8cb555fba958c2899bca65  Main.lean
```
