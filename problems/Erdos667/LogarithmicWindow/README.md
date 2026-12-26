# Erdős problem 667, LogarithmicWindow

**Near the top of the range of q, the clique exponent c(p, q) rises somewhere in every window of length ⌈3 log₂ p⌉ + 2.**

[All results](../../../README.md), [everything on problem 667](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 667? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos667.LogarithmicWindow.logarithmic_window` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 24 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 259 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Take a graph on n points in which any p points have at least q edges among them. It must contain a complete graph on some number of points, and H(n) is the largest number that is certain. The exponent c(p, q) is the lower limit of log H(n) / log n as n grows. Let T = ⌈3 log₂ p⌉ + 2 and let C(p, 2) = p(p − 1)/2. The theorem has three parts, for every p ≥ 2. First, for every whole number r with p − 2 ≤ r ≤ 2p − T − 1, the value c(p, C(p, 2) − r) lies between p/(r + 1 + T) and (p − 1)/(r + 1). Second, c(p, q) < c(p, q + T) for every q with C(p, 2) − 2p + 1 ≤ q ≤ C(p − 1, 2) + 1 − T. Third, there are at least ⌊(p + 1)/T⌋ values of q from 1 to C(p − 1, 2) with c(p, q) < c(p, q + 1). The same file proves a second theorem, `strict_steps_lower_bound`. It says that the number of those values of q is at least p/(16 √(log₂ p)) for every p ≥ 3. No theorem from a paper is assumed.

## What was known before

Erdős, Faudree, Rousseau and Schelp asked whether c(p, q) rises at every step of q up to C(p − 1, 2) + 1. The question is open. The main term of the lower bound in the first part was known. Theorem 1.4 of [Janzer, Sudakov and Tomon](https://arxiv.org/abs/2207.02170) gives c(p, C(p, 2) − r) ≥ p/r − o(1) as p grows with r/p > 1 fixed, and by our reading its proof gives an error of order √p in r. [Valtr](https://kam.mff.cuni.cz/kamserie/clanky/1997/s349.pdf) (DIMACS Technical Report 97-11, 1997) had found the exponent up to a constant factor. A stronger upper bound, (p − 2)/r, is formula (3.1) of the [report on Problem 667](https://erdosproblemaday.com/report/667), which also proves two single steps strict for each p. [Yi Yu](https://zenodo.org/records/24766131) proved that c(p, q) rises in windows at chosen places, and got a number of rising steps of order p^(2/3). [Ivaj](https://github.com/Ivaj1/erdos-667-implies-159) proved that the single step from r = p + m − 3 is strict for each divisor m ≥ 2 of p − 1. New, as far as we could find, is the error in the lower bound, which is T + 1 in r for every r in the range. From it come the window, which can start at any place in the range, and the two counts of rising steps. The gain is for large p. By our own count, for p ≤ 31 the lower bound, and for p ≤ 37 the windows, follow from Ivaj's argument and the report. For p ≤ 55 the windows also follow from the balanced trees of [Bukh and Conlon](https://arxiv.org/abs/1506.06406) with the edge estimate of Yi Yu, and so do those with r close to p for every p. For p ≤ 1340 the second theorem follows from the count in the [first note of Yi Yu](https://zenodo.org/records/24733040) and the report. The searches do not prove that nobody had these bounds.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos667.LogarithmicWindow.logarithmic_window : ∀ (p : ℕ),
  2 ≤ p →
    (∀ (r : ℕ),
        p - 2 ≤ r →
          r + Erdos667.LogarithmicWindow.window p + 1 ≤ 2 * p →
            ↑p / (↑r + 1 + ↑(Erdos667.LogarithmicWindow.window p)) ≤ Erdos667.LogarithmicWindow.c p (p.choose 2 - r) ∧
              Erdos667.LogarithmicWindow.c p (p.choose 2 - r) ≤ (↑p - 1) / (↑r + 1)) ∧
      (∀ (q : ℕ),
          p.choose 2 + 1 ≤ q + 2 * p →
            q + Erdos667.LogarithmicWindow.window p ≤ (p - 1).choose 2 + 1 →
              Erdos667.LogarithmicWindow.c p q <
                Erdos667.LogarithmicWindow.c p (q + Erdos667.LogarithmicWindow.window p)) ∧
        (p + 1) / Erdos667.LogarithmicWindow.window p ≤ Erdos667.LogarithmicWindow.strictSteps p
```

To read it:

- `p.choose 2` is C(p, 2), the number of pairs of p points.
- `c p (p.choose 2 - r)` uses a difference between natural numbers. In the range of r the number r is smaller than C(p, 2), so it is the usual difference. The same holds for `p - 2` and `p - 1`, because p ≥ 2.
- `↑` turns a natural number into a real number. The quotients with ↑ are between real numbers.
- In the third part `(p + 1) / window p` is a quotient of natural numbers, rounded down.
- The range of r in the first part is empty for p ≤ 11, and so is the range of q in the second part. For p = 12 it is the single value r = 10.
- The conditions `r + window p + 1 ≤ 2 * p` and `p.choose 2 + 1 ≤ q + 2 * p` are r ≤ 2p − T − 1 and q ≥ C(p, 2) − 2p + 1, written without differences.
- `Real.logb 2 p` is log₂ p, and it is a real number.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos667.LogarithmicWindow.LocallyDense`. `LocallyDense p q G` says that any p points of the graph G have at least q edges of G among them.
- `Erdos667.LogarithmicWindow.H`. `H p q n` is the largest m such that every graph on n points with `LocallyDense p q` contains a complete graph on m points.
- `Erdos667.LogarithmicWindow.c`. `c p q` is the lower limit of log H(n) / log n as n grows, where H(n) is `H p q n`.
- `Erdos667.LogarithmicWindow.window`. `window p` is T = ⌈3 log₂ p⌉ + 2, the length of the window.
- `Erdos667.LogarithmicWindow.strictSteps`. `strictSteps p` is the number of q with 1 ≤ q ≤ C(p − 1, 2) and c(p, q) < c(p, q + 1).

## How the proof goes

Pass to the complement F, in which any p points have at most r edges. The upper bound comes from a random graph from which one point of each bad set is deleted, with finite sums in place of probability (`exists_good`, `sparse_graph`, `c_le`). For the lower bound, the points of F are arranged in stages (`Stage`). Each stage has a set Y of points with many neighbours in Y, and a way to add any point of Y to any set already built. The addition brings a known number J of new points and loses at most 1 + a edges against the target density, or it brings fewer points and loses at most 1. The next stage lives in a sphere of the present one. If a point had p neighbours inside one sphere, these cheap additions would build p points with too many edges (`few_neighbors`). So the spheres grow (`sphere_growth`), and the next stage exists (`next_stage`). As J at least doubles each time and is at most p/2, the stages must stop, and this gives n < ((3p + 1)α)^b, where α is the largest number of points of F with no edges among them (`order_lt`). The lower bound for c follows (`floor_bound`, `le_c`). The window compares it with the upper bound (`strict_window`). For the second theorem, a bound for p − 1 gives one for p, by looking at the neighbours of a point (`bound_succ`). This gives windows of length 4T in about √T rows (`row_window`, `rows_sum`). For p from 12 to 463 a table of 452 inequalities between whole numbers is checked by the kernel of Lean (`small_table`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of Problem 667. The theorem does not show that c(p, q) rises at every step, and it does not say which step of a window is strict.
- Any window outside the stated range. The second theorem counts rising steps in further rows and its statement does not give their places.
- The stronger upper bound (p − 2)/r, which was known and is not needed here.
- The comparison with the counts of other authors, which is only in words.

## Credits

- The definition `Erdos667.LogarithmicWindow.LocallyDense` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/667.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/667.lean). Copied into another namespace. Its comments were removed. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos667.LogarithmicWindow.H` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/667.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/667.lean). Copied into another namespace. Its comments were removed. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos667.LogarithmicWindow.c` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/667.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/667.lean). Copied into another namespace. Its comments were removed. Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
- The proof of the upper bound (p − 1)/(r + 1) by deletion is in the third note of Yi Yu, in its Section 4, under "The left endpoint". It is written there for the values of r of that note. See https://zenodo.org/records/24766131
- Counting strict steps row by row through the bound for the neighbours of a point is in the second note of Yi Yu. See https://zenodo.org/records/24766120
- The step from p − 1 to p by looking at the neighbours of a point (`bound_succ`) is formula (4.1) of the report on Problem 667. See https://erdosproblemaday.com/report/667
- With one stage, our method is that of Theorem A of Ivaj, with its path of ancestors. The count of Ivaj is finer. It allows at most m − 2 neighbours inside a sphere, where ours allows p − 1, and it names exact strict steps, which our theorems do not imply. See https://github.com/Ivaj1/erdos-667-implies-159
- Building a dense configuration by steps that double its size and add 1 to its deficiency is the method of Janzer, Methuku, Milojević and Sudakov for sparse hypergraphs, in their Lemma 2.6. Here the weight of a set of points is a real number, and one branch is added at a time. See https://arxiv.org/abs/2311.12765

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos667.LogarithmicWindow.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos667.LogarithmicWindow.logarithmic_window
#print axioms Erdos667.LogarithmicWindow.logarithmic_window
```

This is the SHA-256 of the file that was checked.

```
82400b9765b29cf1f407f17dca27fe2828db46a4b1dc9b224b39d8b707057de7  Main.lean
```
