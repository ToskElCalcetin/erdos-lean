# Erdős problem 165, CliqueFreeAverage

**In a graph with no K_r, the largest independent set exceeds the mean size of a random one by a factor 1 + 1/r, if it is large enough or the degrees are small.**

[All results](../../../README.md), [everything on problem 165](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 165? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos165.CliqueFreeAverage.max_vs_mean` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 480 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a finite simple graph with n ≥ 1 vertices and no clique of r vertices, where r ≥ 2. Let a be the size of its largest independent set. For a number λ > 0, choose an independent set I of G with probability proportional to λ to the power |I|, with the empty set allowed, and let m(λ) be the mean of |I|. For λ = 1 this is a uniform random independent set, with mean m. The theorem has four parts. First, a ≥ m + 2m²/(n + (r − 2)m). Second, if a ≥ (r + 1)n/(r(r + 2)), then a ≥ (1 + 1/r)m. Third, the same conclusion holds if every vertex has at most r + 1 neighbours. Fourth, for every λ > 0, with m = m(λ) and X = λ(n − m)/m, we have X ≥ 1 and a ≥ m + (m/λ)/P, where P is the product of 1 + log X/(j log(1 + λ)) over j from 1 to r − 2.

## What was known before

[Davies, Jenssen, Perkins and Roberts](https://arxiv.org/pdf/1606.01043v2) conjectured that a ≥ (1 + 1/r)m for every graph with no K_r (the first half of their Conjecture 4), and their Theorem 6 gives it when a ≥ n/r. For r = 3, a [note of 1337isnot1337](https://github.com/1337isnot1337/solved-conjectures/pull/1934) proves the conjecture when a/n ≥ 4/35 by the same method, and a [follow-up of Clear1nsight](https://github.com/1337isnot1337/solved-conjectures/issues/1919#issuecomment-7985884413) announces a/n ≥ 1/10. Both are better than the second part here for r = 3, which needs a/n ≥ 4/15. For r ≥ 4 the four parts are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos165.CliqueFreeAverage.max_vs_mean : ∀ {V : Type u} [inst : Fintype V] [Nonempty V] (G : SimpleGraph V) (r : ℕ),
  2 ≤ r →
    G.CliqueFree r →
      Erdos165.CliqueFreeAverage.meanSize G 1 +
            2 * Erdos165.CliqueFreeAverage.meanSize G 1 ^ 2 /
              (↑(Fintype.card V) + (↑r - 2) * Erdos165.CliqueFreeAverage.meanSize G 1) ≤
          ↑G.indepNum ∧
        ((↑r + 1) / (↑r * (↑r + 2)) * ↑(Fintype.card V) ≤ ↑G.indepNum →
            (1 + 1 / ↑r) * Erdos165.CliqueFreeAverage.meanSize G 1 ≤ ↑G.indepNum) ∧
          ((∀ (v : V), (G.neighborSet v).ncard ≤ r + 1) →
              (1 + 1 / ↑r) * Erdos165.CliqueFreeAverage.meanSize G 1 ≤ ↑G.indepNum) ∧
            ∀ (lam : ℝ),
              0 < lam →
                1 ≤
                    lam * (↑(Fintype.card V) - Erdos165.CliqueFreeAverage.meanSize G lam) /
                      Erdos165.CliqueFreeAverage.meanSize G lam ∧
                  Erdos165.CliqueFreeAverage.meanSize G lam +
                      Erdos165.CliqueFreeAverage.meanSize G lam / lam *
                        (∏ j ∈ range (r - 2),
                            (1 +
                              Real.log
                                  (lam * (↑(Fintype.card V) - Erdos165.CliqueFreeAverage.meanSize G lam) /
                                    Erdos165.CliqueFreeAverage.meanSize G lam) /
                                ((↑j + 1) * Real.log (1 + lam))))⁻¹ ≤
                    ↑G.indepNum
```

To read it:

- `meanSize G 1` is the mean size of a uniform random independent set of G, and `meanSize G lam` is the mean m(λ). The mean in the statement is over all independent sets, the empty one too.
- `G.CliqueFree r` says that G has no r vertices that are all adjacent to each other. `G.indepNum` is the size of the largest independent set.
- The arrows ↑ turn whole numbers into real numbers, and all the divisions are of real numbers. `↑r - 2` is a subtraction of real numbers. In `range (r - 2)` the subtraction is of natural numbers, and it is exact because 2 ≤ r.
- The index j of the product runs from 0 to r − 3, and the factor uses j + 1. So this is the product over 1, …, r − 2. For r = 2 the product is empty and equals 1.
- `(G.neighborSet v).ncard` is the number of neighbours of the vertex v. `Real.log` is the natural logarithm.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos165.CliqueFreeAverage.indepSets`. `indepSets G` is the collection of all independent sets of G, that is, the sets of vertices with no two adjacent. The empty set is one of them.
- `Erdos165.CliqueFreeAverage.meanSize`. `meanSize G lam` is the sum of lam^|I| · |I| divided by the sum of lam^|I|, both over the independent sets I of G. For lam = 1 it is the sum of the sizes divided by the number of independent sets.

## How the proof goes

Take a random independent set I, and look at the vertices that can still be added to it. Two exact counts (`insert_sum` and `avoid_sum`) give the mean number of these vertices and the mean of the weighted number of independent sets among the available neighbours of such a vertex. The bound of Caro and Wei (`caro_wei`) finds a large independent set among the available vertices, and adding it to I gives `base_bound`. The available neighbours of a vertex contain no clique of size r − 1. So they have many independent sets, by a direct induction (`two_mul_card`) for the first part, and by the bound of Erdős and Szekeres (`erdos_szekeres`) for the fourth. The first part then follows with a tangent line (`quadratic`), and the fourth with the inequality of Jensen (`jensen_bound`). The second part is a computation from the first, and the third uses a bound of Fajtlowicz (`fajtlowicz`), which is also proved in the file.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, the size of R(3, k). The theorem improves no bound on R(3, k). Only the case r = 3 of the conjecture is known to have consequences for it, and for r = 3 the ranges of others are better.
- The first half of Conjecture 4 for all graphs with no K_r. It stays open when a/n is below (r + 1)/(r(r + 2)).
- The comparisons with other work and the example of the Paley graph on 13 vertices, which are in the submission.

## Credits

- The method. For graphs with no triangle, the note of 1337isnot1337 has the two counts and the step of adding a second independent set to the random one. See https://github.com/1337isnot1337/solved-conjectures/pull/1934
- The conjecture, and the general bound that the second part is compared with, are of Davies, Jenssen, Perkins and Roberts. See https://arxiv.org/pdf/1606.01043v2
- Counting independent sets in a clique-free neighbourhood through a Ramsey bound is a known step in work of Davies, Kang, Pirot and Sereni. We read about it in Section 2.2 of this paper of Dhawan. See https://arxiv.org/abs/2403.03054

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos165.CliqueFreeAverage.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos165.CliqueFreeAverage.max_vs_mean
#print axioms Erdos165.CliqueFreeAverage.max_vs_mean
```

This is the SHA-256 of the file that was checked.

```
f72ebe6955cdd2c72a8dbb630d7aac42068e2b75ed04ffa49d1a17352a45b9b5  Main.lean
```
