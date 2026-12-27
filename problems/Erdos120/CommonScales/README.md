# Erdős problem 120, CommonScales

**One null set meets every bi-Lipschitz image of a symmetric Cantor set, and of every closed set with the same gap scales, with no condition on size.**

[All results](../../../README.md), [everything on problem 120](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 120? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos120.CommonScales.common_scales` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 146 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let V be a finite-dimensional real normed space with a Haar measure μ, for example ℝ or ℝⁿ with Lebesgue measure. Let d = (d_j) be positive real numbers that tend to 0, as fast as we like. A set Z has scales d at a point a of Z if, near a, every point z of Z has for every large j another point z' of Z with d_j/C ≤ |z − z'| ≤ C·d_j, where C does not depend on z or j. The theorem has five parts. First, for each d there is one set M of measure 0, a countable union of closed sets, that meets every closed set Z in V with scales d at one of its points. Second, the same M meets f(X) for every complete metric space X with scales d at a and every f from X to V that is bi-Lipschitz on a ball with centre a, and X + cM = V for every closed X in V with scales d at one of its points and every real c ≠ 0. Third, inside every compact Q, and for every ε > 0, there is a compact E with μ(Q) < μ(E) + ε that contains no set with scales d at one of its points. So E contains no copy cA + b with c ≠ 0, and no image f(X) with f bi-Lipschitz near a, of a set A or a metric space X with scales d. Fourth, if the vectors b_j are not 0 and the sum of their norms is finite, the set of all sums of some of the b_j is compact and has scales |b_j| at each of its points, and every symmetric Cantor set in ℝ is a set of this kind. Fifth, the same holds for sums along a binary tree in which each node chooses its own vector, of norm between b_j and 2·b_j at depth j, if b_{j+1} ≤ b_j/8.

## What was known before

For copies cA + b, [Kolountzakis](https://arxiv.org/abs/2209.10823) explains that Bourgain's theorem on sums of three infinite sets covers all symmetric Cantor sets in positive measure, and he proves the full measure case under a condition on size. [Lupini](https://zenodo.org/records/23440153) has one null set for all nonconstant polynomial images of the sets of sums in part four, in ℝ, with no condition on size, so that part of X + cM = ℝ is his. For bi-Lipschitz images, [Shmerkin and Yavicoli](https://arxiv.org/abs/2503.21079) have, for every Cantor set A, one null set B such that f(A) + B misses only a null set, which depends on f. [Gallagher, Lai and Weber](https://arxiv.org/abs/2207.03077) have one set of full measure with no Cantor set of positive Newhouse thickness. [Feng, Lai and Xiong](https://arxiv.org/abs/2312.01319) ask whether a Cantor set can have a bi-Lipschitz image in every set of positive measure. The theorem says no for the sets with common scales, and in particular for symmetric Cantor sets. [Ganz](https://hexagonmath.org/abs/2612.05234) treats sums f(X) + g(Y) of two infinite sets in positive measure. As far as we could find, the statement for bi-Lipschitz images of symmetric Cantor sets of thickness 0, and one M for a whole class when d_j/d_{j+1} is not bounded, are new. The proof is a short variation of a known idea.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos120.CommonScales.common_scales : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure],
  (∀ (d : ℕ → ℝ),
      (∀ (j : ℕ), 0 < d j) →
        Tendsto d atTop (nhds 0) →
          (∃ M,
              μ M = 0 ∧
                (∃ F, (∀ (i : ℕ), IsClosed (F i)) ∧ M = ⋃ i, F i) ∧
                  (∀ (Z : Set V), IsClosed Z → (∃ a, Erdos120.CommonScales.HasScalesAt d Z a) → (Z ∩ M).Nonempty) ∧
                    (∀ (X : Type v) [inst_6 : MetricSpace X] [CompleteSpace X] (a : X),
                        Erdos120.CommonScales.HasScalesAt d univ a →
                          ∀ (f : X → V), Erdos120.CommonScales.BiLipschitzNear f a → (range f ∩ M).Nonempty) ∧
                      ∀ (X : Set V),
                        IsClosed X →
                          (∃ a, Erdos120.CommonScales.HasScalesAt d X a) → ∀ (c : ℝ), c ≠ 0 → X + c • M = univ) ∧
            ∀ (Q : Set V),
              IsCompact Q →
                ∀ (ε : ENNReal),
                  0 < ε →
                    ∃ E ⊆ Q,
                      IsCompact E ∧
                        μ Q < μ E + ε ∧
                          (∀ Z ⊆ E, ∀ (a : V), ¬Erdos120.CommonScales.HasScalesAt d Z a) ∧
                            (∀ (A : Set V),
                                (∃ a, Erdos120.CommonScales.HasScalesAt d A a) →
                                  ∀ (c : ℝ), c ≠ 0 → ∀ (b : V), ¬(fun x => c • x + b) '' A ⊆ E) ∧
                              ∀ (X : Type v) [inst_6 : MetricSpace X] (a : X),
                                Erdos120.CommonScales.HasScalesAt d univ a →
                                  ∀ (f : X → V), Erdos120.CommonScales.BiLipschitzNear f a → ¬range f ⊆ E) ∧
    (∀ (b : ℕ → V),
        (∀ (j : ℕ), b j ≠ 0) →
          (Summable fun j => ‖b j‖) →
            IsCompact (Erdos120.CommonScales.subsetSums b) ∧
              ∀ a ∈ Erdos120.CommonScales.subsetSums b,
                Erdos120.CommonScales.HasScalesAt (fun j => ‖b j‖) (Erdos120.CommonScales.subsetSums b) a) ∧
      (∀ (l : ℕ → ℝ),
          (∀ (n : ℕ), 0 < l n) →
            (∀ (n : ℕ), 2 * l (n + 1) < l n) →
              Erdos120.CommonScales.symmetricCantor l = Erdos120.CommonScales.subsetSums fun n => l n - l (n + 1)) ∧
        ∀ (b : ℕ → ℝ) (c : List Bool → V),
          (∀ (j : ℕ), 0 < b j) →
            (∀ (j : ℕ), 8 * b (j + 1) ≤ b j) →
              (∀ (s : List Bool), b s.length ≤ ‖c s‖ ∧ ‖c s‖ ≤ 2 * b s.length) →
                IsCompact (Erdos120.CommonScales.treeSums c) ∧
                  ∀ a ∈ Erdos120.CommonScales.treeSums c,
                    Erdos120.CommonScales.HasScalesAt b (Erdos120.CommonScales.treeSums c) a
```

To read it:

- In the definition of `HasScalesAt`, `d j / C` is a division of real numbers, and C ≥ 1.
- `univ` is the whole space X, so `HasScalesAt d univ a` says that X itself has scales d at a. A subset of V is a metric space, so X can be any subset of V, or of another ℝⁿ.
- `c • M` is the set of the points c·m with m in M, and `X + c • M` is the set of all sums x + c·m. For V = ℝ, `c • x + b` is c·x + b.
- `ε` is a number in [0, ∞], and `μ Q < μ E + ε` says that E has almost all the measure of Q. The measure of a compact set is finite.
- M is chosen after d and before Z, X, f and c. E is chosen after d, Q and ε, and before Z, A, X, f, c and b.
- The spaces X live in one universe of types `u_2`, which is arbitrary. Subsets of ℝⁿ are in the lowest one.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos120.CommonScales.HasScalesAt`. `HasScalesAt d Z a` says that a is in Z and that there are ρ > 0, C ≥ 1 and j₀ such that for every z in Z with |z − a| < ρ and every j ≥ j₀ there is z' in Z with d_j/C ≤ |z − z'| ≤ C·d_j. For example, the set of all sums of some of the numbers 1/3^j has scales 1/3^j at each point, and a set with isolated points near a has no scales at a.
- `Erdos120.CommonScales.BiLipschitzNear`. `BiLipschitzNear f a` says that f is bi-Lipschitz on some open ball with centre a. There are r > 0, K and L such that |f(x) − f(y)| ≤ K·|x − y| and |x − y| ≤ L·|f(x) − f(y)| for all x and y in the ball of centre a and radius r. `domRestrict` is the restriction of f to the ball.
- `Erdos120.CommonScales.subsetSums`. `subsetSums b` is the set of the sums Σ ε_j·b_j where each ε_j is 0 or 1. The word e gives the digits, with true for 1.
- `Erdos120.CommonScales.leftEnds`. `leftEnds l n` is the set of the left ends of the intervals at step n of the symmetric Cantor set with lengths l. At step 0 it is {0}. Each left end x gives the two left ends x and x + (l_n − l_{n+1}) at step n + 1.
- `Erdos120.CommonScales.symmetricCantor`. `symmetricCantor l` is the symmetric Cantor set with lengths l_0 > l_1 > …. It is the set of the points that are, for every n, in an interval [x, x + l_n] with x in `leftEnds l n`.
- `Erdos120.CommonScales.treeSums`. `treeSums c` is the set of the sums Σ ε_j·c(ε_0 … ε_{j−1}) where each ε_j is 0 or 1. The vector added at place j depends on the digits before it, so each node of the binary tree has its own vector.

## How the proof goes

Pass to a subsequence e of d that decreases very fast (`exists_fast_subsequence`). For each m put K = m + 1 and take, for each j ≥ m, a net of points with mutual distances at least 4K·e_j that comes within 4K·e_j of every point (`exists_net`). The set F_m has the points at distance at least e_j/(4K) from the net, for every j ≥ m. It has measure 0 by the Lebesgue density theorem (`measure_avoiding`), and M is the union of the F_m. To find a point of Z in M, start at a and move once per scale. If the point is too near the net at scale e_j, it jumps to a neighbour in Z at distance about e_j, which leaves the hole and does not reach another one (`exists_step`). The later jumps are so short that they do not undo this (`exists_chain`), and the limit is in Z and in F_m (`exists_limit`, `exists_null_set`). Part two follows because a bi-Lipschitz map keeps the scales (`HasScalesAt.image`). Part three takes E compact outside M and uses that the closure keeps the scales (`HasScalesAt.closure`). In part four, changing one digit moves the point by exactly |b_j| (`hasScalesAt_subsetSums`), and `symmetricCantor_eq` identifies the Cantor set. Part five changes one digit and puts zeros after it (`hasScalesAt_treeSums`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The problem asks about every infinite set A. This file covers only the sets A with common scales at one of their points. It says nothing about sequences that tend to 0, which have no common scales.
- Cantor sets whose parts have gaps of very different sizes at the same depth, with no control.
- The remark of the submission on the Cantor sets of Iosevich and Yavicoli that are linearly independent over the rational numbers.

## Credits

- The idea of leaving a hole through a neighbour of the set at the same scale comes from the game on diffuse sets of Broderick, Fishman, Kleinbock, Reich and Weiss, Definition 4.2 and Proposition 4.9. There the scales are geometric. See https://arxiv.org/abs/1106.1621
- The question on Cantor sets and bi-Lipschitz images is of Feng, Lai and Xiong, page 5. See https://arxiv.org/abs/2312.01319
- The statement X + cM = ℝ for all perfect sets X is Conjecture 4.8 of Jung and Lai. See https://arxiv.org/abs/2410.01275

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos120.CommonScales.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos120.CommonScales.common_scales
#print axioms Erdos120.CommonScales.common_scales
```

This is the SHA-256 of the file that was checked.

```
98439e304a324e8e36a453146e20be4a878fad3a17df1ec9cd8207de2ad13050  Main.lean
```
