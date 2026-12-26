# Erdős problem 1045, RadialInterpolations

**Pushing the diameters of a regular 2m-gon by a continuous function g gains a constant factor exactly when g is Lipschitz and not A cos θ + B sin θ.**

[All results](../../../README.md), [everything on problem 1045](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1045? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1045.RadialInterpolations.radial_interpolations` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 166 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [gb7327](https://erdosproblemaday.com/submission/gb7327) |

## In words

Take a regular polygon with an even number n of vertices on the unit circle, and a continuous function g on the real line with g(θ + π) = −g(θ). Choose a push t > 0 and move the vertex at angle θ outwards by t·g(θ)/n, inwards if this is negative. Each segment that joins two opposite vertices keeps its length 2 and slides along itself. The push fits if no two of the new points are more than 2 apart. Let Δ be the product of the distances over all ordered pairs of different points. The regular polygon has Δ = n^n. We say that g works if there are pushes, one for each even n, that fit and make Δ at least c·n^n for all large even n, with one constant c > 1. The theorem says that g works exactly when g is Lipschitz and is not of the form A cos θ + B sin θ. If g works, there is a single push τ > 0 that fits for every even n, and one constant c > 1 is enough for all pushes s ≥ τ that fit, for every large even n. The last line gives two examples. The function cos θ + (1/10) cos 5θ works, and cos θ does not.

## What was known before

[Sothanaphan](https://arxiv.org/abs/2512.14251) pushed the diameters by a piecewise linear function and got Δ ≥ 1.0378·n^n for large even n. He saw in numerics that the cosine gives no gain, and wrote that there was no good understanding of which interpolations work. [Cambie, Decadt, Dong, Hu and Tang](https://arxiv.org/abs/2603.07088) used a triangular wave of frequency 3 and got about 1.2685. Their lemmas give the case of a Lipschitz function and a fixed push. [Haosen Wang](https://doi.org/10.5281/zenodo.24987328) explained, for triangular waves, why the first harmonic adds nothing. The quadratic form in the proof is in the paper of [Boyang Hu](https://github.com/Rogerhu12/Erdos1045), who states the exact limit 1.304457 for the maximum. The theorem here is a short consequence of the paper of Cambie and others. We found no statement of the criterion for every continuous function.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1045.RadialInterpolations.radial_interpolations : (∀ (g : ℝ → ℝ),
    Continuous g →
      (∀ (x : ℝ), g (x + Real.pi) = -g x) →
        (Erdos1045.RadialInterpolations.Works g ↔
            (∃ K, LipschitzWith K g) ∧ ¬∃ A B, ∀ (x : ℝ), g x = A * cos x + B * sin x) ∧
          (Erdos1045.RadialInterpolations.Works g →
            ∃ τ,
              0 < τ ∧
                (∀ (n : ℕ), 0 < n → Even n → Erdos1045.RadialInterpolations.Fits g τ n) ∧
                  ∃ c,
                    1 < c ∧
                      ∃ N,
                        ∀ (n : ℕ),
                          N ≤ n →
                            Even n →
                              ∀ (s : ℝ),
                                τ ≤ s →
                                  Erdos1045.RadialInterpolations.Fits g s n →
                                    c * ↑n ^ n ≤
                                      Erdos1045.RadialInterpolations.Delta (Erdos1045.RadialInterpolations.pt g s n))) ∧
  (Erdos1045.RadialInterpolations.Works fun x => cos x + cos (5 * x) / 10) ∧ ¬Erdos1045.RadialInterpolations.Works cos
```

To read it:

- `pt g t n j` is the point number j, for j from 0 to n − 1. The arrows ↑ turn whole numbers into real or complex numbers, so every division is exact.
- `LipschitzWith K g` says that |g(x) − g(y)| ≤ K·|x − y| for all x and y. Here K is a real number that is not negative.
- `c * ↑n ^ n ≤ Delta (pt g (t n) n)` for some c > 1 and all large even n says that the lower limit of Δ/n^n along even n is greater than 1.
- The second part, after the arrow that follows `Works g`, uses the same c and N for every push s ≥ τ that fits.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1045.RadialInterpolations.pt`. `pt g t n j` is the point (1 + t·g(2πj/n)/n)·e^(2πij/n) of the plane, for j from 0 to n − 1. This is the vertex number j of the regular polygon, pushed along its radius.
- `Erdos1045.RadialInterpolations.Delta`. `Delta z` is the product of the distances |z_i − z_j| over all ordered pairs with i ≠ j, as in the problem.
- `Erdos1045.RadialInterpolations.Fits`. `Fits g t n` says that all the distances between the n points `pt g t n j` are at most 2.
- `Erdos1045.RadialInterpolations.Works`. `Works g` says that there are pushes t(n), positive and fitting for every even n > 0, and a constant c > 1, such that Δ ≥ c·n^n for all large even n.

## How the proof goes

The lemma `log_PP` writes log Δ exactly in terms of the pushes. The lemma `diam_step` shows that, if the push fits, the pushes of neighbouring vertices differ by at most 20/n², and `diam_ok` is a converse. So log(Δ/n^n) is a quadratic form `SS` up to an error of order 1/n (`log_upper`, `log_lower`). Parseval's identity on the integers mod n diagonalizes it (`TT_spectral`). It is 0 for A cos θ + B sin θ (`SS_pure`), and `SS_ge` bounds it below by a sum of squares that is large for any other continuous g (`pure_char`, `big_sum`). This gives the gain (`uniform_gain`). In the other direction, a gain keeps the pushes away from 0 (`TT_small`), and then the bound on neighbouring vertices makes g Lipschitz (`lip_of_works`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, which asks for the maximum of Δ. The theorem gives no new bound for it.
- The size of the gain for a given g, and the largest push that fits.
- Odd n, functions g that are not continuous, and points that also move in angle.

## Credits

- The construction, the question of which interpolations work, and the cancellation by opposite points are Sothanaphan's. See https://arxiv.org/abs/2512.14251
- The second-order expansion and the limit for a Lipschitz push are in Lemmas 22 to 27 and 34 of Cambie, Decadt, Dong, Hu and Tang, written for one triangular wave. See https://arxiv.org/abs/2603.07088
- The quadratic form with weights (k − 1)(n − 1 − k), and the sum k(n − k) that gives it, are in the paper of Boyang Hu. See https://github.com/Rogerhu12/Erdos1045
- Haosen Wang diagonalized the form for the pushes cos kθ with the discrete Parseval identity, and explained why the first harmonic adds nothing. See https://doi.org/10.5281/zenodo.24987328
- The abstract of Dylan Z. Liu has a sum over roots of unity with the same weights. See https://doi.org/10.5281/zenodo.23290302

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1045.RadialInterpolations.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1045.RadialInterpolations.radial_interpolations
#print axioms Erdos1045.RadialInterpolations.radial_interpolations
```

This is the SHA-256 of the file that was checked.

```
efca6fde35e2585acf5dcddf8dd6878cdb4ab8350527b0ad553625e350ac3679  Main.lean
```
