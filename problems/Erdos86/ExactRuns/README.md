# Erdős problem 86, ExactRuns

**Exact size of the largest color class in a 2-coloring of the cube Q_n with no one-colored 4-cycle, for long runs of dimensions n.**

[All results](../../../README.md), [everything on problem 86](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 86? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos86.ExactRuns.exact_value` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 221 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let M = 2^m with m ≥ 1, let k ≥ 1 and r = kM, let s be 1 or −1, and let a be a whole number with 3a ≤ M or 2a = M. Put n = r² + 1 + 2ska. Color each edge of the n-dimensional cube with one of two colors so that no 4-cycle has a single color. Then the largest possible size of a color is exactly B = (n + r + sa/M)·2^n/4. If every 4-cycle must have one or three red edges, the least possible number of red edges is exactly F = (n − r − sa/M)·2^n/4. One coloring attains both values. Also F ≤ (n − √n + (2 − √2)/√n)·2^n/4. For k = 1 and r = 2^m this covers every odd n with |n − r² − 1| ≤ 2r/3.

## What was known before

[Lujia Wang](https://arxiv.org/abs/2611.14906) found both exact values for n = r² + 1, and for n = r² + 1 + pr/2 when 4 divides r and p is ±1, ±2 or ±3. The theorem here extends his Theorem 1.1 by his method and is a short consequence of his paper. As far as we could find, the values for the other n are new, and the first of them is n = 31. For n = 31 the best lower bound that we found was that of [Kawane](https://zenodo.org/records/24953515), with 19,553,845,248 edges, and the theorem gives 19,595,788,288. Wang also asked if the constant 2 − √2 in the last inequality works for every n. The theorem says yes only for its own n, which have density 0.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos86.ExactRuns.exact_value : ∀ (m k a n : ℕ) (s : ℤ),
  1 ≤ m →
    1 ≤ k →
      3 * a ≤ 2 ^ m ∨ 2 * a = 2 ^ m →
        s = 1 ∨ s = -1 →
          ↑n = (↑k * 2 ^ m) ^ 2 + 1 + 2 * s * ↑k * ↑a →
            ∃ B F,
              ↑B = (↑n + ↑k * 2 ^ m + ↑s * ↑a / 2 ^ m) * 2 ^ n / 4 ∧
                ↑F = (↑n - ↑k * 2 ^ m - ↑s * ↑a / 2 ^ m) * 2 ^ n / 4 ∧
                  IsGreatest {e | ∃ R, Erdos86.ExactRuns.Good R ∧ R.edgeSet.ncard = e} B ∧
                    IsLeast {e | ∃ R, Erdos86.ExactRuns.FullyFrustrated R ∧ R.edgeSet.ncard = e} F ∧
                      (∃ R,
                          Erdos86.ExactRuns.Good R ∧
                            Erdos86.ExactRuns.FullyFrustrated (Erdos86.ExactRuns.cube n \ R) ∧
                              R.edgeSet.ncard = B ∧ (Erdos86.ExactRuns.cube n \ R).edgeSet.ncard = F) ∧
                        ↑F ≤ (↑n - √↑n + (2 - √2) / √↑n) * 2 ^ n / 4
```

To read it:

- The vertices of the cube are the functions `Fin n → Bool`, that is, the lists of n zeros and ones.
- `IsGreatest S B` says that B belongs to the set S and that no element of S is larger. `IsLeast S F` is the same with the smallest element.
- `R.edgeSet.ncard` is the number of edges of R. `cube n \ R` is the graph of the edges of the cube that are not in R.
- The two equations for B and F are between rational numbers, so the divisions are exact, and the subtractions too. The last inequality is between real numbers.
- The number s is an integer, and n is a natural number that satisfies the equation in the hypothesis `hn`. The conditions make n odd and at least 3.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos86.ExactRuns.cube`. `cube n` is the graph of the n-dimensional cube. Two lists of n zeros and ones are joined when they differ in exactly one position.
- `Erdos86.ExactRuns.Good`. `Good R` says that R is a part of the cube, that R has no 4-cycle, and that the rest of the cube has no 4-cycle. So coloring R with one color and the rest with the other leaves no 4-cycle of one color.
- `Erdos86.ExactRuns.redCount`. `redCount R a b c d` is the number of edges of R among ab, bc, cd and da.
- `Erdos86.ExactRuns.FullyFrustrated`. `FullyFrustrated R` says that R is a part of the cube and that every 4-cycle of the cube has one or three edges in R.

## How the proof goes

Give blue edges the sign 1 and red edges the sign −1. The sum of the signs at a vertex is odd and r is even, and its mean square is at most n (`second_moment`), which gives the upper bound (`bound`). For the construction, a cube whose directions have weights is refined to a cube with more directions and smaller weights, and the weighted sums of signs do not change (`block`, `Has.four`, `Has.pair`). The lemma `ref_reach` starts from one direction of weight M and reaches a list of weights with an entry a and another entry M/2. Multiplying by k and changing one weight by s makes every sum equal to r + 1 or r − 1 (`has_change`), and `ref_ones` refines the list to n weights equal to 1. The lemma `constant` proves the last inequality.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem. The upper bound here is only for a graph whose complement in the cube also has no 4-cycle. For one graph with no 4-cycle the theorem gives only a lower bound.
- The question of Wang on the constant 2 − √2 for every n.
- The comparisons with other work, which are in the submission.

## Credits

- The method. The upper bound, the refinements of weighted cubes, the reduction to weights equal to 1 and the change of one weight by 1 are Proposition 6.1, Lemma 2.1, Theorem 2.2 and the proof of (1.3) in this paper of Lujia Wang. He credits the averaging argument to Derrida, Pomeau, Toulouse and Vannimenus. The lemma `ref_reach` follows the idea of his Lemma 4.1. See https://arxiv.org/abs/2611.14906

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos86.ExactRuns.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos86.ExactRuns.exact_value
#print axioms Erdos86.ExactRuns.exact_value
```

This is the SHA-256 of the file that was checked.

```
3a5c9bdf706404d48041c5e7a3de68504456df6ca38e2fd84600cc0dc34fa14c  Main.lean
```
