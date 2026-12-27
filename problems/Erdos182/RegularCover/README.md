# Erdős problem 182, RegularCover

**For odd d and k a power of 2, a k-regular subgraph always covers a fixed share of a d-regular graph exactly when d ≥ 2k − 1.**

[All results](../../../README.md), [everything on problem 182](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 182? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos182.RegularCover.regular_cover` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 121 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [f3q9ha](https://erdosproblemaday.com/submission/f3q9ha) |

## In words

All graphs are finite and simple, and d is an odd number. A k-regular subgraph covers its own vertices. The theorem has four parts. First, let k be a power of 2. Then d + 3 ≤ 2k holds exactly when, for every M, there is a nonempty d-regular graph in which no k-regular subgraph covers more than 1/M of the vertices. Second, let k be a power of 2 with 2k ≤ d + 1. Then every d-regular graph with n vertices has a k-regular subgraph that covers at least n/(4dk) vertices. Third, let k be even with d + 3 ≤ 2k. Then for every N with d ≤ 2N + 1 there is a d-regular graph with 2N + (d + 2)(d² − 1)/2 vertices in which every k-regular subgraph misses at least 2N vertices. Fourth, let k be even and positive with 2k ≤ d + 1. Then for every N with k ≤ N + 1 there is a d-regular graph with 2N((d + 2)(d + 2 − 2k) + 1) + 2(d + 2)k(k − 1) vertices in which every k-regular subgraph misses at least 2N vertices.

## What was known before

Problem 182 was solved by [Janzer and Sudakov](https://arxiv.org/abs/2204.12455) in 2022. The question here is from [Sivashankar](https://arxiv.org/abs/2609.19777), who asks how the uncovered share depends on both degrees when k grows with d. He proved that for even k and odd d the uncovered share can be at least 1/(d² − 3), with equality for k = 2, and gave an upper bound of order k/√d. The second part, with a better constant than the one here, follows in a few lines from Theorem 4.3 of Alon, Friedland and Kalai (Regular subgraphs of almost regular graphs, J. Combin. Theory Ser. B 37 (1984), 79 to 91). For the third part, [Tashkinov](https://www.mathnet.ru/eng/mzm4388) (Mat. Zametki 43 (1988), 263 to 275, Theorem 6) proved that for every r ≥ 5 some r-regular graph has no (r − 1)-regular subgraph, so the case d = k + 1 was known, and so was the cut-off for k ≤ 4. The third part for d ≥ k + 3 and the exact cut-off for k ≥ 8 are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos182.RegularCover.regular_cover : ∀ (d : ℕ),
  Odd d →
    (∀ (r : ℕ), Erdos182.RegularCover.Vanishes (2 ^ r) d ↔ d + 3 ≤ 2 * 2 ^ r) ∧
      (∀ (r : ℕ),
          2 * 2 ^ r ≤ d + 1 →
            ∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V),
              Erdos182.RegularCover.IsReg G d →
                ∃ H, Erdos182.RegularCover.IsRegSub H (2 ^ r) ∧ Fintype.card V ≤ 4 * d * 2 ^ r * H.verts.ncard) ∧
        (∀ (k N : ℕ),
            Even k →
              d + 3 ≤ 2 * k →
                d ≤ 2 * N + 1 →
                  ∃ V x G,
                    Erdos182.RegularCover.IsReg G d ∧
                      Fintype.card V = 2 * N + (d + 2) * ((d ^ 2 - 1) / 2) ∧
                        ∀ (H : G.Subgraph),
                          Erdos182.RegularCover.IsRegSub H k → 2 * N + H.verts.ncard ≤ Fintype.card V) ∧
          ∀ (k N : ℕ),
            Even k →
              0 < k →
                2 * k ≤ d + 1 →
                  k ≤ N + 1 →
                    ∃ V x G,
                      Erdos182.RegularCover.IsReg G d ∧
                        Fintype.card V = 2 * N * ((d + 2) * (d + 2 - 2 * k) + 1) + 2 * (d + 2) * (k * (k - 1)) ∧
                          ∀ (H : G.Subgraph),
                            Erdos182.RegularCover.IsRegSub H k → 2 * N + H.verts.ncard ≤ Fintype.card V
```

To read it:

- `2 ^ r` is the power of 2 that the text calls k. The value r = 0, which is k = 1, is allowed.
- All numbers are natural numbers. `d ^ 2 - 1`, `d + 2 - 2 * k` and `k - 1` are never cut off at 0 under the conditions of each part, and `(d ^ 2 - 1) / 2` is exact because d is odd.
- `H.verts.ncard` is the number of vertices that H covers, and `Fintype.card V` is the number of vertices of the graph.
- The subgraph with no vertices counts as k-regular and covers 0 vertices. In the second part the inequality excludes it when the graph has a vertex.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos182.RegularCover.IsReg`. `IsReg G d` says that every vertex of G has exactly d neighbours. For finite graphs it is the same as `IsRegularOfDegree` in Mathlib.
- `Erdos182.RegularCover.IsRegSub`. `IsRegSub H k` says that every vertex of the subgraph H has exactly k neighbours in H. H need not be induced or spanning.
- `Erdos182.RegularCover.Vanishes`. `Vanishes k d` says that for every natural number M there is a nonempty finite d-regular graph in which M times the number of vertices of any k-regular subgraph is at most the number of vertices of the graph. In words, no positive share can always be covered.

## How the proof goes

Constructions: take a core graph with no k-regular subgraph and attach, at each missing unit of degree, a graph with d + 2 vertices by one edge (`hang`). A parity count shows that a k-regular subgraph with k even uses none of these edges (`no_cut`). A covered core vertex of smallest index would have fewer than k neighbours in the subgraph (`hang_miss`). Covering: a largest matching misses fewer than half of the vertices, by a fixed margin (`matching`). Petersen's 2-factor argument, with Hall's theorem used for an orientation (`orient`) and for the factors (`factor`), deletes few edges to lower the degrees (`trim`). Together they give a subgraph with degrees at most 2k − 1 and more than (k − 1)n edges. The Chevalley-Warning theorem over the field with two elements shows that more than (k − 1)|U| edges inside a vertex set U contain a nonempty subgraph with all degrees divisible by k (`divisible`). Applied to the vertices missed by a largest k-regular subgraph, this gives the bound (`upper_edges`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem 182 itself, which Janzer and Sudakov solved. This file is about how many vertices a k-regular subgraph can cover in a regular graph.
- The exact share that can always be covered when d ≥ 2k − 1 and k ≥ 4.
- Even k that is not a power of 2 with d ≥ 2k − 1. For k = 6 we do not know the answer for d = 11 and d = 13.
- Odd k ≥ 3.
- The lower bound 1/((d + 2)(d + 2 − 2k) + 1) for the uncovered share as a supremum. It is the limit of the fourth part when N grows, and the limit is not in Lean.

## Credits

- The attached graph with d + 2 vertices and the parity argument for the joining edges. Sivashankar uses them in Section 4.3 and takes the construction from O and West. See https://arxiv.org/abs/2609.19777

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos182.RegularCover.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos182.RegularCover.regular_cover
#print axioms Erdos182.RegularCover.regular_cover
```

This is the SHA-256 of the file that was checked.

```
9d47d508f091a132ecdb8d37f81d41721b18d13b7faf4170be9f16193ee4f76e  Main.lean
```
