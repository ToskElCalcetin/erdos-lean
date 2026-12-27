# Erdős problem 713, HangingCopies

**Hanging copies of K_{2,t} on every vertex of a K_{2,t} multiplies its Turán constant by 4√6/9.**

[All results](../../../README.md), [everything on problem 713](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 713? | No, a part of it |
| What it takes for granted | [Füredi (1996)](https://arxiv.org/abs/1306.5167) |
| Theorem in Lean | `Erdos713.HangingCopies.hanging_constant` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 117 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Write ex(n;H) for the largest number of edges of a graph with n vertices that does not contain the graph H. The graph K_{2,t} has 2 vertices called centres and t vertices called rays, and each centre is joined to each ray. Take one copy of K_{2,t}, the core, and hang k new copies of K_{2,t} from each of its t + 2 vertices, so that this vertex is a centre of each new copy. Call this graph H. Let t ≥ 2 and k ≥ 1. The theorem has five parts. First, there is a number C such that ex(n;H) ≤ (2/3)^(3/2)·√(t−1)·n^(3/2) + C·n for every n. Second, if k ≥ 2 or t = 2, then ex(3m;H) ≥ 2·ex(2m;K_{2,t}) for every m. Third, if k ≥ 2 or t = 2, and if ex(n;K_{2,t})/n^(3/2) tends to √(t−1)/2, then ex(n;H)/n^(3/2) tends to (2/3)^(3/2)·√(t−1). The last two parts are about the graph H' in which the new copies hang only from the 2 centres of the core. Fourth, there is a number C such that ex(n;K_{2,t}) ≤ ex(n;H') ≤ (√(t−1)/2)·n^(3/2) + C·n for every n. Fifth, if ex(n;K_{2,t})/n^(3/2) tends to √(t−1)/2, then so does ex(n;H')/n^(3/2). The condition in the third and fifth parts is a theorem of Füredi. For t = 2 and k = 1, H is a 4-cycle with another 4-cycle hanging from each vertex, and its constant is 2√6/9 = 0.5443, while the constant of one 4-cycle is 1/2.

## What was known before

[Füredi and Simonovits](https://arxiv.org/abs/1306.5167) state the theorem of Füredi (1996) that ex(n;K_{2,t})/n^(3/2) tends to √(t−1)/2. We did not open the paper of Füredi. [A submission of Txena](https://erdosproblemaday.com/submission/9bm5rd) proves that the constant is still √(t−1)/2 for connected graphs made of edges and blocks K_{2,s} with s ≤ t, if all the large blocks share a vertex that is a centre in all of them or a ray in all of them. [Zhao, Cheng, Chi, Győri, Tompkins and Wang](https://arxiv.org/abs/2604.11366) prove that the constant is between 0.518 and 0.603 for two 4-cycles that share an edge. [Dong, Gao and Liu](https://arxiv.org/abs/2501.12953) show that gluing two copies of a connected bipartite graph at a vertex of the same part does not change the order of the extremal number, and they give no constants. The exact constant of the graphs here is new as far as we could find. It shows that the common vertex cannot simply be dropped from the theorem of Txena.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos713.HangingCopies.hanging_constant : ∀ (t k : ℕ),
  2 ≤ t →
    1 ≤ k →
      (∃ C,
          ∀ (n : ℕ),
            ↑(extremalNumber n (Erdos713.HangingCopies.HungAll t k)) ≤
              (2 / 3) ^ (3 / 2) * √(↑t - 1) * ↑n ^ (3 / 2) + C * ↑n) ∧
        (2 ≤ k ∨ t = 2 →
            ∀ (m : ℕ),
              2 * extremalNumber (2 * m) (Erdos713.HangingCopies.K2 t) ≤
                extremalNumber (3 * m) (Erdos713.HangingCopies.HungAll t k)) ∧
          (2 ≤ k ∨ t = 2 →
              Erdos713.HangingCopies.TuranConstant (Erdos713.HangingCopies.K2 t) (√(↑t - 1) / 2) →
                Erdos713.HangingCopies.TuranConstant (Erdos713.HangingCopies.HungAll t k)
                  ((2 / 3) ^ (3 / 2) * √(↑t - 1))) ∧
            (∃ C,
                ∀ (n : ℕ),
                  extremalNumber n (Erdos713.HangingCopies.K2 t) ≤
                      extremalNumber n (Erdos713.HangingCopies.HungCenters t k) ∧
                    ↑(extremalNumber n (Erdos713.HangingCopies.HungCenters t k)) ≤
                      √(↑t - 1) / 2 * ↑n ^ (3 / 2) + C * ↑n) ∧
              (Erdos713.HangingCopies.TuranConstant (Erdos713.HangingCopies.K2 t) (√(↑t - 1) / 2) →
                Erdos713.HangingCopies.TuranConstant (Erdos713.HangingCopies.HungCenters t k) (√(↑t - 1) / 2))
```

To read it:

- In `(2 / 3) ^ (3 / 2)`, `↑n ^ (3 / 2)` and `√(↑t - 1) / 2` the numbers are real, so 3 / 2 is one and a half and the powers are real powers.
- `↑t`, `↑n` and the arrow before `SimpleGraph.extremalNumber` turn a natural number into a real number. So `↑t - 1` is a subtraction of real numbers. In `2 * m` and `3 * m` the numbers are natural.
- `2 ≤ k ∨ t = 2` means that k ≥ 2 or t = 2.
- The theorem of Füredi appears inside the statement, as the condition of the third and the fifth part. The other parts do not depend on it.

The statement uses these definitions from the file. `Erdos713.HangingCopies.TuranConstant (Erdos713.HangingCopies.K2 t) (√(↑t - 1) / 2)` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos713.HangingCopies.K2`. `K2 t` is the graph K_{2,t}. Its vertices are 2 centres and t rays, and each centre is joined to each ray.
- `Erdos713.HangingCopies.hang`. `hang K r t` starts from the graph K. For each index j it adds a new vertex `(j, none)` and t new vertices `(j, some i)`, and it joins these t vertices to `(j, none)` and to the vertex `r j` of K. So a new copy of K_{2,t} hangs from `r j`, with `r j` and `(j, none)` as its centres.
- `Erdos713.HangingCopies.HungAll`. `HungAll t k` is the graph H. It is K_{2,t} with k new copies of K_{2,t} hanging from each of its t + 2 vertices. For t = 2 and k = 1 it has 16 vertices and 20 edges.
- `Erdos713.HangingCopies.HungCenters`. `HungCenters t k` is the graph H'. It is K_{2,t} with k new copies of K_{2,t} hanging from each of its 2 centres, and none from its rays.
- `Erdos713.HangingCopies.TuranConstant`. `TuranConstant H c` says that ex(n;H)/n^(3/2) tends to c when n grows. Here ex(n;H) is `SimpleGraph.extremalNumber n H` of Mathlib, the largest number of edges of a graph with n vertices that does not contain H.

## How the proof goes

For the first part, call a vertex rich if it is a centre of copies of K_{2,t} that avoid any given small set. After deleting a number of edges linear in n (`cleaned_sum`), a vertex that is not rich has at most t − 1 common neighbours with almost every other vertex (`poor_common`), and two rich vertices have at most t − 1 rich common neighbours, because otherwise the copies can be hung one at a time (`hang_isContained`). The lemma `weighted` counts paths of length two with the weight 1 + r(v)/d(v) on a vertex v that is not rich, where d(v) is its degree and r(v) its number of rich neighbours, and weight 1 on a rich vertex. By the inequality `key_pointwise` and Cauchy-Schwarz, the square of the sum of the degrees is at most s·(t − 1)·(2n − s)², up to a term of order n times that sum, for some s between 0 and n. The largest value of s·(2n − s)² is 32n³/27 (`cubic_bound`). For the second part, take a graph with 2m vertices and no K_{2,t}, and add a copy of each of m vertices with large degrees (`lower_all`). A new vertex is a centre of copies of K_{2,t} with only one possible second centre (`clone_partner`), so it cannot be in the core (`clone_free`).

## What it takes for granted

- `Erdos713.HangingCopies.TuranConstant (Erdos713.HangingCopies.K2 t) (√(↑t - 1) / 2)`. This is the condition of the third and the fifth part. It says that ex(n;K_{2,t})/n^(3/2) tends to √(t−1)/2 when n grows, for the number t of the statement. It is a theorem of Füredi. The survey of Füredi and Simonovits states it as Theorem 3.11, on page 30, for every fixed t, with K_{2,t+1} in place of K_{2,t} and with an error of order n^(4/3). We did not open the original paper. This is a theorem of [Füredi (1996)](https://arxiv.org/abs/1306.5167). It was published in Journal of Combinatorial Theory, Series A. It is not proved here.

## What is not proved here

- The theorem of Füredi on K_{2,t}. It is a condition in the two parts about limits.
- The question of the problem for all bipartite graphs. The theorem gives the asymptotic only for the graphs described here.
- The announced negative answer of Kang, Wang and Zhao. It is not used and it was not checked.
- The constant for k = 1 and t ≥ 3 when the copies hang from every vertex. There the file has only the upper bound.
- The constant for two copies of K_{2,t} with t ≥ 3 where a centre of one is a ray of the other.
- The remark of the submission that the limit is the same for every graph between two of these graphs. It follows because ex(n;H) does not decrease when H grows.

## Credits

- The condition in the parts about limits is a theorem of Füredi (1996), read in the survey of Füredi and Simonovits. On page 66 the survey also multiplies the vertices of a graph with no 4-cycle to get a lower bound for another graph. See https://arxiv.org/abs/1306.5167
- The idea of deleting a linear number of edges, so that a vertex that is not a centre of many copies has few common neighbours with almost every other vertex, is in Proposition 2 of the submission of Txena. The code in the file was written for this result. See https://erdosproblemaday.com/submission/9bm5rd
- Zhao, Cheng, Chi, Győri, Tompkins and Wang also add copies of some of the vertices of a graph with no 4-cycle, for two 4-cycles that share an edge (page 6). See https://arxiv.org/abs/2604.11366

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos713.HangingCopies.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos713.HangingCopies.hanging_constant
#print axioms Erdos713.HangingCopies.hanging_constant
```

This is the SHA-256 of the file that was checked.

```
25eb9f07e1729d33ed6ba6afa0616d71175fbd6e8b49e92ff954b5ca9aded804  Main.lean
```
