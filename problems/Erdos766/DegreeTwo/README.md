# Erdős problem 766, DegreeTwo

**If H is bipartite, has a 4-cycle and has degrees at most 2 on one side, then ex(n; H) is (√(m−1)/2 + o(1)) n^(3/2) for an explicit m.**

[All results](../../../README.md), [everything on problem 766](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 766? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167) |
| Theorem in Lean | `Erdos766.DegreeTwo.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 137 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [6dvrtn](https://erdosproblemaday.com/submission/6dvrtn) |

## In words

For a graph H, ex(n; H) is the largest number of edges of a graph with n vertices that contains no copy of H, induced or not. Let H be a finite bipartite graph with sides A and B, and suppose that every vertex of B has at most 2 neighbours. Let m be the largest number of common neighbours of two vertices of A, and suppose that m ≥ 2, which means that H contains a 4-cycle. The theorem has two parts. (1) For every ε > 0 and all large n, ex(n; H) ≤ (√(m−1)/2 + ε) n^(3/2). This part uses no theorem from a paper. (2) If ex(n; K_{2,m}) / n^(3/2) tends to √(m−1)/2 as n grows, which is a theorem of Füredi, then ex(n; H) / n^(3/2) has the same limit.

## What was known before

The upper bound with this constant is new, as far as we could find. The proof is short, and most of its ideas are in the papers named under Credits. Füredi proved ex(n; H) = O(n^(3/2)) for all of these graphs, with a constant that grows with the size of H. It is Theorem 7.15 and formula (7.4) of [the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167). For H = K_{2,m} the constant √(m−1)/2 is also his, and it is Theorem 3.11 of the same survey. When H has no 4-cycle, [Conlon and Lee](https://arxiv.org/abs/1807.05008) proved that ex(n; H) = O(n^(3/2 − δ)) for some δ > 0 that depends on H, and [Janzer](https://arxiv.org/abs/1809.00468) gave a larger δ. [Sudakov and Tomon](https://arxiv.org/abs/1910.11048) proved ex(n; H) = o(n^(2 − 1/t)) when one side of H has degrees at most t and H has no K_{t,t}. With t = 2 this leaves out every H with a 4-cycle. If H is t copies of the 4-cycle that share one vertex, Theorem 1.5 of [Desai](https://arxiv.org/abs/2303.15635), on the largest spectral radius, gives an upper bound with the constant √t/2. The constant here is 1/2. [Zhao, Cheng, Chi, Győri, Tompkins and Wang](https://arxiv.org/abs/2604.11366) proved, in their Theorem 4.2, an upper bound with the constant √(t−1)/(2√2) for bipartite graphs with n vertices and some graphs H with t vertices on one side. It is the best possible for K_{2,t}. [Kang, Wang and Zhao](https://arxiv.org/abs/2612.24129) found bipartite graphs H, with vertices of degree 3 or more on both sides, for which ex(n; H) has order n^(3/2) and ex(n; H) / n^(3/2) has no limit. For the function f(n; k, l) of the problem, [a public proposal of 3 December 2026](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7891) gives upper bounds of the form O(n^(1 + 1/r)) for l ≤ 2k − 4, without constants, and leaves open whether f increases strictly with l.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos766.DegreeTwo.main_theorem : ∀ {V : Type u_1} [Fintype V] (H : SimpleGraph V) (A : Set V) (m : ℕ),
  2 ≤ m →
    (∀ (u v : V), H.Adj u v → (u ∈ A ↔ v ∉ A)) →
      (∀ b ∉ A, (H.neighborSet b).ncard ≤ 2) →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (H.commonNeighbors x y).ncard ≤ m) →
          (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (H.commonNeighbors x y).ncard = m) →
            (∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in atTop, ↑(extremalNumber n H) ≤ (√(↑m - 1) / 2 + ε) * ↑n ^ (3 / 2)) ∧
              (Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 2) (Fin m))) / ↑n ^ (3 / 2)) atTop
                  (nhds (√(↑m - 1) / 2)) →
                Tendsto (fun n => ↑(extremalNumber n H) / ↑n ^ (3 / 2)) atTop (nhds (√(↑m - 1) / 2)))
```

To read it:

- The exponent `3 / 2`, the quotients and the difference `↑m - 1` are real numbers. Lean does not print the type. As m ≥ 2, the number under the root is at least 1.
- `↑` turns a natural number into a real number.
- `A` is a set of vertices of H, and the other side B is its complement. The hypothesis on `H.Adj u v` says that every edge joins A and its complement.
- `.ncard` is the number of elements of a set. The graph H is finite, so no set here is infinite.
- `∀ᶠ (n : ℕ) in atTop` means for every natural number n from some point on, which may depend on H and ε.
- `Tendsto F atTop (nhds a)` means that F(n) tends to a as n grows.
- `completeBipartiteGraph (Fin 2) (Fin m)` is the complete bipartite graph with sides 2 and m.
- The first `Tendsto` in the statement is followed by an arrow `→`. It is the hypothesis of the second part only. The first part does not depend on it.

`Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 2) (Fin m))) / ↑n ^ (3 / 2)) atTop` is explained below, under "What it takes for granted". The other names are from Mathlib.

## How the proof goes

Take a graph G with n vertices and no copy of H. A copy of H can be built from a list of vertices of G in which every pair has enough common neighbours, with Hall's marriage theorem (`copy_of_roots`). So no such list of a fixed length k has all of its pairs with very many common neighbours (`heavy_empty`), and a simple form of Turán's theorem (`no_tuple`) gives a bound of the right order for the number of edges between any two sets of vertices (`coarse`). Call a pair rich if it has at least m common neighbours. If a set X of vertices contains few rich pairs, Cauchy's inequality bounds the sum of the degrees in X with the constant √(m−1) (`sparse_bound`). By induction on j, the same holds if X contains few lists of j vertices with all pairs rich (`clique_bound`). For this, X is cut into a small set, blocks of vertices that are rich partners of one vertex, and a rest with few rich pairs. The edges at vertices of very large degree are deleted at a small cost (`trim_degrees`). Then a list of k vertices with all pairs rich gives a copy of H, unless one vertex is joined to three of its members or one member is joined to two others (`bad_tuple`). There are few such lists (`tuple_bound`), so the set of all vertices satisfies the condition for j = k (`degree_two_upper_bound`). For part (2), H contains K_{2,m}, which gives the lower bound.

## What it takes for granted

- `Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 2) (Fin m))) / ↑n ^ (3 / 2)) atTop`. This is the hypothesis of part (2). Part (1) does not use it. For the number m of the theorem, ex(n; K_{2,m}) / n^(3/2) tends to √(m−1)/2 as n grows. It is Theorem 3.11 of the survey of Füredi and Simonovits, with t = m − 1. The survey cites it as reference [113], Z. Füredi, New asymptotics for bipartite Turán numbers. We did not open the original article and quote it through the survey. Only the lower bound is used. This is a theorem of [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167). It was published in J. Combin. Theory Ser. A 75 (1996), pages 141 to 144. It is not proved here.

## What is not proved here

- Both questions of the problem. The theorem gives the constant of ex(n; H) for one class of graphs H. The estimates of f(n; k, l) and the steps from l to l + 1 that the submission takes from it, in its Corollary 3, are not in Lean.
- The error term in Theorem 2 of the submission, which is O(n^(3/2 − c)) with c = 10^(−k). For s ≥ 2, part (1) with H = U(k,2,s) gives the constant of that theorem, with ε in place of the error term. No rate for the error is in Lean.
- Theorem 2 of the submission in the case s = 1, where the graph has no 4-cycle.
- Füredi's theorem for K_{2,m}. It is the hypothesis of part (2).
- Bipartite graphs with a vertex of degree 3 or more on each side.
- The same questions for another function in a paper of Erdős from 1964, the least number of edges that forces some graph with k vertices and l edges.

## Credits

- The use of Turán's theorem among the neighbours of one vertex, for pairs with many common neighbours (`heavy_empty`, `no_tuple` and `coarse`), is in Conlon and Lee, at the end of the proof of Lemma 3.2. Section 5 of the same paper has a count like that of the bad lists. See https://arxiv.org/abs/1807.05008
- The same use of Turán's theorem is in Lemma 10 of Janzer, as a lower bound for the number of pairs with few common neighbours. See https://arxiv.org/abs/1809.00468
- The count of the bad lists, where one vertex is joined to three members of the list (`bad_tuple` and `tuple_bound`), is close to Claim 12 of Sudakov and Tomon. They prove ex(n; H) = o(n^(2 − 1/t)) when H has no K_{t,t} and one side has degrees at most t. See https://arxiv.org/abs/1910.11048

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos766.DegreeTwo.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos766.DegreeTwo.main_theorem
#print axioms Erdos766.DegreeTwo.main_theorem
```

This is the SHA-256 of the file that was checked.

```
5daf7d23243c992d6c10e0ba12114ba8be055b50dcd8b7feaa15d22d37c6c003  Main.lean
```
