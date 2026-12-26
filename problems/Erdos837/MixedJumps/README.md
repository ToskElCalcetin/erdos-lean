# Erdős problem 837, MixedJumps

**If a hypergraph may have edges of several sizes, the largest being k ≥ 3, every density from 1 up to the maximum is a non-jump, and below 1 only size k matters.**

[All results](../../../README.md), [everything on problem 837](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 837? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [Li and Liu (2026)](https://arxiv.org/abs/2610.07049v2), not in a journal |
| Theorem in Lean | `Erdos837.MixedJumps.mixed_jumps` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 363 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [6z3cug](https://erdosproblemaday.com/submission/6z3cug) |

## In words

Let R be a finite set of positive whole numbers with at least two elements, and let k ≥ 3 be the largest one. An R-graph is a finite hypergraph in which the size of every edge is in R. Its density h(G) adds, over the sizes r in R, the fraction of the sets of r vertices that are edges. So h(G) goes from 0 to |R|, the number of elements of R. A number α is a jump for R if there is c > 0 such that, for every ε > 0 and every t ≥ k, every large enough R-graph with density at least α + ε has t vertices on which the density is at least α + c. It is a strong jump if density at least α − c is already enough for this. It is a weak jump if it is a jump and not a strong jump, and a non-jump if it is not a jump. The theorem has four parts, for α from 0 to |R|. First, α fails to be a strong jump for R exactly when it fails to be a strong jump for {k} or α ≥ 1. Second, every α with 1 ≤ α < |R| is a non-jump for R. Third, for α < 1, α is a jump for R exactly when it is a jump for {k}, and the same holds for strong jumps. Fourth, the weak jumps for R are the weak jumps for {k} below 1, together with |R|. The proof takes one theorem of Li and Liu on hypergraphs with edges of size 3 for granted, as the hypothesis `li_liu`.

## What was known before

[Johnston and Lu](https://arxiv.org/abs/1403.1220) defined these notions for several edge sizes and settled R = {1, 2}, where every number is a jump. [Li and Liu](https://arxiv.org/abs/2610.07049v2) proved that every number in [4/9, 1] is the Turán density of a family of hypergraphs with edges of size 3, and that the same holds for [2·k!/k^k, 1] and edges of size k, for every k ≥ 3. They treat one size at a time. For one size, the question is due to Erdős, and Frankl and Rödl found the first non-jumps (Hypergraphs do not jump, Combinatorica 4 (1984), 149–159). We did not open that paper. [A submission of Ledesma Márquez](https://erdosproblemaday.com/submission/5re8j3) gives other non-jumps for size 3, near 0.24. The theorem here is a short consequence of the papers of Johnston and Lu and of Li and Liu. The part that mixes the sizes, mainly the sets {1, 3} and {1, 4}, and the statement for all R are new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos837.MixedJumps.mixed_jumps : (∀ (α : ℝ), 4 / 9 ≤ α → α < 1 → ¬Erdos837.MixedJumps.IsJump {3} α) →
  ∀ (R : Finset ℕ) (k : ℕ),
    (∀ r ∈ R, 1 ≤ r) →
      2 ≤ R.card →
        3 ≤ k →
          k ∈ R →
            (∀ r ∈ R, r ≤ k) →
              (∀ (α : ℝ),
                  0 ≤ α →
                    α ≤ ↑R.card →
                      (¬Erdos837.MixedJumps.IsStrongJump R α ↔ ¬Erdos837.MixedJumps.IsStrongJump {k} α ∨ 1 ≤ α)) ∧
                (∀ (α : ℝ), 1 ≤ α → α < ↑R.card → ¬Erdos837.MixedJumps.IsJump R α) ∧
                  (∀ (α : ℝ),
                      0 ≤ α →
                        α < 1 →
                          (Erdos837.MixedJumps.IsJump R α ↔ Erdos837.MixedJumps.IsJump {k} α) ∧
                            (Erdos837.MixedJumps.IsStrongJump R α ↔ Erdos837.MixedJumps.IsStrongJump {k} α)) ∧
                    ∀ (α : ℝ),
                      0 ≤ α →
                        α ≤ ↑R.card →
                          (Erdos837.MixedJumps.IsWeakJump R α ↔
                            α < 1 ∧ Erdos837.MixedJumps.IsWeakJump {k} α ∨ α = ↑R.card)
```

To read it:

- The parenthesis in the first line, before the arrow, is the hypothesis `li_liu`. The statement does not show its name.
- In `4 / 9` the division is of real numbers. It is four ninths.
- `↑R.card` is |R|, the number of elements of R, as a real number. The numbers α are real, and k and the elements of R are natural numbers.
- `¬` means not. `{3}` and `{k}` are the sets with one element, so they stand for the usual hypergraphs with all edges of size 3 or of size k.
- In `α < 1 ∧ IsWeakJump {k} α ∨ α = ↑R.card` the word and is read before the word or.

The statement uses these definitions from the file. `∀ (α : ℝ), 4 / 9 ≤ α → α < 1 → ¬Erdos837.MixedJumps.IsJump {3} α` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos837.MixedJumps.IsJump`. `IsJump R α` says that α is a jump for R. There is a real number c > 0 such that for every ε > 0 and every t at least as large as all elements of R there is n₀ such that every R-graph G with n ≥ n₀ vertices and density at least α + ε has a set T of t vertices on which the density is at least α + c. This is Definition 2 of Johnston and Lu. They ask for a subgraph on t vertices. Here G keeps all its edges inside T, which gives the largest density, so the two conditions are the same.
- `Erdos837.MixedJumps.IsStrongJump`. `IsStrongJump R α` says that α is a strong jump for R. It is the same as `IsJump`, but the condition on G is density at least α − c, and there is no ε. This is Definition 3 of Johnston and Lu.
- `Erdos837.MixedJumps.IsWeakJump`. `IsWeakJump R α` says that α is a jump for R and not a strong jump for R.
- `Erdos837.MixedJumps.lubellOn`. It is used in `IsJump` and `IsStrongJump`. `lubellOn G T` is the density of the hypergraph G on the set T of vertices. It adds 1/C(|T|, |e|) over the edges e of G inside T, where C(|T|, |e|) is the number of subsets of T with |e| elements. With T equal to the set of all vertices it is h(G).

## How the proof goes

Call N(R) the set of numbers that are not strong jumps for R. The lemma `attains_iff` says that α is in N(R) exactly when there are large R-graphs of density close to α in which no large set of vertices has density much above α. The main tool is a construction with two parts, S and T, that hold graphs of given densities inside and across. Its density is a polynomial F(t), where t is the share of the vertices in T, and `twoPart_max` says that the maximum of F on [0, 1] is in N(R). When a parameter moves over an interval, so does this maximum (`sweep`). From this and `li_liu`, the lemma `uniform_interval` gets [2·k!/k^k, 1] inside N({k}) for every k ≥ 3, by the method of Li and Liu. Then `pair_interval` puts [1, 2] inside N({r, k}) for every r < k. For {1, 3} it uses 15 choices of the parameters (`pair_one_three`), and each one gives an inequality for a polynomial of degree 3. The other sizes are added one by one (`add_mem`, `extend_interval`), and this gives [1, |R|] inside N(R). Below 1, a theorem of Erdős from 1964, proved in the file as `Caja.box`, shows that an R-graph with many edges of a size r < k has a set of t vertices with density at least r!/r^r, which is at least 2·k!/k^k. So the smaller edges can be removed (`dense_or_uniform`), and jumps and strong jumps for {k} pass to R.

## What it takes for granted

- `∀ (α : ℝ), 4 / 9 ≤ α → α < 1 → ¬Erdos837.MixedJumps.IsJump {3} α`. This is the hypothesis `li_liu`. Every real number α with 4/9 ≤ α < 1 is a non-jump for hypergraphs with all edges of size 3. The source is Theorem 1.1(iii) of version 2 of the preprint. It says that every number in [4/9, 1] is the Turán density of a family of such hypergraphs. The form used here follows from two theorems of Johnston and Lu (Theorems 2 and 5 of arXiv 1403.1220), because every number in [4/9, 1) is then a limit of larger Turán densities. That step is not in Lean. The preprint uses a computer check in its proof, and it says that all its proofs were generated by GPT. This is a theorem of [Li and Liu (2026)](https://arxiv.org/abs/2610.07049v2). It is not published in a journal, as far as we could find. It is not proved here.

## What is not proved here

- The theorem of Li and Liu on edges of size 3. It is a hypothesis here.
- The question of the problem, which asks for the set A_3. The theorem is about several edge sizes together. For R with k = 3 it gives the answer in terms of A_3, and it says nothing new about A_3.
- The corollary of the submission for k ≥ 4, that the jumps for R are exactly the numbers in [0, k!/k^k) and |R|. It needs another theorem of Li and Liu, for edges of size at least 4.
- That the weak jumps for {k} are the set A_k of the problem, which is defined with sequences of hypergraphs. The submission takes this from Johnston and Lu, and it is not in Lean.
- Infinite sets R, and the case k ≤ 2, which Johnston and Lu settled for {1, 2}.

## Credits

- The hypothesis `li_liu` is a theorem of Li and Liu. The step from size 3 to every size k, which the file proves as `uniform_interval`, is also theirs. It is the second half of the same Theorem 1.1(iii), and the file follows their method, whose first case they credit to Grosu. See https://arxiv.org/abs/2610.07049v2
- The definitions of jump, strong jump and weak jump for several edge sizes are of Johnston and Lu. The lemma `add_mem` is their Theorem 1 when one size is added at a time, and `not_isJump_of` is one direction of their Theorem 2. That the numbers that are not strong jumps form a closed set, the lemma `isClosed_attains`, is their Proposition 3. The idea of comparing R with {k} below 1 is in their Section 5, for {1, 2}. See https://arxiv.org/abs/1403.1220
- The theorem `Caja.box` is of Erdős, On extremal problems of graphs and generalized graphs, Israel J. Math. 2 (1964), 183–190. We did not open that paper, and we read about it in Li and Liu. The proof in the file was written for this result. See https://arxiv.org/abs/2610.07049
- The construction with two parts and all edges of size 1 in one of them is in Johnston and Lu, Turán problems on non-uniform hypergraphs, for {1, k}. The rows of `pair_one_three` with p = q = 1 are, at y = 1, theirs (Theorem 3). See https://arxiv.org/abs/1301.1870
- The rows of `pair_one_three` with (p, q) equal to (0, 1) and (1/2, 1) are, at y = 1, constructions of Bai and Lu for {1, 3}. See https://arxiv.org/abs/1802.06143
- For one size, the closed set of the lemma `isClosed_attains` is also in Pikhurko (Proposition 1). See https://arxiv.org/abs/1204.4423

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos837.MixedJumps.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos837.MixedJumps.mixed_jumps
#print axioms Erdos837.MixedJumps.mixed_jumps
```

This is the SHA-256 of the file that was checked.

```
71557c69446417238771a4a11ce5da895cae2b8a9f39f94d418b9f623995427c  Main.lean
```
