# Erdős problem 904, ExactValue

**The exact minimum, over graphs with n vertices and m edges, of the largest degree sum of an r-clique, for m at least the Turán number.**

[All results](../../../README.md), [everything on problem 904](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 904? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos904.ExactValue.minCliqueDegreeSum_eq` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 112 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a graph G, take the largest value of d(x_1) + … + d(x_r) over the sets of r vertices of G that are pairwise adjacent, where d is the degree. Let Δ_r(n, m) be the least such value over all graphs with n vertices and m edges. Suppose 1 ≤ r ≤ n, that m is at least the number of edges of the Turán graph with n vertices and r classes, and that m is less than n(n − 1)/2. Write 2m = nk + s with 0 ≤ s < n. Then Δ_r(n, m) = rk + min(r, ⌈s/(n − 1 − k)⌉).

## What was known before

[Bollobás and Nikiforov](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1n21) proved the bound 2rm/n of the problem in 2005, and their Corollary 1 says 2rm/n ≤ Δ_r(n, m) < 2rm/n + r. We found no earlier statement of the exact value. We did not open Edwards (1977, 1978) or the full text of Faudree (1992).

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos904.ExactValue.minCliqueDegreeSum_eq : ∀ (r n m k s : ℕ),
  1 ≤ r →
    r ≤ n →
      (SimpleGraph.turanGraph n r).edgeFinset.card ≤ m →
        m < n.choose 2 →
          2 * m = n * k + s → s < n → Erdos904.ExactValue.minCliqueDegreeSum r n m = r * k + min r ⌈↑s / (↑n - 1 - ↑k)⌉₊
```

To read it:

- `cliqueDegreeSum G r` is a maximum over the r-cliques of G, and it is 0 if G has no r-clique, as in the paper of Bollobás and Nikiforov.
- `minCliqueDegreeSum r n m` is the infimum of a set of natural numbers. The set is not empty because m < n(n − 1)/2, so the infimum is its least element.
- The graphs have the vertex set `Fin n`. Every graph with n vertices is a copy of one of them.
- The division and the subtractions inside `⌈ ⌉₊` are of rational numbers. The hypotheses give k ≤ n − 2, so the divisor is at least 1.
- `(turanGraph n r).edgeFinset.card` is the number t_r(n) of the problem, written as in Formal Conjectures. `n.choose 2` is n(n − 1)/2.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos904.ExactValue.cliqueDegreeSum`. cliqueDegreeSum G r is the largest sum of the degrees of r pairwise adjacent vertices of G, and 0 if there are no such vertices
- `Erdos904.ExactValue.minCliqueDegreeSum`. minCliqueDegreeSum r n m is the least value of cliqueDegreeSum G r over the graphs G with n vertices and m edges, the number Δ_r(n, m) of Bollobás and Nikiforov

## How the proof goes

The lower bound follows a greedy algorithm of Faudree. `State` holds what is known after some steps, `State.step` does one step, and `State.next` shows that r steps are possible. `exists_clique` and `lower` turn this into the bound, with a count in integers. For the upper bound, `balance` makes the degrees on a set of vertices differ by at most 1. `room` shows that the construction fits, `exists_blocks` builds the complement of the graph, and `upper` joins the two cases.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The bound 2rm/n of the problem as a separate statement. Bollobás and Nikiforov proved it, and it also has a Lean proof by others.
- Any value for m below the Turán number.

## Credits

- The question, the definitions, and the bound on the greedy clique are of Bollobás and Nikiforov. `State.next` is part of their Theorem 1, and `State.total` is an inequality in the proof of their Theorem 2. They tell the greedy algorithm as Faudree's. See https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1n21
- Khadzhiivanov and Nenov have the inequality of `State.total` as line (4.9), for sequences made by the same algorithm. See https://www.fmi.uni-sofia.bg/sites/default/files/biblio/fulltext/97-081-095.pdf

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos904.ExactValue.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos904.ExactValue.minCliqueDegreeSum_eq
#print axioms Erdos904.ExactValue.minCliqueDegreeSum_eq
```

This is the SHA-256 of the file that was checked.

```
20317042f910712386dcabf908af65c8dda1e720620ab52be72529d68bdc73ca  Main.lean
```
