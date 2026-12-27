# Erdős problem 146, DepthBound

**For every bipartite r-degenerate graph H, the exponent 2 − 1/(4r) in the general upper bound for ex(n, H) can be lowered by an amount that depends on H.**

[All results](../../../README.md), [everything on problem 146](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 146? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos146.DepthBound.depth_bound` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 141 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let r ≥ 1. The number ex(n, H) is the largest number of edges of a graph with n vertices that does not contain H as a subgraph. A graph H has depth at most l if its vertices can be put on levels 0, 1, …, l so that adjacent vertices are on different levels and each vertex has at most r neighbours on lower levels. The theorem has two parts. First, for all l, h ≥ 1 there is a constant C > 0, which depends only on r, l and h, such that every bipartite graph H with h vertices and depth at most l satisfies ex(n, H) ≤ C · n^(2 − 1/((4 − 2/2^l) r)) for every n ≥ 1. Second, for every bipartite r-degenerate graph H there is ε > 0, which depends on H, such that ex(n, H) = O(n^(2 − 1/(4r) − ε)).

## What was known before

The problem asked if ex(n, H) = O(n^(2 − 1/r)) for all these graphs. OpenAI answered no in 2026. We did not open that paper. The general upper bound with exponent 2 − 1/(4r) is Theorem 3.5 of [Alon, Krivelevich and Sudakov](https://people.math.ethz.ch/~sudakovb/bipartite-turan-numbers.pdf) (2003), who ask to reduce the constant 4. [Jiang and Longbrake](https://arxiv.org/abs/2201.10699) say that it is the best known bound. For depth 1 the exponent 2 − 1/r was already known. [Grzesik, Janzer and Nagy](https://arxiv.org/abs/1904.07219) and [Quintero](https://github.com/king-tero/layered-graph-turan-exponents) have better exponents for some families. An exponent below 2 − 1/(4r) for every H is new as far as we could find. It is a short consequence of the method of 2003, with the way to place H of [Fox and Sudakov](https://arxiv.org/abs/0707.4159).

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos146.DepthBound.depth_bound : ∀ (r : ℕ),
  0 < r →
    (∀ (l h : ℕ),
        0 < l →
          0 < h →
            ∃ C,
              0 < C ∧
                ∀ (H : SimpleGraph (Fin h)),
                  H.IsBipartite →
                    Erdos146.DepthBound.DepthAtMost H r l →
                      ∀ (n : ℕ), 0 < n → ↑(extremalNumber n H) ≤ C * ↑n ^ (2 - 1 / ((4 - 2 / 2 ^ l) * ↑r))) ∧
      ∀ (q : ℕ) (H : SimpleGraph (Fin q)),
        H.IsBipartite →
          Erdos146.DepthBound.IsDegenerate H r →
            ∃ ε, 0 < ε ∧ (fun n => ↑(extremalNumber n H)) =O[Filter.atTop] fun n => ↑n ^ (2 - 1 / (4 * ↑r) - ε)
```

To read it:

- `extremalNumber n H` is Mathlib's ex(n, H). The arrow `↑` turns it into a real number.
- All the divisions and powers in the exponents are of real numbers. `2 / 2 ^ l` is 2 divided by 2 to the power l, so `4 - 2 / 2 ^ l` is 3 for l = 1, 3.5 for l = 2, and tends to 4.
- `SimpleGraph (Fin h)` is a graph with the h vertices 0, 1, …, h − 1. `H.IsBipartite` says that H has a proper colouring with 2 colours.
- `f =O[Filter.atTop] g` says that |f(n)| is at most a constant times |g(n)| for all large n. The constant can depend on H.
- In the first part C is chosen before H and n. In the second part ε is chosen after H.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos146.DepthBound.DepthAtMost`. `DepthAtMost H r l` says that there is a function `lam` from the vertices of H to the numbers 0, …, l such that adjacent vertices have different values, and each vertex v has at most r neighbours u with `lam u < lam v`. `ncard` is the number of elements of a set.
- `Erdos146.DepthBound.IsDegenerate`. `IsDegenerate H r` says that every nonempty finite set s of vertices has a vertex with at most r neighbours inside s. It has the same meaning as `SimpleGraph.IsDegenerate` in Formal Conjectures.

## How the proof goes

Let G be a graph with n vertices and density p. The lemma `joined_lower` counts pairs of 2r-tuples of vertices that are completely joined. By `small_sum`, few of these pairs have a small common neighbourhood. By `bad_sum`, the r-tuples inside one common neighbourhood that have few common neighbours in the other one are few on average. The lemma `select` picks one good pair, for all the thresholds at the same time. In `contains_of_dense` the thresholds fall with the level of the vertex, by the rule x_k² = w · x_(k−1), and the smallest one is large exactly when n · p^D is large, with D = (4 − 2/2^l) r. Then `embed` places H level by level. It counts seeds, which choose one place in a list for each vertex. The lemmas `run_unique` and `fiber_count` say how many seeds give fixed images to some vertices. Few seeds meet a bad tuple or send two vertices to the same place, so one seed gives a copy of H. The lemma `exists_parents` first adds 2r vertices to H, so that every vertex above level 0 has exactly r lower neighbours. For the second part, `depth_of_degenerate` orders the vertices of a degenerate graph.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- An improvement of 2 − 1/(4r) that depends only on r. Here the gain depends on H and tends to 0 when the depth grows.
- The question of the problem, if ex(n, H) = O(n^(2 − 1/r)). It is false, and this file does not prove that it is false.
- Lower bounds for ex(n, H). The file does not say that the new exponent is the best one.

## Credits

- The count of joined 2r-tuples and of bad r-tuples follows the proof of Theorem 3.5 of Alon, Krivelevich and Sudakov See https://people.math.ethz.ch/~sudakovb/bipartite-turan-numbers.pdf
- The idea of accepting a few bad tuples and placing H one vertex at a time is in Theorem 3.1 and Lemma 3.2 of Fox and Sudakov See https://arxiv.org/abs/0707.4159

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos146.DepthBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos146.DepthBound.depth_bound
#print axioms Erdos146.DepthBound.depth_bound
```

This is the SHA-256 of the file that was checked.

```
d063d82e6274aadeeb58e294d5855af54bb2e18a72dd367dc092d0d2aa82a195  Main.lean
```
