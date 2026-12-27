# Erdős problem 72, AverageDegreeTwo

**A set of cycle lengths of density zero that every graph of average degree at least c must hit exists exactly when c > 2.**

[All results](../../../README.md), [everything on problem 72](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 72? | **Yes** |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos72.AverageDegreeTwo.average_degree_two` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 143 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [c27xeg](https://erdosproblemaday.com/submission/c27xeg) |

## In words

Graphs are finite and simple, with at least one vertex. The average degree of a graph is twice the number of edges divided by the number of vertices. A set of whole numbers has density zero if the share of the numbers from 1 to x that are in it tends to 0 when x grows. Let A be the set of the whole numbers from 4^k to 4^k + 2^k, for k = 0, 1, 2 and so on. The theorem has three parts. First, A has at most 3√x elements from 1 to x, and for every real c > 2 there is a number M such that every graph of average degree at least c has a cycle whose length is in A or is at most M. Second, for a real number c, there is a set of density zero such that every graph of average degree at least c has a cycle with length in the set if and only if c > 2. Third, if c ≤ 2, then for every set of density zero and every N there is a graph with at least N vertices and average degree at least c that has no cycle with length in the set.

## What was known before

The problem was already solved. [Verstraëte](https://mathweb.ucsd.edu/~jverstra/ucycles.pdf) proved in 2005 that there is a set with O(n^0.99) elements up to n that works for every graph of average degree at least 10. [Liu and Montgomery](https://arxiv.org/abs/2010.15802) proved that the powers of 2, and other sparse sets of even numbers, work from some large average degree on, and [a Lean proof](https://github.com/plby/lean-proofs) of the case of the powers of 2 already exists. [Nostos](https://doi.org/10.5281/zenodo.24635955) proved that every graph of minimum degree at least 3 without short cycles has a cycle whose length is a power of 2, and the constant 4 follows from it in one line, with a set much sparser than A. The exact constant, 2, is new as far as we could find. It is a short consequence of known expansion methods. The closest is Lemma 3.14 of [Liu and Montgomery](https://arxiv.org/abs/2010.15802), for graphs of large degree, and Lemma 1.2 of [Shapira and Sudakov](https://arxiv.org/abs/1208.3568).

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos72.AverageDegreeTwo.average_degree_two : ((∀ (x : ℕ),
      1 ≤ x → ↑(Erdos72.AverageDegreeTwo.lengths ∩ Set.Icc 1 x).ncard ≤ 3 * √↑x) ∧
    ∀ (c : ℝ),
      2 < c →
        ∃ M,
          ∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V),
            c ≤ Erdos72.AverageDegreeTwo.avgDegree G →
              Erdos72.AverageDegreeTwo.HasCycleIn (Erdos72.AverageDegreeTwo.lengths ∪ Set.Iic M) G) ∧
  (∀ (c : ℝ),
      (∃ A,
          Erdos72.AverageDegreeTwo.DensityZero A ∧
            ∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V),
              c ≤ Erdos72.AverageDegreeTwo.avgDegree G → Erdos72.AverageDegreeTwo.HasCycleIn A G) ↔
        2 < c) ∧
    ∀ c ≤ 2,
      ∀ (A : Set ℕ),
        Erdos72.AverageDegreeTwo.DensityZero A →
          ∀ (N : ℕ),
            ∃ n, N ≤ n ∧ ∃ G, c ≤ Erdos72.AverageDegreeTwo.avgDegree G ∧ ¬Erdos72.AverageDegreeTwo.HasCycleIn A G
```

To read it:

- `lengths` is the set A. `Set.Iic M` is the set of the whole numbers from 0 to M, so `lengths ∪ Set.Iic M` says that the length is in A or is at most M.
- `(lengths ∩ Set.Icc 1 x).ncard` is the number of elements of A from 1 to x, as a real number, and `√↑x` is the real square root of x.
- In the first part M depends on c and not on the graph.
- In the third part the vertices of the graph are the numbers from 0 to n − 1. It is the form that answers the problem, which asks only about graphs on sufficiently many vertices.
- `¬` means not.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos72.AverageDegreeTwo.avgDegree`. `avgDegree G` is the average degree of G, which is twice the number of edges divided by the number of vertices, as a real number.
- `Erdos72.AverageDegreeTwo.DensityZero`. `DensityZero A` says that the number of elements of A from 1 to x, divided by x, tends to 0.
- `Erdos72.AverageDegreeTwo.HasCycleIn`. `HasCycleIn A G` says that G has a cycle whose length is in A. The length is the number of edges.
- `Erdos72.AverageDegreeTwo.lengths`. `lengths` is the set of the whole numbers m with 4^k ≤ m ≤ 4^k + 2^k for some whole number k ≥ 0.

## How the proof goes

Take a set U of vertices, as small as possible, that has many edges inside for its size n. If n is bounded, U has a short cycle (`cycle_of_inside`). If not, `exists_expander` shows that every set X of at most half of U has at least |X|/R neighbours outside X, where R is a small power of n. So a set much larger than R times a forbidden set Z reaches more than half of U, avoiding Z, in few steps (`ball_big`). Then two such sets are joined by a short walk (`exists_meet`), and there are sets of a chosen size with short walks inside, called groups here (`exists_group`). A path grows by short steps, and both its ends are in groups that the rest of the path does not touch (`state_grow`). When its length reaches 4^k it is closed by a short path (`state_close`), and the cycle has length from 4^k to 4^k + 2^k. The lemma `sizes` checks that the numbers fit, and `lengths_count` counts A. For c ≤ 2 the example is a single cycle whose length is not in the set (`no_cycle_at_two`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The cases that Erdős named, as the powers of 2, the squares and the numbers p ± 1 with p prime. The theorem is about a set that can be chosen.
- How sparse the set can be for a given c, and the best value of M.

## Credits

- The answer to the problem, with average degree at least 10, is of Verstraëte. His proof is different and is not used here. See https://mathweb.ucsd.edu/~jverstra/ucycles.pdf
- Joining two vertices by a path of almost prescribed length, which grows by short steps between large sets, is Lemma 3.14 of Liu and Montgomery, for graphs of large degree. The file proves its own version, for average degree near 2 and many vertices. See https://arxiv.org/abs/2010.15802
- A subgraph with weak expansion and almost the same average degree is Lemma 1.2 of Shapira and Sudakov. The file proves a weaker version that is enough here. See https://arxiv.org/abs/1208.3568
- Finding cycles of almost prescribed length in an expanding graph is in Friedman and Krivelevich, for a fixed expansion. The file does not use their theorem, and proves what it needs for an expansion that decays with the number of vertices. See https://arxiv.org/abs/1912.11011
- Passing to a subgraph with weak expansion is a known method. The survey of Montgomery tells its history. See https://arxiv.org/abs/2607.26049

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos72.AverageDegreeTwo.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos72.AverageDegreeTwo.average_degree_two
#print axioms Erdos72.AverageDegreeTwo.average_degree_two
```

This is the SHA-256 of the file that was checked.

```
1ea08606db1390992ff08631f9745c9131fef2953a34ef143389ccda9f2c841c  Main.lean
```
