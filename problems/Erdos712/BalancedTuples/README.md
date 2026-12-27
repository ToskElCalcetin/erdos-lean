# Erdős problem 712, BalancedTuples

**Balancing the l-tuples of an (r+1)-partite r-graph does not help to force K_{r+1}^r up to l = r−2 if r = 2^m−1, and at l = r−1 the bound 1−1/r is exact.**

[All results](../../../README.md), [everything on problem 712](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 712? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos712.BalancedTuples.balanced_tuples_threshold` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 170 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

An r-graph is a set of edges, and each edge is a set of r vertices. Here the vertices are split in r + 1 classes of the same size M, and an edge has at most one vertex in each class, so it omits exactly one class. The density d(i) is the number of edges that omit class i, divided by M^r. The complete r-graph K_{r+1}^r is a set of r + 1 vertices whose subsets of size r are all edges. A partite l-tuple is a set of l vertices in l different classes. It is balanced if the number of edges that contain it and omit class i is the same for every class i that it does not touch. The theorem has six parts. First, if r + 1 = 2^m with m ≥ 2, then for arbitrarily large M there is such an r-graph without K_{r+1}^r, with all densities equal to r/(r+1), in which all partite l-tuples are balanced for every l ≤ r − 2. Second, the same holds for every r with 2^m·k ≤ r + 1, for every l ≤ (2^m − 2)·k − 1. With m = 2 and k = 1 this gives balanced vertices for every r ≥ 3. Third, if all densities are equal to one number d > r/(r+1), then there is a K_{r+1}^r. Fourth, if all partite (r − 1)-tuples are balanced and there is no K_{r+1}^r, then every density is at most 1 − 1/r. Fifth, for every prime power q ≤ r and for arbitrarily large M, there is such an r-graph without K_{r+1}^r, with all densities equal to 1 − 1/q and with all partite l-tuples balanced for every l. Sixth, if r is a prime power, then 1 − 1/r is the largest density that can be reached without K_{r+1}^r when all the densities are equal and all partite (r − 1)-tuples are balanced.

## What was known before

[Markström and Thomassen](https://arxiv.org/abs/1903.04270) proved the third part (Theorem 2.6 and Corollary 2.7) and the fourth part (Theorem 3.4 and Corollary 3.5). They wrote that they had no matching lower bound for the fourth part when r > 2, and they asked which densities force K_{r+1}^r if the partite l-tuples are balanced for some l < r − 1 (Questions 4.1 and 4.2). The first, second and fifth parts are new as far as we could find. We could not see the whole list of works that cite their paper.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos712.BalancedTuples.balanced_tuples_threshold : (∀ (r m N : ℕ),
    2 ≤ m →
      r + 1 = 2 ^ m →
        ∃ M,
          N < M ∧
            ∃ G,
              ¬G.HasComplete ∧ (∀ (i : Fin (r + 1)), G.density i = ↑r / (↑r + 1)) ∧ ∀ l ≤ r - 2, G.TuplesBalanced l) ∧
  (∀ (r m k N : ℕ),
      2 ≤ m →
        1 ≤ k →
          2 ^ m * k ≤ r + 1 →
            ∃ M,
              N < M ∧
                ∃ G,
                  ¬G.HasComplete ∧
                    (∀ (i : Fin (r + 1)), G.density i = ↑r / (↑r + 1)) ∧
                      ∀ l ≤ (2 ^ m - 2) * k - 1, G.TuplesBalanced l) ∧
    (∀ (r M : ℕ),
        2 ≤ r →
          ∀ (G : Erdos712.BalancedTuples.PartiteHypergraph r M) (d : ℚ),
            (∀ (i : Fin (r + 1)), G.density i = d) → ↑r / (↑r + 1) < d → G.HasComplete) ∧
      (∀ (r M : ℕ),
          2 ≤ r →
            0 < M →
              ∀ (G : Erdos712.BalancedTuples.PartiteHypergraph r M),
                G.TuplesBalanced (r - 1) → ¬G.HasComplete → ∀ (i : Fin (r + 1)), G.density i ≤ 1 - 1 / ↑r) ∧
        (∀ (r q N : ℕ),
            IsPrimePow q →
              q ≤ r →
                ∃ M,
                  N < M ∧
                    ∃ G,
                      ¬G.HasComplete ∧
                        (∀ (i : Fin (r + 1)), G.density i = 1 - 1 / ↑q) ∧ ∀ (l : ℕ), G.TuplesBalanced l) ∧
          ∀ (r : ℕ),
            IsPrimePow r →
              IsGreatest
                {d |
                  ∃ M, 0 < M ∧ ∃ G, ¬G.HasComplete ∧ (∀ (i : Fin (r + 1)), G.density i = d) ∧ G.TuplesBalanced (r - 1)}
                (1 - 1 / ↑r)
```

To read it:

- The vertices are the pairs in `Fin (r + 1) × Fin M`. The first coordinate is the class and the second one is the place in the class.
- The densities are rational numbers. In `↑r / (↑r + 1)`, `1 - 1 / ↑r` and `1 - 1 / ↑q` the operations are those of the rational numbers.
- In `r - 2`, `r - 1` and `(2 ^ m - 2) * k - 1` the numbers are natural. The conditions of each part make r at least 2, or at least 3 in the first two parts, so no subtraction is cut at 0.
- `∀ N, ∃ M, N < M ∧ ...` says that M can be taken as large as one wants.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos712.BalancedTuples.PartiteHypergraph`. `PartiteHypergraph r M` is an r-graph whose vertices are split in r + 1 classes of size M. It is a finite set of edges. Each edge is a set of r vertices, and two vertices of an edge in the same class are equal.
- `Erdos712.BalancedTuples.PartiteHypergraph.HasComplete`. `G.HasComplete` says that G contains K_{r+1}^r. There is a set S of r + 1 vertices such that every subset of S with r elements is an edge of G.
- `Erdos712.BalancedTuples.PartiteHypergraph.density`. `G.density i` is the number of edges with no vertex in class i, divided by M^r.
- `Erdos712.BalancedTuples.PartiteHypergraph.degree`. `G.degree g i` is the number of edges that contain the set g and have no vertex in class i.
- `Erdos712.BalancedTuples.PartiteHypergraph.TuplesBalanced`. `G.TuplesBalanced l` says that for every set g of l vertices in different classes, and for any two classes i and j that g does not touch, `G.degree g i = G.degree g j`. This is Definition 3.3 of Markström and Thomassen.

## How the proof goes

It is enough to choose for each class i a set of transversals that does not depend on the coordinate i, so that these sets cover all transversals (`exists_graph`, `graph_of_count`). Deleting the coordinate i from the transversals of the set i gives the r-tuples that are not edges. For the second part, each class is H × Z_{r+1}, where H is a hyperplane over the field with 2 elements in the field F with 2^m elements. The classes are split in blocks numbered by F. The equation Σ (b − a)·T_b = a, where T_b is the sum of the H coordinates in the block b, has exactly one solution a (`blockForm_eq`), and it chooses the block. The other coordinates choose the class in the block (`twin_fiber`). If few vertices are fixed, two blocks different from a have a free class (`two_blocks`). Two hyperplanes c·H and c'·H with c ≠ c' add up to F (`hyperplane_add`), so all values appear equally often (`fiber_card`, `exists_blocks`). The first part is the case with blocks of one class. For the fifth part, each class gets a vector of F² so that all lines through 0 are used, and a transversal is in the set i if the sum of its coordinates times these vectors is on the line of i (`exists_lines`). The third part is a count (`density_forces`). The fourth part is the argument of Markström and Thomassen, with Cauchy-Schwarz over the pairs of classes (`sq_le_pairs`, `density_le_of_balanced`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The densities asked in the problem. The theorem is about r-graphs whose vertices are split in r + 1 classes, and it does not change any bound for r-graphs without classes.
- Classes of different sizes.
- The threshold for balanced l-tuples when r + 1 is not a power of 2 and l is between (2^m − 2)·k and r − 2.
- The largest density with balanced (r − 1)-tuples when r is not a prime power.
- The remark of the submission that for r even the density r/(r+1) is not attained with balanced (r − 2)-tuples. It is proved in the text and not in this file.
- The remark of the submission that balanced l-tuples with 1 ≤ l ≤ r − 1 make all the densities equal.

## Credits

- The question, the definition of balanced tuples, the third part and the fourth part with its proof are of Markström and Thomassen. The code in the file was written for this result. See https://arxiv.org/abs/1903.04270
- For r = 3 the construction of the first part is the antipodal perfect matching of the 4-cube, which Potapov calls well-known (page 2). See https://arxiv.org/abs/1905.04461
- The construction of the fifth part is the Hamming code of redundancy 2 with repeated columns. Pikhurko uses a link between covering codes and Turán systems for r-graphs without classes (page 3). See https://arxiv.org/abs/2406.07443

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos712.BalancedTuples.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos712.BalancedTuples.balanced_tuples_threshold
#print axioms Erdos712.BalancedTuples.balanced_tuples_threshold
```

This is the SHA-256 of the file that was checked.

```
c96a52993fad458531d9c2decb69c67f04659a140c7fb501daff1c081af02300  Main.lean
```
