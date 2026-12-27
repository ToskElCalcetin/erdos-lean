# Erdős problem 500, CodegreeExtension

**The exact minimum codegree that puts every edge, or every set of r−1 vertices, of an r-graph in a K_{r+1}^r, for all n and r.**

[All results](../../../README.md), [everything on problem 500](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 500? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos500.CodegreeExtension.codegree_extension_thresholds` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 129 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

An r-graph on n vertices is a set of edges, and each edge is a set of r vertices. The codegree of a set of r − 1 vertices is the number of edges that contain it, and the minimum codegree is the smallest of these numbers. A K_{r+1}^r is a set of r + 1 vertices whose subsets of size r are all edges. For r = 3 it is a tetrahedron. Let r ≥ 2, n ≥ r + 1 and E = ⌊(r−1)n/r⌋ − r + 2. First, the largest minimum codegree of an r-graph on n vertices that has an edge in no K_{r+1}^r is E. Second, the largest minimum codegree of an r-graph on n vertices that has a set of r − 1 vertices in no K_{r+1}^r is E, except if r is odd and 2r divides n, and then it is E − 1. For r = 3 the first value is ⌊(2n−3)/3⌋, and the second is one less exactly when 6 divides n.

## What was known before

[Falgas-Ravry and Zhao](https://arxiv.org/abs/1512.01144) asked on page 18 what happens to their covering codegree threshold if one wants to cover every pair, or to extend every edge, and not every vertex. For r = 3 their Remark 2.2 is the upper bound of the first part. Their Theorem 1.1 leaves two consecutive candidates for each value if n is not 1 mod 3, and only one if n is 1 mod 3. For r = 2 both values are ⌊n/2⌋, which is classical. The values for r = 3 when n is not 1 mod 3, with the drop when 6 divides n, and all the values for r ≥ 4 are new as far as we could find. We could not see the whole list of works that cite their paper.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos500.CodegreeExtension.codegree_extension_thresholds : ∀ (r n : ℕ),
  2 ≤ r →
    r + 1 ≤ n →
      IsGreatest
          {d |
            ∃ G,
              (∀ e ∈ G, e.card = r) ∧
                Erdos500.CodegreeExtension.minCodegree r G = d ∧
                  ∃ e ∈ G, ¬Erdos500.CodegreeExtension.InCompleteCopy r G e}
          ((r - 1) * n / r + 2 - r) ∧
        IsGreatest
          {d |
            ∃ G,
              (∀ e ∈ G, e.card = r) ∧
                Erdos500.CodegreeExtension.minCodegree r G = d ∧
                  ∃ S, S.card = r - 1 ∧ ¬Erdos500.CodegreeExtension.InCompleteCopy r G S}
          (if Odd r ∧ 2 * r ∣ n then (r - 1) * n / r + 1 - r else (r - 1) * n / r + 2 - r)
```

To read it:

- All the numbers are natural numbers, so a division is rounded down and a subtraction stops at 0. Here (r − 1) * n / r + 2 is at least r + 1, so no subtraction in the statement is cut.
- `IsGreatest A a` says that a is in the set A and that no element of A is larger. So each value is attained, and it is an upper bound.
- The number n of vertices is fixed, and the vertices are the elements of `Fin n`.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos500.CodegreeExtension.codegree`. `codegree G T` is the number of edges of G that contain the set T.
- `Erdos500.CodegreeExtension.minCodegree`. `minCodegree r G` is the smallest codegree of a set of r − 1 vertices. It is written as the infimum of the set of these codegrees. That set is not empty if r − 1 ≤ n, so the infimum is attained.
- `Erdos500.CodegreeExtension.InCompleteCopy`. `InCompleteCopy r G A` says that some set of r + 1 vertices contains A and that all its subsets with r elements are edges of G. So A is inside a K_{r+1}^r of G.

## How the proof goes

If an edge e is in no K_{r+1}^r, each vertex w outside e fails to form an edge with some subset of r − 1 vertices of e (`exists_missing`), and a count over the r subsets gives the upper bound (`edge_upper`). For the lower bound the vertices outside e are split in r classes as equal as possible, and the class says which edge is missing (`edge_lower`). For a set S of r − 1 vertices the upper bound follows from the one for edges (`set_upper`). If r is odd and 2r divides n, equality in the count gives a regular graph of odd degree on an odd number of vertices, which cannot exist (`set_upper_odd`). For the lower bound the pairs of a set N of vertices are coloured with the elements of S so that no colour appears too often at a vertex (`exists_colouring`), and the colour of a pair says which edge is missing (`set_lower`, `exists_set_graph`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The number asked in the problem, the largest number of edges of a 3-graph on n vertices without a K_4^3, and its density. The theorem changes no bound for them.
- The largest minimum codegree of a 3-graph without any K_4^3.
- The two questions of Falgas-Ravry and Zhao for a 3-graph F different from K_4^3.
- The comparison with the threshold for covering vertices, which the submission takes from Theorem 1.1 of Falgas-Ravry and Zhao.

## Credits

- The two questions, and for r = 3 the upper bound of the first part, are of Falgas-Ravry and Zhao (page 18 and Remark 2.2). The code in the file was written for this result. See https://arxiv.org/abs/1512.01144
- The count behind the upper bound of the first part for every r is used with an error term by Lo and Markström (page 18). See https://arxiv.org/abs/1105.3411

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos500.CodegreeExtension.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos500.CodegreeExtension.codegree_extension_thresholds
#print axioms Erdos500.CodegreeExtension.codegree_extension_thresholds
```

This is the SHA-256 of the file that was checked.

```
85d9daa3fdd8851388eeb8664c6c85f4e246d16f96a6801f062eb455bc715690  Main.lean
```
