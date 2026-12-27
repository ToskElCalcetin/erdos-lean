# Erdős problem 702, PlaneUniqueness

**If a projective plane of order q ≥ 3 exists, the largest families of (q+1)-sets on q²+q+1 points with no two meeting in one point are the 2-point stars.**

[All results](../../../README.md), [everything on problem 702](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 702? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos702.PlaneUniqueness.uniqueness_and_colors` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 59 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let q ≥ 3 be a whole number for which there is a projective plane of order q, for example a power of a prime. Let V be a set of q² + q + 1 points, and let F be a family of subsets of V with q + 1 elements each, such that no two of them have exactly one common point. Then F has at most C(q² + q − 1, q − 1) members. It has exactly that many members if and only if there are two different points a and b such that F is the family of all the (q+1)-subsets of V that contain both. Moreover, if all the (q+1)-subsets of V are coloured so that two of them with exactly one common point always have different colours, then at least q² + q + 2 colours are used.

## What was known before

Problem 702 was solved by Frankl in 1977, for n large in terms of k. We did not open that paper. The case here, n = k² − k + 1 with k = q + 1, is Conjecture 6.1 of [Aljohani, Bamberg and Cameron](https://arxiv.org/abs/1706.01365), who say that they checked q = 3 and q = 4 by computer. The upper bound was known. [Cherkashin](https://arxiv.org/abs/2408.00484) proved it for every k > 1, and with a plane it is a short count. He asked who attains it for every k > 3. For q = 3 the answer is a theorem of [Keevash, Mubayi and Wilson](https://people.maths.ox.ac.uk/keevash/papers/no-singleton-journal.pdf). For q very large it is covered by results of Kupavskii and Zakharov and of Keller and Lifshitz, according to [Cherkashin and Shubin](https://doi.org/10.47443/dml.2026.157), who called the case n = k² − k + 1 open in August 2026. As far as we could find, the case of equality is new from q = 5 on. It is a short consequence of the known count.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos702.PlaneUniqueness.uniqueness_and_colors : ∀ {V : Type u} {P : Type v} {L : Type w} [inst : Fintype V]
  [inst_1 : DecidableEq V] [Finite P] [Finite L] [inst_4 : Membership P L] [inst_5 : Configuration.ProjectivePlane P L]
  (q : ℕ),
  3 ≤ q →
    Configuration.ProjectivePlane.order P L = q →
      Fintype.card V = q ^ 2 + q + 1 →
        (∀ (F : Finset (Finset V)),
            (∀ S ∈ F, S.card = q + 1) →
              (∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1) →
                F.card ≤ (q ^ 2 + q - 1).choose (q - 1) ∧
                  (F.card = (q ^ 2 + q - 1).choose (q - 1) ↔
                    ∃ a b, a ≠ b ∧ ∀ (S : Finset V), S ∈ F ↔ S.card = q + 1 ∧ a ∈ S ∧ b ∈ S)) ∧
          ↑(q ^ 2 + q + 2) ≤ (Erdos702.PlaneUniqueness.meetOnceGraph V (q + 1)).chromaticNumber
```

To read it:

- `Configuration.ProjectivePlane P L` is the projective plane of Mathlib, with set of points P and set of lines L. Its order is one less than the number of points on a line. The plane is only assumed to exist, and it has no relation with V except for the number of points.
- `(q ^ 2 + q - 1).choose (q - 1)` is the binomial coefficient C(q² + q − 1, q − 1). The subtractions are of natural numbers, and as q ≥ 3 they are never cut at 0.
- The condition on F is written for all S and T in F, also when S = T. This changes nothing, because S ∩ S = S has q + 1 elements, and that is not 1.
- The last line says that the chromatic number is at least q² + q + 2. The arrow before the number turns it into an extended natural number, where chromatic numbers live in Mathlib.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos702.PlaneUniqueness.meetOnceGraph`. `meetOnceGraph V k` is the graph whose vertices are the subsets of V with k elements. Two different subsets are joined when they have exactly one common point. For k = q + 1 and |V| = q² + q + 1 it is the graph Γ_q of the conjecture.

## How the proof goes

Take the lines of the plane as sets of points of V and move them with all the permutations of V. For each permutation at most one of the moved lines is in F, because two lines meet in one point (`hits_le_one`). The average over all permutations gives the bound (`average`), and if there is equality, exactly one moved line is in F for every permutation. Now take two lines L and M, three points of L with their common point among them, and the three other points on M, and exchange points in three pairs. The signed sum over the 8 ways of doing it is 0, and every line except L cancels. This gives `cross_exchange`. It says that a signed sum of four values of F on the sets T + a + c, T + b + c, T + a + d and T + b + d does not change when one point of T is exchanged for another. The theorem `star_of_cross` does not use the plane. From that property it finds two points that are in every member of F. The bound and the case of equality are joined in `design_extremal`. For the colours, with at most q² + q + 1 colours each class would have the largest size, so it would consist of all the sets through two points, and two such classes share a set (`design_colors`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, for n large in terms of k, which Frankl solved.
- The values of k for which there is no projective plane of order k − 1. The submission has a proof for every k ≥ 4, and that part is not in Lean. Its last step is the theorem `star_of_cross` of this file.
- That a projective plane of order q exists when q is a power of a prime. It is a known fact, and the plane is a condition of the theorem.

## Credits

- The statement is Conjecture 6.1 of Aljohani, Bamberg and Cameron, for the orders with a plane. The argument for the colours is their Theorem 2.5, and the count for a clique and a coclique, with its case of equality, is also in their paper. See https://arxiv.org/abs/1706.01365
- The bound is of Cherkashin. The short count with a projective plane is in Section 4.1, and the question of who attains it is in Section 4.2. See https://arxiv.org/abs/2408.00484

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos702.PlaneUniqueness.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos702.PlaneUniqueness.uniqueness_and_colors
#print axioms Erdos702.PlaneUniqueness.uniqueness_and_colors
```

This is the SHA-256 of the file that was checked.

```
43d342ac32d96919cc75703222c678272f10f7519c4b950278f04a70132adfdb  Main.lean
```
