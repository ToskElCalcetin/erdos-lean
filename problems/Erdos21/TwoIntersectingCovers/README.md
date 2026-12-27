# Erdős problem 21, TwoIntersectingCovers

**For every r ≥ 4, the r-sets of 2r − 2 points are not the only 2-intersecting family of r-sets with cover number r − 1.**

[All results](../../../README.md), [everything on problem 21](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 21? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos21.TwoIntersectingCovers.two_intersecting_covers` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 111 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A family E of sets with r points each is 2-intersecting if every two of its members share at least 2 points. Its cover number is the least size of a set of points that meets every member. For such a family it is at most r − 1. The family of all r-sets of a set of 2r − 2 points reaches r − 1. The theorem has two parts. First, for every r ≥ 4 there is a finite 2-intersecting family of r-sets with cover number r − 1 that has fewer than C(2r − 2, r) members, and that is not the family of all r-sets of any set of 2r − 2 points. Second, for every r ≥ 3, every finite 2-intersecting family of r-sets with cover number r − 1 has at least r(r − 1)/2 + 1 members, and if it has exactly that many it is a biplane. A biplane is a family in which two members share exactly 2 points, two points lie together in exactly 2 members, and there are as many points as members.

## What was known before

[Barát](https://arxiv.org/abs/2011.04444) asked in Problem 2.1 whether the family of all r-sets of 2r − 2 points is the only example for infinitely many r, and whether there are infinitely many other examples. He gave one more example for r = 4, the complement of the Fano plane, and one for r = 5, the biplane on 11 points, and he showed that for r = 3 there is no other. He proved the bound r(r − 1)/2 + 1 when no two members share 3 or more points, and a bound of more than 5r for large r without that condition. [Yan and Peng](https://arxiv.org/abs/2410.23723v3) studied close families, for sets that share at least 1 point, and asked in Question 4 a related question for t points. The examples for r ≥ 6, the bound without the extra condition and the case of equality are new as far as we could find. The bound has a very short proof.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos21.TwoIntersectingCovers.two_intersecting_covers : (∀ (r : ℕ),
    4 ≤ r →
      ∃ n E,
        Erdos21.TwoIntersectingCovers.IsUniform r E ∧
          Erdos21.TwoIntersectingCovers.TwoIntersecting E ∧
            Erdos21.TwoIntersectingCovers.coverNumber E = r - 1 ∧
              E.card < (2 * r - 2).choose r ∧ ¬Erdos21.TwoIntersectingCovers.IsCompleteCopy r E) ∧
  ∀ (r : ℕ),
    3 ≤ r →
      ∀ (α : Type u) [inst : DecidableEq α] (E : Finset (Finset α)),
        Erdos21.TwoIntersectingCovers.IsUniform r E →
          Erdos21.TwoIntersectingCovers.TwoIntersecting E →
            Erdos21.TwoIntersectingCovers.coverNumber E = r - 1 →
              r * (r - 1) / 2 + 1 ≤ E.card ∧ (E.card = r * (r - 1) / 2 + 1 → Erdos21.TwoIntersectingCovers.IsBiplane E)
```

To read it:

- `r * (r - 1) / 2` is a division of natural numbers. It is exact, because r(r − 1) is even.
- The subtractions `r - 1` and `2 * r - 2` are of natural numbers. Here r ≥ 3, so none of them is cut off at 0.
- `Fin n` is a set of n points, and `(2 * r - 2).choose r` is the number of r-sets of 2r − 2 points.
- In the second part `α` is any type of points, finite or not. The family E and its members are finite.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos21.TwoIntersectingCovers.IsUniform`. `IsUniform r E` says that every member of the family E has exactly r points.
- `Erdos21.TwoIntersectingCovers.TwoIntersecting`. `TwoIntersecting E` says that every two different members of E share at least 2 points.
- `Erdos21.TwoIntersectingCovers.IsCover`. It is used in `coverNumber`. `IsCover E T` says that the set T of points meets every member of E.
- `Erdos21.TwoIntersectingCovers.coverNumber`. `coverNumber E` is the least number of points of a set that meets every member of E. If no such set existed it would be 0, which happens only if the empty set is a member.
- `Erdos21.TwoIntersectingCovers.IsCompleteCopy`. `IsCompleteCopy r E` says that there is a set S of 2r − 2 points such that E is the family of all the subsets of S with r points. Every copy of the standard example inside the same points has this form.
- `Erdos21.TwoIntersectingCovers.IsBiplane`. `IsBiplane E` says that two different members of E share exactly 2 points, that two different points of the union lie together in exactly 2 members, and that the union has as many points as E has members.

## How the proof goes

Take m pairs of points with m odd, a block of 0 or 6 points and one extra point z. A transversal takes one point from each pair and half of the block, and it has a color, 0 or 1, from a parity rule. The complement of a transversal has the other color (`tr_compl`, `col_compl`). The family has the transversals of color 1 with z added, and the sets of r points without z that contain no transversal of color 0. Two members share 2 points by `meet` and `meet_two`. No r − 2 points cover the family, by `avoid_one` when z is not among them and by `avoid_two` when it is. The lemma `count` shows that the family has fewer members than all the r-sets of 2r − 2 points. This gives r even and r ≥ 7 odd (`family`, `coloring_empty`, `coloring_hex`). The case r = 5 is the biplane on 11 points (`five`). For the lower bound, fix a member e. For each pair A in e there is a member that meets e exactly in A (`pair_member`), and `lower_bound` counts them. With equality this is a bijection, and double counting gives the biplane (`biplane_of_eq`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, about families in which two members share at least 1 point. Kahn answered it in 1994. This file says nothing about it.
- The least number of members for large r. It is at least r(r − 1)/2 + 1, and the families of this file are much larger.
- A list of all the examples for a given r.

## Credits

- The question is Problem 2.1 of Barát. The biplane on 11 points as an example for r = 5, and the bound r(r − 1)/2 + 1 when no two members share 3 or more points, are in the same paper. See https://arxiv.org/abs/2011.04444
- Yan and Peng present Frankl's family of sets with odd sum, which already uses a parity condition, and they add common points to get families whose members share more points (Corollary 3.5). See https://arxiv.org/abs/2410.23723v3
- Wang, Wang and Yue count the members that meet a fixed member in a given single point (Lemma 2.1). The lower bound here does the same with pairs of points. See https://arxiv.org/abs/2611.01915v2

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos21.TwoIntersectingCovers.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos21.TwoIntersectingCovers.two_intersecting_covers
#print axioms Erdos21.TwoIntersectingCovers.two_intersecting_covers
```

This is the SHA-256 of the file that was checked.

```
07e7e49b45593821874cb5fe298ea4911a8dc1190d72f9eb2dab4260d8869e26  Main.lean
```
