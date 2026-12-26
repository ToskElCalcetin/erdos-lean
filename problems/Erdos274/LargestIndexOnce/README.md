# Erdős problem 274, LargestIndexOnce

**In an exact cover of a finite abelian group by cosets the largest index can occur only once, so a conjecture of Zhi-Wei Sun from 2004 is false.**

[All results](../../../README.md), [everything on problem 274](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 274? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos274.LargestIndexOnce.largest_index_once` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 213 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A uniform cover of a finite abelian group G is a finite list of cosets of subgroups that contains every element of G the same number m of times. For m = 1 it is an exact cover. In 2004 Zhi-Wei Sun conjectured that if not all the subgroups are G, then the number of cosets with the largest index n is at least the least prime factor of n. The theorem has three parts. First, for any two different primes p and q there are whole numbers r, s ≥ 1 with qs = pr + 1, and for all such r and s the group (Z/p)^(r+1) × (Z/q)^(s+1) has an exact cover in which one coset has index |G| and all the others have index at most |G|/2. So the largest index occurs once, and the conjecture fails. Second, for a nonempty set S of primes, the conjecture holds for all finite abelian groups whose order has all its prime factors in S exactly when S has one element. Third, the group (Z/2)² × (Z/3)², with 36 elements, has an exact cover by 16 cosets, 1 of index 36, 10 of index 18 and 5 of index 12. No other theorem is taken for granted.

## What was known before

The conjecture is Conjecture 4.1 of [Sun](https://arxiv.org/abs/math/0306099) (J. Algebra 273, 2004), and he repeated it as Conjecture 19 in his notes of 2009. For the integers it is true. Sun says it is known and cites Newman, and Novák and Znám, whose papers we did not open. In the same paper he proved that some index, not said to be the largest, occurs at least p times, where p is the least prime factor of the least common multiple of the indices. [Berger, Felzenbaum and Fraenkel](https://doi.org/10.4153/cmb-1986-050-0) proved in 1986 that an exact cover of a finite nilpotent group by at least two cosets has two of the same index, so for abelian groups the question of problem 274 was already answered. [Borodzik, Nguyen and Robins](https://arxiv.org/abs/1306.2644) proved that in a partition of Z^d into translates of sublattices the one of largest determinant has a translate in the partition if its quotient is cyclic. We found no earlier refutation of the conjecture, and some works that could mention one were not opened.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos274.LargestIndexOnce.largest_index_once : (∀ (p q : ℕ),
    Nat.Prime p →
      Nat.Prime q →
        p ≠ q →
          (∃ r s, 1 ≤ r ∧ 1 ≤ s ∧ q * s = p * r + 1) ∧
            ∀ (r s : ℕ),
              1 ≤ r →
                1 ≤ s →
                  q * s = p * r + 1 →
                    ∃ k g H,
                      Erdos274.LargestIndexOnce.IsUniformCover 1 g H ∧
                        ∃ i₀,
                          (H i₀).index = p ^ (r + 1) * q ^ (s + 1) ∧
                            ∀ (i : Fin k), i ≠ i₀ → 2 * (H i).index ≤ p ^ (r + 1) * q ^ (s + 1)) ∧
  (∀ (S : Set ℕ),
      S.Nonempty →
        (∀ p ∈ S, Nat.Prime p) →
          ((∀ (G : Type) [inst : AddCommGroup G] [Finite G],
              (∀ (p : ℕ), Nat.Prime p → p ∣ Nat.card G → p ∈ S) → Erdos274.LargestIndexOnce.LargestIndexRepeats G) ↔
            ∃ p, S = {p})) ∧
    ∃ g H,
      Erdos274.LargestIndexOnce.IsUniformCover 1 g H ∧
        {i | (H i).index = 36}.ncard = 1 ∧ {i | (H i).index = 18}.ncard = 10 ∧ {i | (H i).index = 12}.ncard = 5
```

To read it:

- Groups are written with addition. `-g i + x ∈ H i` says that x is in the coset g i + H i.
- `Fin (r + 1) → ZMod p` is the group (Z/p)^(r+1), and × is the product of two groups.
- `(H i).index` is the index of the subgroup H i in the group. `2 * (H i).index ≤ N` says that the index is at most N/2.
- `.ncard` is the number of elements of a finite set, and `.minFac` is the least prime factor of a number greater than 1. In `LargestIndexRepeats` the largest index is greater than 1 when G is finite, because some H i is not G.
- `G : Type` covers every finite abelian group up to isomorphism.
- `k` is not asked to be at least 2. In the first part it follows, because the coset of index |G| has one element and G has more.
- In an abelian group every subgroup is normal, so the condition of Sun that the subgroups are subnormal always holds here.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos274.LargestIndexOnce.IsUniformCover`. `IsUniformCover m g H` says that every element x of G is in exactly m of the cosets g i + H i, where i goes from 1 to k. With m = 1 it is an exact cover
- `Erdos274.LargestIndexOnce.LargestIndexRepeats`. `LargestIndexRepeats G` is Conjecture 4.1 of Sun for the abelian group G. For every m ≥ 1 and every cover of G with multiplicity m in which some subgroup is not G, the number of cosets of the largest index is at least the least prime factor of that index

## How the proof goes

The lemma `exists_cover_of_direction` turns a function φ, which gives a subgroup φ(z) to each element z and is constant on each coset z + φ(z), into an exact cover. In (Z/n)^(h+1) take the line spanned by the first vector of the basis (`spine`) and the hn other lines in the h planes that join it to another vector of the basis (`line`). They meet only in 0 (`line_unique`). The equation qs = pr + 1 says that the pr + 1 lines on the side of p, with the spine, are as many as the qs lines on the side of q, without the spine. The lemmas `exists_direction` and `exists_invariant_direction` pair them and define φ by cases, with φ(z) different from 0 for z different from 0. `exists_cover` joins the pieces. For a group whose order is a power of p, `largestIndexRepeats_of_card` counts elements modulo p. The case of 36 elements is checked one element at a time in `cover_thirty_six`.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of problem 274, on which this says nothing new. The covers of the theorem repeat other indices.
- Which single abelian groups satisfy the conjecture of Sun. The second part is about all groups with given primes.
- The conjecture of Sun for groups that are not abelian, and whether 36 is the smallest order of a counterexample.

## Credits

- The conjecture and the notion of uniform cover are of Zhi-Wei Sun. See https://arxiv.org/abs/math/0306099
- That in a group whose order is a power of a prime the largest index is a multiple of all the others is used by Sun after Conjecture 1.2 of this other paper. See https://arxiv.org/abs/math/0501451
- The proof of Theorem 1.4 of Borodzik, Nguyen and Robins compares powers of a prime in the sum of the inverses of the indices, as the count modulo p does here. See https://arxiv.org/abs/1306.2644
- Families of subspaces that meet only in 0 are the usual tool for partitions of vector spaces, which Akman and Sissokho relate to partitions into cosets. See https://doi.org/10.4153/S0008439525100787

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos274.LargestIndexOnce.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos274.LargestIndexOnce.largest_index_once
#print axioms Erdos274.LargestIndexOnce.largest_index_once
```

This is the SHA-256 of the file that was checked.

```
78a07545b0e9e7ae087be621c8c8ae363edb9174fb7e1fe30c2e5d36ee410c9d  Main.lean
```
