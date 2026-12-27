# Erdős problem 1123, CoarseDensity

**An ideal equivalent to the density zero ideal in the Rudin-Blass order, whose quotient is never isomorphic to that of an Erdős-Ulam ideal.**

[All results](../../../README.md), [everything on problem 1123](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1123? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1123.CoarseDensity.coarse_density` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 186 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [gybdud](https://erdosproblemaday.com/submission/gybdud) |

## In words

Let h be a map from the natural numbers onto the natural numbers. Suppose that only finitely many numbers go to each k, and that how many go to k tends to infinity with k. Call a set A small for h if its image h(A) has density 0. The sets that are small for h form an ideal, called S_h here. The theorem compares S_h with the ideal Z of the sets of density 0, and with the ideals given by weights. A weight is a function f with values at least 0 whose sums f(0) + ... + f(n-1) tend to infinity, and its ideal has the sets A whose share of that sum tends to 0. The theorem has five parts. First, S_h and Z are equivalent in the Rudin-Blass order. This means that there is a map g from numbers to numbers, with finitely many numbers going to each value, such that A is in S_h exactly when the preimage of A by g is in Z, and that there is another such map with S_h and Z exchanged. Second, the sets modulo S_h and the sets modulo Z, ordered by inclusion up to a set of the ideal, embed in each other as ordered sets. Third, for every weight f, the sets modulo S_h and the sets modulo the ideal of f are not isomorphic, and no permutation of the natural numbers carries one ideal to the other. Fourth, the sets modulo S_h are not isomorphic to the sets modulo density 0. Fifth, they are not isomorphic to the sets modulo logarithmic density 0. An example is h(n) = the integer part of the square root of n.

## What was known before

The question of the problem is independent of ZFC. Just and Krawczyk (On certain Boolean algebras P(ω)/I, Trans. Amer. Math. Soc. 285 (1984)) proved that under the continuum hypothesis the quotients of all Erdős-Ulam ideals are isomorphic, and [Just](https://doi.org/10.4153/CJM-1990-047-5) proved that it is consistent that the two algebras of the problem are not. We did not open the paper of 1984, and we read about it in the paper of 1990. That S_h is below Z in the Rudin-Blass order is a case of Theorem 2.7.12 of [Farah, Analytic quotients](https://ifarah.mathstats.yorku.ca/files/2026/01/20-aq.pdf). [Kwela](https://arxiv.org/abs/1711.03578) asked in 2018 whether an ideal equivalent to Z in this order has to be an Erdős-Ulam ideal. Read literally, the answer is no by Tryba (Different kinds of density ideals, 2021), Corollary 3.9, as cited by [Sobota and Żuchowski](https://arxiv.org/abs/2510.19744), because an ideal isomorphic to an Erdős-Ulam ideal need not be one. We could not open Tryba's paper. For density ideals the answer up to isomorphism is yes, even for Katětov equivalence ([Żuchowski](https://arxiv.org/abs/2403.07484), Theorem 5.5). Oliver ([2004](https://doi.org/10.2178/jsl/1096901768)) proved in ZFC that continuum many analytic P-ideals have pairwise nonisomorphic quotients. His method tells shallow ideals from copies of Fin. Z and S_h are both shallow, so it does not separate them. That the answer to Kwela's question is no in general, even up to isomorphism and for the quotients, is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos1123.CoarseDensity.coarse_density : ∀ (h : ℕ → ℕ),
  Function.Surjective h →
    (∀ (k : ℕ), (h ⁻¹' {k}).Finite) →
      Tendsto (fun k => (h ⁻¹' {k}).ncard) atTop atTop →
        (Erdos1123.CoarseDensity.RudinBlassLE (Erdos1123.CoarseDensity.ImageDensityZero h)
              Erdos1123.CoarseDensity.DensityZero ∧
            Erdos1123.CoarseDensity.RudinBlassLE Erdos1123.CoarseDensity.DensityZero
              (Erdos1123.CoarseDensity.ImageDensityZero h)) ∧
          (Nonempty
                (Erdos1123.CoarseDensity.SetsMod (Erdos1123.CoarseDensity.ImageDensityZero h) ↪o
                  Erdos1123.CoarseDensity.SetsMod Erdos1123.CoarseDensity.DensityZero) ∧
              Nonempty
                (Erdos1123.CoarseDensity.SetsMod Erdos1123.CoarseDensity.DensityZero ↪o
                  Erdos1123.CoarseDensity.SetsMod (Erdos1123.CoarseDensity.ImageDensityZero h))) ∧
            (∀ (f : ℕ → ℝ),
                (∀ (n : ℕ), 0 ≤ f n) →
                  Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop →
                    IsEmpty
                        (Erdos1123.CoarseDensity.SetsMod (Erdos1123.CoarseDensity.ImageDensityZero h) ≃o
                          Erdos1123.CoarseDensity.SetsMod (Erdos1123.CoarseDensity.WeightZero f)) ∧
                      ¬∃ σ,
                          ∀ (A : Set ℕ),
                            Erdos1123.CoarseDensity.ImageDensityZero h A ↔
                              Erdos1123.CoarseDensity.WeightZero f (⇑σ '' A)) ∧
              IsEmpty
                  (Erdos1123.CoarseDensity.SetsMod (Erdos1123.CoarseDensity.ImageDensityZero h) ≃o
                    Erdos1123.CoarseDensity.SetsMod Erdos1123.CoarseDensity.DensityZero) ∧
                IsEmpty
                  (Erdos1123.CoarseDensity.SetsMod (Erdos1123.CoarseDensity.ImageDensityZero h) ≃o
                    Erdos1123.CoarseDensity.SetsMod Erdos1123.CoarseDensity.LogDensityZero)
```

To read it:

- `h ⁻¹' {k}` is the set of the n with h(n) = k, and `ncard` is its number of elements.
- `≃o` is an isomorphism of ordered sets and `↪o` is an embedding of ordered sets. For these quotients an isomorphism of ordered sets is the same as an isomorphism of Boolean algebras.
- `σ '' A` is the image of the set A by the permutation σ.
- The sums over `Finset.range n` go from 0 to n - 1. The values of f are real numbers.
- The usual definition of an Erdős-Ulam ideal also asks that f(n) divided by the sum up to n tends to 0. The theorem does not ask it, so it covers all of those ideals and more.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos1123.CoarseDensity.DensityZero`. `DensityZero A` says that A has density 0. The number of elements of A below n, divided by n, tends to 0.
- `Erdos1123.CoarseDensity.LogDensityZero`. `LogDensityZero A` says that A has logarithmic density 0. The sum of 1/k over the k in A with k ≤ n, divided by log n, tends to 0. In Lean 1/0 is 0, so k = 0 adds nothing.
- `Erdos1123.CoarseDensity.WeightZero`. `WeightZero f A` says that A is in the ideal of the weight f. The sum of f over the elements of A below n, divided by the sum of f over all numbers below n, tends to 0.
- `Erdos1123.CoarseDensity.ImageDensityZero`. `ImageDensityZero h A` says that A is in S_h, that is, that the image of A by h has density 0.
- `Erdos1123.CoarseDensity.dualFilter`. `dualFilter Small` is the filter generated by the sets whose complement is small. For each ideal in the theorem its members are exactly those sets, which the file proves as `mem_dualFilter`.
- `Erdos1123.CoarseDensity.SetsMod`. `SetsMod Small` is the algebra of the sets of natural numbers modulo the small sets. A set is given by the property of being in it, two sets are the same when they differ by a small set, and the order is inclusion up to a small set.
- `Erdos1123.CoarseDensity.RudinBlassLE`. `RudinBlassLE I J` says that I is below J in the Rudin-Blass order. There is a map g from numbers to numbers, with finitely many numbers going to each value, such that a set is in I exactly when its preimage by g is in J.

## How the proof goes

The lemma `rb_image` gives the map g. It lists the finitely many ways to choose one point over each number of a block from 2^m to 2^(m+1) (`choices`), and it uses that density 0 can be read block by block (`dyadic`). For the quotients, `Sys.cont` says that an isomorphism takes sets of small upper density to sets of small upper density, in a uniform way. On the side of the weight f, the lemma `spread` says that if finitely many sets are disjoint and one takes a piece of each, all of small upper density, then the union of the pieces also has small upper density, after a small part of each set is left out. The bound does not depend on how many sets there are. It comes from two short inductions, `W_thin` and `W_thick`. On the side of S_h this fails. The sets `piece` take the point number j over each k with k in a fixed class modulo M. Each one has upper density at most 1/M, but M of them together cover almost every k. The lemma `gather` counts this and `no_iso` puts the two sides together.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, which is about the algebras of density 0 and of logarithmic density 0. It is independent of ZFC, and this theorem does not change that. It compares both with a third algebra.
- Maps h for which the number of points over k does not tend to infinity.
- The remarks of the submission on the continuum hypothesis, on density ideals, on the invariants of Farah and on hypergraph ideals.

## Credits

- That S_h is below Z in the Rudin-Blass order, the lemma `rb_image`, is a case of Theorem 2.7.12 of Farah. The lemma `Sys.cont` also follows from his Proposition 5.2.4. The proofs in the file were written for this result, and `choices` lists finitely many pieces for each block, as his proof does. See https://ifarah.mathstats.yorku.ca/files/2026/01/20-aq.pdf
- The question of whether being equivalent to Z in the Rudin-Blass order makes an ideal an Erdős-Ulam ideal is Problem 1 of Kwela. See https://arxiv.org/abs/1711.03578
- The way to write the quotients, as germs of properties along the filter generated by the sets with small complement, is that of the statement of Problem 1123 in a pull request to Formal Conjectures. The definitions in the file were written for this result. See https://github.com/google-deepmind/formal-conjectures/pull/9321

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1123.CoarseDensity.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1123.CoarseDensity.coarse_density
#print axioms Erdos1123.CoarseDensity.coarse_density
```

This is the SHA-256 of the file that was checked.

```
6b78194224f3b20524649042e51353fe56adbdf08a4b5d5456a352bb1d1cd559  Main.lean
```
