# Erdős problem 902, TripleExcess

**If any n ≥ 3 of the N ≥ n vertices of a tournament have at least K ≥ 1 common dominators, then N ≤ (16(N − 2^n(K + 1) + 8))³.**

[All results](../../../README.md), [everything on problem 902](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 902? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos902.TripleExcess.triple_excess` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 267 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [7yjmhy](https://erdosproblemaday.com/submission/7yjmhy) |

## In words

A tournament is a set of N vertices in which, for any two different vertices, exactly one beats the other. A common dominator of a set of vertices is a vertex that beats all of them. Let n ≥ 3, N ≥ n and K ≥ 1 be whole numbers, and suppose that every set of n vertices of a tournament with N vertices has at least K common dominators. Then N ≤ (16(N − 2^n(K + 1) + 8))³. For n = 3 this is N ≤ (16(N − 8K))³. So the excess N − 8K is at least the cube root of N divided by 16, and it must grow with N. In other words, every tournament with N ≥ 3 vertices has three vertices with at most N/8 − N^(1/3)/128 common dominators. The well-known argument of halving gives only N ≥ 2^n(K + 1) − 1. For each fixed n ≥ 3 the theorem shows that the distance from N to this bound grows without limit when K grows.

## What was known before

The question of Schütte and Erdős is the case K = 1, and this theorem improves no bound for it. The bound N ≥ 2^n(K + 1) − 1 comes from halving n times. It is Theorem 16 in Section 11 of the book of J. W. Moon, [Topics on Tournaments](https://www.gutenberg.org/ebooks/42833) (1968). [Jeffries](https://arxiv.org/abs/2604.08790) says that E. and G. Szekeres looked at the version with K dominators in 1965. We did not open their paper. For n = 1 and n = 2 the bound is reached by regular and by doubly regular tournaments. [Vittal Mukunda](https://github.com/Vittal-Mukunda/erdos-902-schutte) proved in 2026 that every tournament with at most 51 vertices has three vertices with at most 4 common dominators. Section 8 of that paper has an identity between third moments that excludes doubly regular tournaments with 51 vertices. The same repository has [notes of Mukunda](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/main/notes/f5/README.md) of 5 December 2026 for every K ≥ 3. Their author says that nobody has refereed them. Theorem B there says, by the same argument, that in a doubly regular tournament with 8K + 11 vertices some three vertices have fewer than K common dominators. Theorem C says that N ≥ 8K + 12 if every three vertices have at least K common dominators. [Zeel Patel](https://zeel-patel-math.vercel.app/ceilings.pdf) has the same bound and the same argument with a variable parameter, in a note of 13 December 2026. So it was known from these notes that the bound of halving is not reached for n = 3 and K ≥ 3. Working files of Mukunda, in the same repository since 4 November 2026, have the second and third moments without double regularity, [for every tournament with 52 vertices](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/main/proof/swarm/r1_MOM-EXACT.md) and [for regular tournaments with 51 vertices](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/main/proof/N52_SESSION_2026-11-02.md). [Another note of Patel](https://zeel-patel-math.vercel.app/eleven.pdf) also has them for regular tournaments with 51 vertices. The [notes of Svyable](https://github.com/Svyable/erdos-902) have a bound with K for all n ≥ 2. For n = 3 and K ≥ 2 it is weaker than halving. For n ≥ 7 it is stronger than halving, and for large K the gain does not grow with K. The theorem here is a short consequence of the identity of Mukunda. What is new, as far as we could search, is an excess that grows with N for every tournament, without any condition of regularity. It is stronger than N ≥ 8K + 12 when N is larger than 192³ = 7077888.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos902.TripleExcess.triple_excess : ∀ (n N K : ℕ),
  3 ≤ n →
    n ≤ N →
      1 ≤ K →
        ∀ (G : Digraph (Fin N)),
          Erdos902.TripleExcess.IsTournament G →
            Erdos902.TripleExcess.EveryDominated G n K → ↑N ≤ (16 * (↑N - 2 ^ n * (↑K + 1) + 8)) ^ 3
```

To read it:

- The vertices are the elements of `Fin N`, that is, the numbers from 0 to N − 1.
- `G.Adj x e` says that x beats e.
- `↑` turns a natural number into an integer. The conclusion is about integers, so N − 2^n(K + 1) + 8 can be negative and the subtraction is not cut off at 0. As the cube of a negative number is negative and N is positive, the theorem also says that N − 2^n(K + 1) + 8 is positive.
- The condition n ≤ N is needed. With fewer than n vertices there is no set of n vertices, and the condition on dominators would hold for a trivial reason.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos902.TripleExcess.IsTournament`. `IsTournament G` says that no vertex beats itself and that for two different vertices a and b exactly one of them beats the other. For example three vertices 0, 1, 2 in which 0 beats 1, 1 beats 2 and 2 beats 0 are a tournament.
- `Erdos902.TripleExcess.commonDominators`. It is used in `EveryDominated`. `commonDominators G E` is the set of the vertices that beat every vertex of E. In a tournament no vertex of E is in it.
- `Erdos902.TripleExcess.EveryDominated`. `EveryDominated G n K` says that every set of exactly n vertices has at least K common dominators. For example the tournament of Paley with 19 vertices, in which v beats a if v − a is a nonzero square modulo 19, has this property with n = 3 and K = 1.

## How the proof goes

First, `halve` shows that if every m + 1 vertices have at least K common dominators, then every m vertices have at least 2K + 1. Repeating this, `reduce` leads to n = 3. Now let S(v, a) be 1 if v beats a, −1 if a beats v, and 0 if v = a (`signs`). Let r(a), G(a, b) and e(a, b, c) be the sums over v of S(v, a), of S(v, a)S(v, b) and of S(v, a)S(v, b)S(v, c). In the file they are `colSum`, `gram` and `tri`. Put δ = N − 8K. The sum over v of (1 + S(v, a))(1 + S(v, b))(1 + S(v, c)) is at least 8K for any a, b, c, equal or not. So e is at least −X, where X is made of values of r and G with a small average (`three_case`, `sum_gram_bounds`). The sum of e³ over all triples is 0, because S changes its sign when its two arguments are exchanged (`sum_tri_cube`). This is the identity of Mukunda in signed form. So the sums of |e| and of |e|³ are small. The lemma `row_le` bounds the sum of e² over c for fixed a and b, and also the sum of G² over a row. The sum of e² over all triples equals the sum of G³ over all pairs (`sum_tri_sq`), and it is at least 0.858 N⁴ if N > 4096δ³ (`second_moment`). The inequality of Cauchy and Schwarz between the sums of |e|, e² and |e|³ then gives a contradiction (`core`, `numeric`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The size of f(n), which is the question of the problem. The theorem says nothing new about it.
- The remark that every tournament with N ≥ 3 vertices has three vertices with at most N/8 − N^(1/3)/128 common dominators. It follows at once from the theorem with n = 3, and it is only in words.
- The true size of the excess N − 8K. The theorem gives at least the cube root of N divided by 16. The tournaments of Paley show, by a theorem of Weil that is not used here, that it can be as small as a constant times the square root of N.
- The comparisons with the bound of halving and with N ≥ 8K + 12.

## Credits

- The identity between third moments and its use against tournaments in which all triples have many common dominators are in Section 8 of the paper of Vittal Mukunda, for doubly regular tournaments with 51 vertices. The lemma `sum_tri_cube` is the double count of Lemma 8.1 (M4) in signed form, and `sum_tri_sq` is the double count of (M3) in signed form. See https://github.com/Vittal-Mukunda/erdos-902-schutte
- The bound N ≥ 8K + 12 for K ≥ 3 is Theorem C in these notes of Vittal Mukunda of 5 December 2026. The argument with third moments for doubly regular tournaments with 8K + 11 vertices, for every K ≥ 3, is Theorem B there. The notes say that they are not refereed. See https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/main/notes/f5/README.md
- This note of Zeel Patel, of 13 December 2026, has the bound N ≥ 8K + 12 for K ≥ 3 and the argument of Mukunda with a variable parameter for doubly regular tournaments. Both were already in the notes of Mukunda of 5 December 2026. See https://zeel-patel-math.vercel.app/ceilings.pdf
- In this working file of Vittal Mukunda, in his repository since 4 November 2026, formula (I3) is the second moment and formula (I5) is the identity between third moments, for every tournament with 52 vertices, without any condition of regularity. See https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/main/proof/swarm/r1_MOM-EXACT.md
- Parts S6 and S7 of this working file of Vittal Mukunda, in his repository since 4 November 2026, use the sums that are called G and e here, for tournaments with 52 vertices. They have the second moment of e, which is close to the lemma `sum_tri_sq`, and a bound for the part of a row of e that comes from orthogonal rows of S, which is close to the lemma `row_le`. Part S13 has the second and third moments for regular tournaments with 51 vertices. See https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/main/proof/N52_SESSION_2026-11-02.md
- Section 6 of this note of Zeel Patel, of 13 December 2026, also has the second and third moments for regular tournaments with 51 vertices that need not be doubly regular. Its formula (3) is like the equality behind the lemma `row_le`. See https://zeel-patel-math.vercel.app/eleven.pdf
- The halving of the lemma `halve` is the argument of Theorem 16 in the book of J. W. Moon (1968). Moon says that E. and G. Szekeres (1965) deduced their bound for f(n) from that theorem. We did not open the paper of 1965. The same step is Lemma 2.3 in the paper of Mukunda. See https://www.gutenberg.org/ebooks/42833

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos902.TripleExcess.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos902.TripleExcess.triple_excess
#print axioms Erdos902.TripleExcess.triple_excess
```

This is the SHA-256 of the file that was checked.

```
a55c137cc920604f3e010a856f8547e4a969617dd4d30a426de7d035f8fa2ea5  Main.lean
```
