# Erdős problem 548, RainbowSpiders

**The rainbow Erdős–Sós conjecture on the hypercube holds for spiders with legs of length 1 or 2 and at least one leg of length 1.**

[All results](../../../README.md), [everything on problem 548](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 548? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos548.RainbowSpiders.rainbow_spiders` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 139 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A spider here is a tree with a centre, a legs of length 2 and m legs of length 1, so it has k = 2a + m edges. A colouring of the edges of a graph is proper if two edges that share a vertex have different colours, and a copy of a tree is rainbow if its edges have pairwise different colours. Let m ≥ 1. The theorem has three parts. First, let G be a finite graph without triangles in which two different vertices have at most 2 common neighbours. If the average degree of G is greater than k − 1, then every proper edge colouring of G contains a rainbow copy of the spider. Second, let Q_n be the hypercube, whose vertices are the 2^n strings of n bits, with an edge between two strings that differ in exactly one place. Every subgraph of Q_n with more than (k−1)·2^(n−1) edges contains, in every proper edge colouring, a rainbow copy of the spider. Third, let ex*(Q_n, T) be the largest number of edges of a subgraph of Q_n that has a proper edge colouring without a rainbow copy of T. For every n this number is min(k−1, n)·2^(n−1) for the spider, and it is the same for the star with k edges. So the bound of the second part is exact when n ≥ k − 1.

## What was known before

Problem 548 itself, the Erdős–Sós conjecture, was proved by GPT-6 Astra in 2026, and [Riordan and Scott](https://arxiv.org/abs/2609.15893) simplified the proof. The question answered here for one family is Conjecture 2 of [Crawford, King and Spiro](https://arxiv.org/abs/2502.00135), a version with colours on the hypercube. They proved it for paths with 3 or 4 edges and for trees with a vertex next to more than 3k/4 leaves. [Crawford, Sankar, Schildkraut and Spiro](https://arxiv.org/abs/2508.14186) proved the version with minimum degree and left the version with average degree open. [Shevtsov](https://zenodo.org/records/24692750) proved the case of double stars, which gives a ≤ 1. For m ≥ 2a − 1 the result on the hypercube also follows in a few lines from Theorem 3.2 of the second paper. This result is not new. It was proved before us, for every a ≥ 1 and every m ≥ 0, by thriller1982 on 7 December 2026 ([Zenodo 24921130](https://zenodo.org/records/24921130), with a Lean proof, [PALOMAR-2026-12-07-000039](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000039)). We found that paper only after this file was finished. So this is an independent second proof of a part of it, and it was not submitted to the problem page.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos548.RainbowSpiders.rainbow_spiders : ∀ (a m : ℕ),
  1 ≤ m →
    (∀ (V : Type u) (C : Type v) [Finite V] (G : SimpleGraph V) (χ : Sym2 V → C),
        G.CliqueFree 3 →
          (∀ (x y : V), x ≠ y → (G.commonNeighbors x y).ncard ≤ 2) →
            (2 * a + m - 1) * Nat.card V < 2 * G.edgeSet.ncard →
              Erdos548.RainbowSpiders.IsProper G χ →
                Erdos548.RainbowSpiders.HasRainbowCopy (Erdos548.RainbowSpiders.spider a m) G χ) ∧
      (∀ (n : ℕ) (C : Type v) (H : SimpleGraph (Fin n → Bool)) (χ : Sym2 (Fin n → Bool) → C),
          H ≤ Erdos548.RainbowSpiders.cube n →
            (2 * a + m - 1) * 2 ^ (n - 1) < H.edgeSet.ncard →
              Erdos548.RainbowSpiders.IsProper H χ →
                Erdos548.RainbowSpiders.HasRainbowCopy (Erdos548.RainbowSpiders.spider a m) H χ) ∧
        ∀ (n : ℕ),
          Erdos548.RainbowSpiders.exStar (Erdos548.RainbowSpiders.cube n) (Erdos548.RainbowSpiders.spider a m) =
              min (2 * a + m - 1) n * 2 ^ (n - 1) ∧
            Erdos548.RainbowSpiders.exStar (Erdos548.RainbowSpiders.cube n)
                (completeBipartiteGraph (Fin 1) (Fin (2 * a + m))) =
              min (2 * a + m - 1) n * 2 ^ (n - 1)
```

To read it:

- `2 * a + m - 1` is k − 1. It is a subtraction of natural numbers, and it is the usual one because m ≥ 1.
- `2 ^ (n - 1)` is 1 when n = 0, by the convention that 0 − 1 = 0. Then Q_0 has 1 vertex and no edges, and the second and third parts are still true as printed.
- `Nat.card V` is the number of vertices of G, and `ncard` is the number of elements of a finite set. So `(2 * a + m - 1) * Nat.card V < 2 * G.edgeSet.ncard` says that the average degree is greater than k − 1.
- `G.CliqueFree 3` says that G has no triangles, and `H ≤ cube n` says that H is a subgraph of Q_n.
- `completeBipartiteGraph (Fin 1) (Fin (2 * a + m))` is the star with k edges.
- A colouring is given as a function on all pairs of vertices. Only its values on the edges are used.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos548.RainbowSpiders.SpiderVertex`. The vertices of the spider. They are the centre, the middle vertex and the tip of each of the a long legs, and the m leaves next to the centre.
- `Erdos548.RainbowSpiders.spider`. `spider a m` is the spider with a legs of length 2 and m legs of length 1. The centre is joined to each middle vertex and to each leaf, and each middle vertex is joined to its own tip. The lemma `spider_ncard` proves that it has 2a + m edges.
- `Erdos548.RainbowSpiders.cube`. `cube n` is the hypercube Q_n. Its vertices are the functions from n places to {true, false}, and two of them are joined if they differ in exactly one place, which is Hamming distance 1.
- `Erdos548.RainbowSpiders.IsProper`. `IsProper G χ` says that χ gives different colours to any two different edges of G that share a vertex.
- `Erdos548.RainbowSpiders.HasRainbowCopy`. `HasRainbowCopy T G χ` says that there is a copy of T in G, in the sense of Mathlib's `SimpleGraph.Copy`, whose edges have pairwise different colours. The copy does not have to be an induced subgraph.
- `Erdos548.RainbowSpiders.exStar`. `exStar G T` is the number ex*(G, T) of Crawford, King and Spiro. It is the largest number of edges of a subgraph H of G that has a proper edge colouring without a rainbow copy of T. The colours are natural numbers. For a finite graph this is enough.

## How the proof goes

The lemma `exists_center` chooses, by an average with weights, a vertex c of degree at least k whose neighbours do not have too small degrees. A leg is a path of length 2 from c, and a system is a set of legs with all colours different and all ends different (`Sys`). Take a largest system M (`exists_max`). If M has at least a legs, `copy_of_sys` takes a of them and adds m neighbours of c with unused colours. If M has fewer than a legs, let P be the set of neighbours of c whose colour M does not use (`free_count`). An exchange that removes 1 leg of M and adds 2 (`good_le`), with the condition on common neighbours (`pair_count` and `bad_le`), bounds the sum of the degrees over P (`legs_le`, `degree_sum_le`). In `general_case` the Cauchy–Schwarz inequality turns this into a contradiction with the choice of c. For the hypercube, `cube_tri` and `cube_noThree` check the two conditions and `cube_case` gives the second part. For the third part, the graph `slab` has the edges of the first min(k−1, n) directions, coloured by direction, and `exStar_cube` puts both bounds together.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Conjecture 2 of Crawford, King and Spiro for the other trees. It is open. Spiders with a ≥ 3 legs of length 2 and no leg of length 1 are not covered here, and they are covered by Zenodo 24921130. Spiders with longer legs are not covered.
- Problem 548 itself. It asks for a copy of every tree in a graph without colours, and it is already solved.
- The remark of the submission that the case m ≥ 2a − 1 on the hypercube follows from Theorem 3.2 of arXiv 2508.14186.

## Credits

- The theorem was first proved by thriller1982, also for spiders without a leg of length 1. The count behind `legs_le` is Lemma 1 of that paper. See https://zenodo.org/records/24921130
- The question, the number ex*(G, T) and the example with min(k−1, n) directions are of Crawford, King and Spiro (Conjecture 2 and Proposition 1). Placing the leaves of the centre at the end, on neighbours with unused colours, is in their proof of Theorem 6, part 4. See https://arxiv.org/abs/2502.00135
- The exchange that removes 1 element of a largest system and adds 2 is a usual step for rainbow matchings. Lo uses it in Claims 2.2 and 2.3. See https://arxiv.org/abs/1108.5273

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos548.RainbowSpiders.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos548.RainbowSpiders.rainbow_spiders
#print axioms Erdos548.RainbowSpiders.rainbow_spiders
```

This is the SHA-256 of the file that was checked.

```
f0dd54bebc432a51fe81776ca87d5758cc8f63b48ed235715888e7041d285a8f  Main.lean
```
