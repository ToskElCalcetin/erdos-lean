# Erdős problem 591, OddCycles

**For n ≥ (k+1)(k+2)/2, the pairs of ω^n have a colouring with no red set of type ω^n and no blue odd cycle of length at most 2k+1.**

[All results](../../../README.md), [everything on problem 591](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 591? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos591.OddCycles.odd_cycles_omega_pow` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 119 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [qazkru](https://erdosproblemaday.com/submission/qazkru) |

## In words

Let k and n be natural numbers with (k+1)(k+2) ≤ 2n. The ordinal ω^n is the set of sequences of n natural numbers in lexicographic order. There is a graph G on ω^n with two properties. First, no independent set of G has order type ω^n, so every subset that is as long as the whole order contains an edge. Second, every closed walk of odd length in G is longer than 2k+1, so G has no cycle of length 3, 5, and so on up to 2k+1. If the edges of G are called blue and the other pairs red, this is a red and blue colouring of the pairs of ω^n with no red copy of ω^n and no blue odd cycle of length at most 2k+1. For k = 1 it is Specker's theorem on the triangle for n ≥ 3. For k = 2 it covers the triangle and the pentagon from ω^6 on.

## What was known before

Specker proved that the relation with the triangle holds for ω² and fails for ω^n with 3 ≤ n < ω. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/590.lean) states this and links a Lean proof. The closest work is on graphs whose vertices are increasing n-tuples, joined if their entries interlace as a fixed word. [Lambie-Hanson](https://arxiv.org/abs/2004.04189) proved that one such family has no odd cycle of length at most 2k+1 if n > 2k²+3k+1, and wrote that his bound can likely be improved. In [an earlier paper](https://arxiv.org/abs/1902.08177) he quotes the same for n ≥ 2k²+1 from Erdős and Hajnal (1966), which we did not open. With the lemmas `big_of_ot` and `pick` of this file, those results give the theorem for those n. Remark 1 of [Avart, Łuczak and Rödl](https://impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/226/2/88526/on-generalized-shift-graphs) states a stronger bound for another word, but it is false for n ≥ 5, as Lambie-Hanson points out. The number (k+1)(k+2)/2 comes from another word and is new as far as we could find. It is not always the least possible n.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos591.OddCycles.odd_cycles_omega_pow : ∀ (k n : ℕ),
  (k + 1) * (k + 2) ≤ 2 * n →
    ∃ G,
      (∀ (s : Set (Ordinal.omega0 ^ ↑n).ToType),
          G.IsIndepSet s → (Ordinal.type fun x1 x2 => x1 < x2) ≠ Ordinal.omega0 ^ ↑n) ∧
        ∀ (v : (Ordinal.omega0 ^ ↑n).ToType) (p : G.Walk v v), Odd p.length → 2 * k + 1 < p.length
```

To read it:

- `Ordinal.omega0 ^ ↑n` is the ordinal ω^n, where n is a natural number seen as an ordinal. `(Ordinal.omega0 ^ ↑n).ToType` is a well-ordered set of that order type.
- `Ordinal.type fun x1 x2 => x1 < x2` is the order type of the subset s with the order it inherits. In the file it is written `typeLT s`.
- `G.Walk v v` is the type of closed walks from v to v, which may repeat vertices. Every cycle is one of them.

## How the proof goes

A set of sequences is called big if, at each step, infinitely many first digits leave a big set of rests. The lemma `big_of_ot` says that a set of order type ω^n is big, and `pick` says that a big set has two elements whose digits interlace in any given way. The graph joins x and y if their digits interlace as one fixed word, which comes from a triangle of indices with rows of 1, 2, ..., k+1 places (`Before`). So every set of type ω^n has an edge. For the cycles, `no_short` starts a closed walk of odd length at the last place where the number of forward steps minus the number of backward steps is least. Then `core` follows one digit along the walk. If the length is at most 2k+1, the digit never leaves the triangle, and at the end the last digit of the triangle in the first vertex is less than another digit of the triangle in the same vertex, which is false because the digits increase.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem 591 itself, which asks about ω^(ω²) and the triangle. Schipperus and Darby solved it, and nothing here is used for it or taken from it.
- The least n for each k. The file does not claim that (k+1)(k+2)/2 is the least. For k = 6 it is not, by a word of width 27 that was checked with programs and is not in Lean.
- That for a finite bipartite graph the relation holds for every ω^n. This is a published theorem, and it is not in the file.

## Credits

- The case k = 1 is a theorem of Specker. We did not open his paper, and we read the statement in Formal Conjectures. See https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/590.lean
- The study of odd cycles in graphs of tuples that interlace as a fixed word is due to Erdős and Hajnal. We read their statement in Lambie-Hanson, Theorem 2.4. See https://arxiv.org/abs/1902.08177
- The published proof closest to this one, for another word and n > 2k²+3k+1, is of Lambie-Hanson (Theorem 5). See https://arxiv.org/abs/2004.04189

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos591.OddCycles.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos591.OddCycles.odd_cycles_omega_pow
#print axioms Erdos591.OddCycles.odd_cycles_omega_pow
```

This is the SHA-256 of the file that was checked.

```
b10506c1d9821ce8cb9a0bd4633613c9d68c2462eee46353bbf5a88af25161ae  Main.lean
```
