# Erdős problem 720, OrderedPaths

**If r grows slower than every power of s, the ordered size Ramsey number of the increasing paths P_r and P_s is more than any constant times r²s.**

[All results](../../../README.md), [everything on problem 720](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 720? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos720.OrderedPaths.ordered_size_ramsey` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 192 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [xncb9g](https://erdosproblemaday.com/submission/xncb9g) |

## In words

An ordered graph is a finite graph whose vertices are 1 < 2 < … < n. The increasing path P_r has r edges and its vertices go up. The number r̃(P_r, P_s) is the least number of edges of an ordered graph in which every colouring of the edges with red and blue has a red P_r or a blue P_s. The theorem has three parts. First, if r ≥ 2, k ≥ 1 and (3kr)^k ≤ s, then r̃(P_r, P_s) is more than k·⌊r²/4⌋·⌊s/2⌋, where ⌊x⌋ is x rounded down. Second, if 2 ≤ r ≤ s, then r̃(P_r, P_s) is more than (1/27)·r²·s·ln s / ln(3·r·ln s), where ln is the natural logarithm. Third, for every whole number C there are m and s₀ such that r̃(P_r, P_s) > C·r²·s for all r ≥ 2 and s ≥ s₀ with r^m ≤ s.

## What was known before

[Balogh, Clemen, Heath and Lavrov](https://arxiv.org/abs/1810.08325) proved r²s/8 ≤ r̃(P_r, P_s) ≤ C·r²·s·(log s)³ for 2 ≤ r ≤ s, and wrote that it would be interesting to determine the true order. For fixed r, that r²s is not the order follows in a few lines from an inequality of [Erdős, Graham and Szemerédi (1975)](https://mathweb.ucsd.edu/~ronspubs/75_07_dense_paths.pdf). The case where r grows is new as far as we could find. It is a short consequence of the idea of 1975, which is also in Valiant (1977), and of the colouring of Balogh and others. If r = s it says nothing new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos720.OrderedPaths.ordered_size_ramsey : (∀ (r s k : ℕ),
    2 ≤ r → 1 ≤ k → (3 * k * r) ^ k ≤ s → k * (r ^ 2 / 4) * (s / 2) < Erdos720.OrderedPaths.orderedSizeRamsey r s) ∧
  (∀ (r s : ℕ),
      2 ≤ r →
        r ≤ s →
          1 / 27 * ↑r ^ 2 * ↑s * Real.log ↑s / Real.log (3 * ↑r * Real.log ↑s) <
            ↑(Erdos720.OrderedPaths.orderedSizeRamsey r s)) ∧
    ∀ (C : ℕ),
      ∃ m s₀, ∀ (r s : ℕ), 2 ≤ r → r ^ m ≤ s → s₀ ≤ s → C * (r ^ 2 * s) < Erdos720.OrderedPaths.orderedSizeRamsey r s
```

To read it:

- In `r ^ 2 / 4` and `s / 2` the division is of natural numbers, so it rounds down.
- In the second part all the operations are of real numbers. `1 / 27` is one over twenty-seven, and the arrow `↑` turns a natural number into a real one.
- `Real.log` is the natural logarithm. In the second part r and s are at least 2, so 3·r·ln s is more than 4, its logarithm is more than 1, and there is no division by zero.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos720.OrderedPaths.HasIncreasingPath`. `HasIncreasingPath H m` says that the graph H has an increasing path with m edges. It is a strictly increasing list of m + 1 vertices in which every two consecutive ones are joined by an edge of H.
- `Erdos720.OrderedPaths.Arrows`. `Arrows G r s` says that every colouring of the edges of G with red and blue has a red increasing path with r edges or a blue one with s edges. The red edges are any graph `red` contained in G, and `G \ red` is the graph of the other edges, the blue ones.
- `Erdos720.OrderedPaths.orderedSizeRamsey`. `orderedSizeRamsey r s` is r̃(P_r, P_s), the least number of edges of a graph G on the vertices 0 < 1 < … < n − 1, for any n, with `Arrows G r s`. In Lean `sInf` of an empty set of natural numbers is 0, but this set is never empty.

## How the proof goes

If every vertex has two labels, one below r and one below s, and on every edge one of them goes up, then the graph has a colouring with no red P_r and no blue P_s (`not_arrows_of_labels`). Suppose that G has at most k·⌊r²/4⌋·⌊s/2⌋ edges. The vertices with at least ⌊r/2⌋ later neighbours are few, and their positions are written in base 3kr. The scale of an edge is the highest digit that changes. One of k scales has few edges (`exists_small_class`). The vertices with many edges of that scale go into blocks (`not_arrows_of_split`). For the others, a greedy colouring with ⌊r/2⌋ colours (`exists_colour`) takes care of the edges of that scale, and the remaining digits take care of the rest. This is `scale_bound`, and `fits` checks that the second label stays below s. The second part (`log_bound`) chooses k from r and s, and uses `base_bound` when s is small. The third part is `uniform_bound`. The lemma `complete_graph_arrows` shows that the minimum in the definition is over a non-empty set.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Problem 720 itself, which has no order on the vertices. Beck solved it in 1983.
- The true order of r̃(P_r, P_s). The upper bound of Balogh, Clemen, Heath and Lavrov is not in this file, and there is still a gap between the two bounds, also for fixed r.
- The case r = s, where the known bound n³/8 is better than the ones here.

## Credits

- The question, the function r̃(P_r, P_s) and the colouring are of Balogh, Clemen, Heath and Lavrov. The colouring puts the vertices with many neighbours into blocks and colours the others greedily. They extend an argument of Reimer (The Ramsey size number of dipaths, 2002), which we did not open, and use what they call an Erdős–Szekeres colouring. The lemma `base_bound` is, up to the constant, their lower bound. See https://arxiv.org/abs/1810.08325
- The idea of splitting the edges by scale and using the class with the fewest edges is in the proof of Theorem 2 of Erdős, Graham and Szemerédi. See https://mathweb.ucsd.edu/~ronspubs/75_07_dense_paths.pdf
- The same idea is in the depth reduction lemma of Valiant (Graph-theoretic arguments in low-level complexity, 1977). We did not open that paper, and we read the lemma as Lemma 4.7 here. See https://arxiv.org/abs/1805.08554
- The lemma `complete_graph_arrows` is the theorem of Erdős and Szekeres (1935), which Balogh, Clemen, Heath and Lavrov state for ordered graphs in their introduction. The proof with two labels is usually credited to Seidenberg (1959), which we did not open. See https://arxiv.org/abs/1810.08325

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos720.OrderedPaths.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos720.OrderedPaths.ordered_size_ramsey
#print axioms Erdos720.OrderedPaths.ordered_size_ramsey
```

This is the SHA-256 of the file that was checked.

```
b0a47708a4100c17965e9e0cd34920b995e866a9d7495197b14e7a8e8a1df544  Main.lean
```
