# Erdős problem 426, HypergraphUpperBound

**For every k ≥ 3, no k-uniform hypergraph has more than a proportion 1/e + o(1) of all k-uniform hypergraphs as unique subhypergraphs.**

[All results](../../../README.md), [everything on problem 426](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 426? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos426.HypergraphUpperBound.unique_subhypergraphs` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 148 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A k-graph is a hypergraph in which every edge has k vertices. A k-graph G is a unique subhypergraph of a k-graph H if H contains exactly one subhypergraph isomorphic to G. For H with n vertices, count the k-graphs with at most n vertices, up to isomorphism, that are unique subhypergraphs of H, and divide by 2^C(n,k)/n!, which is close to the number of all k-graphs with n vertices. Let f_k(n) be the largest value of this ratio over all H. The theorem has two parts. First, let k ≥ 1 and n ≥ 2, let H be a k-graph with vertices 0, 1, …, n − 1, and pick a k-graph G on the same vertices uniformly at random. The probability that exactly one permutation of the vertices sends G into H is at most r(m), where m is (n − 1)/k rounded up and r(m) = (1 + 1/√m)/(e(1 − e^(−√m))). Second, for every k ≥ 3 and every ε > 0, f_k(n) ≤ 1/e + ε for every large enough n. The theorem `limsup_maxRatio_le` in the same file says the second part as limsup f_k(n) ≤ 1/e.

## What was known before

The question of the problem, which is the case k = 2, was already answered, with no, by [Bradač and Christoph](https://arxiv.org/abs/2410.16233) in 2024. [Shu, Wu and Xue](https://arxiv.org/abs/2606.02546), in a preprint of 2026, proved that liminf f_k(n) ≥ 2/9 for every k ≥ 3, and wrote that a Poisson heuristic suggests that the best constant may be 1/e. They give no upper bound, and we found none elsewhere. The theorem here proves the upper half. It is a short consequence of Lemma 3.4 of [Fox, Kwan and Sauermann](https://arxiv.org/abs/1905.12142), which used directly gives 1/2.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos426.HypergraphUpperBound.unique_subhypergraphs : (∀ (k n : ℕ),
    1 ≤ k →
      2 ≤ n →
        ∀ H ⊆ Erdos426.HypergraphUpperBound.allEdges k n,
          Erdos426.HypergraphUpperBound.uniqueProb k H ≤ Erdos426.HypergraphUpperBound.bound ⌈(↑n - 1) / ↑k⌉₊) ∧
  ∀ (k : ℕ), 3 ≤ k → ∀ (ε : ℝ), 0 < ε → ∃ n₀, ∀ n ≥ n₀, Erdos426.HypergraphUpperBound.maxRatio k n ≤ 1 / Real.exp 1 + ε
```

To read it:

- A k-graph on n vertices is a set of k-element subsets of `Fin n`. `H ⊆ allEdges k n` says that every edge of H has k elements.
- `⌈((n : ℝ) - 1) / k⌉₊` is the real number (n − 1)/k rounded up to a natural number.
- The square root, the divisions and `Real.exp` are of real numbers, and `Real.exp 1` is e.
- For n = 1 the first part would be false, because m = 0 and Lean gives r(0) = 0. For k = 1 the second part would be false.
- A k-graph with fewer than n vertices is also counted, and its isolated vertices are part of it.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos426.HypergraphUpperBound.allEdges`. allEdges k n is the set of all subsets with k elements of the n vertices, so its subsets are the k-graphs on n vertices
- `Erdos426.HypergraphUpperBound.push`. push φ G is the hypergraph whose edges are the images under φ of the edges of G
- `Erdos426.HypergraphUpperBound.IsCopy`. IsCopy G W E says that the subhypergraph with vertex set W and edge set E is isomorphic to G, by an injective map from the vertices of G onto W that sends the edges of G onto E
- `Erdos426.HypergraphUpperBound.UniqueSub`. UniqueSub G H says that H contains exactly one subhypergraph isomorphic to G, that is, exactly one pair (W, E) with E inside H that is a copy of G
- `Erdos426.HypergraphUpperBound.isoClass`. isoClass G is the set of all the hypergraphs on the same vertices that are isomorphic to G, so two of them are isomorphic exactly when their classes are equal
- `Erdos426.HypergraphUpperBound.uniqueClasses`. uniqueClasses k H a is the number of isomorphism classes of k-graphs with a vertices that are unique subhypergraphs of H
- `Erdos426.HypergraphUpperBound.ratio`. ratio k H is f_k(H), the sum of uniqueClasses k H a for a from 0 to n, divided by 2^C(n,k)/n!
- `Erdos426.HypergraphUpperBound.maxRatio`. maxRatio k n is f_k(n), the largest value of ratio k H over all the k-graphs H on n vertices
- `Erdos426.HypergraphUpperBound.uniqueProb`. uniqueProb k H is the probability that a uniform random k-graph G on the n vertices of H is sent into H by exactly one permutation of the vertices
- `Erdos426.HypergraphUpperBound.bound`. bound m is r(m) = (1 + 1/√m)/(e(1 − e^(−√m))), which tends to 1/e

## How the proof goes

Let F be the set of k-sets that are not edges of H, and R the set of k-sets that are not edges of G. A permutation sends G into H exactly when its inverse sends F into R (`subset_iff`, `count_eq`). If F has fewer than (n − 1)/k edges, two vertices are in none of them, and swapping them gives a second embedding (`many_edges`). The lemma `one_round` is Lemma 3.4 of Fox, Kwan and Sauermann as a weighted sum. The lemma `two_rounds` keeps each element of R with probability close to 1. The only copy of F inside R is then lost almost surely, and what is still to be seen is random with a small probability, where `one_round` gives almost 1/e. This is `finite_bound`. To pass to f_k(n), `fixed_le` bounds the k-graphs fixed by a permutation, `symmetric_classes` bounds the classes with a nontrivial automorphism, `top_classes` and `ratio_le` compare f_k with the probability, and `error_tendsto` shows that the difference tends to 0 for k ≥ 3.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, which is about graphs, the case k = 2. The second part of the theorem is only for k ≥ 3.
- Whether f_k(n) has a limit for k ≥ 3, and its value if it does. It is not known.
- The Observation of the submission. If Proposition 5 of Shu, Wu and Xue is correct, then for k ≥ 3 the liminf of f_k(n) is at least (ln 2)/2 and the limsup is exactly 1/e. It is proved there only in words.

## Credits

- The lemma `one_round` is Lemma 3.4 of Fox, Kwan and Sauermann, with their induction, written as a weighted sum. They also expose random variables in two rounds, in the proof of their Proposition 1.9. See https://arxiv.org/abs/1905.12142
- The definition of f_k(n), the change from G inside H to F inside the complement of G, and the comparison of f_k(H) with a probability, their Lemma 4, are in Shu, Wu and Xue. They cite a count of unlabelled hypergraphs, and the file proves the bound it needs directly. See https://arxiv.org/abs/2606.02546
- For graphs, the comparison with a probability is Lemma 2.1 of Bradač and Christoph. Their Lemma 2.2 adds random edges to a graph that has exactly one embedding. See https://arxiv.org/abs/2410.16233

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos426.HypergraphUpperBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos426.HypergraphUpperBound.unique_subhypergraphs
#print axioms Erdos426.HypergraphUpperBound.unique_subhypergraphs
```

This is the SHA-256 of the file that was checked.

```
fb09f88b90e69c382115cc268e340033773f6b43e3de6d51be44a683c0940fe9  Main.lean
```
