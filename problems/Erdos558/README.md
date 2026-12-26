# Erdős problem 558

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/558)

## The question

R_k(G) is the least m such that every colouring of the edges of the complete graph on m vertices with k colours has a copy of G in one colour. What is R_k(K_{s,t}), where K_{s,t} is the complete bipartite graph with s vertices on one side and t on the other, for positive integers k, s and t?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For odd t and even k ≥ tj² + 2j + 1 with j ≥ 1, the k-colour Ramsey number of K_{2,t+1} is at most tk² + k + 1 − j. | No, a part of it | Nothing beyond Mathlib | [page](EvenColours/README.md), [Lean](EvenColours/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. For s = 2, the [survey of Radziszowski](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1) of April 2026 gives tk² + k + 2 as the general upper bound for K_{2,t+1}, and tk² + 1 as a lower bound when t and k are powers of the same prime.
