# Erdős problem 112

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/112)

## The question

Let k(n,m) be the least number k such that every directed graph with k vertices contains an independent set of n vertices or a transitive tournament with m vertices. Determine k(n,m).

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Every digraph with (4/5)(n-1)² + (36/5)(n-1) + 1 vertices has n independent vertices or a transitive triangle, so k(n,3) is at most that. | No, a part of it | Nothing beyond Mathlib | [page](FourFifthsUpperBound/README.md), [Lean](FourFifthsUpperBound/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. For m = 3 the order of k(n,3) is known to be n²/log n, by [Ihringer, Rajendraprasad and Weinert](https://arxiv.org/abs/1707.09556), who also found k(4,3) = 15 and k(5,3) = 23.
