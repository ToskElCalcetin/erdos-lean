# Erdős problem 760

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/760)

## The question

The cochromatic number of a graph is the least number of classes in a partition of its vertices in which every class is a clique or an independent set. Is there a constant c > 0 such that every graph with chromatic number m has a subgraph with cochromatic number at least c·m/log m?

## What is proved here

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Every graph with chromatic number m has a subgraph with cochromatic number at least m/(2 log₂ m + 6√(log₂ m) + 16). | **Yes** | Nothing beyond Mathlib | [page](CochromaticHalf/README.md), [Lean](CochromaticHalf/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Nothing. The answer is yes, and Alon, Krivelevich and Sudakov proved it in 1997.
