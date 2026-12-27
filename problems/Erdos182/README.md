# Erdős problem 182

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/182)

## The question

How many edges can a graph on n vertices have if it contains no k-regular subgraph, for a fixed k ≥ 3?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For odd d and k a power of 2, a k-regular subgraph always covers a fixed share of a d-regular graph exactly when d ≥ 2k − 1. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](RegularCover/README.md), [Lean](RegularCover/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Nothing in the original question about the order of growth. Janzer and Sudakov proved in 2022 that C n log log n edges are enough, with C depending on k. They quote a construction of Pyber, Rödl and Szemerédi which shows that this order is best possible.
