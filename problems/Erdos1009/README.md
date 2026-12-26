# Erdős problem 1009

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/1009)

## The question

Is it true that for every c > 0 there is a number f(c) such that every graph with n vertices and at least ⌊n²/4⌋ + k edges, where k < cn, has at least k − f(c) triangles with no common edge?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A graph without K₄ that has n vertices, e edges and a greedy partition into r cliques has a fractional triangle packing of value at least e − r(n − r). | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](GreedyPartitionPacking/README.md), [Lean](GreedyPartitionPacking/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Nothing. Győri proved in 1988 that the answer is yes.
