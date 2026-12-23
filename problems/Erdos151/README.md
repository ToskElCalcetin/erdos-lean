# Erdős problem 151

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/151)

## The question

Let τ(G) be the least number of vertices that meet every maximal clique of G with at least two vertices. Let H(n) be the largest number such that every triangle-free graph on n vertices has an independent set of H(n) vertices. If G has n vertices, is τ(G) ≤ n − H(n)?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| In every claw-free graph with n vertices, some set of at most 3n/5 vertices meets every maximal clique with at least two vertices, and 3n/5 is sharp. | No, a part of it | Nothing beyond Mathlib | [page](ClawFreeGraphs/README.md), [Lean](ClawFreeGraphs/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open for graphs in general.
