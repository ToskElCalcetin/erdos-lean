# Erdős problem 65

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/65)

## The question

Let G be a graph with n vertices and kn edges, and let a₁ < a₂ < … be the lengths of its cycles. Is the sum of 1/aᵢ at least a constant times log k? Is the sum smallest, among all graphs with n vertices and kn edges, when G is a complete bipartite graph?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For fixed α > 1, graphs with at least α\|V\| edges and girth g have a sum of reciprocals of cycle lengths that grows linearly in g. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](LargeGirth/README.md), [Lean](LargeGirth/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The first question has a positive answer, by Gyárfás, Komlós and Szemerédi. The second is open. [Milojević, Montgomery, Pokrovskiy and Sudakov](https://arxiv.org/abs/2609.26401) proved a form of it for large k, where the graph is compared with the complete bipartite graph with parts of sizes k and n − k.
