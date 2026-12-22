# Erdős problem 583

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/583)

## The question

Can the edges of every connected graph with n vertices be split into at most ⌈n/2⌉ paths, so that each edge is in exactly one path? Here ⌈n/2⌉ is n/2 rounded up. This is a problem of Erdős and Gallai, and the answer yes is known as Gallai's conjecture.

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A large graph with few low-degree vertices, compared with its minimum degree, splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Peng and Wu (2026)](https://zenodo.org/records/25027084), not in a journal | [page](FewLowDegreeVertices/README.md), [Lean](FewLowDegreeVertices/Main.lean) |

## What is still open

The question is open. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked the problem as falsifiable on 21 December 2026, which means that it is open and that a single finite example could disprove it. The result here is about large graphs in which few vertices, compared with the minimum degree, have degree below (1/2 + ε)n, and it takes a theorem from a manuscript for granted. It says nothing about small graphs, or about graphs in which many vertices have degree below n/2.
