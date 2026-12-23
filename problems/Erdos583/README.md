# Erdős problem 583

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/583)

## The question

Can the edges of every connected graph with n vertices be split into at most ⌈n/2⌉ paths, so that each edge is in exactly one path? Here ⌈n/2⌉ is n/2 rounded up. This is a problem of Erdős and Gallai, and the answer yes is known as Gallai's conjecture.

## What is proved here

Each result proves a part of the problem. None of them answers the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A large graph with few low-degree vertices, compared with its minimum degree, splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Peng and Wu (2026)](https://zenodo.org/records/25027084), not in a journal | [page](FewLowDegreeVertices/README.md), [Lean](FewLowDegreeVertices/Main.lean) |
| A graph with at least C(n log n)^(2/3) vertices joined to all the others splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | Nothing beyond Mathlib | [page](SublinearUniversalVertices/README.md), [Lean](SublinearUniversalVertices/Main.lean) |
| Every large graph that is dense across all its cuts splits into ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219) | [page](CutDense/README.md), [Lean](CutDense/Main.lean), [proof in words](CutDense/Proof.md) |
| If a vertex is joined to all others and n ≥ 449(D + 1), the graph splits into exactly ⌊n/2⌋ paths, where D is the maximum degree of the rest. | No, a part of it | [Lovász (1968)](https://arxiv.org/abs/2510.12806) | [page](DominatingVertex/README.md), [Lean](DominatingVertex/Main.lean) |
| If every vertex has (1/2 + δ)\|A\| neighbours in a set A with \|A\| ≥ C(n log n)^(5/6), then p(G) ≤ ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219) | [page](SmallDenseSet/README.md), [Lean](SmallDenseSet/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked the problem as falsifiable on 21 December 2026, which means that it is open and that a single finite example could disprove it.
