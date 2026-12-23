# Erdős problem 567

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/567)

## The question

Let G be the cube graph Q₃, the complete bipartite graph K₃,₃, or the graph H₅, which is K₄ with one new vertex in the middle of one edge. Is there a constant C such that r(G, F) ≤ Cm for every graph F with m edges and no isolated vertices? Here r(G, F) is the smallest N such that every graph with N vertices contains G or has F in its complement. The question is due to Erdős, Faudree, Rousseau and Schelp.

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| If F has m edges, no isolated vertices, and e edges left after deleting s vertices and an independent set, then r(H₅, F) ≤ C(m + s^{5/2} + e^{5/4}). | No, a part of it | Nothing beyond Mathlib | [page](FewEdgesOutside/README.md), [Lean](FewEdgesOutside/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open for the three graphs. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked the problem as open on 21 December 2026. For H₅ the answer is known to be yes when F is bipartite.
