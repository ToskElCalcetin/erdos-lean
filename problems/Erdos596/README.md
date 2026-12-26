# Erdős problem 596

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/596)

## The question

For which finite graphs G₁ and G₂ are both of these true? First, for every whole number R there is a graph H without a copy of G₁ such that, however the edges of H are coloured with R colours, some copy of G₂ has all its edges in one colour. Second, the edges of every graph H without a copy of G₁, finite or infinite, can be coloured with countably many colours so that no copy of G₂ has all its edges in one colour. This is a problem of Erdős and Hajnal.

## What is proved here

5 results prove a part of the problem, and 1 result is about a related question and decides no part of the problem. None of them answers the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| If F is K_{n,n} minus a perfect matching, n ≥ 4, and G₁ is bipartite and contains two copies of F glued along an edge, then (G₁, F) is a pair as in the problem. | No, a part of it | Nothing beyond Mathlib | [page](CrownGraphPairs/README.md), [Lean](CrownGraphPairs/Main.lean) |
| If F is solid and not balanced complete multipartite, some two to four copies of F glued along one edge can be avoided in Ramsey graphs of F. | No, a part of it | Nothing beyond Mathlib | [page](CellRamsey/README.md), [Lean](CellRamsey/Main.lean) |
| A graph made of dense blocks glued along edges occurs in all Ramsey graphs of F for some number of colours exactly when it fits in finitely many patterns. | No, a part of it | Nothing beyond Mathlib | [page](DressedCopies/README.md), [Lean](DressedCopies/Main.lean) |
| For s ≥ 4 and large n, an exact rule says when K_{s,s} with copies of F_n = K_{n,n} minus a perfect matching glued on its edges in S forms a pair with F_n. | No, a part of it | Nothing beyond Mathlib | [page](PastedCrowns/README.md), [Lean](PastedCrowns/Main.lean) |
| For a bipartite graph F made of chained copies of K_{4,4}, all copies of F glued at single vertices are unavoidable iff a condition on orbits holds. | No, a part of it | Nothing beyond Mathlib | [page](VertexForests/README.md), [Lean](VertexForests/Main.lean) |
| If R colours force a one-coloured K_{n,n} minus a perfect matching in H, and no two copies share just an edge, then χ(H) is at least doubly exponential in R. | No. It is about a related question and decides no part of the problem | [OpenAI (2026)](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), not in a journal | [page](DoubleExponentialChromaticBound/README.md), [Lean](DoubleExponentialChromaticBound/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked the problem as open on 21 December 2026. Erdős and Hajnal first conjectured that no such pair exists, but the 4-cycle as G₁ with the 6-cycle as G₂ is one. Infinitely many pairs are known, and there is no description of all of them.
