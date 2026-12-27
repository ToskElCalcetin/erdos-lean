# Erdős problem 713

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/713)

## The question

Write ex(n;H) for the largest number of edges of a graph with n vertices that does not contain the graph H. Is it true that for every bipartite graph H with at least two edges there are numbers c > 0 and α with 1 ≤ α < 2 such that ex(n;H) divided by c·n^α tends to 1 when n grows?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Hanging copies of K_{2,t} on every vertex of a K_{2,t} multiplies its Turán constant by 4√6/9. | No, a part of it | [Füredi (1996)](https://arxiv.org/abs/1306.5167) | [page](HangingCopies/README.md), [Lean](HangingCopies/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

[The page of the problem](https://erdosproblemaday.com/problem/713) listed it as open on 27 December 2026. A [preprint of Kang, Wang and Zhao](https://arxiv.org/abs/2612.24129) of December 2026 announces that the answer is no, with infinitely many graphs H for which ex(n;H)/n^(3/2) has no limit. We did not check its proof.
