# Erdős problem 766

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/766)

## The question

Let ex(n; G) be the largest number of edges of a graph with n vertices that contains no copy of G as a subgraph, induced or not. Let f(n; k, l) be the smallest value of ex(n; G) over all graphs G with k vertices and l edges. Give good estimates of f(n; k, l) for k < l ≤ k²/4. For fixed k and large n, is f(n; k, l) strictly increasing in l?

## What is proved here

3 results prove a part of the problem, and 1 result is about a related question and decides no part of the problem. None of them answers the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| There is a constant C such that f(n; 7, 10) ≤ (√3/2) n^(3/2) + C n for every n. | No, a part of it | Nothing beyond Mathlib | [page](SevenTenUpperBound/README.md), [Lean](SevenTenUpperBound/Main.lean) |
| There is a constant C such that f(n; 6, 7) ≤ n^(3/2)/√3 + C n^(11/8) for every n. | No, a part of it | Nothing beyond Mathlib | [page](SixSevenUpperBound/README.md), [Lean](SixSevenUpperBound/Main.lean) |
| For large n, f(n; 8, 10) < f(n; 8, 11) < f(n; 8, 12), and f(n; 8, 11) is (1/√2 + o(1)) n^(3/2). | No, a part of it | [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), [Brown (1966) and Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), [our submission sydgyu (2026)](https://erdosproblemaday.com/submission/sydgyu), not in a journal | [page](EightVertices/README.md), [Lean](EightVertices/Main.lean) |
| If H is bipartite, has a 4-cycle and has degrees at most 2 on one side, then ex(n; H) is (√(m−1)/2 + o(1)) n^(3/2) for an explicit m. | No. It is about a related question and decides no part of the problem | [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167) | [page](DegreeTwo/README.md), [Lean](DegreeTwo/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Both questions are open. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked the problem as open on 21 December 2026. A paper of Erdős from 1964, cited as [Er64c] on the page of the problem, also asks this for another function, the least number of edges that forces some graph with k vertices and l edges.
