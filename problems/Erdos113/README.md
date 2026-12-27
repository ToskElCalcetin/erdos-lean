# Erdős problem 113

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/113)

## The question

For a graph G, let ex(n;G) be the largest number of edges of a graph on n vertices that does not contain G as a subgraph. A graph is 2-degenerate if it has no induced subgraph in which every vertex has degree at least 3. Is it true that, for every bipartite graph G, ex(n;G) is at most a constant times n^(3/2) if and only if G is 2-degenerate?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A chordal bipartite graph G on v vertices has ex(n;G) = O(n^(3/2)) exactly when it is 2-degenerate, and then ex(n;G) ≤ √v·n^(3/2) for all n. | No. It is about a related question and decides no part of the problem | [Brown (1966)](https://arxiv.org/abs/1306.5167) | [page](ChordalBipartite/README.md), [Lean](ChordalBipartite/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Nothing is open in the question as stated. The answer is no in both directions. [Janzer](https://arxiv.org/abs/2109.06110) found, for every ε > 0, a 3-regular bipartite graph H with ex(n;H) = O(n^(4/3+ε)). [OpenAI](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) (August 2026, Chapter 10) found a 2-degenerate bipartite graph H and constants c, ε > 0 with ex(n;H) ≥ c·n^(3/2+ε) for all large n.
