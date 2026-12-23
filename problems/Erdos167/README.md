# Erdős problem 167

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/167)

## The question

Let G be a graph in which at most k triangles can be chosen so that no two share an edge. Can G always be made free of triangles by removing at most 2k edges? The question is due to Tuza.

## What is proved here

Each result proves a part of the problem. None of them answers the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| One constant c > 0 gives τ(G) ≤ 2ν(G) − c(ν(G) − κ(G)) whenever χ(G) ≤ 4, given a theorem from a PhD thesis. | No, a part of it | [Szestopalow, Matchings and Covers in Hypergraphs, PhD thesis, University of Waterloo (2016)](https://uwspace.uwaterloo.ca/handle/10012/10497), not in a journal | [page](FourColorableStability/README.md), [Lean](FourColorableStability/Main.lean) |
| One constant c > 0 gives τ_w ≤ 2ν_w − c(ν_w − κ_w) for every weighted graph with χ ≤ 4, from a theorem about 3-partite hypergraphs. | No, a part of it | Nothing beyond Mathlib | [page](WeightedFourColorableStability/README.md), [Lean](WeightedFourColorableStability/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open for graphs in general. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked it on 21 December 2026 as falsifiable, which means that it is open and that one finite graph could refute it. For graphs that can be coloured with four colours the answer is known to be yes.
