# Erdős problem 1178

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/1178)

## The question

Let r and e be whole numbers, both at least 3. Is (r − 2)e + 3 the smallest d such that every family of sets of r points, taken from n points, in which no e sets lie inside d points has only o(n²) sets? Here o(n²) means that the number of sets divided by n² tends to 0 as n grows. This is a conjecture of Brown, Erdős and Sós.

## What is proved here

3 results are about related questions and decide no part of the problem. None of them answers the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Sets of r points on n points with no k on (r − 2)k + 3 points number at most ((k − 3)(3r − 5)/(2r²(r − 1)²(r − 2)) + o(1))n², for r ≥ 3 and k ≥ 4. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](FixedSizeDensity/README.md), [Lean](FixedSizeDensity/Main.lean) |
| For r, k ≥ 3, a family of r-point sets on n points with no k sets on (r − 2)k + 3 points has at most (2r + 2)/(r²(2r² − 2r − 3)) n² + (10k²/r)n sets. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](UniformDensityAllHypergraphs/README.md), [Lean](UniformDensityAllHypergraphs/Main.lean) |
| For k ≥ 7, a linear triple system on n points with no k triples on k + 3 points has at most (8k − 30)/(9(9k − 31)) n² + 7kn triples. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](UniformDensityThreshold/README.md), [Lean](UniformDensityThreshold/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The conjecture is open. For sets of three points it is known for e = 3, by a theorem of Ruzsa and Szemerédi, and it is open already for e = 4.
