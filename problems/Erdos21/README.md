# Erdős problem 21

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/21)

## The question

Let f(n) be the least number of members of a family of sets with n points each, such that every two members share a point and no set of at most n − 1 points meets all of them. Is f(n) at most a constant times n?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For every r ≥ 4, the r-sets of 2r − 2 points are not the only 2-intersecting family of r-sets with cover number r − 1. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](TwoIntersectingCovers/README.md), [Lean](TwoIntersectingCovers/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is solved. Kahn proved in 1994 that f(n) is at most a constant times n. The best constant is not known. Erdős and Lovász proved that f(n) ≥ 8n/3 − 3, and [Sivashankar](https://arxiv.org/abs/2606.24878) improved it to 3n − 4, and to about 3.053n for large n.
