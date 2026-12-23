# Erdős problem 917

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/917)

## The question

Let k ≥ 4, and let f(k, n) be the largest number of edges of a graph with n vertices that has chromatic number k and whose chromatic number drops when any edge is removed. Is f(k, n) at least a constant times n², with a positive constant that depends on k? Is f(6, n) ~ n²/4?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For large n a 4-critical graph has fewer edges than some 5-critical graph with as many vertices, with explicit constants for 4 and 5 colours. | No, a part of it | Nothing beyond Mathlib | [page](FourBelowFive/README.md), [Lean](FourBelowFive/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Toft answered the first question in 1970, with yes. Whether f(6, n) ~ n²/4 is open, as far as we could find on 23 December 2026.
