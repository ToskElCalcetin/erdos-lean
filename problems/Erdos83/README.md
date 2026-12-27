# Erdős problem 83

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/83)

## The question

Take a family of subsets of {1, …, 4n}, each with 2n elements, such that any two of them share at least 2 elements. Is it true that the family has at most (C(4n, 2n) − C(2n, n)²)/2 members, where C(a, b) is the binomial coefficient?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Among sets of size at most k, the last Frankl family is not a largest t-intersecting family for k up to (n+t)/2 + c√(n log n), c < 1/2. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](TruncatedThreshold/README.md), [Lean](TruncatedThreshold/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Nothing is open in the question. Erdős, Ko and Rado conjectured the bound, and Ahlswede and Khachatrian proved it in 1997, as a case of their complete intersection theorem.
