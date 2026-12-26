# Erdős problem 902

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/902)

## The question

In a tournament every two players play once and there are no draws. How many players does a tournament need so that for every n players there is another player who beats all of them? Let f(n) be the smallest such number of players. The question is to estimate f(n).

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| If any n ≥ 3 of the N ≥ n vertices of a tournament have at least K ≥ 1 common dominators, then N ≤ (16(N − 2^n(K + 1) + 8))³. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](TripleExcess/README.md), [Lean](TripleExcess/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The size of f(n). The known lower bound is a constant times n·2^n, and the known upper bound is a constant times n²·2^n, so they differ by a factor of n. The first unknown value is f(4).
