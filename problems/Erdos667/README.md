# Erdős problem 667

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/667)

## The question

Fix whole numbers p and q, both at least 1. Let H(n) be the largest m such that every graph on n points, in which any p points have at least q edges among them, contains a complete graph on m points. Let c(p, q) be the lower limit of log H(n) / log n as n grows. Is c(p, q) strictly increasing in q for q from 1 to C(p − 1, 2) + 1? The question is due to Erdős, Faudree, Rousseau and Schelp.

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Near the top of the range of q, the clique exponent c(p, q) rises somewhere in every window of length ⌈3 log₂ p⌉ + 2. | No, a part of it | Nothing beyond Mathlib | [page](LogarithmicWindow/README.md), [Lean](LogarithmicWindow/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. It is known that c(p, q) never goes down as q grows, and that it rises at some steps.
