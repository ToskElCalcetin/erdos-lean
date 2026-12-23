# Erdős problem 580

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/580)

## The question

Let G be a graph with n vertices in which at least n/2 vertices have at least n/2 neighbours. Must G contain every tree with at most n/2 vertices?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| If n ≥ Ca, any 2a − 1 vertices of degree at least ⌊n/2⌋ − 1 force every tree on at most n/2 vertices with a colour class of size a, and 2a − 2 are not enough. | No, a part of it | Nothing beyond Mathlib | [page](SmallColourClass/README.md), [Lean](SmallColourClass/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The problem for all n. The answer is yes for every large enough n, by a theorem of Zhao (2011), and for small n only some cases are known.
