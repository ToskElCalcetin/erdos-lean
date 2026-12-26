# Erdős problem 128

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/128)

## The question

Let G be a graph with n vertices such that every set of at least n/2 vertices, rounded down, contains more than n²/50 edges. Must G contain a triangle?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A graph on n vertices without triangles or pentagons has a half with at most n²/85 edges, and at most n²/98 if some vertex has degree at least 2n/7. | No, a part of it | Nothing beyond Mathlib | [page](OddGirthSeven/README.md), [Lean](OddGirthSeven/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. The best published bound that we opened is that of [Razborov](https://arxiv.org/abs/2104.09406), who proved that every triangle-free graph has a half with at most 27n²/1024 edges. The conjecture asks for n²/50.
