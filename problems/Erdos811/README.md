# Erdős problem 811

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/811)

## The question

Let n leave remainder 1 when divided by m. A colouring of the edges of the complete graph on n vertices with m colours is balanced if every vertex sees the same number of edges of each colour. For which graphs G, with m edges, does every balanced colouring with m colours of every large enough complete graph of this kind contain a copy of G whose edges all have different colours?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A long cycle with all colours different appears in every balanced colouring that has at least three more colours than the cycle has edges. | No, a part of it | Nothing beyond Mathlib | [page](LongCycle/README.md), [Lean](LongCycle/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The classification of all graphs is open. According to the repository of [6l5uar](https://github.com/6l5uar/erdos-811), every graph with at most 5 edges has the property, and no complete graph with 4 or more vertices has it, which it credits to Kitamura.
