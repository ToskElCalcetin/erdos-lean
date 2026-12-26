# Erdős problem 837

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/837)

## The question

Take hypergraphs in which every edge has k vertices, and call density the fraction of the sets of k vertices that are edges. The set A_k has the numbers α in [0, 1] with two properties. First, there is a number β > α such that every sequence of such hypergraphs whose densities stay above α in the limit has subgraphs, with more and more vertices, whose densities stay above β in the limit. Second, this can fail if the densities of the sequence are only asked to be at least α in the limit. What is A_3?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| If a hypergraph may have edges of several sizes, the largest being k ≥ 3, every density from 1 up to the maximum is a non-jump, and below 1 only size k matters. | No. It is about a related question and decides no part of the problem | [Li and Liu (2026)](https://arxiv.org/abs/2610.07049v2), not in a journal | [page](MixedJumps/README.md), [Lean](MixedJumps/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. [The public list of Erdős problems](https://github.com/teorth/erdosproblems) marked the problem as open on 21 December 2026. A [preprint of Li and Liu](https://arxiv.org/abs/2610.07049) says that for every k ≥ 4 the jumps below 1 are exactly the numbers below k!/k^k, and that for k = 3 every number from 5/16 up to 1 is a non-jump. For k = 3 the numbers between 2/9 and 5/16 are not all decided.
