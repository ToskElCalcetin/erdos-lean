# Erdős problem 1092

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/1092)

## The question

An edge budget g is admissible for r if every finite graph G in which each subgraph with n vertices can be coloured with r colours after deleting at most g(n) edges has chromatic number at most r + 1. Let f_r be the maximal admissible budget. Does f_r(n) grow at least linearly in n, for r = 2 and for every r ≥ 2?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For r ≥ 3 the nondecreasing edge budgets that force chromatic number at most r + 1 are found exactly, and all of them are at most 2. | No, a part of it | Nothing beyond Mathlib | [page](ConstantBudgets/README.md), [Lean](ConstantBudgets/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

Nothing in the question as asked. The answer is no, by Rödl in 1982, who showed that f_r(n) = o(n) for every fixed r ≥ 2.
