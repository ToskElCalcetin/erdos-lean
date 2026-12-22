# Erdős problem 1017

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/1017)

## The question

Let f(n, k) be the smallest number such that the edges of every graph with n vertices and k edges can be split into at most f(n, k) complete graphs, with no edge in two of them. Estimate f(n, k) for k > n²/4.

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For large n and n²/4 ≤ k ≤ (1/4 + c)n², the number f(n, k) is between an explicit maximum W(n, k) and W(n, k) + C. | No, a part of it | [Peter Keevash, Counting designs (2018)](https://arxiv.org/abs/1504.02909), [D. K. Ray-Chaudhuri and R. M. Wilson, Solution of Kirkman's schoolgirl problem (1971)](https://doi.org/10.1090/pspum/019/9959) | [page](CliquePartitionUpToConstant/README.md), [Lean](CliquePartitionUpToConstant/Main.lean) |

## What is still open

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/1017.lean) marks the question as solved by the formula of Plasma AI, which gives f(n, k) up to an error smaller than n². As far as we could find, the exact value of f(n, k) is open, and so is an estimate with a bounded error for larger k. The result here gives a bounded error only for k from n²/4 to (1/4 + c)n², with a small c that is not explicit.
