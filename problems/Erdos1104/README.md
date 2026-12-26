# Erdős problem 1104

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/1104)

## The question

Let f(n) be the largest chromatic number of a triangle-free graph on n vertices. How does f(n) grow?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Triangle-free graphs with n vertices and minimum degree d below n/3 can need on the order of (n/d) · log n / log(n/d) colors. | No. It is about a related question and decides no part of the problem | [Lovász (1978)](https://arxiv.org/abs/1007.1670), [Kim (1995)](https://arxiv.org/abs/2107.12288) | [page](MinimumDegree/README.md), [Lean](MinimumDegree/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The question is open. It is known that f(n) lies between (1 − o(1))√(n/log n), by Hefty, Horn, King and Pfender, and (2 + o(1))√(n/log n), by Davies and Illingworth. The constant is not known.
