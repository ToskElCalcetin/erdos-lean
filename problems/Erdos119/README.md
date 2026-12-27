# Erdős problem 119

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/119)

## The question

Let z_1, z_2, … be an infinite sequence of points on the unit circle, and let M_n be the maximum, for z on the circle, of |(z − z_1)(z − z_2)⋯(z − z_n)|. Is M_n unbounded? Is there c > 0 such that M_n > n^c for infinitely many n? Is there c > 0 such that M_1 + ⋯ + M_n > n^(1+c) for all large n?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| For any sequence of points on the unit circle and 0 < c < 1/2, the n with M_n > n^c have lower density at least 1 − 2c, with a count in every long window. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](MostIndices/README.md), [Lean](MostIndices/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The three questions are answered, all with yes. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean) credits Wagner, Beck, and GPT 5.6 and Korsky. [Schubr](https://zenodo.org/records/25640094) leaves open whether some sequence has M_n at most a constant times √n for all n.
