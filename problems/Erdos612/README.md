# Erdős problem 612

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/612)

## The question

Let G be a connected graph with n vertices, minimum degree d and diameter D. If G contains no K₂ᵣ and (r − 1)(3r + 2) divides d, is D ≤ (2(r − 1)(3r + 2)/(2r² − 1))·n/d + O(1)? If G contains no K₂ᵣ₊₁ and 3r − 1 divides d, is D ≤ ((3r − 1)/r)·n/d + O(1)?

## What is proved here

1 result proves a part of the problem, and 1 result is about a related question and decides no part of the problem. None of them answers the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| A connected K₄-free graph with minimum degree at least δ = 4p + 2, p ≥ 5, has diameter below (7p + 17)n/(12p² + 36p + 16) + 7. | No, a part of it | Nothing beyond Mathlib | [page](DiameterUpperBoundTwoModFour/README.md), [Lean](DiameterUpperBoundTwoModFour/Main.lean) |
| A connected graph with n vertices, minimum degree at least d and no K_{k+1} has diameter at most (3 − 3/(2k))·n/d + 4, for every k ≥ 2. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](DiameterCliqueFree/README.md), [Lean](DiameterCliqueFree/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

[Czabarka, Singgih and Székely](https://arxiv.org/abs/2009.02611) disproved the first bound for every r ≥ 2 and large d. The article where Erdős, Pach, Pollack and Tuza posed the problem in 1989 has the second bound for r = 1, according to [the page of the problem](https://www.erdosproblems.com/612). [A repository of KitaKen1](https://github.com/KitaKen1/erdos-612-lean) announces proofs in Lean that the second bound is true for r = 2 and false for r = 3, and [Chen and Chen](https://arxiv.org/abs/2609.03346) announce that it is false for every r ≥ 4. The best factor of n/d is not known in general.
