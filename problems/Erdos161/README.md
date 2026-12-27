# Erdős problem 161

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/161)

## The question

Let F^(t)(n, α) be the least m for which the sets of t points among n points have a 2-colouring where every set of at least m points contains at least a fraction α of its t-sets in each colour. For fixed t, when α grows from 0 to 1/2, does F^(t)(n, α) change continuously or are there jumps? Is there only one jump?

## What is proved here

This result proves a part of the problem. It does not answer the whole question.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Almost monochromatic sets of triples have a constant that is a single exponential in 1/ε, and this is the right dependence for 4 or more colours. | No, a part of it | Nothing beyond Mathlib | [page](AlmostMonochromatic/README.md), [Lean](AlmostMonochromatic/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

[The page of the problem](https://erdosproblemaday.com/problem/161) listed it as open on 27 December 2026. For t ≥ 4 the only jump is at α = 0, by Mubayi. For t = 3 it is not known if there is a jump at α = 0.
