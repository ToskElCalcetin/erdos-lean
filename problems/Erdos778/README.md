# Erdős problem 778

[All results](../../README.md), [the problem on erdosproblemaday.com](https://erdosproblemaday.com/problem/778)

## The question

Alice and Bob colour the edges of a complete graph with n vertices in turns, Alice in red and Bob in blue, until every edge has a colour. Alice starts. There are three questions of Erdős. First, each player colours one edge per turn, and Alice wins if the largest red clique is larger than the largest blue clique. Does Bob win for every n ≥ 3? Second, Bob colours two edges per turn, and he wins if the largest blue clique is larger than the largest red clique. Does Bob win for every n > 3? Third, each player colours one edge per turn, and Alice wins if the largest degree in the red graph is larger than the largest degree in the blue graph. Who wins?

## What is proved here

This result is about a related question. It decides no part of the problem.

| What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|
| Every finite graph G with ω(G) ≥ 2 is an induced subgraph of a finite graph H with ω(H) = ω(G) + 3 on which Alice wins the clique game. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](CliqueGameLargeCliqueNumber/README.md), [Lean](CliqueGameLargeCliqueNumber/Main.lean) |

The page of each result lists what it does not prove.

## What is still open

The first and the third question are open. For the first one, [Malekshahian and Spiro](https://arxiv.org/abs/2410.18304) proved that Bob wins for a set of n of density at least 3/4, and [Cambie and Provoost](https://arxiv.org/abs/2505.03497) checked by computer that he wins for n from 3 to 8. For the second one, [a text of wamlart](https://erdosproblemaday.com/submission/phfv2e) proves in Lean that Bob wins for every n > 3. The site Erdős Problem a Day, where it was sent, marked it as verified. Ten of its finite checks rest on the Lean compiler and not only on the kernel, and that site recomputed them with its own program. We did not check it ourselves. For the third one, Malekshahian and Spiro proved that Bob wins for a set of n of density at least 2/3.
