# Lean proofs for Erdős problems

These are the Lean 4 proofs of results that ToskElCalcetin sends to [erdosproblemaday.com](https://erdosproblemaday.com). Each result has its own folder, with the proof and a page that says what it proves, how much of the problem it covers and what it takes for granted.

Now there are 59 results on 42 problems. 27 cover a part of a problem, 3 answer a whole problem, and 29 are about related questions and decide no part of their problems.

## Before you trust this

- Claude, an AI model made by Anthropic, found and wrote the proofs. It also wrote the statements in Lean and these pages.
- Lean checked every proof. No person has reviewed them.
- Before a result is sent, another instance of the same model reads its text and compares it with the statement in Lean. That is not an independent review.
- Lean checks that a proof follows from its definitions and its assumptions. It does not check that a statement in Lean means what the page says in words. The page of each result has the statement and explains the definitions, so you can compare them.
- A theorem by someone else is cited where it is used, and it is not listed as ours.
- 29 of our submissions have no Lean proof here.

ToskElCalcetin is the name that signs the submissions. In these pages, "we" means Claude and the person who owns this account.

## Results

| Problem | What is proved | Solves the problem? | What it takes for granted | Read it |
|---|---|---|---|---|
| [62](problems/Erdos62/README.md), subgraphs common to ℵ₁-chromatic graphs | One graph with chromatic number ℵ₁ omits, for every g, a 3-chromatic bipartite graph plus one edge, of girth at least g and bounded degree. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos62/BipartitePlusEdge/README.md), [Lean](problems/Erdos62/BipartitePlusEdge/Main.lean) |
| [65](problems/Erdos65/README.md), cycle lengths | For fixed α > 1, graphs with at least α\|V\| edges and girth g have a sum of reciprocals of cycle lengths that grows linearly in g. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos65/LargeGirth/README.md), [Lean](problems/Erdos65/LargeGirth/Main.lean) |
| [86](problems/Erdos86/README.md), 4-cycles in the cube | Exact size of the largest color class in a 2-coloring of the cube Q_n with no one-colored 4-cycle, for long runs of dimensions n. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos86/ExactRuns/README.md), [Lean](problems/Erdos86/ExactRuns/Main.lean) |
| [103](problems/Erdos103/README.md), Distances in the plane | For n ≥ 10^16, n points in the plane at pairwise distance at least 1 have diameter at least √(2√3·n/π) − √3/2 + 1/100. | No. It is about a related question and decides no part of the problem | [Cheng, Dey and Shewchuk (2013)](https://www.cs.purdue.edu/homes/tamaldey/book/Delmesh/chapter2-old.pdf), [Barbier (1860), as stated by González Merino (2023)](https://arxiv.org/abs/2309.07772), [Osserman (1978)](https://sites.math.washington.edu/~toro/Courses/20-21/MSF/osserman.pdf) | [page](problems/Erdos103/DiameterLowerBound/README.md), [Lean](problems/Erdos103/DiameterLowerBound/Main.lean) |
| [112](problems/Erdos112/README.md), directed Ramsey numbers | Every digraph with (4/5)(n-1)² + (36/5)(n-1) + 1 vertices has n independent vertices or a transitive triangle, so k(n,3) is at most that. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos112/FourFifthsUpperBound/README.md), [Lean](problems/Erdos112/FourFifthsUpperBound/Main.lean) |
| [128](problems/Erdos128/README.md), sparse halves | A graph on n vertices without triangles or pentagons has a half with at most n²/85 edges, and at most n²/98 if some vertex has degree at least 2n/7. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos128/OddGirthSeven/README.md), [Lean](problems/Erdos128/OddGirthSeven/Main.lean) |
| [151](problems/Erdos151/README.md), clique transversals | In every claw-free graph with n vertices, some set of at most 3n/5 vertices meets every maximal clique with at least two vertices, and 3n/5 is sharp. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos151/ClawFreeGraphs/README.md), [Lean](problems/Erdos151/ClawFreeGraphs/Main.lean) |
| [165](problems/Erdos165/README.md), Ramsey numbers R(3, k) | In a graph with no K_r, the largest independent set exceeds the mean size of a random one by a factor 1 + 1/r, if it is large enough or the degrees are small. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos165/CliqueFreeAverage/README.md), [Lean](problems/Erdos165/CliqueFreeAverage/Main.lean) |
| [167](problems/Erdos167/README.md), triangles in graphs | One constant c > 0 gives τ(G) ≤ 2ν(G) − c(ν(G) − κ(G)) whenever χ(G) ≤ 4, given a theorem from a PhD thesis. | No, a part of it | [Szestopalow, Matchings and Covers in Hypergraphs, PhD thesis, University of Waterloo (2016)](https://uwspace.uwaterloo.ca/handle/10012/10497), not in a journal | [page](problems/Erdos167/FourColorableStability/README.md), [Lean](problems/Erdos167/FourColorableStability/Main.lean) |
| [167](problems/Erdos167/README.md), triangles in graphs | One constant c > 0 gives τ_w ≤ 2ν_w − c(ν_w − κ_w) for every weighted graph with χ ≤ 4, from a theorem about 3-partite hypergraphs. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos167/WeightedFourColorableStability/README.md), [Lean](problems/Erdos167/WeightedFourColorableStability/Main.lean) |
| [195](problems/Erdos195/README.md), progressions in permutations | All integers can be listed, with no first and no last term, so that no four terms in arithmetic progression appear in order. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos195/DoublyInfinite/README.md), [Lean](problems/Erdos195/DoublyInfinite/Main.lean) |
| [274](problems/Erdos274/README.md), partitions of groups into cosets | In an exact cover of a finite abelian group by cosets the largest index can occur only once, so a conjecture of Zhi-Wei Sun from 2004 is false. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos274/LargestIndexOnce/README.md), [Lean](problems/Erdos274/LargestIndexOnce/Main.lean) |
| [426](problems/Erdos426/README.md), unique subgraphs | For every k ≥ 3, no k-uniform hypergraph has more than a proportion 1/e + o(1) of all k-uniform hypergraphs as unique subhypergraphs. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos426/HypergraphUpperBound/README.md), [Lean](problems/Erdos426/HypergraphUpperBound/Main.lean) |
| [558](problems/Erdos558/README.md), complete bipartite Ramsey numbers | For odd t and even k ≥ tj² + 2j + 1 with j ≥ 1, the k-colour Ramsey number of K_{2,t+1} is at most tk² + k + 1 − j. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos558/EvenColours/README.md), [Lean](problems/Erdos558/EvenColours/Main.lean) |
| [567](problems/Erdos567/README.md), Ramsey numbers of graphs | If F has m edges, no isolated vertices, and e edges left after deleting s vertices and an independent set, then r(H₅, F) ≤ C(m + s^{5/2} + e^{5/4}). | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos567/FewEdgesOutside/README.md), [Lean](problems/Erdos567/FewEdgesOutside/Main.lean) |
| [579](problems/Erdos579/README.md), Ramsey-Turán theory | The statement of Erdős Problem 579 is false, because dense graphs without K_{2,2,2} can have only small independent sets. | **Yes** | Nothing beyond Mathlib | [page](problems/Erdos579/OctahedronFree/README.md), [Lean](problems/Erdos579/OctahedronFree/Main.lean) |
| [580](problems/Erdos580/README.md), Trees in dense graphs | If n ≥ Ca, any 2a − 1 vertices of degree at least ⌊n/2⌋ − 1 force every tree on at most n/2 vertices with a colour class of size a, and 2a − 2 are not enough. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos580/SmallColourClass/README.md), [Lean](problems/Erdos580/SmallColourClass/Main.lean) |
| [583](problems/Erdos583/README.md), path decompositions | A large graph with few low-degree vertices, compared with its minimum degree, splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Peng and Wu (2026)](https://zenodo.org/records/25027084), not in a journal | [page](problems/Erdos583/FewLowDegreeVertices/README.md), [Lean](problems/Erdos583/FewLowDegreeVertices/Main.lean) |
| [583](problems/Erdos583/README.md), path decompositions | A graph with at least C(n log n)^(2/3) vertices joined to all the others splits into at most ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos583/SublinearUniversalVertices/README.md), [Lean](problems/Erdos583/SublinearUniversalVertices/Main.lean) |
| [583](problems/Erdos583/README.md), path decompositions | Every large graph that is dense across all its cuts splits into ⌊n/2⌋ paths exactly when it has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219) | [page](problems/Erdos583/CutDense/README.md), [Lean](problems/Erdos583/CutDense/Main.lean), [proof in words](problems/Erdos583/CutDense/Proof.md) |
| [583](problems/Erdos583/README.md), path decompositions | If a vertex is joined to all others and n ≥ 449(D + 1), the graph splits into exactly ⌊n/2⌋ paths, where D is the maximum degree of the rest. | No, a part of it | [Lovász (1968)](https://arxiv.org/abs/2510.12806) | [page](problems/Erdos583/DominatingVertex/README.md), [Lean](problems/Erdos583/DominatingVertex/Main.lean) |
| [583](problems/Erdos583/README.md), path decompositions | If every vertex has (1/2 + δ)\|A\| neighbours in a set A with \|A\| ≥ C(n log n)^(5/6), then p(G) ≤ ⌊n/2⌋ exactly when G has at most ⌊n/2⌋(n − 1) edges. | No, a part of it | [Kühn and Osthus (2013)](https://arxiv.org/abs/1202.6219) | [page](problems/Erdos583/SmallDenseSet/README.md), [Lean](problems/Erdos583/SmallDenseSet/Main.lean) |
| [596](problems/Erdos596/README.md), Ramsey pairs of graphs | If F is K_{n,n} minus a perfect matching, n ≥ 4, and G₁ is bipartite and contains two copies of F glued along an edge, then (G₁, F) is a pair as in the problem. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos596/CrownGraphPairs/README.md), [Lean](problems/Erdos596/CrownGraphPairs/Main.lean) |
| [596](problems/Erdos596/README.md), Ramsey pairs of graphs | If F is solid and not balanced complete multipartite, some two to four copies of F glued along one edge can be avoided in Ramsey graphs of F. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos596/CellRamsey/README.md), [Lean](problems/Erdos596/CellRamsey/Main.lean) |
| [596](problems/Erdos596/README.md), Ramsey pairs of graphs | A graph made of dense blocks glued along edges occurs in all Ramsey graphs of F for some number of colours exactly when it fits in finitely many patterns. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos596/DressedCopies/README.md), [Lean](problems/Erdos596/DressedCopies/Main.lean) |
| [596](problems/Erdos596/README.md), Ramsey pairs of graphs | For s ≥ 4 and large n, an exact rule says when K_{s,s} with copies of F_n = K_{n,n} minus a perfect matching glued on its edges in S forms a pair with F_n. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos596/PastedCrowns/README.md), [Lean](problems/Erdos596/PastedCrowns/Main.lean) |
| [596](problems/Erdos596/README.md), Ramsey pairs of graphs | For a bipartite graph F made of chained copies of K_{4,4}, all copies of F glued at single vertices are unavoidable iff a condition on orbits holds. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos596/VertexForests/README.md), [Lean](problems/Erdos596/VertexForests/Main.lean) |
| [596](problems/Erdos596/README.md), Ramsey pairs of graphs | If R colours force a one-coloured K_{n,n} minus a perfect matching in H, and no two copies share just an edge, then χ(H) is at least doubly exponential in R. | No. It is about a related question and decides no part of the problem | [OpenAI (2026)](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), not in a journal | [page](problems/Erdos596/DoubleExponentialChromaticBound/README.md), [Lean](problems/Erdos596/DoubleExponentialChromaticBound/Main.lean) |
| [612](problems/Erdos612/README.md), diameter of clique-free graphs | A connected K₄-free graph with minimum degree at least δ = 4p + 2, p ≥ 5, has diameter below (7p + 17)n/(12p² + 36p + 16) + 7. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos612/DiameterUpperBoundTwoModFour/README.md), [Lean](problems/Erdos612/DiameterUpperBoundTwoModFour/Main.lean) |
| [612](problems/Erdos612/README.md), diameter of clique-free graphs | A connected graph with n vertices, minimum degree at least d and no K_{k+1} has diameter at most (3 − 3/(2k))·n/d + 4, for every k ≥ 2. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos612/DiameterCliqueFree/README.md), [Lean](problems/Erdos612/DiameterCliqueFree/Main.lean) |
| [619](problems/Erdos619/README.md), diameter of triangle-free graphs | A connected triangle-free graph with n vertices and k ≥ 2 colors can be made of diameter at most 4, still triangle-free, by adding fewer than (1 − 1/k)n edges. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos619/DiameterFour/README.md), [Lean](problems/Erdos619/DiameterFour/Main.lean) |
| [667](problems/Erdos667/README.md), cliques in dense graphs | Near the top of the range of q, the clique exponent c(p, q) rises somewhere in every window of length ⌈3 log₂ p⌉ + 2. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos667/LogarithmicWindow/README.md), [Lean](problems/Erdos667/LogarithmicWindow/Main.lean) |
| [743](problems/Erdos743/README.md), packing trees | A graph of chromatic number at least k with no clique above (2 − 2/√3)k contains edge-disjoint copies of any trees T_2, …, T_k, where T_i has i vertices. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos743/SmallClique/README.md), [Lean](problems/Erdos743/SmallClique/Main.lean) |
| [753](problems/Erdos753/README.md), list colouring | The least sum of the list chromatic numbers of a graph with n vertices and of its complement is between 2√n and 512√n. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos753/ExactOrder/README.md), [Lean](problems/Erdos753/ExactOrder/Main.lean) |
| [760](problems/Erdos760/README.md), cochromatic number | Every graph with chromatic number m has a subgraph with cochromatic number at least m/(2 log₂ m + 6√(log₂ m) + 16). | **Yes** | Nothing beyond Mathlib | [page](problems/Erdos760/CochromaticHalf/README.md), [Lean](problems/Erdos760/CochromaticHalf/Main.lean) |
| [762](problems/Erdos762/README.md), cochromatic number | For every k ≥ 4 there are arbitrarily large graphs with clique number 4, cochromatic number k and chromatic number k + 3. | **Yes** | Nothing beyond Mathlib | [page](problems/Erdos762/CochromaticGap/README.md), [Lean](problems/Erdos762/CochromaticGap/Main.lean) |
| [766](problems/Erdos766/README.md), extremal graph theory | There is a constant C such that f(n; 7, 10) ≤ (√3/2) n^(3/2) + C n for every n. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos766/SevenTenUpperBound/README.md), [Lean](problems/Erdos766/SevenTenUpperBound/Main.lean) |
| [766](problems/Erdos766/README.md), extremal graph theory | There is a constant C such that f(n; 6, 7) ≤ n^(3/2)/√3 + C n^(11/8) for every n. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos766/SixSevenUpperBound/README.md), [Lean](problems/Erdos766/SixSevenUpperBound/Main.lean) |
| [766](problems/Erdos766/README.md), extremal graph theory | For large n, f(n; 8, 10) < f(n; 8, 11) < f(n; 8, 12), and f(n; 8, 11) is (1/√2 + o(1)) n^(3/2). | No, a part of it | [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), [Brown (1966) and Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), [our submission sydgyu (2026)](https://erdosproblemaday.com/submission/sydgyu), not in a journal | [page](problems/Erdos766/EightVertices/README.md), [Lean](problems/Erdos766/EightVertices/Main.lean) |
| [766](problems/Erdos766/README.md), extremal graph theory | If H is bipartite, has a 4-cycle and has degrees at most 2 on one side, then ex(n; H) is (√(m−1)/2 + o(1)) n^(3/2) for an explicit m. | No. It is about a related question and decides no part of the problem | [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167) | [page](problems/Erdos766/DegreeTwo/README.md), [Lean](problems/Erdos766/DegreeTwo/Main.lean) |
| [778](problems/Erdos778/README.md), clique-building games | Every finite graph G with ω(G) ≥ 2 is an induced subgraph of a finite graph H with ω(H) = ω(G) + 3 on which Alice wins the clique game. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos778/CliqueGameLargeCliqueNumber/README.md), [Lean](problems/Erdos778/CliqueGameLargeCliqueNumber/Main.lean) |
| [811](problems/Erdos811/README.md), rainbow subgraphs in balanced colourings | A long cycle with all colours different appears in every balanced colouring that has at least three more colours than the cycle has edges. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos811/LongCycle/README.md), [Lean](problems/Erdos811/LongCycle/Main.lean) |
| [837](problems/Erdos837/README.md), hypergraph jumps | If a hypergraph may have edges of several sizes, the largest being k ≥ 3, every density from 1 up to the maximum is a non-jump, and below 1 only size k matters. | No. It is about a related question and decides no part of the problem | [Li and Liu (2026)](https://arxiv.org/abs/2610.07049v2), not in a journal | [page](problems/Erdos837/MixedJumps/README.md), [Lean](problems/Erdos837/MixedJumps/Main.lean) |
| [902](problems/Erdos902/README.md), Schütte's tournaments | If any n ≥ 3 of the N ≥ n vertices of a tournament have at least K ≥ 1 common dominators, then N ≤ (16(N − 2^n(K + 1) + 8))³. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos902/TripleExcess/README.md), [Lean](problems/Erdos902/TripleExcess/Main.lean) |
| [904](problems/Erdos904/README.md), degree sums in cliques | The exact minimum, over graphs with n vertices and m edges, of the largest degree sum of an r-clique, for m at least the Turán number. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos904/ExactValue/README.md), [Lean](problems/Erdos904/ExactValue/Main.lean) |
| [905](problems/Erdos905/README.md), edges in many triangles | The exact least number of triangles with ⌊n²/4⌋ + 1 edges when every edge is in at most b triangles, for b at least half of ⌊n/2⌋ + 1. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos905/BoundedBook/README.md), [Lean](problems/Erdos905/BoundedBook/Main.lean) |
| [914](problems/Erdos914/README.md), disjoint cliques | Every graph of maximum degree at most Δ with nonnegative vertex weights has a k-coloring balanced up to one vertex, for all k ≥ 2Δ. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos914/EquitableUpToOne/README.md), [Lean](problems/Erdos914/EquitableUpToOne/Main.lean) |
| [917](problems/Erdos917/README.md), edges of critical graphs | For large n a 4-critical graph has fewer edges than some 5-critical graph with as many vertices, with explicit constants for 4 and 5 colours. | No, a part of it | Nothing beyond Mathlib | [page](problems/Erdos917/FourBelowFive/README.md), [Lean](problems/Erdos917/FourBelowFive/Main.lean) |
| [1008](problems/Erdos1008/README.md), subgraphs with no 4-cycle | Order of the largest subgraph without K(s_1,...,s_k) that every k-graph with m edges has, for parts of any sizes from 2 up. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1008/UnequalParts/README.md), [Lean](problems/Erdos1008/UnequalParts/Main.lean) |
| [1009](problems/Erdos1009/README.md), edge-disjoint triangles | A graph without K₄ that has n vertices, e edges and a greedy partition into r cliques has a fractional triangle packing of value at least e − r(n − r). | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1009/GreedyPartitionPacking/README.md), [Lean](problems/Erdos1009/GreedyPartitionPacking/Main.lean) |
| [1017](problems/Erdos1017/README.md), clique partitions | For large n and ⌊n²/4⌋ ≤ k ≤ (1/4 + c)n², the number f(n, k) is an explicit maximum W(n, k), rounded up. | No, a part of it | [Thomas P. Kirkman, On a problem in combinations (1847)](https://arxiv.org/abs/2201.04554) | [page](problems/Erdos1017/CliquePartitionExactValue/README.md), [Lean](problems/Erdos1017/CliquePartitionExactValue/Main.lean) |
| [1017](problems/Erdos1017/README.md), clique partitions | For large n and n²/4 ≤ k ≤ (1/4 + c)n², the number f(n, k) is between an explicit maximum W(n, k) and W(n, k) + C. | No, a part of it | [Peter Keevash, Counting designs (2018)](https://arxiv.org/abs/1504.02909), [D. K. Ray-Chaudhuri and R. M. Wilson, Solution of Kirkman's schoolgirl problem (1971)](https://doi.org/10.1090/pspum/019/9959) | [page](problems/Erdos1017/CliquePartitionUpToConstant/README.md), [Lean](problems/Erdos1017/CliquePartitionUpToConstant/Main.lean) |
| [1038](problems/Erdos1038/README.md), sublevel sets of polynomials | Every degree n ≥ 2 comes within a constant times (log n)/n of the infimum in Problem 1038. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1038/DegreeRate/README.md), [Lean](problems/Erdos1038/DegreeRate/Main.lean) |
| [1045](problems/Erdos1045/README.md), Products of distances | Pushing the diameters of a regular 2m-gon by a continuous function g gains a constant factor exactly when g is Lipschitz and not A cos θ + B sin θ. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1045/RadialInterpolations/README.md), [Lean](problems/Erdos1045/RadialInterpolations/Main.lean) |
| [1066](problems/Erdos1066/README.md), independent sets in penny graphs | In every normed plane whose unit ball is not a parallelogram, n points at distances at least 1 have (5 − √5)n/10 points with no two at distance 1. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1066/NormedPlanes/README.md), [Lean](problems/Erdos1066/NormedPlanes/Main.lean) |
| [1104](problems/Erdos1104/README.md), triangle-free coloring | Triangle-free graphs with n vertices and minimum degree d below n/3 can need on the order of (n/d) · log n / log(n/d) colors. | No. It is about a related question and decides no part of the problem | [Lovász (1978)](https://arxiv.org/abs/1007.1670), [Kim (1995)](https://arxiv.org/abs/2107.12288) | [page](problems/Erdos1104/MinimumDegree/README.md), [Lean](problems/Erdos1104/MinimumDegree/Main.lean) |
| [1178](problems/Erdos1178/README.md), sparse hypergraphs | Sets of r points on n points with no k on (r − 2)k + 3 points number at most ((k − 3)(3r − 5)/(2r²(r − 1)²(r − 2)) + o(1))n², for r ≥ 3 and k ≥ 4. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1178/FixedSizeDensity/README.md), [Lean](problems/Erdos1178/FixedSizeDensity/Main.lean) |
| [1178](problems/Erdos1178/README.md), sparse hypergraphs | For r, k ≥ 3, a family of r-point sets on n points with no k sets on (r − 2)k + 3 points has at most (2r + 2)/(r²(2r² − 2r − 3)) n² + (10k²/r)n sets. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1178/UniformDensityAllHypergraphs/README.md), [Lean](problems/Erdos1178/UniformDensityAllHypergraphs/Main.lean) |
| [1178](problems/Erdos1178/README.md), sparse hypergraphs | For k ≥ 7, a linear triple system on n points with no k triples on k + 3 points has at most (8k − 30)/(9(9k − 31)) n² + 7kn triples. | No. It is about a related question and decides no part of the problem | Nothing beyond Mathlib | [page](problems/Erdos1178/UniformDensityThreshold/README.md), [Lean](problems/Erdos1178/UniformDensityThreshold/Main.lean) |

[index.json](index.json) has the same list for programs, with the full statements.

## Check it on your computer

You need [git](https://git-scm.com/downloads) and [Lean](https://lean-lang.org/install/). Do this once. The last line downloads a compiled Mathlib, which takes several GB of disk.

```
git clone https://github.com/ToskElCalcetin/erdos-lean
cd erdos-lean
lake exe cache get
```

Then this command checks every result.

```
lake build
```

The page of each result has the command that checks only that one, such as `lake build Erdos62.BipartitePlusEdge.Check`.

`Build completed successfully` means that Lean accepted the proofs and that they use only the axioms listed on their pages. A `sorry` or an extra axiom makes the build fail, because the file `Check.lean` of each result compares its axioms with that list.

Lake can also print a warning that suggests adding `module` to each file. It does not affect the check. On our computer, Lean took between 58 and 1168 seconds to check each result. The time depends on the computer and on what else it is doing, and the page of each result has its own.

If you already have a project with the same Mathlib commit, run `lake env lean <path to Main.lean>` inside it. Lean accepts the file if no line of the output says `error`. Some files print warnings about style, and they do not change the check. This does not check the axioms, and the page of each result has the lines that print them. Every `Main.lean` imports only Mathlib, so it can be checked alone.

Two results on the same problem can repeat a name, because nothing here imports both. A definition that is repeated says the same in both files.

## How it is ordered

```
README.md                     this page, with the list of results
index.json                    the same list for programs
problems/Erdos<number>/       one folder per problem
  README.md                   the question, our results and what is still open
  problem.json                the data of that page
  <Result>/                   one folder per result
    README.md                 what it proves, in words and in Lean
    Main.lean                 the proof
    Proof.md                  the whole proof in words, when it is too long for the submission
    Check.lean                fails if the proof uses an axiom that is not listed
    result.json               the data of the page
LICENSE, NOTICE               the license, and the code that comes from other works
lean-toolchain                the version of Lean
lakefile.toml                 the commit of Mathlib and the files to build
lake-manifest.json            the exact version of every package
```

The number of a problem is its number on [erdosproblems.com](https://www.erdosproblems.com). A program writes the pages and the list from the `.json` files of each folder.

## Versions

`lake build` in this folder uses Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51).

The version will change with time. The proofs will stay where they are. The three files that name the old version will go to a folder named `older`, and the old proofs will still be checked with them.

## Links

A published `Main.lean` does not change and does not move. If one needs a correction, the correction is a new result, and the page of the old one links to it. Links to a fixed commit, the ones with a long code in the address, always show the same text.

A `Proof.md` can be corrected here, and then its submission still links to the text that was sent.

## License

[Apache License 2.0](LICENSE), the same license as Mathlib. Copyright 2026 ToskElCalcetin. Some definitions come from other works, and [NOTICE](NOTICE) lists each one with its author and its license.
