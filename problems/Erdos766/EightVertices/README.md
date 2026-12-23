# Erdős problem 766, EightVertices

**For large n, f(n; 8, 10) < f(n; 8, 11) < f(n; 8, 12), and f(n; 8, 11) is (1/√2 + o(1)) n^(3/2).**

[All results](../../../README.md), [everything on problem 766](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 766? | No, a part of it |
| What it takes for granted | [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), [Brown (1966) and Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), [our submission sydgyu (2026)](https://erdosproblemaday.com/submission/sydgyu), not in a journal |
| Theorem in Lean | `Erdos766.EightVertices.main_theorem` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 274 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a graph G, ex(n; G) is the largest number of edges of a graph with n vertices that contains no copy of G. The number f(n; 8, l) is the smallest value of ex(n; G) over all graphs G with 8 vertices and l edges. The theorem has four parts, in this order. (1) Let L_t be two copies of K_{2,t+1} glued along an edge. That is, a vertex x is joined to v, to t vertices p and to t vertices q, a vertex w is joined to v and to all the p, and a vertex w' is joined to v and to all the q. For every even t ≥ 2 there is a constant K such that ex(n; L_t) ≤ (√t/2) n^(3/2) + K n for every n. (2) Let D be the graph with 8 vertices and 10 edges made of two disjoint edges xz and wy, two common neighbours of x and w, and two common neighbours of z and y. For all large n, ex(n; D) ≤ 0.656 n^(3/2). (3) For all large n, f(n; 8, 10) < f(n; 8, 11) and f(n; 8, 11) < f(n; 8, 12). (4) The quotient f(n; 8, 11) / n^(3/2) tends to 1/√2 as n grows. Parts (1) and (2) are also proved alone, in `upper_bounds`, and they use no hypothesis. Parts (3) and (4) are proved in `steps`, from theorems that are taken for granted. Part (3) uses the three hypotheses `furedi`, `brown` and `sydgyu`. Part (4) uses only `furedi`.

## What was known before

The steps for l = 10 and l = 11, the value of f(n; 8, 11), part (2), and part (1) for graphs that need not be bipartite are new, as far as we could find. Theorem 4.2 of [Zhao, Cheng, Chi, Győri, Tompkins and Wang](https://arxiv.org/abs/2604.11366) gives the constant of part (1), for every t, only for bipartite graphs with n vertices. Taking a bipartite subgraph with half of the edges then gives twice that constant for all graphs. For t = 1 the graph L_t is two 4-cycles with a common edge, and their Theorem 1.1 shows that the bound of part (1) is false for it. For D, Theorem 7.6 of [the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167), due to Füredi and West, gives the constant √5/2, which is about 1.118. That f(n; k, l) increases strictly at the last step, from l = ⌊k²/4⌋ − 1, was proved for every k in [a submission of Gabriel Hill](https://erdosproblemaday.com/submission/fuepvy). The argument here for the cube, whose edges are all alike, is of the same kind.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos766.EightVertices.main_theorem : (∀ (r : ℕ),
    1 ≤ r →
      Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1)))) / ↑n ^ (3 / 2)) atTop
        (nhds (√↑r / 2))) →
  Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))) / ↑n ^ (5 / 3)) atTop (nhds (1 / 2)) →
    (∀ (ε : ℝ),
        0 < ε →
          ∀ᶠ (n : ℕ) in atTop,
            (√3 / 2 - ε) * ↑n ^ (3 / 2) ≤ ↑(extremalNumber n Erdos766.EightVertices.K34MinusTwoDisjointEdges)) →
      (∀ (t : ℕ),
          2 ≤ t →
            Even t →
              ∃ K, ∀ (n : ℕ), ↑(extremalNumber n (Erdos766.EightVertices.glued t)) ≤ √↑t / 2 * ↑n ^ (3 / 2) + K * ↑n) ∧
        (∀ᶠ (n : ℕ) in atTop, ↑(extremalNumber n Erdos766.EightVertices.D) ≤ 0.656 * ↑n ^ (3 / 2)) ∧
          (∀ᶠ (n : ℕ) in atTop,
              Erdos766.EightVertices.minExtremalNumber n 8 10 < Erdos766.EightVertices.minExtremalNumber n 8 11 ∧
                Erdos766.EightVertices.minExtremalNumber n 8 11 < Erdos766.EightVertices.minExtremalNumber n 8 12) ∧
            Tendsto (fun n => ↑(Erdos766.EightVertices.minExtremalNumber n 8 11).toNat / ↑n ^ (3 / 2)) atTop
              (nhds (1 / √2))
```

To read it:

- The exponents `3 / 2` and `5 / 3`, the quotients `√↑t / 2`, `√↑r / 2`, `√3 / 2` and `1 / √2`, and the limit `1 / 2` in the second hypothesis are real numbers. Lean does not print the type.
- `0.656` is the real number 656/1000.
- `∀ᶠ (n : ℕ) in atTop` means for every natural number n from some point on. The file does not say in the statement from which one.
- `Tendsto F atTop (nhds a)` means that F(n) tends to a as n grows.
- `↑` turns a natural number into a real number. `.toNat` turns an extended natural number into a natural number. It would turn ⊤ into 0, but f(n; 8, 11) is never ⊤, because there are graphs with 8 vertices and 11 edges (`L_ncard`).
- `completeBipartiteGraph (Fin a) (Fin b)` is the complete bipartite graph with sides a and b.
- In (1) the constant K may depend on t and does not depend on n. In (3) the two inequalities hold for the same large n.
- The statement starts with three hypotheses, each followed by an arrow `→`. They are what is assumed. The file calls them `furedi`, `brown` and `sydgyu`, in this order, and the printed statement does not show these names. The four parts of the theorem come after the third one, and `∧` joins them.

The statement uses these definitions from the file. `Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1)))) / ↑n ^ (3 / 2)) atTop`, `Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))) / ↑n ^ (5 / 3)) atTop (nhds (1 / 2))` and `(√3 / 2 - ε) * ↑n ^ (3 / 2) ≤ ↑(extremalNumber n Erdos766.EightVertices.K34MinusTwoDisjointEdges)` are explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos766.EightVertices.minExtremalNumber`. `minExtremalNumber n k l` is f(n; k, l), the smallest value of Mathlib's `extremalNumber n G` over the graphs G on k vertices with l edges. Its value is an extended natural number, and it is ⊤ when there is no such graph.
- `Erdos766.EightVertices.glued`. `glued t` is L_t, two copies of K_{2,t+1} glued along an edge. `inl 0` is x, `inl 1` is v, `inl 2` is w and `inl 3` is w'. `inr (0, j)` are the t vertices p and `inr (1, j)` are the t vertices q. It has 2t + 4 vertices, and `glued 2` has 8 vertices and 11 edges.
- `Erdos766.EightVertices.gluedAdj`. It is used in `glued`. It lists each edge of L_t in one direction, x to v, to the p and to the q, w to v and to the p, and w' to v and to the q.
- `Erdos766.EightVertices.D`. The graph with vertices 0 to 7 and the ten edges 02, 13, 04, 05, 14, 15, 26, 27, 36, 37. The two disjoint edges are 02 and 13. The common neighbours of 0 and 1 are 4 and 5, and those of 2 and 3 are 6 and 7.
- `Erdos766.EightVertices.K34MinusTwoDisjointEdges`. The graph with vertices 0 to 6 and the ten edges 23, 24, 25, 26, 04, 05, 06, 13, 15, 16. It is the complete bipartite graph with sides {0, 1, 2} and {3, 4, 5, 6} minus the two disjoint edges 03 and 14. It is used only in the hypothesis `sydgyu`.

## How the proof goes

For part (1), fix a vertex x of a graph without L_t. Two vertices are a heavy pair if they have at least 2t + 2 common neighbours. Each neighbour of x has at most one heavy partner among the neighbours of x (`heavy_unique`). Take a vertex w that is not joined to x and has between t + 1 and 2t + 1 common neighbours with x. If all of these common neighbours were in many such sets, they would be matched in heavy pairs, so their number would be even and at least t + 2, and one of them would have a second heavy partner (`parity`). This bounds the number of such w (`row`), and Cauchy's inequality ends the proof (`A_edges`). For part (2), delete the edges at vertices of degree above n/6400000 (`trim`). Let A be the adjacency matrix. The trace of A⁶ is a sum of products a·b of two numbers of common neighbours. In a graph without D, the products with a and b both at least 2 have a small sum (`exc`, `ex_sum`). This gives two upper bounds for the trace (`point`, `facts`). Together with the largest absolute value of an eigenvalue (`spectral`) they contradict more than 0.656 n^(3/2) edges (`numeric`, `B_edges`). For parts (3) and (4), a graph G that is not bipartite has ex(n; G) ≥ ⌊n²/4⌋ (`nonbip`). A bipartite graph with 8 vertices and 11 edges contains K_{2,3} or the cube without a vertex (`class11`). One with 12 edges contains K_{2,4}, K_{3,3}, K_{3,4} minus two disjoint edges, or the cube (`class12`). Doubling every vertex of a graph without 4-cycles gives a graph that does not contain the cube without a vertex (`blow_free`, `Qv_lim`). For the cube, one edge can be added to a largest graph without the cube minus an edge, and no cube appears (`cube_edge`).

## What it takes for granted

- `Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1)))) / ↑n ^ (3 / 2)) atTop`. This hypothesis is called `furedi` in the file. For every fixed r ≥ 1, ex(n; K_{2,r+1}) / n^(3/2) tends to √r/2 as n grows. The file uses it for r = 1, 2 and 3. It is Theorem 3.11 of the survey of Füredi and Simonovits, which cites it as reference [113], Z. Füredi, New asymptotics for bipartite Turán numbers. We did not open the original article and quote it through the survey. Parts (1) and (2) of the theorem do not use it. This is a theorem of [Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167). It was published in J. Combin. Theory Ser. A 75 (1996), pages 141 to 144. It is not proved here.
- `Tendsto (fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))) / ↑n ^ (5 / 3)) atTop (nhds (1 / 2))`. This hypothesis is called `brown` in the file. ex(n; K_{3,3}) / n^(5/3) tends to 1/2 as n grows. It is Theorem 3.18 of the survey of Füredi and Simonovits. The lower bound is reference [36] there, W. G. Brown, On graphs that do not contain a Thomsen graph, and the upper bound is reference [112], Z. Füredi, An upper bound on Zarankiewicz problem. We did not open the original articles and quote them through the survey. Only the step from l = 11 to l = 12 uses it, and there the lower bound is enough. Parts (1) and (2) of the theorem do not use it. This is a theorem of [Brown (1966) and Füredi (1996), in the survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167). It was published in Canad. Math. Bull. 9 (1966), pages 281 to 285, and Combin. Probab. Comput. 5 (1996), pages 29 to 33. It is not proved here.
- `(√3 / 2 - ε) * ↑n ^ (3 / 2) ≤ ↑(extremalNumber n Erdos766.EightVertices.K34MinusTwoDisjointEdges)`. This hypothesis is called `sydgyu` in the file. Let J be the complete bipartite graph with sides 3 and 4 minus two disjoint edges, `K34MinusTwoDisjointEdges` in the file. For every ε > 0, ex(n; J) ≥ (√3/2 − ε) n^(3/2) for all large n. It is proved in Steps 8 to 13 of our earlier submission sydgyu, from the theorem that the quotient of two consecutive primes tends to 1. Another instance of Claude, the AI model that wrote this file, went through those steps by hand and found no error. As far as we know, no person and no journal has checked them. Only the step from l = 11 to l = 12 uses it. Parts (1) and (2) of the theorem do not use it. This is a theorem of [our submission sydgyu (2026)](https://erdosproblemaday.com/submission/sydgyu). It is not published in a journal, as far as we could find. It is not proved here.

## What is not proved here

- The steps from l to l + 1 for l = 9, 12, 13 and 15, which are in Theorem 1 of the submission. They follow there from published theorems and are not in Lean.
- The step from l = 14 to l = 15, which stays open. So the case k = 8 is not settled.
- The lower bound for ex(n; L_t), which shows that the constant √t/2 of part (1) is the best possible. The submission takes it from Füredi's theorem for K_{2,t+1}, which L_t contains. It is not in Lean.
- Part (1) for odd t.
- The best constant for D.
- The three theorems `furedi`, `brown` and `sydgyu`. They are hypotheses here.
- Any number k of vertices other than 8.
- The same questions for another function in a paper of Erdős from 1964, the least number of edges that forces some graph with k vertices and l edges.

## Credits

- The definition `Erdos766.EightVertices.minExtremalNumber` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/766.lean](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/766.lean). Its comments were removed, some names are written in a shorter form, and it is in another namespace. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- Doubling every vertex of a graph without 4-cycles, to get many edges and no cube minus a vertex, is a known construction. It is on page 66 of the survey of Füredi and Simonovits. See https://arxiv.org/abs/1306.5167
- The way in which part (1) looks at the sets of common neighbours inside the neighbourhood of one vertex is close to Section 2 of Zhao, Cheng, Chi, Győri, Tompkins and Wang. The argument with a matching of heavy pairs and parity is not there. See https://arxiv.org/abs/2604.11366
- The argument that adds one edge to a largest graph, for a graph whose edges are all alike, is in the submission of Gabriel Hill. See https://erdosproblemaday.com/submission/fuepvy

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos766.EightVertices.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos766.EightVertices.main_theorem
#print axioms Erdos766.EightVertices.main_theorem
```

This is the SHA-256 of the file that was checked.

```
4efca7c0a5301fe49440662adaa3feb7bb33319a51ec6f3bfe40635643693bab  Main.lean
```
