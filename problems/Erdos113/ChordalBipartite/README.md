# Erdős problem 113, ChordalBipartite

**A chordal bipartite graph G on v vertices has ex(n;G) = O(n^(3/2)) exactly when it is 2-degenerate, and then ex(n;G) ≤ √v·n^(3/2) for all n.**

[All results](../../../README.md), [everything on problem 113](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 113? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [Brown (1966)](https://arxiv.org/abs/1306.5167) |
| Theorem in Lean | `Erdos113.ChordalBipartite.chordal_bipartite` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 136 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a chordal bipartite graph with v vertices. This means that G is bipartite and has no induced cycle of length 6 or more. The number ex(n;G) is the largest number of edges of a graph on n vertices that does not contain G as a subgraph. G is 2-degenerate if every nonempty set S of its vertices contains a vertex with at most 2 neighbours in S. K_{3,3} is the complete bipartite graph with 3 vertices on each side. The theorem has three parts. First, G is 2-degenerate if and only if it does not contain K_{3,3} as a subgraph. Second, if G does not contain K_{3,3}, then ex(n;G) ≤ √v·n^(3/2) for every n. Third, ex(n;G) is at most a constant times n^(3/2) if and only if G is 2-degenerate. The third part takes a weak form of a theorem of Brown on K_{3,3} for granted, as the hypothesis `brown`. The first two parts do not use it.

## What was known before

Problem 113 asked if, for every bipartite graph G, ex(n;G) = O(n^(3/2)) holds exactly when G is 2-degenerate. It is already solved, and the answer is no in both directions. [Janzer](https://arxiv.org/abs/2109.06110) found 3-regular bipartite graphs with a smaller exponent, and [OpenAI](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) (August 2026, Chapter 10) found a 2-degenerate bipartite graph with a larger one. Lemma 3.8 of [Gao, Janzer, Liu and Xu](https://arxiv.org/abs/2303.13380) gives the bound O(n^(3/2)) for every graph that is built from a 4-cycle by changing one vertex at a time, so most of the second part was within reach of their method. That a chordal bipartite graph with no K_{3,3} is 2-degenerate is Lemma 9 of [Chalermsook, Orgo and Zarsav](https://arxiv.org/abs/2510.20737). As far as we could find, the bound √v·n^(3/2) for chordal bipartite graphs, the equivalence with ex(n;G) = O(n^(3/2)) in this family, and the lemma on cuts behind them are new.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos113.ChordalBipartite.chordal_bipartite : ∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V),
  Erdos113.ChordalBipartite.IsChordalBipartite G →
    (Erdos113.ChordalBipartite.IsTwoDegenerate G ↔ (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) ∧
      ((completeBipartiteGraph (Fin 3) (Fin 3)).Free G →
          ∀ (n : ℕ), ↑(extremalNumber n G) ≤ √↑(Fintype.card V) * ↑n ^ (3 / 2)) ∧
        ((¬(fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)))) =O[atTop] fun n => ↑n ^ (3 / 2)) →
          (((fun n => ↑(extremalNumber n G)) =O[atTop] fun n => ↑n ^ (3 / 2)) ↔
            Erdos113.ChordalBipartite.IsTwoDegenerate G))
```

To read it:

- In `3 / 2` the division is of real numbers. The exponent is three halves.
- `↑` turns a natural number into a real number. `↑(Fintype.card V)` is v, the number of vertices of G, and `√` is the square root.
- `extremalNumber n G` is ex(n;G), from Mathlib. `Free` means that the graph after it does not contain the graph before it as a subgraph, induced or not.
- `f =O[atTop] g` says that |f(n)| is at most a constant times |g(n)| for all large n. The constant may depend on G.
- The hypothesis `brown` is the condition that starts with `¬` in the last part. The statement does not show its name. It is a condition only for that last part, because the three parts are joined by `∧`, which means and.

The statement uses these definitions from the file. `¬(fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)))) =O[atTop] fun n => ↑n ^ (3 / 2)` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos113.ChordalBipartite.IsChordalBipartite`. `IsChordalBipartite G` says that G is bipartite and that, for every k ≥ 6, the cycle with k vertices is not an induced subgraph of G.
- `Erdos113.ChordalBipartite.IsTwoDegenerate`. `IsTwoDegenerate G` says that every nonempty finite set S of vertices of G contains a vertex x with at most 2 neighbours in S. For a finite graph this is the usual meaning of 2-degenerate, and it is the condition of the problem, that no induced subgraph has minimum degree 3 or more.

## How the proof goes

Two vertices are wide if they have at least 3 common neighbours, and linked if they are adjacent or wide. A set S of vertices is good if every wide pair in S has at least 2 common neighbours in S. The lemma `chain` uses that there are no long induced cycles. It says that a vertex adjacent to both ends of a shortest path is adjacent to every second vertex of the path. From it, `fork` finds a small set whose removal disconnects the graph of linked pairs. Then `cut_induction` says that a good set is empty, a vertex, an edge or a 4-cycle, or it is a union of two smaller good sets that meet in the empty set, a vertex, an edge or a path with 3 vertices. This gives a vertex of degree at most 2 (`low_degree`), and so the first part. For the second part, `exists_rich` and `rich_of_edges` take a graph on n vertices with more than √v·n^(3/2) edges and find a nonempty family of 4-cycles in which each used path with 3 vertices has at least v − 1 fourth vertices. The theorem `embedding` places G inside such a family, by the same induction. For the third part, if G contains K_{3,3} then ex(n;G) is at least ex(n;K_{3,3}), and `brown` applies.

## What it takes for granted

- `¬(fun n => ↑(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)))) =O[atTop] fun n => ↑n ^ (3 / 2)`. This is the hypothesis `brown`. It says that ex(n;K_{3,3}) is not at most a constant times n^(3/2). It is a weak form of a theorem of Brown, who showed that ex(n;K_{3,3}) is of order at least n^(5/3). We read it in the survey of Füredi and Simonovits, Theorem 3.18, which says that ex(n;K_{3,3}) = (1/2)·n^(5/3) + O(n^(5/3 − c)) for some c > 0. We did not open the paper of Brown. Only the third part of the theorem uses the hypothesis, to show that a graph with ex(n;G) = O(n^(3/2)) does not contain K_{3,3}. This is a theorem of [Brown (1966)](https://arxiv.org/abs/1306.5167). It was published in Canadian Mathematical Bulletin 9 (1966), 281–285. It is not proved here.

## What is not proved here

- The theorem of Brown on K_{3,3}. It is a hypothesis of the third part.
- The two counterexamples to the original question, by Janzer and by OpenAI. The original question for bipartite graphs that are not chordal bipartite is not treated.
- That the order √v cannot be improved. The submission takes this from a theorem of Füredi on K_{2,t+1}, as quoted by Füredi and Simonovits, and it is not in Lean.
- The example with 9 vertices in the submission.
- The version with r in place of 2, with exponent 2 − 1/r and K_{r+1,r+1}. We do not answer it.

## Credits

- The idea of a family of cycles in which each vertex of each cycle can be changed in many ways, and of placing a graph in it one vertex at a time, is of Gao, Janzer, Liu and Xu (Definition 3.2 and Lemma 3.8). The proof of `exists_rich` in the file is by a maximum and gives an explicit constant for every n. See https://arxiv.org/abs/2303.13380
- That a chordal bipartite graph with no K_{3,3} is 2-degenerate is Lemma 9 of Chalermsook, Orgo and Zarsav, with k = 3. The proof in the file is another one, by the cut lemma. See https://arxiv.org/abs/2510.20737
- The hypothesis `brown` is a weak form of a theorem of Brown, read in the survey of Füredi and Simonovits, Theorem 3.18. See https://arxiv.org/abs/1306.5167
- Kloks, Liu and Poon prove that every minimal separator of a chordal bipartite graph induces a complete bipartite graph (Lemma 1). The cuts of `cut_induction` are of this kind. See https://arxiv.org/abs/1104.3915

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos113.ChordalBipartite.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos113.ChordalBipartite.chordal_bipartite
#print axioms Erdos113.ChordalBipartite.chordal_bipartite
```

This is the SHA-256 of the file that was checked.

```
1b5076855cc4099401321e45808f1510de33c233a3efe6249a16c52b0aaa7852  Main.lean
```
