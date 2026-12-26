# Erdős problem 778, CliqueGameLargeCliqueNumber

**Every finite graph G with ω(G) ≥ 2 is an induced subgraph of a finite graph H with ω(H) = ω(G) + 3 on which Alice wins the clique game.**

[All results](../../../README.md), [everything on problem 778](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 778? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos778.CliqueGameLargeCliqueNumber.exists_aliceWinsClique` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 24 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 89 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Graphs are finite, and ω(G) is the clique number of G, the largest number of vertices of G that are all joined to each other. In the clique game on a graph H, Alice and Bob take turns and Alice starts. On each turn the player colours one edge of H that has no colour yet, Alice in red and Bob in blue, until every edge has a colour. Alice wins if the largest red clique has more vertices than the largest blue clique. Otherwise Bob wins, also when they are equal. The theorem says that for every graph G with ω(G) ≥ 2 there is a graph H such that G is an induced subgraph of H, ω(H) = ω(G) + 3, and Alice has a winning strategy on H. Since G can be a complete graph, this gives a graph with clique number r on which Alice wins, for every r ≥ 5. The usual clique game of the problem is played on a complete graph, and the theorem does not say who wins there.

## What was known before

[Malekshahian and Spiro](https://arxiv.org/abs/2410.18304) asked in Question 1 whether there are graphs H with arbitrarily large clique number on which the first player wins. [Cambie and Provoost](https://arxiv.org/abs/2505.03497) repeat it as Question 20, and write that they cannot exclude that Bob wins on every graph with clique number at least 5. They also suggest a way to a positive answer, which is to glue copies of a suitable graph along triangles, and they do not give such a graph. The examples in these two papers have clique number at most 4. They are copies of K_4 that share an edge in the first paper, and a triangle joined to separate vertices in the second. This theorem answers yes to that question, for every clique number r ≥ 5. Malekshahian and Spiro also ask for infinitely many edge-transitive graphs on which the first player wins. That part stays open, and Cambie and Provoost conjecture that K_2 is the only one. Cambie and Provoost state that the red clique number is never more than 1 above the blue one when both play well, so the margin cannot be larger. That the first player can build a given graph on a board with the same clique number was known from [Nešetřil and Valla](https://iti.mff.cuni.cz/series/2007/359.pdf) and [Allin, Barkey and Clemens](https://arxiv.org/abs/2609.02588). Those results do not bound the cliques of the second player. The main step of the lemma `eleccion` is also in the second of these papers, in the proof of its Theorem 5.1, as the credits say. As far as we could find, by searching for the topic and for the words of the question, nobody had answered it before.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos778.CliqueGameLargeCliqueNumber.exists_aliceWinsClique : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
  2 ≤ G.cliqueNum →
    ∃ W x H, Nonempty (G ↪g H) ∧ H.cliqueNum = G.cliqueNum + 3 ∧ Erdos778.CliqueGameLargeCliqueNumber.AliceWinsClique H
```

To read it:

- `G.cliqueNum` is ω(G). `G.cliqueNum + 3` is an addition of natural numbers, and the statement has no subtraction or division.
- `G ↪g H` is the type of the one-to-one maps from the vertices of G to the vertices of H that keep both the edges and the missing edges. `Nonempty (G ↪g H)` says that there is one, so G is an induced subgraph of H.
- `Finite V` says that G has finitely many vertices. `(x : Fintype W)` says the same of H, in the form that the definition of the game needs.
- The word `AliceWinsClique` means that Alice has a strategy that wins against every play of Bob. Only the final colours count, not who completes a clique first.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos778.CliqueGameLargeCliqueNumber.AliceWinsClique`. `AliceWinsClique H` says that Alice, who starts, has a winning strategy in the clique game on the edges of H. Each player colours one edge per turn until all the edges have a colour, and Alice wins if the clique number of the red graph is larger than that of the blue graph.
- `Erdos778.CliqueGameLargeCliqueNumber.BiasedFirstWins`. It is used in `AliceWinsClique`. `BiasedFirstWins H p q win` says that the first player can force the condition `win red blue` on the final colours, starting with no edge coloured, when the first player colours p edges per turn and the second player q edges. Here p = q = 1.
- `Erdos778.CliqueGameLargeCliqueNumber.FirstWins`. It is used in `BiasedFirstWins`, and is the same statement from any position. On a turn of the first player there must be a good choice of p uncoloured edges, and on a turn of the second player every choice of q uncoloured edges must be good. If fewer are left, the player takes them all. The number `fuel` bounds the number of turns. It starts as the number of edges, and each turn uses up at least one edge, so the game always reaches the end.
- `Erdos778.CliqueGameLargeCliqueNumber.boardEdges`. It is used in `FirstWins`. `boardEdges H` is the set of edges of H.
- `Erdos778.CliqueGameLargeCliqueNumber.graphOf`. It is used in `AliceWinsClique`. `graphOf s` is the graph on the same vertices whose edges are the ones in the set s.

## How the proof goes

The graph H is a triangle joined to everything else, where everything else is two separate copies of a graph on a set V, and G. Alice first takes two edges of the triangle that meet at a vertex p, which is always possible (`apertura`). Call q and r the other two vertices of the triangle. From then on the edges are put in pairs (`Mate`), and when Bob takes one edge of a pair, Alice takes the other. The lemma `parejas` shows that at the end every pair has a red edge, except perhaps the pair with the one edge that Bob took during the opening. The pairs {qx, rx} stop Bob from using q and r together, so his cliques have at most ω(G) + 1 vertices (`azul_le`). The set V and the other pairs come from the lemma `eleccion`, which is proved by induction with the pigeonhole principle. Whatever edge of each pair is red, there is a red copy of a chosen graph F with all its vertices joined in red to p. The graph F comes from `folkman`. It has no clique with more than ω(G) vertices, and every colouring of its vertices with two colours has a clique with ω(G) vertices in one colour. Each vertex of the red copy of F is joined in red to q or to r. Colour it by which one. The clique in one colour, with p and with q or r, is a red clique with ω(G) + 2 vertices (`rojo_ge`). There are two copies of V because the edge that Alice left unanswered touches at most one of them (`copia_libre`). The clique number of H is computed in `tablero_cliqueNum`, and the theorem `exists_aliceWinsClique` puts the parts together.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- All three questions of the problem. They are about complete graphs, and this theorem is about other graphs.
- The second half of Question 1 of Malekshahian and Spiro, on infinitely many edge-transitive graphs.
- What the submission derives from the theorem. For example, that every r ≥ 5 is the clique number of a graph on which Alice wins, which follows by taking a complete graph with r − 3 vertices as G.
- The remarks that the final red clique number is at least ω(G) + 2 and that the blue one is at most ω(G) + 1. They are proved inside the file, in `rojo_ge` and `azul_le`, and are not in the statement of the theorem. The remark that the number of vertices added to G depends only on ω(G) is not stated in the file.

## Credits

- The definition `Erdos778.CliqueGameLargeCliqueNumber.boardEdges` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/778.lean](https://github.com/google-deepmind/formal-conjectures/blob/8ff7488690d16241081d2ece0083ec306e502cd6/FormalConjectures/ErdosProblems/778.lean). The original is the set of edges of the complete graph on n vertices. Here it is the set of edges of any finite graph H, and it is a noncomputable definition instead of an abbreviation. Its comment was removed, and it is in another namespace. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos778.CliqueGameLargeCliqueNumber.FirstWins` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/778.lean](https://github.com/google-deepmind/formal-conjectures/blob/8ff7488690d16241081d2ece0083ec306e502cd6/FormalConjectures/ErdosProblems/778.lean). The original is played on the complete graph on n vertices. Here the number n is replaced by any finite graph H. The rules of the turns are the same. Its comment was removed, and it is in another namespace. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos778.CliqueGameLargeCliqueNumber.BiasedFirstWins` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/778.lean](https://github.com/google-deepmind/formal-conjectures/blob/8ff7488690d16241081d2ece0083ec306e502cd6/FormalConjectures/ErdosProblems/778.lean). The number n is replaced by any finite graph H. Its comment was removed, and it is in another namespace. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos778.CliqueGameLargeCliqueNumber.graphOf` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/778.lean](https://github.com/google-deepmind/formal-conjectures/blob/8ff7488690d16241081d2ece0083ec306e502cd6/FormalConjectures/ErdosProblems/778.lean). The vertices were the numbers below n and are now of any type. Its comment was removed, and it is in another namespace. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The definition `Erdos778.CliqueGameLargeCliqueNumber.AliceWinsClique` comes from [Formal Conjectures, FormalConjectures/ErdosProblems/778.lean](https://github.com/google-deepmind/formal-conjectures/blob/8ff7488690d16241081d2ece0083ec306e502cd6/FormalConjectures/ErdosProblems/778.lean). The number n is replaced by any finite graph H. The condition for winning is the same. Its comment was removed, and it is in another namespace. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The question is the first half of Question 1 of Malekshahian and Spiro. See https://arxiv.org/abs/2410.18304
- The opening, in which Alice takes two edges of a triangle that is joined to the rest, is from Cambie and Provoost. They use it on a triangle joined to separate vertices. See https://arxiv.org/abs/2505.03497
- The pairs {qx, rx}, which stop a player from using q and r in the same large clique, are already in the proofs of Propositions 6 and 7 of Malekshahian and Spiro, where the second player uses them. Cambie and Provoost use them in the same way in the proof of their Proposition 9. See https://arxiv.org/abs/2410.18304
- The induction step of the lemma `eleccion` is close to a step in the proof of Theorem 5.1 of Allin, Barkey and Clemens. There too new vertices are added for every family of pairs, the player gets one edge from each new vertex to each pair by a pairing strategy, and the pigeonhole principle gives many new vertices with the same neighbours. They do it once, during the game, on a board that is first won with a criterion of Beck. Here it is repeated for all the parts, so that one family of pairs fixed in advance is enough and no such criterion is used. See https://arxiv.org/abs/2609.02588
- The pairs {px, pτ(x)} have the form of the twin vertices in the proof of Theorem 3.1 of Nešetřil and Valla, which is about a game on vertices. See https://iti.mff.cuni.cz/series/2007/359.pdf
- The lemma `folkman` is the case of two colours of a theorem of Folkman (1970), and the construction in the file is the one in the proof of Theorem 3 of Xu, Liang and Radziszowski. They note that the same bound follows from a construction of Nenov. The file proves the lemma and does not assume it. We did not open the papers of Folkman and Nenov. See https://arxiv.org/abs/1612.08136

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos778.CliqueGameLargeCliqueNumber.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos778.CliqueGameLargeCliqueNumber.exists_aliceWinsClique
#print axioms Erdos778.CliqueGameLargeCliqueNumber.exists_aliceWinsClique
```

This is the SHA-256 of the file that was checked.

```
db242c5d6191221e2a0acb0827cf2dc16ea8ac8f29c80e21935cdf2614c1cdaa  Main.lean
```
