# Erdős problem 619, DiameterFour

**A connected triangle-free graph with n vertices and k ≥ 2 colors can be made of diameter at most 4, still triangle-free, by adding fewer than (1 − 1/k)n edges.**

[All results](../../../README.md), [everything on problem 619](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 619? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos619.DiameterFour.diameter_four` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 109 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [7z4b7q](https://erdosproblemaday.com/submission/7z4b7q) |

## In words

Take a connected graph G with n vertices and no triangle. Add edges to G, on the same vertices, so that the new graph has no triangle and any two vertices are joined by a path of at most 4 edges. Let h be the smallest number of new edges that is enough. The theorem has three parts. First, such a new graph exists, and one with exactly h new edges exists. Second, suppose k ≥ 2 and G has a proper coloring with k colors. Then h < (1 − 1/k)n, and if n ≥ 2 the sharper bound h ≤ n − ⌈n/k⌉ − 1 holds, where ⌈n/k⌉ is n/k rounded up. Third, with no condition on colors, h ≤ n + 1 − 2√n.

## What was known before

The problem is solved, and the answer is no. [Claude Fable 5 found the proof and GPT 5.5 wrote it in Lean](https://github.com/nick-kuhn/erdos-619). For every η > 0 some connected triangle-free graph needs at least (1 − η)n new edges. The question is Problem 6 of [Gyárfás](https://arxiv.org/abs/1307.1768), and it comes from a paper of Erdős, Gyárfás and Ruszinkó of 1998. For every connected triangle-free graph, that paper proves that n − 1 new edges are enough for diameter 3, so they are enough for diameter 4. We did not open that paper, and it may contain a bound for some class of graphs. As far as we could find, the bound with k is not stated anywhere. It is a short consequence of a device of that paper.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos619.DiameterFour.diameter_four : ∀ {V : Type u} [inst : Fintype V] (G : SimpleGraph V),
  G.Connected →
    G.CliqueFree 3 →
      (∃ H, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 4 ∧ (H \ G).edgeSet.ncard = Erdos619.DiameterFour.minNewEdges 4 G) ∧
        (∀ (k : ℕ),
            2 ≤ k →
              G.Colorable k →
                (2 ≤ Fintype.card V →
                    Erdos619.DiameterFour.minNewEdges 4 G + ⌈↑(Fintype.card V) / ↑k⌉₊ + 1 ≤ Fintype.card V) ∧
                  ↑(Erdos619.DiameterFour.minNewEdges 4 G) < (1 - 1 / ↑k) * ↑(Fintype.card V)) ∧
          ↑(Erdos619.DiameterFour.minNewEdges 4 G) ≤ ↑(Fintype.card V) + 1 - 2 * √↑(Fintype.card V)
```

To read it:

- `minNewEdges 4 G` is the number h.
- `H.ediam ≤ 4` says that H has diameter at most 4. If H is not connected its diameter is infinite, so this also says that H is connected.
- `(H \ G).edgeSet.ncard` is the number of edges of H that are not edges of G.
- In `↑(Fintype.card V) / ↑k` and in `1 / ↑k` the division is of real numbers. `⌈ ⌉₊` rounds up to a natural number.
- The bound h ≤ n − ⌈n/k⌉ − 1 is written as h + ⌈n/k⌉ + 1 ≤ n, so no subtraction of natural numbers is cut at 0.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos619.DiameterFour.minNewEdges`. `minNewEdges r G` is the smallest number of edges in a graph H and not in G, over all graphs H on the same vertices that contain G, have no triangle and have diameter at most r. It would be 0 if no such H existed, but the first part of the theorem shows that one exists for r = 4. For a path with 2 vertices and r = 4 it is 0, because the path already has diameter 1.

## How the proof goes

The lemma `center` joins one vertex c to a maximal independent set that contains all neighbours of c. No triangle appears, and every vertex is then at distance at most 2 from c. The lemma `completion` counts the new edges. If T is an independent set that contains all neighbours of some vertex, and N(T) is the set of vertices with a neighbour in T, then at most n − |N(T)| − 1 new edges are enough. The main step is `large_neighborhood`, which finds such a set T with |N(T)| ≥ n/k. It takes the color classes, and the sets made of the neighbours of c and of the vertices of one color that are not at the end of a walk of length 2 from c. If all of them had |N(T)| < n/k, a double count over c and the colors would leave some vertex out of every case. The lemma `root_completion` takes c of maximum degree and gives the bound with 2√n.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The answer to the original question, which is no. It was proved before, by others, and it is not in this file.
- That 1/k is the best constant for graphs with k colors. We do not prove it.
- That the bound n + 1 − 2√n is sharp. We do not know if it is.

## Credits

- The definition `Erdos619.DiameterFour.minNewEdges` comes from [Formal Conjectures, file FormalConjectures/ErdosProblems/619.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/619.lean). The definition was copied into another namespace. Its comment was removed, and the universe of its vertex type has a name. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The question is Problem 6 of Gyárfás, and it comes from Erdős, Gyárfás and Ruszinkó (Combinatorica 18 (1998), 493–501). See https://arxiv.org/abs/1307.1768
- The construction in the lemma `center` is a device of Erdős, Gyárfás and Ruszinkó, used here with one vertex. We did not open their paper. Sadhu uses the device for diameter 2 and says that it is in the proofs of their Theorems 4.2 and 4.4. See https://doi.org/10.5281/zenodo.22650427
- The bound with 2√n has the form of a bound of Bollobás and Cockayne for the smallest maximal independent set. We read it as cited by Glebov and Kostochka, and we do not claim the count behind ours as new. See https://kostochk.web.illinois.edu/docs/2000/dm1998Gleb.pdf
- The fraction 1 − 1/k was known for the smallest maximal independent set of a connected graph with chromatic number k ≥ 3. It is a theorem of MacGillivray and Seyffarth (2004). We read it as cited in this paper. See https://arxiv.org/abs/2410.21808

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos619.DiameterFour.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos619.DiameterFour.diameter_four
#print axioms Erdos619.DiameterFour.diameter_four
```

This is the SHA-256 of the file that was checked.

```
a9ec44b1b9eebfffa2a26a48cee4d1af76b4e5a91400839a42d15aa0a68bf366  Main.lean
```
