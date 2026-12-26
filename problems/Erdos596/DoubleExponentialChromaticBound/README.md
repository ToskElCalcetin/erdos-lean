# Erdős problem 596, DoubleExponentialChromaticBound

**If R colours force a one-coloured K_{n,n} minus a perfect matching in H, and no two copies share just an edge, then χ(H) is at least doubly exponential in R.**

[All results](../../../README.md), [everything on problem 596](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 596? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [OpenAI (2026)](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), not in a journal |
| Theorem in Lean | `Erdos596Five.lower` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 22 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 400 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [wvtdca](https://erdosproblemaday.com/submission/wvtdca) |

## In words

All graphs here are finite. Take a whole number n ≥ 4. The graph F_n has vertices a_1, …, a_n and b_1, …, b_n, and a_i is joined to b_j exactly when i ≠ j. It is the complete bipartite graph K_{n,n} with a perfect matching removed, and F_4 is the graph of the cube. A copy of F_n in a graph H is a part of H with this shape, and H may have more edges between its vertices. Two copies are glued along an edge if they have one edge and its two ends in common, and no other vertex. The chromatic number χ(H) is the smallest number of colours for the vertices of H such that joined vertices always get different colours. The theorem says that for every n ≥ 4 there are a real number c > 0 and a number R₀ that work for all R ≥ R₀ and all finite graphs H with these two properties. First, H has no two copies of F_n glued along an edge. Second, however the edges of H are coloured with R colours, some copy of F_n in H has all its edges in one colour. For such H the theorem gives χ(H) ≥ 2^(2^(c·R·log R)), where log is the natural logarithm. Without the first property nothing like this is true, because a large enough complete bipartite graph has the second property and its chromatic number is 2. The file has only this lower bound. The proof takes one theorem of OpenAI for granted, as the hypothesis `openai`.

## What was known before

Problem 596 is about pairs of graphs G₁ and G₂. One of its two conditions asks for graphs H without G₁ that force a one-coloured G₂, one such H for every number of colours. Here G₂ is F_n and G₁ is two glued copies of F_n, and the theorem says that such graphs H need a very large chromatic number. If two glued copies are allowed, the smallest possible χ(H) is a version for R colours of the chromatic Ramsey number of Burr, Erdős and Lovász, which we read about in [Axenovich, Gaa and Liu](https://arxiv.org/abs/2409.07535). For F_n it is 2, because of the large complete bipartite graphs. [Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830) study which unions of copies of a graph F must appear in every graph that forces a one-coloured F for many colours. Their Theorem 1.3 covers n = 3, where F_3 is the cycle with 6 vertices. There two glued copies always appear when R is large, and this is why the theorem here starts at n = 4. Their Theorem 1.4 says that for some other graphs F two glued copies can be avoided. We found no bound on the chromatic number in that paper. A search by topic on 22 December 2026 found no earlier bound of this kind, so the theorem is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos596Five.lower : (∃ c,
    0 < c ∧ ∀ (r : ℕ), 2 ≤ r → (c * ↑r ^ (1 / 3) / Real.log ↑r) ^ r ≤ ↑(Erdos596Five.triangleRamsey r)) →
  ∀ (n : ℕ),
    4 ≤ n →
      ∃ c,
        0 < c ∧
          ∃ R₀,
            ∀ (R : ℕ),
              R₀ ≤ R →
                ∀ (V : Type) [Finite V] (H : SimpleGraph V),
                  ¬Erdos596Five.HasGluedPair n H →
                    Erdos596Five.Forces n R H → ∀ (k : ℕ), H.Colorable k → 2 ^ 2 ^ (c * ↑R * Real.log ↑R) ≤ ↑k
```

To read it:

- The large parenthesis in the first two lines is the hypothesis, which the file calls `openai`. All the rest is proved from it.
- `H.Colorable k` says that the vertices of H can be coloured with k colours so that joined vertices get different colours. So the last line says that every such k is at least 2^(2^(c·R·log R)), which is the same as χ(H) ≥ 2^(2^(c·R·log R)).
- `2 ^ 2 ^ (c * ↑R * Real.log ↑R)` is read from the right, as 2^(2^(c·R·log R)). The two numbers 2 and both exponents are real numbers.
- In `(1 / 3)` the number `1 / 3` is a real number, one third. The division by `Real.log ↑r` is also a division of real numbers.
- `Real.log` is the natural logarithm. The hypothesis uses it only for r ≥ 2, where it is positive.
- `↑` turns a natural number into a real number. The numbers n, r, R, R₀ and k are natural numbers, and c is a real number. The c of the hypothesis and the c of the conclusion are different numbers.
- `¬` means not, and `[Finite V]` says that H has finitely many vertices.

The statement uses these definitions from the file. `(c * ↑r ^ (1 / 3) / Real.log ↑r) ^ r ≤ ↑(Erdos596Five.triangleRamsey r)` is explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos596Five.HasGluedPair`. `HasGluedPair n H` says that H has two copies of `F n` glued along an edge. The two copies share an edge between two vertices u and v, and the vertices that are in both copies are exactly u and v.
- `Erdos596Five.Forces`. `Forces n R H` says that in every colouring of the edges of H with R colours there is a copy of `F n` with all its edges in one colour.
- `Erdos596Five.F`. It is used in `HasGluedPair` and `Forces`. `F n` is the graph F_n. A vertex is a number from 0 to n − 1 together with one of two sides, and two vertices are joined when their numbers are different and their sides are different.
- `Erdos596Five.triangleRamsey`. It is used in the hypothesis. `triangleRamsey r` is the smallest M for which `TriangleFreeColourable M r` is false. If there were no such M, Lean would give it the value 0. The hypothesis rules this out for r ≥ 2, because its left side is positive.
- `Erdos596Five.TriangleFreeColourable`. It is used in `triangleRamsey`. `TriangleFreeColourable M r` says that the edges of the complete graph on M vertices can be coloured with r colours so that no triangle has its three edges in one colour.

## How the proof goes

The main step is the theorem `core`, which has no hypothesis taken from elsewhere. It says that for every n ≥ 4 there is a number C with this property. Suppose that the edges of the complete graph on M vertices can be coloured with r ≥ 1 colours without a one-coloured triangle. Then the edges of every finite graph H with χ(H) ≤ 2^M and no two glued copies of F_n can be coloured with C·r colours without a one-coloured F_n. To prove it, fix an edge e of H. Any two copies of F_n through e have a common vertex outside e, because H has no two glued copies. The lemma `kernel` gives a set of vertices of bounded size such that any two of these copies have a common vertex inside that set. A first colouring of the edges, from the lemma `dig`, gives e a different colour from every other edge inside that set and e together. After this, all the one-coloured copies through e contain one and the same extra vertex s(e), which in the copy is not joined to an end of e (`exists_s`). Now give the vertices of H numbers below 2^M, with different numbers at the two ends of every edge. A few more colours make sure that, in a one-coloured copy, the number of s(e) lies between the numbers of the ends of e (`low`). So each edge of the copy gives three numbers in order. The lemma `fork` finds the same pattern of four such triples in every copy, and it needs n ≥ 4. The colouring of the complete graph without a one-coloured triangle gives a colouring of the triples of numbers below 2^M, by the stepping-up argument of Erdős and Hajnal, and the pattern cannot have only one colour (`delta`, `ne_delta`, `no_fork`). The theorem `lower` then takes from `openai` a large M that `core` can use for a given r, and `growth` is the estimate with logarithms. The submission has the same proof in words. The file proves `kernel` in another way and gets a different C.

## What it takes for granted

- `(c * ↑r ^ (1 / 3) / Real.log ↑r) ^ r ≤ ↑(Erdos596Five.triangleRamsey r)`. The hypothesis, called `openai` in the file, says that there is a real number c > 0 for which this inequality holds for every whole number r ≥ 2. The number on the right is the smallest M such that every colouring of the edges of the complete graph on M vertices with r colours has a triangle with its three edges in one colour. The source is Theorem 1.1 in Chapter 9 of "Ten Advances in Mathematics and Theoretical Computer Science", a collection that OpenAI published on its own site in August 2026. It says that its results were obtained by an internal model of OpenAI. OpenAI also gives a Lean proof, the theorem `erdos_problem_183_explicit` in [MulticolorTriangleRamsey.lean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean), which gives a value for c. The hypothesis here only asks that some c exists, so it is weaker. We compared the statements, and a search of that file found no `sorry` and no `axiom`. We did not compile it and we did not check its proof. This is a theorem of [OpenAI (2026)](https://cdn.openai.com/pdf/ten-proofs-oai.pdf). It is not published in a journal, as far as we could find. It is not proved here.

## What is not proved here

- The theorem of OpenAI. It is a hypothesis here.
- The upper bound. The submission says that the bound here has the right size. For every n ≥ 4 there is C > 0 such that, for all large R, some graph H with the two properties has χ(H) ≤ 2^(2^(C·R·log R)). That half rests on another result of ours about this problem, which has its own submission. It is not proved in this file, and the lower bound does not use it.
- That graphs H with the two properties exist. This also comes from that other result. If there were none for some n and R, the theorem here would still be true for them, but it would say nothing.
- The weaker bound of the submission that needs no theorem of OpenAI, which has 2^(2^m) with m equal to R divided by a constant and rounded down. It follows from `core` in a few lines, and those lines are not in Lean.
- The remark in the submission that the same proof works for some other graphs in place of F_n. The file is only about F_n.
- Values for c and R₀. The theorem only says that they exist.
- The question of Erdős and Hajnal itself. The theorem does not decide any pair of graphs.

## Credits

- The hypothesis `openai` is a theorem of OpenAI, and this is OpenAI's own Lean proof of it. No code was copied from that file. See https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean
- The way to colour triples of numbers in `core` is from the proof of Theorem 6 of Axenovich, Gyárfás, Liu and Mubayi. It uses the stepping-up argument of Erdős and Hajnal, whose original paper we did not open. See https://arxiv.org/abs/1302.5304
- Giving each edge a bounded set of vertices, and a colour different from the edges inside it, is the method of Section 4 of Reiher, Rödl and Schacht. The lemma `dig` is the finite case of a theorem of de Bruijn and Erdős, which we read there as Theorem 4.1. See https://arxiv.org/abs/2502.09830
- The fact behind `kernel` is a theorem of Calczyńska-Karłowicz (1964). We did not open that paper and read about it in Alon and Füredi. The file proves a version for two families of sets. See https://web.math.princeton.edu/~nalon/PDFS/Publications/On%20the%20kernel%20of%20intersecting%20families.pdf

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos596.DoubleExponentialChromaticBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos596Five.lower
#print axioms Erdos596Five.lower
```

This is the SHA-256 of the file that was checked.

```
67ca7b98cbbabe082d97fc4fced2566722dc71750182f3479374444d12f06c4c  Main.lean
```
