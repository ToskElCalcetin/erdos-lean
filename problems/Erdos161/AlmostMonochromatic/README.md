# Erdős problem 161, AlmostMonochromatic

**Almost monochromatic sets of triples have a constant that is a single exponential in 1/ε, and this is the right dependence for 4 or more colours.**

[All results](../../../README.md), [everything on problem 161](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 161? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos161.AlmostMonochromatic.almost_monochromatic` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 114 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Colour all the triples of N points with l colours. The question is how large a set S must exist where at least a fraction 1 − ε of the triples have one colour. Logarithms are in base 2. The theorem has six parts. First, if l, h ≥ 2, n ≥ 1 and N ≥ l^(n²·l^(4l(h−2)+4)), there are a colour c and h disjoint sets of n points such that every triple with its points in three different sets has colour c. Second, for l ≥ 2 and 0 < ε ≤ 1 there is always such an S with at least l^(−6l/ε)·√(log N) points. Third, let F^(3)(n, α) be the least m for which some 2-colouring of the triples of n points gives, in every set with at least m points, at least one triple and at least a fraction α of the triples in each colour. Then F^(3)(n, α) > 2^(−12/α)·√(log n) for all n and 0 < α ≤ 1. Fourth, if l ≥ 4, K ≥ 1 and N ≤ 2^(2^K), there is one colouring where, for every 0 < ε ≤ 1/(4K), every such S has at most 3/(2ε) points. Fifth, if l ≥ 4, 0 < ε ≤ 1 and a number c is such that S with at least c·√(log N) points exists for every N and every colouring, then c ≤ (3/ε)·2^(−1/(8ε)). Sixth, with 2 colours, F^(3)(n, 0) is at least a constant times √(log n) for all n if and only if one positive constant c works in this sense for every ε > 0.

## What was known before

[Conlon, Fox and Sudakov](https://arxiv.org/abs/0901.3912) proved that such a constant c(l, ε) > 0 exists (Theorem 1). Their proof gives a double exponential in 1/ε. On pages 6 and 7 they ask for the best dependence and say that the double exponential is likely not correct. [Mubayi](https://arxiv.org/abs/2611.33108) proved the same for sets of k points and settled the problem for k ≥ 4, without an explicit constant. [Voskresenskii](https://zenodo.org/records/25470018) has a bound that is explicit in a density of cliques, and says that his constant decays like the inverse of a tower as α tends to 0. The bounds of this file are new as far as we could find. We did not see the full list of works that cite the paper of Conlon, Fox and Sudakov.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos161.AlmostMonochromatic.almost_monochromatic : (∀ (l h n N : ℕ),
    2 ≤ l →
      2 ≤ h →
        1 ≤ n →
          l ^ (n ^ 2 * l ^ (4 * l * (h - 2) + 4)) ≤ N →
            ∀ (χ : Finset (Fin N) → Fin l),
              ∃ c B,
                (∀ (i : Fin h), (B i).card = n) ∧
                  (∀ (i j : Fin h), i ≠ j → Disjoint (B i) (B j)) ∧
                    ∀ (i j k : Fin h), i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, χ {x, y, z} = c) ∧
  (∀ (l : ℕ) (ε : ℝ),
      2 ≤ l → 0 < ε → ε ≤ 1 → Erdos161.AlmostMonochromatic.AdmissibleConstant l ε (↑l ^ (-(6 * ↑l / ε)))) ∧
    (∀ (n : ℕ) (α : ℝ),
        0 < α →
          α ≤ 1 →
            2 ^ (-(12 / α)) * √(Real.logb 2 ↑n) < ↑(Erdos161.AlmostMonochromatic.balancedColoringThreshold n 3 α)) ∧
      (∀ (l K N : ℕ),
          4 ≤ l →
            1 ≤ K →
              N ≤ 2 ^ 2 ^ K →
                ∃ χ,
                  ∀ (i : Fin l) (S : Finset (Fin N)) (ε : ℝ),
                    0 < ε →
                      ε ≤ 1 / (4 * ↑K) →
                        (1 - ε) * ↑(S.card.choose 3) ≤ ↑{e ∈ powersetCard 3 S | χ e = i}.card → ↑S.card ≤ 3 / (2 * ε)) ∧
        (∀ (l : ℕ) (ε c : ℝ),
            4 ≤ l →
              0 < ε →
                ε ≤ 1 → Erdos161.AlmostMonochromatic.AdmissibleConstant l ε c → c ≤ 3 / ε * 2 ^ (-(1 / (8 * ε)))) ∧
          ((∃ a,
              0 < a ∧
                ∀ (n : ℕ), a * √(Real.logb 2 ↑n) ≤ ↑(Erdos161.AlmostMonochromatic.balancedColoringThreshold n 3 0)) ↔
            ∃ c, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → Erdos161.AlmostMonochromatic.AdmissibleConstant 2 ε c)
```

To read it:

- The points are the elements of `Fin N`, and a colouring is a function on all finite sets of points. Only its values on sets of 3 points matter.
- `h - 2` is a subtraction of natural numbers, and h ≥ 2 is assumed. For h = 2 the first part says nothing about triples.
- `6 * ↑l / ε`, `12 / α`, `1 / (4 * ↑K)`, `3 / (2 * ε)` and `1 / (8 * ε)` are divisions of real numbers. `Real.logb 2 0` is 0 in Mathlib, so the bounds are 0 for N = 0.
- A set S with at most 2 points has no triples and satisfies the condition on the fraction. The second part has content when its bound is larger than 2.
- In the fifth part, c has to serve every N.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos161.AlmostMonochromatic.balancedColoringThreshold`. `balancedColoringThreshold n r α` is F^(r)(n, α), the least m for which there is a 2-colouring of the sets of r points among n points such that every set X with at least m points contains, in each colour, at least one r-set and at least α times the number of r-sets of X. It is the definition of Formal Conjectures.
- `Erdos161.AlmostMonochromatic.AdmissibleConstant`. `AdmissibleConstant l ε c` says that for every N, every colouring of the triples of N points with l colours has a colour i and a set S with at least c·√(log₂ N) points such that at least a fraction 1 − ε of the triples of S have colour i.

## How the proof goes

For the first part, choose r = l^k blocks of the same size, with k = l(h−2)+1, such that the colour of a triple x, y, z in the blocks i < j < k depends only on x and j (`block_step`, `exists_blocks`). The blocks never shrink. Then run the argument of Ramsey from the last block, where each block loses a factor l at most k times (`exists_chain`), and pick h − 1 equal colours (`exists_transversal_blocks`). The union of h = ⌈3/ε⌉ sets has a fraction of at least 1 − 3/h of its triples in three different sets (`exists_dense_union`, `exists_strict`, `lt_threshold`). For the fourth part, take the stepping-up colouring of Erdős and Hajnal over a random colouring of pairs (`exists_graph`, `exists_coloring`). For a fixed least or greatest point x, the triples of one colour are the edges of a graph without K_(2K+1), and Turán's theorem bounds them (`card_pairs_le`, `card_triples_le`, `size_bound`). The fifth part uses it with N = 2^(2^K) and K = ⌊1/(4ε)⌋ (`admissible_le`). The sixth takes ε so small that almost one colour is one colour (`no_jump_iff`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Whether F^(3)(n, α) has a jump at α = 0. It stays open.
- The case where ε is fixed and N grows. The upper bound of the fifth part is for a constant that serves every N.
- A single exponential upper bound for the constant with 2 or 3 colours.
- The remark of the submission that the left side of the sixth part means that there is no jump at 0. It uses the theorem of Conlon, Fox and Sudakov that F^(3)(n, α) has order √(log n) for every fixed 0 < α < 1/2.
- The two remarks of the submission about an α or an ε that goes to 0 with n. They are short deductions from the second, third and fourth parts.

## Credits

- The definition `Erdos161.AlmostMonochromatic.balancedColoringThreshold` comes from [Formal Conjectures, FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean). Its comment was removed. It was moved from the namespace Hypergraph to the namespace of this file. Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
- The question on the dependence on ε, and the scheme of choosing sets of points one by one, which extends that of Erdős and Rado, are of Conlon, Fox and Sudakov. They also quote the stepping-up colouring of Erdős and Hajnal. The code of the proof was written for this result. See https://arxiv.org/abs/0901.3912

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos161.AlmostMonochromatic.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos161.AlmostMonochromatic.almost_monochromatic
#print axioms Erdos161.AlmostMonochromatic.almost_monochromatic
```

This is the SHA-256 of the file that was checked.

```
7fc7b9ca0e8183c813fa3a5889a246d169672bd3db29cea6a3af24bf1e867b56  Main.lean
```
