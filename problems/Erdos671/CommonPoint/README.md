# Erdős problem 671, CommonPoint

**One node sequence gives every compact family a common convergence point with λ_n unbounded, and no array with λ_n unbounded everywhere does so.**

[All results](../../../README.md), [everything on problem 671](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 671? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos671.CommonPoint.common_point` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 138 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

For a finite set of nodes in [−1,1], L f is the Lagrange interpolant of f and λ is the Lebesgue function, the sum of the absolute values of the fundamental polynomials. Part (a) says that there is one infinite sequence of distinct points of [−1,1] with the following property, where row n is the set of its first n terms. For every countable list of compact sets F_0, F_1, … of continuous functions on [−1,1] there is a point t, the same for all of them, where λ_n(t) is unbounded and where L_n f(t) tends to f(t), uniformly over f in F_j for each j. Part (b) is about any array with n distinct nodes in row n. If λ_n(t) is unbounded at every t in [−1,1], then there is a compact set F of continuous functions such that for every t some f in F has L_n f(t) unbounded.

## What was known before

Problem 671 is already solved. Liam Price (July 2026, with GPT Pro) and QuietMethod (July 2026, with Codex) answered both questions with yes. Erdős himself announced a yes to the first one in 1958 (Acta Math. Acad. Sci. Hungar. 9, 381–388), as [a note in the GPT-Erdos repository](https://github.com/neelsomani/gpt-erdos/blob/main/data/solutions/671/candidate_solution.md) says. We did not open his article and do not know whether it has a proof. [Colby J](https://github.com/Jxstrr0/Kelbo-Research) checked the proofs of Price and QuietMethod. We did not open the originals and know them from his notes. Their rows are chosen one by one. By Proposition 2.2 of [Bilet, Dovgoshey and Prestin](https://arxiv.org/abs/1610.05026) no point with λ_n unbounded can serve all continuous functions. They quote the theorem of Erdős and Vértesi (1980) that for every array one continuous f has L_n f unbounded almost everywhere. The theorem here is new as far as we could find. We could not open an article of Zeraoulia and Cáceres (2026, DOI 10.13140/RG.2.2.24616.84483) whose title suggests something close to part (b).

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos671.CommonPoint.common_point : (∃ x,
    Function.Injective x ∧
      ∀ (F : ℕ → Set C(Erdos671.CommonPoint.Seg, ℝ)),
        (∀ (j : ℕ), IsCompact (F j)) →
          ∃ t,
            (∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < Erdos671.CommonPoint.lam (Erdos671.CommonPoint.row x n) t) ∧
              ∀ (j : ℕ),
                ∀ ε > 0,
                  ∃ N, ∀ n ≥ N, ∀ f ∈ F j, |Erdos671.CommonPoint.interp (Erdos671.CommonPoint.row x n) f t - f t| < ε) ∧
  ∀ (X : ℕ → Finset Erdos671.CommonPoint.Seg),
    (∀ (n : ℕ), (X n).card = n) →
      (∀ (t : Erdos671.CommonPoint.Seg) (K : ℝ) (N : ℕ), ∃ n ≥ N, K < Erdos671.CommonPoint.lam (X n) t) →
        ∃ F,
          IsCompact F ∧
            ∀ (t : Erdos671.CommonPoint.Seg),
              ∃ f ∈ F, ∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < |Erdos671.CommonPoint.interp (X n) f t|
```

To read it:

- `Seg` is the interval [−1,1] of real numbers. `C(Seg, ℝ)` has the maximum norm, and `IsCompact` is compactness for it.
- `∀ K N, ∃ n ≥ N, K < …` says that the limsup is ∞.
- In (a) the sequence `x` is chosen before the sets `F`. The point `t` depends on `F` and is not claimed to be unique.
- In `ell` the nodes d and c are different, so there is no division by zero.
- In (b) the condition `(X n).card = n` is part of the statement, and the proof does not use it.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos671.CommonPoint.Seg`. The interval [−1,1] of real numbers, as a type.
- `Erdos671.CommonPoint.ell`. The fundamental polynomial of the node c for the finite set of nodes X, at the point t. It is the product of (t − d)/(c − d) over the nodes d different from c.
- `Erdos671.CommonPoint.lam`. The Lebesgue function of X at t, the sum of |ell X c t| over the nodes c.
- `Erdos671.CommonPoint.interp`. The Lagrange interpolant of f at the nodes X, at the point t, the sum of f(c) times ell X c t over the nodes c.
- `Erdos671.CommonPoint.row`. The set of the first n terms of the sequence x, which are x 0, …, x (n − 1).

## How the proof goes

For (a), the lemma `step` adds a node a very near an old node p, so that λ is large at some point near p and is 1 at p, and the intermediate value theorem gives a point y with λ(y) = K exactly. That y is the next node. The lemmas `extend` and `exists_seq` repeat this near every node, for every K, infinitely often, with λ < 2 at y in the rows between. The lemma `next_ball` gives nested closed sets, and t is a point in all of them. Between two peaks λ_n(t) < 2, and a peak is used only when `threshold` gives polynomials so near to all the functions that the error is small. For (b), the lemma `cover` finds by compactness finitely many functions that make L_n large at every point, and `part_b` sums them with small coefficients chosen one after the other. The sums form a compact set, and for each t a choice of the terms gives a function with L_n f(t) unbounded.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Question (ii) of the problem, an array with λ_n unbounded at every point such that each continuous f has a point of convergence. Price and QuietMethod answered it with yes. For one sequence of nodes it is impossible, by `node_bounded`.
- Which families F have a common point. Only countable unions of compact sets are treated.
- A common point for every countable family of functions in question (ii). It seems to follow from Price's construction, and it is not written here.

## Credits

- The questions are of Erdős. Question (i) is Problem 2.40 of Some of Paul's favorite problems (Budapest, 1999). See https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf
- The proofs of the answers that we know of are of Liam Price and of QuietMethod, and Erdős announced a yes to the first question in 1958. The frame of the proof of (a) is also in their construction, with nested intervals, rows with λ ≤ 2 near a node, at the chosen point one large row per stage and the bound with 1 + λ. We know it from the notes of Colby J. See https://github.com/Jxstrr0/Kelbo-Research
- The fact that λ_n(x) is bounded if and only if L_n f(x) tends to f(x) for all continuous f, from the theorem of Banach and Steinhaus, and the statement of the theorem of Erdős and Vértesi. The proof of (b) is a gliding hump argument, made uniform in the point by compactness. See https://arxiv.org/abs/1610.05026

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos671.CommonPoint.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos671.CommonPoint.common_point
#print axioms Erdos671.CommonPoint.common_point
```

This is the SHA-256 of the file that was checked.

```
d1232385d5f54de72a78664f88b46f086015908bf84a20703b276208e9787dc6  Main.lean
```
