# Erdős problem 19, EqualityCases

**For n even, which linear spaces on n points need n colours, if their large lines are pairwise disjoint or at most two.**

[All results](../../../README.md), [everything on problem 19](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 19? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos19.EqualityCases.equality_cases` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 125 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

A linear space on n points is a family of sets of at least 2 points, called lines, such that every two different points are in exactly one line. A line is large if it has 3 or more points. The chromatic index is the smallest number of colours for the lines such that two different lines that meet get different colours. Let n ≥ 2 be even, and let H be a linear space on n points whose large lines are pairwise disjoint, or are at most two. Then the chromatic index of H is n if and only if H has exactly one large line and its size is odd. In all other cases it is at most n − 1.

## What was known before

[Kirchweger, Peitl and Szeider](https://repositum.tuwien.at/handle/20.500.12708/190010) found by computer all linear spaces with at most 12 points and chromatic index n, and wrote on page 13:13 that one is almost tempted to conjecture that for n even the spaces with exactly one large line, of odd size, are the only ones. [Kang, Kelly, Kühn, Methuku and Osthus](https://arxiv.org/abs/2106.13733) asked on page 17 when equality holds. That one large line of odd size needs n colours is Theorem 22 of the first paper. Its Theorem 27 is the bound n − 1 if all lines have even size and the large ones are disjoint. [Hughes](https://zenodo.org/records/24735034) has the value for one large line, for every n. The bound n − 1 here also follows from a theorem of Chetwynd and Hilton of 1989, which this file does not use. The case of an odd number of odd large lines with at least one more large line, and the case of two large lines of any sizes that meet, are new for all even n as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos19.EqualityCases.equality_cases : ∀ {V : Type u} [inst : Fintype V] (n : ℕ),
  Fintype.card V = n →
    0 < n →
      Even n →
        ∀ (H : Finset (Finset V)),
          Erdos19.EqualityCases.IsLinearSpace H →
            (∀ A ∈ Erdos19.EqualityCases.largeLines H, ∀ B ∈ Erdos19.EqualityCases.largeLines H, A ≠ B → Disjoint A B) ∨
                (Erdos19.EqualityCases.largeLines H).card ≤ 2 →
              (Erdos19.EqualityCases.lineChromaticIndex H = n ↔
                  ∃ L, Erdos19.EqualityCases.largeLines H = {L} ∧ Odd L.card) ∧
                ((¬∃ L, Erdos19.EqualityCases.largeLines H = {L} ∧ Odd L.card) →
                  Erdos19.EqualityCases.lineChromaticIndex H ≤ n - 1)
```

To read it:

- The points are the elements of any finite type `V`, and `hV` says that there are n of them. The lines are finite sets of points, and `H` is the finite set of the lines.
- The number n is even and positive, so it is at least 2, and `n - 1` is not cut at 0. For n = 0 there are no lines, the chromatic index is 0, and the statement would be false.
- `largeLines H = {L}` says that L is the only large line of H.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos19.EqualityCases.IsLinearSpace`. `IsLinearSpace H` says that every line of H has at least 2 points and that every two different points are in exactly one line of H.
- `Erdos19.EqualityCases.largeLines`. `largeLines H` is the set of the lines of H with 3 or more points.
- `Erdos19.EqualityCases.LineColorable`. `LineColorable H m` says that the lines of H can be coloured with m colours so that two different lines that are not disjoint get different colours.
- `Erdos19.EqualityCases.lineChromaticIndex`. `lineChromaticIndex H` is the smallest m with `LineColorable H m`. There is always such an m, because one colour for each line works, so the infimum is attained.

## How the proof goes

The points go on the positions 0 to n − 1, and the pairs get the classical colouring of the complete graph with n − 1 colours (`base_inj`). Its colours 0 and 1 are the pairs of neighbours on a cycle through all the positions (`base_zero`, `base_one`). The large lines are placed as intervals and get the colours 0 and 1. A pair inside a large line is not a line, so its colour is free, and the few pairs that still clash move to colour 1 or 2 (`layout`). The places are given for disjoint lines (`disjoint_case`) and for two lines that meet (`touching_near`, `touching_far`). For one large line L of odd size, the pairs with the colour of L would split the points outside L into pairs, and their number is odd (`not_colorable`).

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The conjecture for any new n. The theorem improves no bound, because at most n colours was easy for this family.
- Three or more large lines when two of them meet, as three through one point or three that form a triangle.
- All odd n.
- The translation from the graph of the problem to linear spaces, which the submission explains.

## Credits

- The question for n even, the exception with its proof (Theorem 22), and the colouring by sums with even lines that are unions of pairs of one colour (Theorem 27) are of Kirchweger, Peitl and Szeider. The code in the file was written for this result. See https://repositum.tuwien.at/handle/20.500.12708/190010
- The general question of when equality holds is of Kang, Kelly, Kühn, Methuku and Osthus (page 17). See https://arxiv.org/abs/2106.13733

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos19.EqualityCases.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos19.EqualityCases.equality_cases
#print axioms Erdos19.EqualityCases.equality_cases
```

This is the SHA-256 of the file that was checked.

```
61afdd911fd3cca5cc944228ac9d2fefcefe318fe03108136e64296bcd503085  Main.lean
```
