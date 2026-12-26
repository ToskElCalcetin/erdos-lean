# Erdős problem 1066, NormedPlanes

**In every normed plane whose unit ball is not a parallelogram, n points at distances at least 1 have (5 − √5)n/10 points with no two at distance 1.**

[All results](../../../README.md), [everything on problem 1066](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 1066? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos1066.NormedPlanes.independent_set` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 177 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Take a real normed space E of dimension 2 in which no two unit vectors x and y have ‖x + y‖ = 2 and ‖x − y‖ = 2 at the same time. This condition says that the unit ball is not a parallelogram. Let P be a finite set of points of E, any two of them at distance at least 1. Then P has a subset S with at least (5 − √5)/10 times as many points as P, and no two points of S are at distance exactly 1. No theorem is taken for granted.

## What was known before

In the Euclidean plane this theorem is due to [Tom de Groot](https://hexagonmath.org/2612.02197v1), with the same constant, and this file does not improve it. For normed planes, Section 4.3 of the [survey of Swanepoel](https://arxiv.org/abs/1702.00066) gives n/4 for every norm, and quotes from a paper of his of 2002, which we did not open, the bound n/(4 − ε) with ε > 0 depending on the norm when the unit circle has no segment longer than 1. His Conjecture 9 asks for an ε > 0 that depends only on the length of the longest segment of the unit circle. The theorem here gives ε = (3 − √5)/2 for every norm whose unit ball is not a parallelogram, and is new for norms that are not Euclidean as far as we could find. For a parallelogram no ε > 0 is possible.

## In Lean

This is what the file proves, as Lean prints it.

```lean
@Erdos1066.NormedPlanes.independent_set : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E],
  Module.finrank ℝ E = 2 →
    (¬∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2) →
      ∀ (P : Finset E),
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ ‖x - y‖) →
          ∃ S ⊆ P, (5 - √5) / 10 * ↑P.card ≤ ↑S.card ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≠ 1
```

To read it:

- `Module.finrank ℝ E = 2` says that E has dimension 2 over the real numbers.
- `(5 - √5) / 10` is a real number, about 0.2764, and not a division of natural numbers.
- The arrow ↑ in front of `P.card` and `S.card` turns the number of points into a real number.
- The set P may be empty. Then S is empty too and the statement says 0 ≤ 0.

## How the proof goes

The plan is the one of de Groot. New here is the geometry, which has to work without angles. Unit vectors a and b with b − a of norm 1 are chosen so that the contacts avoid finitely many bad directions (`good_hexagon`, `exists_geo`). In the coordinates they give, each site has at most one neighbour in each of six cones (`NE.uniq`, `NW.uniq`). Flat contacts, and added steps between the two upper or the two lower neighbours of a site, form disjoint paths, the rows, because the vectors of two steps differ by less than 1 in norm (`Step.vec`, `Vec.close`). Contacts and steps do not cross (`touch_touch`, `Step.touch`, `Step.step`). Each row is drawn as a curve, extended a little at both ends, and the curves of different rows are disjoint. At the midpoint of a contact between two rows no third row passes between them (`wedge`, `squeeze`, `Crossing.no_middle`). `Geo.frame` collects these properties. From them `Frame.independent`, adapted from the Lean proof of de Groot, sweeps the rows from below and couples two Markov chains along alternating paths. This chooses each point with probability (5 − √5)/10, so some choice has at least that share of the points.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- Any improvement for the Euclidean plane, which is what the problem asks about. There the bound is the one of de Groot.
- The best constant for any norm.
- The remark that the condition on x and y says that the unit ball is not a parallelogram, and the comparison with Conjecture 9 of Swanepoel. They are only in words.
- For norms that are not Euclidean, a random set without two points at distance 1 that contains each point with probability (5 − √5)/10. The submission does not claim it.

## Credits

- The definition `Erdos1066.NormedPlanes.AdaptedFromDeGroot.Frame.independent` comes from [Independence in penny graphs, the Lean project of Tom de Groot, folder Penny/Lower](https://github.com/Tomodovodoo/Erdosproblems/tree/11be3dac9f0399bd7b3943d1bdcba2fcfbc899a3). This theorem and everything else in the namespace AdaptedFromDeGroot come from 16 files of his folder Penny/Lower, which are Average, Boundary, Clearance, Coordinates, Cut, Incoming, Interface, Interleave, Middle, Order, Passage, Plot, Steps, Sweep, Tracks and Transition. We modified them. They were joined in one file, without their comments, and the namespace has another name. The structure Frame was rewritten. It had two coordinates and two conditions for the Euclidean distance, and now it has two coordinates, a width k, the relations Touch and Step, and the list of properties that the rest of the argument uses. The short lemmas of Steps now read those properties from the structure, and the Euclidean computations of Coordinates, Steps, Clearance and Middle were removed. In Tracks, Plot, Middle, Incoming, Sweep and Cut the width 1/2 became k or strict inequalities became non-strict. The points may be in a type of any universe. The proof of OnTrace.apart is another one. The proof of Tracks.no_middle is also another one, and it calls a lemma that is outside this namespace and is ours. The author is Tom de Groot. His files carry no copyright line. His README says: "Tom de Groot directed the project. AI agents contributed to the mathematics, Lean development, calculations and manuscript." It also says: "This repository is licensed under the Apache License, Version 2.0 (SPDX identifier Apache-2.0)." Apache License, Version 2.0.
- The theorem for the Euclidean plane, the rows, the added steps, the sweep, the alternating paths and the coupling of two Markov chains are of Tom de Groot. See https://hexagonmath.org/2612.02197v1
- The question for normed planes is Conjecture 9 of the survey of Swanepoel. Its Section 7.1 tells the work of Brass on hexagons with vertices on the unit circle and on segments of the unit circle longer than 1, which is close to our choice of the hexagon. See https://arxiv.org/abs/1702.00066

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos1066.NormedPlanes.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos1066.NormedPlanes.independent_set
#print axioms Erdos1066.NormedPlanes.independent_set
```

This is the SHA-256 of the file that was checked.

```
d5350351e7b31a4106f90fa78cab5186185fa7a31fe583fba04c9448aafc50b6  Main.lean
```
