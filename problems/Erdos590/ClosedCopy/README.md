# Erdős problem 590, ClosedCopy

**For every finite m, every graph without K_m on the ordinals below ω^ω has an independent set that is a closed copy of ω^ω.**

[All results](../../../README.md), [everything on problem 590](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 590? | **Yes** |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos590.ClosedCopy.closed_copy` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 27 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 117 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

The ordinals below ω^ω are the points of the graph G, and G has no m points that are pairwise joined. Then there is a function f from the ordinals below ω^ω to themselves with three properties. It is strictly increasing. It is a homeomorphism onto its image, and the image is a closed set in the order topology of ω^ω. And G joins no two points of the image. So the image is a copy of ω^ω, in order and in topology, that contains all its limit points below ω^ω, and no two of its points are joined. In the notation with arrows this is ω^ω →cl (ω^ω, m)², and also ω^ω →top (ω^ω, m)². The case m = 3 says that ω^ω is a countable topological partition ordinal different from ω.

## What was known before

Problem 590 is already solved. Chang (1972) proved ω^ω → (ω^ω, 3)², Milner proved it with every finite m in place of 3, and Larson (1973) gave a short proof. We did not open these papers, and we read about them in [Džamonja, Koutsoukou-Argyraki and Paulson](https://arxiv.org/abs/2011.13218). There the independent set has the order type ω^ω and need not contain its limit points. For closed copies, [Caicedo and Hilton](https://arxiv.org/abs/1510.00078) proved bounds such as R^cl(ω^ω, 3) ≤ ω^(ω²) (Corollary 10.5) and asked if there is a countable topological partition ordinal other than ω (Question 11.2). [Duman, Gönül, Kaya, Saxena and Tamer](https://arxiv.org/abs/2604.23433) wrote in April 2026 that the question remains open. The theorem answers it with yes. It is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos590.ClosedCopy.closed_copy : ∀ (m : ℕ) (G : SimpleGraph ↑(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0))),
  G.CliqueFree m →
    ∃ f,
      StrictMono f ∧
        Topology.IsClosedEmbedding f ∧ ∀ (x y : ↑(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0))), ¬G.Adj (f x) (f y)
```

To read it:

- `Set.Iio (ω ^ ω)` is the set of the ordinals below ω^ω. Its topology is the one it has inside the ordinals, which is its order topology.
- `G.CliqueFree m` says that no m vertices of G are pairwise joined. `G.Adj a b` says that a and b are joined.
- `Topology.IsClosedEmbedding f` says that f is a homeomorphism onto its image and that the image is closed. In particular f is continuous.
- A red and blue colouring of the pairs is the same as a graph, with the blue pairs as edges.

## How the proof goes

Lengths and entries of finite lists are chosen one after the other with a nonprincipal ultrafilter. A type of pair says how two lists grow by turns and to which lengths, and it has a colour. The lemma `same` treats two lists with a common start. If such a type were blue, then a list that keeps growing, with a new list that leaves it in every round, would give a clique of any size (`chain`). The lemma `cross` treats lists with different roots, and builds the clique in rounds (`pick`, `rounds`), as Larson does. So all types are red in a graph without K_m. The lemma `tree` then builds, one node at a time, a tree of lists that are pairwise not joined, with roots of every finite height and infinitely many children for each node of positive height. Each list gives an ordinal below ω^ω, and the lemma `frame` says that the points of the children converge to the point of their parent. So the set of these points is closed (`Frame.closed`), and by induction on the height its order type is ω^ω (`Frame.enum_le`). The function f is the enumeration of this set.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The problem was solved in 1972. The case m = 3 of the theorem contains its statement, and what is new is that the copy is closed.
- The other countable candidates for a topological partition ordinal, ω^(ω²) and the ordinals ω^(ω^(ω^β)).
- That R^cl(ω^ω, m) and R^top(ω^ω, m) are not smaller than ω^ω for m ≥ 2. This holds because no smaller ordinal contains a copy of ω^ω, and it is not in Lean.

## Credits

- The way to treat two lists with different roots is of Larson. She sorts the pairs by blocks that alternate, with the lengths below the entries, and gets for each type an m-element set whose pairs all have that type. The lemmas `pick`, `rounds` and `cross` do this with an ultrafilter. We did not open her paper, and we read about it in section 3.2 of the paper of Džamonja, Koutsoukou-Argyraki and Paulson. See https://arxiv.org/abs/2011.13218
- The question, the relation for closed copies, the use of a nonprincipal ultrafilter in this subject (section 7) and the tree order on the ordinals (section 8) are in Caicedo and Hilton. See https://arxiv.org/abs/1510.00078
- Mermelstein uses the same tree order to thin out closed sets of ordinals below ω^ω, and he sorts the colours of pairs below one ordinal δ < ω^ω (Proposition 3.11). See https://arxiv.org/abs/1702.03878

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos590.ClosedCopy.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos590.ClosedCopy.closed_copy
#print axioms Erdos590.ClosedCopy.closed_copy
```

This is the SHA-256 of the file that was checked.

```
05becd153d855da17516583da912fc7b3b218a7dfae64acceab375277ce12d81  Main.lean
```
