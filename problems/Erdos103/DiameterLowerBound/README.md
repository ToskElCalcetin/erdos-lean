# Erdős problem 103, DiameterLowerBound

**For n ≥ 10^16, n points in the plane at pairwise distance at least 1 have diameter at least √(2√3·n/π) − √3/2 + 1/100.**

[All results](../../../README.md), [everything on problem 103](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 103? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | [Cheng, Dey and Shewchuk (2013)](https://www.cs.purdue.edu/homes/tamaldey/book/Delmesh/chapter2-old.pdf), [Barbier (1860), as stated by González Merino (2023)](https://arxiv.org/abs/2309.07772), [Osserman (1978)](https://sites.math.washington.edu/~toro/Courses/20-21/MSF/osserman.pdf) |
| Theorem in Lean | `Erdos103.DiameterLowerBound.diameter_lower_bound` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 602 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | [2y8jgy](https://erdosproblemaday.com/submission/2y8jgy) |

## In words

Take a finite set A of points in the plane such that any two different points of A are at distance at least 1, and let n be the number of points of A. The diameter of A is the largest distance between two of its points. The theorem says that if n is at least 10^16, then the diameter of A is at least √(2√3·n/π) − √3/2 + 1/100. The first term is the size that comes from comparing areas with the densest packing of the plane by discs, and the point of the theorem is the constant after it. The bound with −√3/2 and without the gain of 1/100, up to a term that goes to 0, was known. The proof takes three classical theorems for granted, as the hypotheses `hDelaunay`, `hCauchy` and `hBonnesen`.

## What was known before

Problem 103 is about sets of n points in the plane at pairwise distance at least 1 with the least possible diameter D(n). It asks whether the number of different optimal sets, up to congruence, goes to infinity with n. [Jeong](https://hexagonmath.org/abs/2612.00324) proves, in Corollary 3.2, that D(n) ≥ √(2√3·n/π) − √3/2 − 3/(16·D(n)). It follows from the inequality of Groemer (1960) between the number of points, the area and the perimeter. The second question of his Open Problem 3 is whether the constant √3/2 can be improved, and the theorem here says that it can. In the other direction, his Theorem 1 gives D(n) ≤ √(2√3·n/π) − 1/250 for large n. A search by topic on 22 December 2026 found no earlier bound with a constant better than √3/2, so the theorem is new as far as we could find.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos103.DiameterLowerBound.diameter_lower_bound : Erdos103.DiameterLowerBound.DelaunayExistence →
  Erdos103.DiameterLowerBound.CauchyPerimeterBound →
    Erdos103.DiameterLowerBound.BonnesenInequality →
      ∀ (A : Finset Erdos103.DiameterLowerBound.Plane),
        Erdos103.DiameterLowerBound.UnitSeparated A →
          10 ^ 16 ≤ A.card → √(2 * √3 * ↑A.card / Real.pi) - √3 / 2 + 1 / 100 ≤ diam ↑A
```

To read it:

- The first three lines are hypotheses, and each of them is a classical theorem of other people. The file calls them `hDelaunay`, `hCauchy` and `hBonnesen`. Each name in those lines is a definition of the file that says exactly what is supposed. The conditions of the theorem are `UnitSeparated A` and `10 ^ 16 ≤ A.card`.
- `↑A.card` is the number of points of A, read as a real number. All the divisions and square roots in the conclusion are of real numbers. `1 / 100` is the real number 0.01.
- `10 ^ 16 ≤ A.card` compares natural numbers.
- `Metric.diam ↑A` is the diameter of A. Mathlib gives the value 0 to a set that is not bounded, and this does not matter here because A is finite.
- `Plane` is another name for the Euclidean plane of Mathlib, `EuclideanSpace ℝ (Fin 2)`, with its usual distance.

The statement uses these definitions from the file. `Erdos103.DiameterLowerBound.DelaunayExistence`, `Erdos103.DiameterLowerBound.CauchyPerimeterBound` and `Erdos103.DiameterLowerBound.BonnesenInequality` are explained below, under "What it takes for granted". The other names are from Mathlib.

- `Erdos103.DiameterLowerBound.Plane`. The Euclidean plane, as pairs of real numbers with the usual distance.
- `Erdos103.DiameterLowerBound.UnitSeparated`. `UnitSeparated A` says that any two different points of A are at distance at least 1.
- `Erdos103.DiameterLowerBound.IsDelaunayTriangulation`. It is used in `DelaunayExistence`. `IsDelaunayTriangulation A T` says that T is a finite family of sets of three points of A, each one the vertices of a triangle with interior points, that two triangles meet exactly in the convex hull of their common vertices, that together they cover the convex hull of A, and that for each triangle there is a circle through its three vertices with no point of A strictly inside.
- `Erdos103.DiameterLowerBound.perimeter`. It is used in `CauchyPerimeterBound` and `BonnesenInequality`. `perimeter K` is the length of the boundary of K, written as the one-dimensional Hausdorff measure of the boundary. If that measure were infinite, Lean would give the value 0. The boundary of a bounded convex set has finite length.
- `Erdos103.DiameterLowerBound.area`. It is used in `BonnesenInequality`. `area K` is the area of K, as its Lebesgue measure. A compact set has finite area.

## How the proof goes

Let K be the convex hull of A. The slack of A is (2/√3)·area(K) + perimeter(K)/2 + 1 − n, and the inequality of Groemer says that it is not negative. The file proves a stronger lower bound for the slack. First, points are added inside K until every point of K is at distance less than 1 from A (`saturate`), which keeps K and only makes n larger. Then `hDelaunay` cuts K into triangles. The slack is written as a sum over the triangles, and triangles with a large circumscribed circle pass part of their share to a neighbour (`tr_sum`). The theorem `local_bound` says that the share of each triangle is at least 1/13 of its longest side times the largest distance from one of its angles to a multiple of 60 degrees, and `gain_sum` adds these up. Next, a vertical line sweeps over K. On one side of the line, the angles of the triangles add up to the turning of the boundary of K, except for multiples of 60 degrees. So the triangles that the line cuts pay for the distance from that turning to a multiple of 60 degrees (`sweep`, `sweep_int`). If the diameter were smaller than the theorem says, `hCauchy` and `hBonnesen` would force K to be very close to a disc. For a disc the turning on one side of the line goes through all values from 0 to 360 degrees, so it is far from the multiples of 60 degrees most of the time (`disc_int`, `compare`, `round_main`). This makes the slack larger than about 0.02 times the diameter, and `final_numbers` shows that this is impossible for n ≥ 10^16. If all the points are on one line, the diameter is at least n − 1 (`collinear`).

## What it takes for granted

- `Erdos103.DiameterLowerBound.DelaunayExistence`. Every finite set A of points in the plane whose convex hull has interior points has a Delaunay triangulation. This is a finite family of triangles with vertices in A. Two of them meet only in a common vertex, in a common side, or not at all, together they cover the convex hull of A, and no point of A is strictly inside the circle through the vertices of one of them. The hypothesis asks for one such triangulation, and it may not be the only one. It is Proposition 2.6 in the authors' draft of Chapter 2 of the book, for every finite set of points in the plane. The triangulation goes back to Delaunay (1934), whose paper we did not open. This is a theorem of [Cheng, Dey and Shewchuk (2013)](https://www.cs.purdue.edu/homes/tamaldey/book/Delmesh/chapter2-old.pdf). It was published in Book, Delaunay Mesh Generation, CRC Press. It is not proved here.
- `Erdos103.DiameterLowerBound.CauchyPerimeterBound`. The perimeter of a compact convex set in the plane with interior points is at most π times its diameter. We read it as inequality (4) of González Merino, who gives it as a consequence of Barbier (1860). It also follows from the formula of Cauchy that writes the perimeter as an integral of the widths. We did not open the papers of Barbier and Cauchy. This is a theorem of [Barbier (1860), as stated by González Merino (2023)](https://arxiv.org/abs/2309.07772). It was published in J. Math. Pures Appl. 5 (1860), 273–286. It is not proved here.
- `Erdos103.DiameterLowerBound.BonnesenInequality`. For every compact convex set K in the plane with interior points there are a disc of radius r > 0 inside K and a disc of radius R that contains K, such that π²·(R − r)² is at most the square of the perimeter minus 4π times the area. The two discs may have different centres. It is inequality (4.7) of Osserman, who takes the inscribed and the circumscribed circle and says that Bonnesen proved it for convex curves. We did not open the papers of Bonnesen. This is a theorem of [Osserman (1978)](https://sites.math.washington.edu/~toro/Courses/20-21/MSF/osserman.pdf). It was published in Bull. Amer. Math. Soc. 84 (1978), 1182–1238. It is not proved here.

## What is not proved here

- The question of Problem 103. The theorem says nothing about how many optimal sets there are for each n.
- The three classical theorems named in the hypotheses. They are supposed here, and not proved.
- Theorem 2 of the submission, the inequality between the slack and the turning of the boundary for every set A that is not on a line, as a statement of its own. The file proves its main steps, `gain_sum` and `sweep_int`, and the submission has it in words.
- The corollary of the submission, that for n ≥ 10^16 an optimal set has slack at least D(n)/70.
- The first question of Open Problem 3 of Jeong, whether √(2√3·n/π) − D(n) has a limit.
- A smaller threshold. The number 10^16 was not optimized, and the theorem says nothing for smaller n.

## Credits

- The question that the theorem answers, and the bound with the constant √3/2 that it improves, are of Jeong. See https://hexagonmath.org/abs/2612.00324
- The inequality between the number of points, the area and the perimeter is a theorem of Groemer (1960). The proof here gives it again, with an extra term. See https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0073/LOG_0047.pdf
- Writing the slack as a sum over the triangles and the sides of the boundary was public before, in this discussion. See https://github.com/SzymonPawlus/clanker-solving-riemman-hypothesis-inator/issues/78
- Lemma 3.1 of Wang, Yue and Zeng is the closest earlier tool that we found. It bounds a weighted sum of angle defects by a constant times the slack for a triangulated disc. It is not used here, and the authors withdrew the paper because another proof came first. See https://arxiv.org/abs/2612.21789v1

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos103.DiameterLowerBound.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos103.DiameterLowerBound.diameter_lower_bound
#print axioms Erdos103.DiameterLowerBound.diameter_lower_bound
```

This is the SHA-256 of the file that was checked.

```
4c54de68a2c817dede8029b5ac2a7873576830292e9399f4bb8607b8397a3231  Main.lean
```
