# Erdős problem 580, SmallColourClass

**If n ≥ Ca, any 2a − 1 vertices of degree at least ⌊n/2⌋ − 1 force every tree on at most n/2 vertices with a colour class of size a, and 2a − 2 are not enough.**

[All results](../../../README.md), [everything on problem 580](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 580? | No, a part of it |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos580.SmallColourClass.exact_number_of_large_vertices` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 23 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 288 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

Let G be a graph with n vertices. The vertices of a tree T split into two classes such that every edge joins the two classes. Let A be one of these colour classes and let a be its size. There is an absolute constant C, the same for all graphs and all trees, with this property. Suppose that T has at most n/2 vertices and that n ≥ Ca. Suppose that L is a set of at least 2a − 1 vertices of G and that every vertex of L has at least ⌊n/2⌋ − 1 neighbours. Then G contains a copy of T in which every vertex of A is in L. The second part says that 2a − 1 cannot be made smaller, even if the vertices are asked to have n/2 neighbours. For all a ≥ 2 and q ≥ 2a + 1 there are a graph with n = 2q vertices, in which exactly 2a − 2 vertices have at least n/2 neighbours, and a tree on q vertices with a colour class of size a, such that the graph does not contain the tree.

## What was known before

The problem itself is the conjecture with n/2 vertices of degree at least n/2. [Zhao](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p27) proved it in 2011 for all large n. For trees with a small colour class it is known for every n. [Liu](https://hexagonmath.org/abs/2612.05424) has it for trees with k edges and 3a ≤ k + 4, and credits Heissan and Tiner with a ≤ k/6 + 1. So this theorem settles the problem for no new n and no new tree. What changes is how many vertices of large degree are needed. [Klimošová, Piguet and Rozhoň](https://arxiv.org/abs/1802.00679), after a question of Simonovits, conjectured the number for trees with one small class. In the case of this theorem they ask for 2a vertices if n is even and for 2a + 1 if n is odd. They proved an asymptotic form for dense graphs with slightly larger degrees, and they say that they verified the conjecture for paths and for trees of diameter at most five. Two results of [Liu](https://hexagonmath.org/abs/2612.05425), from December 2026, give parts of the first statement. Let b be the number of vertices of the other class that are not leaves. His Theorem 1.1 gives the first statement when b ≤ a/(3 + ε) and n is at least a constant times a, where the constant depends on ε. His Lemma 2.1 gives it for every tree when n ≥ 4ab + 2a. What is new, as far as we could search, is one constant C that serves for every tree. It adds the trees with b larger than about a/3 when n lies between Ca and 4ab + 2a. The second part is mostly known. For the degree ⌊n/2⌋ − 1 and even n, two disjoint copies of one graph show that 2a − 1 is needed, and they are in the paper of Klimošová, Piguet and Rozhoň. For the degree n/2, a graph in Liu's proof of his Proposition 5.2 gives the second part for q ≥ a² + 1. Zhao has the same kind of tree in a similar graph with n = 4a and fewer vertices of large degree. What we add there is a matching between the two halves, which gives the range 2a + 1 ≤ q ≤ a².

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos580.SmallColourClass.exact_number_of_large_vertices : (∃ C,
    ∀ (V : Type u) (W : Type v) [inst : Fintype V] [inst_1 : Fintype W] (G : SimpleGraph V) (T : SimpleGraph W)
      (A : Finset W) (L : Finset V),
      T.IsTree →
        Erdos580.SmallColourClass.IsColourClass T A →
          2 * Fintype.card W ≤ Fintype.card V →
            C * A.card ≤ Fintype.card V →
              2 * A.card ≤ L.card + 1 → (∀ x ∈ L, Fintype.card V / 2 ≤ G.degree x + 1) → ∃ f, ∀ x ∈ A, f x ∈ L) ∧
  ∀ (a q : ℕ),
    2 ≤ a →
      2 * a + 1 ≤ q →
        ∃ G T A,
          T.IsTree ∧
            Erdos580.SmallColourClass.IsColourClass T A ∧
              A.card = a ∧ {x | q ≤ G.degree x}.card = 2 * a - 2 ∧ ¬T.IsContained G
```

To read it:

- `Fintype.card V` is n, the number of vertices of G, and `Fintype.card W` is the number of vertices of T. The condition 2 * card W ≤ card V says that T has at most n/2 vertices.
- `Fintype.card V / 2` is a division of natural numbers, which rounds down. So `Fintype.card V / 2 ≤ G.degree x + 1` says that x has at least ⌊n/2⌋ − 1 neighbours.
- `2 * A.card ≤ L.card + 1` says that L has at least 2a − 1 vertices. It is written without a subtraction, so that nothing is cut off at 0.
- In the second part, `2 * a - 2` is a subtraction of natural numbers. It is not cut off, because a ≥ 2.
- `T.Copy G` is a map from the vertices of T to the vertices of G that sends different vertices to different vertices and edges to edges. `T.IsContained G` says that there is one.
- C is chosen before the graph, the tree and the sets. The statement does not show its value. The file proves it with 2^152, and nobody tried to make it small.
- If a = 0, the tree has a single vertex and L may be empty. The statement is still true, because n ≥ 2.

The statement uses these definitions from the file. The other names are from Mathlib.

- `Erdos580.SmallColourClass.IsColourClass`. `IsColourClass T A` says that every edge of T has exactly one of its two ends in A. For example, if T is a single edge xy, then {x} and {y} are colour classes, and the empty set and {x, y} are not. If T is a single vertex, both the empty set and the whole set are.

## How the proof goes

The leaves of T outside A can be added at the end (`red_extend`), so take them away. What is left is handled as a tree with its root in A (`PlantedTree`). The root is a leaf next to the vertex with the largest number of leaves (`red_balanced`). A partial copy grows by one vertex outside A at a time, together with all its children (`PE.extend`, `clo_induction`). If a is at most 2^147, a pair of sets of vertices with large degrees between them is enough (`trim`, `small_case`). If a is larger, let X and Y be a pair of sets that is almost as good, and find a vertex y₁ with at least a neighbours in L and almost a in X (`trimmed`). If some vertex outside A has many leaves, it goes to y₁ and its leaves go last (`heavy_leaf`). If not, there are 2 cases. In the first one, every vertex of L has many common neighbours with many others of L, and the copy can always grow (`many_good`, `grow_small`, `dense_case`). In the second one, L splits into two parts, and each part is joined to almost all of its own half of the graph (`two_clusters`). If the tree has many vertices outside A, a colouring of A with 80 colours finds places for the few vertices of L that are not joined well (`colouring`, `place_wide`, `cluster_many`). If it has few, the vertices that are not leaves are placed first, with exponential weights that keep almost every vertex of L in reach (`pick`, `skeleton`, `few_poor`), and the leaves are placed with Hall's theorem (`few_hall`, `cluster_few`). The example for the second part is `lower_example`.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The problem itself for all n. The theorem says nothing about trees whose colour classes are both larger than n/C, and it settles the problem for no new n and no new tree.
- The value of C. The submission proves the theorem with C = 2^150. The statement in Lean says only that there is a constant, and the file uses 2^152.
- The case of odd n in the second part. The example has an even number of vertices.
- The comparisons with the results of others.

## Credits

- Taking away the leaves outside A, and the plan of placing first the vertices that are not leaves and then the leaves with Hall's theorem, are as in the paper of Mingchang Liu on trees and lists of neighbours. Its Theorem 1.1 and its Lemma 2.1 already give the first part, by other proofs, when b ≤ a/(3 + ε) and when n ≥ 4ab + 2a, where b is the number of vertices outside A that are not leaves. Its proof of Proposition 5.2 already gives the second part for q ≥ a² + 1. No theorem of that paper is used. See https://hexagonmath.org/abs/2612.05425
- The count for small a follows Proposition 5.4 of Waite and Aydin. See https://arxiv.org/abs/2607.29579
- The conjecture with one small colour class, and the example with disjoint copies for the degree ⌊n/2⌋ − 1, are of Klimošová, Piguet and Rozhoň. They also suggest the stability method for dense graphs. See https://arxiv.org/abs/1802.00679
- The division into a general case and a case with two clusters is the stability method, which Zhao used for this problem. The tree of the second part, for n = 4a, and the two halves of its graph are also in his Construction 1.7, with other edges between the halves. See https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p27

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos580.SmallColourClass.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos580.SmallColourClass.exact_number_of_large_vertices
#print axioms Erdos580.SmallColourClass.exact_number_of_large_vertices
```

This is the SHA-256 of the file that was checked.

```
a77043de595daaadee8184adfbbbecbfb37766adc7e216e02f758fc24bd287c5  Main.lean
```
