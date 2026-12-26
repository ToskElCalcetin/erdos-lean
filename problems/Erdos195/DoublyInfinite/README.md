# Erdős problem 195, DoublyInfinite

**All integers can be listed, with no first and no last term, so that no four terms in arithmetic progression appear in order.**

[All results](../../../README.md), [everything on problem 195](../README.md), [the proof in Lean](Main.lean)

| | |
|---|---|
| Solves problem 195? | No. It is about a related question and decides no part of the problem |
| What it takes for granted | Nothing beyond Mathlib |
| Theorem in Lean | `Erdos195.DoublyInfinite.no_four_term` in [Main.lean](Main.lean) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound`, the usual ones of Lean and Mathlib |
| Checked by Lean | 26 December 2026, with Lean 4.36.0-rc1 and Mathlib [625d8914](https://github.com/leanprover-community/mathlib4/commit/625d8914199bc567cca9b91f90e8e5afafa5ae51), in 87 seconds |
| Written by | Claude Opus 5.6, an AI model |
| Reviewed by a person | No |
| Submission | Not sent yet. It will be sent with a link to this repository |

## In words

There is a one-to-one map f from the integers onto the integers, seen as a list … f(−1), f(0), f(1), … with no beginning and no end, with this property. Take any four positions i < j < k < l. The values f(i), f(j), f(k), f(l) are never of the form a, a + d, a + 2d, a + 3d with d ≠ 0. The difference d can be positive or negative, and the four positions need not be consecutive. The theorem has no hypotheses.

## What was known before

[Adenwalla](https://arxiv.org/abs/2211.04451v7) asked this in his Question 2, and proved it for five terms in place of four, in his Theorem 2. He recalls, from Davis, Entringer, Graham and Simmons (1977), that three terms cannot be avoided. [Ho](https://arxiv.org/abs/2609.12780) listed the positive integers, with a beginning, without four terms in arithmetic progression. We found no earlier answer to Question 2.

## In Lean

This is what the file proves, as Lean prints it.

```lean
Erdos195.DoublyInfinite.no_four_term : ∃ f,
  ∀ (i j k l : ℤ),
    i < j → j < k → k < l → ∀ (a d : ℤ), d ≠ 0 → ¬(f i = a ∧ f j = a + d ∧ f k = a + 2 * d ∧ f l = a + 3 * d)
```

To read it:

- `ℤ ≃ ℤ` is the type of bijections from the integers to the integers. The input of f is a position in the list, and the output is the number written there.

## How the proof goes

`Bef` is an order on the integers that compares two numbers at the first binary digit where they differ, and prefers 1 at even places and 0 at odd places. No three terms in arithmetic progression are monotone in it (`bef_two`). The list is built in stages. At each stage a finite list is followed by all the other integers in this order, without four terms in arithmetic progression. The lemma `extension` adds finitely many terms so that the remaining integers can go to the other side. The added set, `clos`, is finite because a quantity `pot` drops at every step (`pot_step`, `clos_finite`). The stages are joined in `exists_stages`, and `exists_equiv` turns the resulting order into a list indexed by the integers.

## What it takes for granted

Nothing beyond Mathlib. The theorem has no hypothesis taken from a paper.

## What is not proved here

- The question of the problem, which is about lists with a beginning. The theorem does not decide it.
- The known fact that every such list contains three terms in arithmetic progression in order. The submission quotes it from Adenwalla.

## Credits

- The method starts from Ho. A finite list followed by the other integers in a binary order, its extension in nested stages, and the comparison of the first pair and the last pair of a progression are his. See https://arxiv.org/abs/2609.12780
- The order `Bef` is the alternating order of Ignacio Rosales. He also uses that the high binary digits of an integer are constant while the preferences alternate. See https://erdosproblemaday.com/submission/pvdzm4
- Thompson proves that a closure is finite with preferences that alternate above some depth, and with a potential equal to twice a rank plus an indicator. The quantity `pot` has that form. See https://arxiv.org/abs/2609.13350
- The question is Question 2 of Adenwalla. His Theorem 2 already adds blocks to the left and to the right in turn. See https://arxiv.org/abs/2211.04451v7

## How to check it

Do this once, in the folder of the repository. It downloads a compiled Mathlib. The [first page](../../../README.md#check-it-on-your-computer) says what to install.

```
lake exe cache get
```

Then this command checks this result.

```
lake build Erdos195.DoublyInfinite.Check
```

`Build completed successfully` means that Lean accepted the proof and that it uses only the axioms in the table. Lake also prints a warning about `module`, which does not affect the check.

The file can also be checked alone, with Lean `v4.36.0-rc1` and Mathlib at commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`. Lean accepts the file if no line of the output says `error`. Warnings about style do not change the check. To print the statement and the axioms, add these lines at the end of a copy.

```lean
#check @Erdos195.DoublyInfinite.no_four_term
#print axioms Erdos195.DoublyInfinite.no_four_term
```

This is the SHA-256 of the file that was checked.

```
15d062f26f4040f262fa87e1fa654c424532af9bd5b1a1d8eb74cf9bba791302  Main.lean
```
