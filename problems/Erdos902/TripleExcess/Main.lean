import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

open Finset

namespace Erdos902.TripleExcess

universe u

def IsTournament {V : Type u} (G : Digraph V) : Prop :=
  (∀ a, ¬ G.Adj a a) ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ ¬ G.Adj b a)

def commonDominators {V : Type u} (G : Digraph V) (E : Finset V) : Set V :=
  {x | ∀ e ∈ E, G.Adj x e}

def EveryDominated {V : Type u} (G : Digraph V) (n K : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → K ≤ (commonDominators G E).ncard

noncomputable def colSum {V : Type u} [Fintype V] (S : V → V → ℝ) (a : V) : ℝ :=
  ∑ v, S v a

noncomputable def gram {V : Type u} [Fintype V] (S : V → V → ℝ) (a b : V) : ℝ :=
  ∑ v, S v a * S v b

noncomputable def tri {V : Type u} [Fintype V] (S : V → V → ℝ) (a b c : V) : ℝ :=
  ∑ v, S v a * S v b * S v c

theorem mono_dominated {V : Type u} [Fintype V] {G : Digraph V} {n K : ℕ}
    (hn : n ≤ Fintype.card V) (h : EveryDominated G n K) (E : Finset V) (hE : E.card ≤ n) :
    K ≤ (commonDominators G E).ncard := by
  obtain ⟨E', h1, h2⟩ := Finset.exists_superset_card_eq hE hn
  exact (h E' h2).trans (Set.ncard_le_ncard (fun x hx e he => hx e (h1 he)) (Set.toFinite _))

theorem halve {V : Type u} [Fintype V] {G : Digraph V} (hG : IsTournament G) {m K : ℕ}
    (hK : 1 ≤ K) (hm : m + 1 ≤ Fintype.card V) (h : EveryDominated G (m + 1) K) :
    EveryDominated G m (2 * K + 1) := by
  classical
  intro E hE
  obtain ⟨D, hD⟩ : ∃ D : Finset V, D = univ.filter fun x => ∀ e ∈ E, G.Adj x e := ⟨_, rfl⟩
  have hDE : commonDominators G E = (D : Set V) := by
    ext x
    simp [commonDominators, hD]
  have hpos : 0 < D.card := by
    have h1 := mono_dominated hm h E (by omega)
    rw [hDE, Set.ncard_coe_finset] at h1
    omega
  rw [hDE, Set.ncard_coe_finset]
  have key : ∀ d ∈ D, K ≤ ∑ x ∈ D, if G.Adj x d then 1 else 0 := by
    intro d hd
    have hdE : d ∉ E := fun hd' => by
      rw [hD, mem_filter] at hd
      exact hG.1 d (hd.2 d hd')
    have h1 := h (insert d E) (by rw [card_insert_of_notMem hdE, hE])
    have h2 : commonDominators G (insert d E)
        = ((D.filter fun x => G.Adj x d : Finset V) : Set V) := by
      ext x
      simp [commonDominators, hD, and_comm]
    rw [h2, Set.ncard_coe_finset, card_filter] at h1
    exact h1
  have tot : ∀ d ∈ D, (∑ x ∈ D, if G.Adj x d then 1 else 0)
      + (∑ x ∈ D, if G.Adj d x then 1 else 0) + 1 = D.card := by
    intro d hd
    have h1 : (∑ x ∈ D, if x = d then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq' D d, if_pos hd]
    calc _ = (∑ x ∈ D, if G.Adj x d then 1 else 0) + (∑ x ∈ D, if G.Adj d x then 1 else 0)
          + ∑ x ∈ D, (if x = d then 1 else 0) := by rw [h1]
      _ = ∑ _x ∈ D, 1 := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : x = d
          · subst hx
            simp [hG.1 x]
          · have := hG.2 x d hx
            by_cases h3 : G.Adj d x <;> simp [hx, h3, this]
      _ = D.card := (card_eq_sum_ones D).symm
  have s1 : ∑ d ∈ D, K ≤ ∑ d ∈ D, ∑ x ∈ D, (if G.Adj x d then 1 else 0) := sum_le_sum key
  have s2 := sum_congr rfl tot
  rw [sum_add_distrib, sum_add_distrib] at s2
  have s3 : ∑ d ∈ D, ∑ x ∈ D, (if G.Adj d x then 1 else 0)
      = ∑ d ∈ D, ∑ x ∈ D, (if G.Adj x d then 1 else 0) := sum_comm
  simp only [sum_const, smul_eq_mul] at s1 s2
  rw [s3] at s2
  refine Nat.le_of_mul_le_mul_left (?_ : D.card * (2 * K + 1) ≤ D.card * D.card) hpos
  nlinarith

theorem reduce {V : Type u} [Fintype V] {G : Digraph V} (hG : IsTournament G) (j : ℕ) :
    ∀ K : ℕ, 1 ≤ K → 3 + j ≤ Fintype.card V → EveryDominated G (3 + j) K →
      ∃ L : ℕ, 1 ≤ L ∧ L + 1 = 2 ^ j * (K + 1) ∧ EveryDominated G 3 L := by
  induction j with
  | zero => exact fun K hK _ h => ⟨K, hK, by simp, h⟩
  | succ j ih =>
    intro K hK hc h
    obtain ⟨L, h1, h2, h3⟩ := ih (2 * K + 1) (by omega) (by omega) (halve hG hK (by omega) h)
    exact ⟨L, h1, by rw [h2, pow_succ]; ring, h3⟩

theorem cube_sum {V : Type u} [Fintype V] (x : V → ℝ) :
    (∑ a, x a) ^ 3 = ∑ a, ∑ b, ∑ c, x a * x b * x c := by
  rw [pow_succ, sq, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

theorem sum_swap {V : Type u} [Fintype V] (f : V → V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ v, f a b c v = ∑ v, ∑ a, ∑ b, ∑ c, f a b c v :=
  calc _ = ∑ a, ∑ b, ∑ v, ∑ c, f a b c v :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ v, ∑ b, ∑ c, f a b c v := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem sum_cyc {V : Type u} [Fintype V] (f : V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, f b c a = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

theorem sum_cyc_two {V : Type u} [Fintype V] (f : V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, f c a b = ∑ a, ∑ b, ∑ c, f a b c :=
  (sum_cyc fun x y z => f y z x).trans (sum_cyc f)

theorem row_sum {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (v : V) : ∑ a, S v a = -colSum S v := by
  rw [colSum, ← sum_neg_distrib]
  exact sum_congr rfl fun a _ => hanti v a

theorem gram_row {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (v w : V) : gram S v w = ∑ c, S v c * S w c := by
  refine sum_congr rfl fun c _ => ?_
  rw [hanti c v, hanti c w]
  ring

theorem gram_symm {V : Type u} [Fintype V] (S : V → V → ℝ) (v w : V) :
    gram S v w = gram S w v :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem tri_cyc {V : Type u} [Fintype V] (S : V → V → ℝ) (a b c : V) :
    tri S b c a = tri S a b c :=
  sum_congr rfl fun v _ => by ring

theorem sum_colSum {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a) :
    ∑ a, colSum S a = 0 := by
  have h : ∑ a, colSum S a = -∑ a, colSum S a :=
    calc ∑ a, ∑ v, S v a = ∑ v, ∑ a, S v a := sum_comm
      _ = ∑ v, -colSum S v := sum_congr rfl fun v _ => row_sum hanti v
      _ = _ := sum_neg_distrib _
  linarith

theorem sum_gram {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a) :
    ∑ a, ∑ b, gram S a b = ∑ v, colSum S v ^ 2 :=
  calc ∑ a, ∑ b, ∑ v, S v a * S v b = ∑ a, ∑ v, ∑ b, S v a * S v b :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ v, ∑ a, ∑ b, S v a * S v b := sum_comm
    _ = ∑ v, colSum S v ^ 2 := sum_congr rfl fun v _ => by
        rw [← sum_mul_sum, row_sum hanti]
        ring

theorem sum_tri {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a) :
    ∑ a, ∑ b, ∑ c, tri S a b c = ∑ v, (-colSum S v) ^ 3 :=
  calc ∑ a, ∑ b, ∑ c, ∑ v, S v a * S v b * S v c
      = ∑ v, ∑ a, ∑ b, ∑ c, S v a * S v b * S v c := sum_swap _
    _ = _ := sum_congr rfl fun v _ => by rw [← cube_sum, row_sum hanti]

theorem sum_tri_sq {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a) :
    ∑ a, ∑ b, ∑ c, tri S a b c ^ 2 = ∑ v, ∑ w, gram S v w ^ 3 :=
  calc ∑ a, ∑ b, ∑ c, tri S a b c ^ 2
      = ∑ a, ∑ b, ∑ c, ∑ v, ∑ w, (S v a * S v b * S v c) * (S w a * S w b * S w c) := by
        simp only [tri, sq, Finset.sum_mul_sum]
    _ = ∑ v, ∑ a, ∑ b, ∑ c, ∑ w, (S v a * S v b * S v c) * (S w a * S w b * S w c) :=
        sum_swap fun a b c v => ∑ w, (S v a * S v b * S v c) * (S w a * S w b * S w c)
    _ = ∑ v, ∑ w, ∑ a, ∑ b, ∑ c, (S v a * S v b * S v c) * (S w a * S w b * S w c) :=
        sum_congr rfl fun v _ => sum_swap _
    _ = _ := sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
        rw [gram_row hanti, cube_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

theorem sum_tri_cube {V : Type u} [Fintype V] {S : V → V → ℝ}
    (hanti : ∀ a b, S a b = -S b a) : ∑ a, ∑ b, ∑ c, tri S a b c ^ 3 = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : V → V → V → V → V → V → ℝ, F = fun a b c x y z =>
      (S x a * S x b * S x c) * (S y a * S y b * S y c) * (S z a * S z b * S z c) := ⟨_, rfl⟩
  have h1 : ∑ a, ∑ b, ∑ c, tri S a b c ^ 3
      = ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z := by
    simp only [tri, cube_sum, hF]
  have h2 : ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z
      = ∑ x, ∑ y, ∑ z, ∑ a, ∑ b, ∑ c, F a b c x y z :=
    calc _ = ∑ x, ∑ a, ∑ b, ∑ c, ∑ y, ∑ z, F a b c x y z :=
          sum_swap fun a b c x => ∑ y, ∑ z, F a b c x y z
      _ = ∑ x, ∑ y, ∑ a, ∑ b, ∑ c, ∑ z, F a b c x y z :=
          sum_congr rfl fun x _ => sum_swap fun a b c y => ∑ z, F a b c x y z
      _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_swap _
  have h3 : ∀ a b c x y z, F a b c x y z = -F x y z a b c := by
    intro a b c x y z
    simp only [hF]
    rw [hanti x a, hanti x b, hanti x c, hanti y a, hanti y b, hanti y c, hanti z a, hanti z b,
      hanti z c]
    ring
  have h4 : ∑ x, ∑ y, ∑ z, ∑ a, ∑ b, ∑ c, F a b c x y z
      = -∑ x, ∑ y, ∑ z, ∑ a, ∑ b, ∑ c, F x y z a b c := by
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => h3 a b c x y z
  rw [h1]
  linarith

theorem abs_entry {V : Type u} {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) (a b : V) : |S a b| ≤ 1 := by
  by_cases h : a = b
  · subst h
    have h0 : S a a = 0 := by linarith [hanti a a]
    simp [h0]
  · exact (sq_le_one_iff_abs_le_one _).1 (hone a b h).le

theorem row_le {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    ∑ c, (∑ v, f v * S v c) ^ 2 ≤ ∑ v, ∑ w, |gram S v w| :=
  calc ∑ c, (∑ v, f v * S v c) ^ 2
      = ∑ c, ∑ v, ∑ w, (f v * S v c) * (f w * S w c) := by simp only [sq, Finset.sum_mul_sum]
    _ = ∑ v, ∑ c, ∑ w, (f v * S v c) * (f w * S w c) := sum_comm
    _ = ∑ v, ∑ w, ∑ c, (f v * S v c) * (f w * S w c) := sum_congr rfl fun v _ => sum_comm
    _ = ∑ v, ∑ w, f v * f w * gram S v w := sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
        rw [gram_row hanti, mul_sum]
        exact sum_congr rfl fun c _ => by ring
    _ ≤ _ := sum_le_sum fun v _ => sum_le_sum fun w _ => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hf v) (abs_nonneg _) (hf w))

theorem tri_row_le {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) (a b : V) :
    ∑ c, tri S a b c ^ 2 ≤ ∑ v, ∑ w, |gram S v w| :=
  row_le hanti (fun v => S v a * S v b) fun v => by
    rw [abs_mul]
    exact mul_le_one₀ (abs_entry hanti hone v a) (abs_nonneg _) (abs_entry hanti hone v b)

theorem gram_row_le {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) (a : V) :
    ∑ c, gram S a c ^ 2 ≤ ∑ v, ∑ w, |gram S v w| :=
  row_le hanti (fun v => S v a) fun v => abs_entry hanti hone v a

theorem sum_sq_colSum_le {V : Type u} [Fintype V] {S : V → V → ℝ}
    (hanti : ∀ a b, S a b = -S b a) (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) {δ N : ℝ}
    (hN : N = Fintype.card V) (hr : ∀ a, 0 ≤ colSum S a + δ) :
    ∑ a, colSum S a ^ 2 ≤ δ * N ^ 2 := by
  have hle : ∀ a, colSum S a ≤ N := fun a =>
    calc colSum S a ≤ ∑ _v : V, (1 : ℝ) :=
          sum_le_sum fun v _ => (abs_le.1 (abs_entry hanti hone v a)).2
      _ = N := by simp [hN]
  have h1 : ∑ a, colSum S a ^ 2 ≤ ∑ a, ((N - δ) * colSum S a + δ * N) :=
    sum_le_sum fun a _ => by nlinarith [mul_nonneg (sub_nonneg.2 (hle a)) (hr a)]
  rw [sum_add_distrib, ← mul_sum, sum_colSum hanti, sum_const, card_univ, nsmul_eq_mul, ← hN] at h1
  linarith

theorem sum_gram_bounds {V : Type u} [Fintype V] {S : V → V → ℝ}
    (hanti : ∀ a b, S a b = -S b a) (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) {δ N : ℝ}
    (hN : N = Fintype.card V) (hr : ∀ a, 0 ≤ colSum S a + δ)
    (hg : ∀ a b, 0 ≤ gram S a b + ((colSum S a + δ) + (colSum S b + δ))) :
    ∑ a, ∑ b, max (gram S a b) 0 ≤ 3 * δ * N ^ 2 ∧ ∑ a, ∑ b, |gram S a b| ≤ 5 * δ * N ^ 2 := by
  have h1 := sum_sq_colSum_le hanti hone hN hr
  rw [← sum_gram hanti] at h1
  have h2 : ∑ a, ∑ b, ((colSum S a + δ) + (colSum S b + δ)) = 2 * δ * N ^ 2 := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN, ← mul_sum,
      sum_colSum hanti]
    ring
  have h3 : ∑ a, ∑ b, max (gram S a b) 0
      ≤ ∑ a, ∑ b, (gram S a b + ((colSum S a + δ) + (colSum S b + δ))) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ =>
      max_le (by linarith [hr a, hr b]) (hg a b)
  have h4 : ∑ a, ∑ b, |gram S a b| = ∑ a, ∑ b, (2 * max (gram S a b) 0 - gram S a b) :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rcases le_total 0 (gram S a b) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h2 h3 h4 ⊢
  constructor <;> linarith

theorem gram_diag {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) {N : ℝ} (hN : N = Fintype.card V) (a : V) :
    gram S a a = N - 1 := by
  classical
  have h : gram S a a = ∑ v, ((1 : ℝ) - if v = a then 1 else 0) :=
    sum_congr rfl fun v _ => by
      by_cases hv : v = a
      · subst hv
        have h0 : S v v = 0 := by linarith [hanti v v]
        simp [h0]
      · rw [if_neg hv, ← sq, hone v a hv, sub_zero]
  rw [h, sum_sub_distrib, Finset.sum_ite_eq' univ a]
  simp [hN]

theorem second_moment {V : Type u} [Fintype V] {S : V → V → ℝ}
    (hanti : ∀ a b, S a b = -S b a) (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) {δ N : ℝ}
    (hN : N = Fintype.card V) (hδ : 1 ≤ δ) (hbig : 4096 * δ ^ 3 < N)
    (hr : ∀ a, 0 ≤ colSum S a + δ)
    (hg : ∀ a b, 0 ≤ gram S a b + ((colSum S a + δ) + (colSum S b + δ))) :
    0.858 * N ^ 4 ≤ ∑ a, ∑ b, ∑ c, tri S a b c ^ 2 := by
  classical
  have hδ3 : δ ≤ δ ^ 3 := le_self_pow₀ hδ (by norm_num)
  have hN0 : 4096 < N := by linarith
  have hNpos : 0 < N := by linarith
  have hA := (sum_gram_bounds hanti hone hN hr hg).2
  have hc : ∀ v, δ * ∑ w, |gram S v w| ≤ 0.035 * N ^ 2 := by
    intro v
    have h1 : (∑ w, |gram S v w|) ^ 2 ≤ N * ∑ w, gram S v w ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun w => |gram S v w|)
      simpa only [card_univ, ← hN, sq_abs] using this
    have h2 : (∑ w, |gram S v w|) ^ 2 ≤ 5 * δ * N ^ 3 :=
      calc _ ≤ N * (5 * δ * N ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left ((gram_row_le hanti hone v).trans hA) hNpos.le)
        _ = _ := by ring
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (δ * ∑ w, |gram S v w|) ^ 2 = δ ^ 2 * (∑ w, |gram S v w|) ^ 2 := by ring
      _ ≤ δ ^ 2 * (5 * δ * N ^ 3) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 5 * N ^ 3 * δ ^ 3 := by ring
      _ ≤ 5 * N ^ 3 * (N / 4096) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (0.035 * N ^ 2) ^ 2 := by nlinarith [pow_pos hNpos 4]
  have hrho : ∑ v, (colSum S v + δ) ^ 2 ≤ δ * N ^ 2 + δ ^ 2 * N := by
    have h1 := sum_sq_colSum_le hanti hone hN hr
    have h2 : ∑ v, (colSum S v + δ) ^ 2 = ∑ v, colSum S v ^ 2 + δ ^ 2 * N := by
      calc _ = ∑ v, (colSum S v ^ 2 + 2 * δ * colSum S v + δ ^ 2) :=
            sum_congr rfl fun v _ => by ring
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_colSum hanti, sum_const,
              card_univ, nsmul_eq_mul, ← hN]
            ring
    linarith
  have hloss : δ * ∑ v, ∑ w, (4 * (colSum S v + δ) ^ 2 * |gram S v w|)
      ≤ δ * (0.14 * (N ^ 4 + δ * N ^ 3)) :=
    calc _ = ∑ v, 4 * (colSum S v + δ) ^ 2 * (δ * ∑ w, |gram S v w|) := by
          simp only [mul_sum]
          exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
      _ ≤ ∑ v, 4 * (colSum S v + δ) ^ 2 * (0.035 * N ^ 2) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hc v) (by positivity)
      _ = 0.14 * N ^ 2 * ∑ v, (colSum S v + δ) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by ring
      _ ≤ 0.14 * N ^ 2 * (δ * N ^ 2 + δ ^ 2 * N) :=
          mul_le_mul_of_nonneg_left hrho (by positivity)
      _ = _ := by ring
  have hloss' := le_of_mul_le_mul_left hloss (by linarith)
  have hpt : ∀ v w, (if v = w then (N - 1) ^ 3 else 0)
      - (2 * (colSum S v + δ) ^ 2 * |gram S v w| + 2 * (colSum S w + δ) ^ 2 * |gram S w v|)
      ≤ gram S v w ^ 3 := by
    intro v w
    rw [gram_symm S w v]
    have h0 : 0 ≤ 2 * (colSum S v + δ) ^ 2 * |gram S v w|
        + 2 * (colSum S w + δ) ^ 2 * |gram S v w| := by positivity
    by_cases hvw : v = w
    · subst hvw
      rw [if_pos rfl, ← gram_diag hanti hone hN v]
      linarith
    · rw [if_neg hvw]
      rcases le_total 0 (gram S v w) with h | h
      · have := pow_nonneg h 3
        linarith
      · rw [abs_of_nonpos h]
        have h1 : -gram S v w ≤ (colSum S v + δ) + (colSum S w + δ) := by linarith [hg v w]
        have h2 : (-gram S v w) ^ 2 ≤ ((colSum S v + δ) + (colSum S w + δ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        have h3 := mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 h)
        nlinarith [mul_nonneg (neg_nonneg.2 h) (sq_nonneg ((colSum S v + δ) - (colSum S w + δ)))]
  have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) =>
    sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => hpt v w
  have hdiag : ∑ v : V, ∑ w, (if v = w then (N - 1) ^ 3 else 0) = N * (N - 1) ^ 3 := by
    simp [← hN]
  have hsw : ∑ v, ∑ w, 2 * (colSum S w + δ) ^ 2 * |gram S w v|
      = ∑ v, ∑ w, 2 * (colSum S v + δ) ^ 2 * |gram S v w| := sum_comm
  have hdb : ∑ v, ∑ w, (4 * (colSum S v + δ) ^ 2 * |gram S v w|)
      = 2 * ∑ v, ∑ w, 2 * (colSum S v + δ) ^ 2 * |gram S v w| := by
    simp only [mul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  simp only [sum_sub_distrib, sum_add_distrib] at hsum
  rw [hdiag, hsw] at hsum
  rw [sum_tri_sq hanti]
  have e1 : N * (N - 1) ^ 3 = N ^ 4 - 3 * N ^ 3 + 3 * N ^ 2 - N := by ring
  have e2 : 4096 * N ^ 3 ≤ N ^ 4 := by
    calc 4096 * N ^ 3 ≤ N * N ^ 3 := mul_le_mul_of_nonneg_right hN0.le (by positivity)
      _ = N ^ 4 := by ring
  have e3 : 4096 * (δ * N ^ 3) ≤ N ^ 4 := by
    calc 4096 * (δ * N ^ 3) = 4096 * δ * N ^ 3 := by ring
      _ ≤ N * N ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = N ^ 4 := by ring
  have e4 : N ≤ N ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have e5 : 0 < N ^ 4 := by positivity
  linarith

theorem numeric {N δ : ℝ} (hδ : 1 ≤ δ) (hbig : 4096 * δ ^ 3 < N)
    (h : (0.858 * N ^ 4) ^ 2 ≤ (N * δ ^ 3 + 24 * δ * N ^ 3) * (120 * δ ^ 2 * N ^ 4)) : False := by
  have hN : 0 < N := by linarith [pow_pos (by linarith : 0 < δ) 3]
  have h1 : 4096 * (δ ^ 3 * N ^ 7) ≤ N ^ 8 := by
    calc 4096 * (δ ^ 3 * N ^ 7) = 4096 * δ ^ 3 * N ^ 7 := by ring
      _ ≤ N * N ^ 7 := mul_le_mul_of_nonneg_right hbig.le (by positivity)
      _ = N ^ 8 := by ring
  have h2 : 4096 * (δ ^ 5 * N ^ 5) ≤ N ^ 8 := by
    have h3 : 1 ≤ N := by linarith [le_self_pow₀ hδ (by norm_num : 3 ≠ 0)]
    have h4 : δ ^ 2 ≤ N := by
      linarith [pow_le_pow_right₀ hδ (by norm_num : 2 ≤ 3), pow_pos (by linarith : 0 < δ) 3]
    calc 4096 * (δ ^ 5 * N ^ 5) = 4096 * δ ^ 3 * (δ ^ 2 * N ^ 5) := by ring
      _ ≤ N * (N * N ^ 5) := mul_le_mul hbig.le
          (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) hN.le
      _ = N ^ 7 := by ring
      _ ≤ N ^ 8 := pow_le_pow_right₀ h3 (by norm_num)
  have h4 : 0 < N ^ 8 := by positivity
  have h5 : (0.858 * N ^ 4) ^ 2 = 0.736164 * N ^ 8 := by ring
  have h6 : (N * δ ^ 3 + 24 * δ * N ^ 3) * (120 * δ ^ 2 * N ^ 4)
      = 120 * (δ ^ 5 * N ^ 5) + 2880 * (δ ^ 3 * N ^ 7) := by ring
  rw [h5, h6] at h
  linarith

theorem core {V : Type u} [Fintype V] {S : V → V → ℝ} (hanti : ∀ a b, S a b = -S b a)
    (hone : ∀ a b, a ≠ b → S a b ^ 2 = 1) {δ N : ℝ} (hN : N = Fintype.card V) (hδ : 1 ≤ δ)
    (hr : ∀ a, 0 ≤ colSum S a + δ)
    (hg : ∀ a b, 0 ≤ gram S a b + ((colSum S a + δ) + (colSum S b + δ)))
    (he : ∀ a b c, 0 ≤ tri S a b c + (gram S a b + gram S b c + gram S c a)
      + ((colSum S a + δ) + (colSum S b + δ) + (colSum S c + δ))) :
    N ≤ 4096 * δ ^ 3 := by
  by_contra hcon
  rw [not_le] at hcon
  have hNpos : 0 < N := by linarith [pow_pos (by linarith : 0 < δ) 3]
  obtain ⟨hP, hA⟩ := sum_gram_bounds hanti hone hN hr hg
  obtain ⟨W, hW⟩ : ∃ W : V → V → ℝ, W = fun a b =>
      ((colSum S a + δ) + (colSum S b + δ)) / 2 + max (gram S a b) 0 := ⟨_, rfl⟩
  have hW0 : ∀ a b, 0 ≤ W a b := fun a b => by
    rw [hW]
    exact add_nonneg (by linarith [hr a, hr b]) (le_max_right _ _)
  have hWs : ∑ a, ∑ b, W a b ≤ 4 * δ * N ^ 2 := by
    have h1 : ∑ a, ∑ b, W a b = δ * N ^ 2 + ∑ a, ∑ b, max (gram S a b) 0 := by
      simp only [hW, sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, ← hN,
        ← mul_sum, sum_colSum hanti]
      ring
    linarith
  have hX : ∀ a b c, -tri S a b c ≤ W a b + W b c + W c a := fun a b c => by
    simp only [hW]
    linarith [he a b c, le_max_left (gram S a b) 0, le_max_left (gram S b c) 0,
      le_max_left (gram S c a) 0]
  have hXs : ∑ a, ∑ b, ∑ c, (W a b + W b c + W c a) ≤ 12 * δ * N ^ 3 := by
    have h1 : ∑ a, ∑ b, ∑ _c : V, W a b = N * ∑ a, ∑ b, W a b := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← hN, ← mul_sum]
    have h2 : ∑ _a : V, ∑ b, ∑ c, W b c = ∑ a, ∑ b, ∑ _c : V, W a b :=
      sum_cyc fun a b _ => W a b
    have h3 : ∑ a, ∑ _b : V, ∑ c, W c a = ∑ a, ∑ b, ∑ _c : V, W a b :=
      sum_cyc_two fun a b _ => W a b
    have h4 : ∑ a, ∑ b, ∑ c, (W a b + W b c + W c a) = ∑ a, ∑ b, ∑ _c : V, W a b
        + ∑ _a : V, ∑ b, ∑ c, W b c + ∑ a, ∑ _b : V, ∑ c, W c a := by
      simp only [sum_add_distrib]
    rw [h4, h2, h3, h1]
    nlinarith [mul_le_mul_of_nonneg_left hWs hNpos.le]
  have hXt : ∑ a, ∑ b, ∑ c, (W a b + W b c + W c a) * tri S a b c ^ 2
      ≤ 60 * δ ^ 2 * N ^ 4 := by
    have h1 : ∑ a, ∑ b, ∑ c, W a b * tri S a b c ^ 2 ≤ 20 * δ ^ 2 * N ^ 4 :=
      calc _ ≤ ∑ a, ∑ b, W a b * (5 * δ * N ^ 2) :=
            sum_le_sum fun a _ => sum_le_sum fun b _ => by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left ((tri_row_le hanti hone a b).trans hA) (hW0 a b)
        _ = (∑ a, ∑ b, W a b) * (5 * δ * N ^ 2) := by simp only [sum_mul]
        _ ≤ 4 * δ * N ^ 2 * (5 * δ * N ^ 2) :=
            mul_le_mul_of_nonneg_right hWs (by positivity)
        _ = _ := by ring
    have h2 : ∑ a, ∑ b, ∑ c, W b c * tri S a b c ^ 2
        = ∑ a, ∑ b, ∑ c, W a b * tri S a b c ^ 2 := by
      refine Eq.trans ?_ (sum_cyc (V := V) fun a b c => W a b * tri S a b c ^ 2)
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
        rw [tri_cyc S a b c]
    have h3 : ∑ a, ∑ b, ∑ c, W c a * tri S a b c ^ 2
        = ∑ a, ∑ b, ∑ c, W a b * tri S a b c ^ 2 := by
      refine Eq.trans ?_ (sum_cyc_two (V := V) fun a b c => W a b * tri S a b c ^ 2)
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
        rw [tri_cyc S c a b]
    simp only [add_mul, sum_add_distrib]
    rw [h2, h3]
    linarith
  have hE1 : ∑ a, ∑ b, ∑ c, |tri S a b c| ≤ N * δ ^ 3 + 24 * δ * N ^ 3 := by
    have h1 : ∑ a, ∑ b, ∑ c, |tri S a b c|
        ≤ ∑ a, ∑ b, ∑ c, (tri S a b c + 2 * (W a b + W b c + W c a)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
        abs_le.2 ⟨by linarith [hX a b c, hW0 a b, hW0 b c, hW0 c a],
          by linarith [hW0 a b, hW0 b c, hW0 c a]⟩
    have h2 : ∑ a, ∑ b, ∑ c, tri S a b c ≤ N * δ ^ 3 := by
      rw [sum_tri hanti]
      calc _ ≤ ∑ _v : V, δ ^ 3 := sum_le_sum fun v _ =>
            (Odd.pow_le_pow (by decide : Odd 3)).2 (by linarith [hr v])
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← hN]
    have h3 : ∑ a, ∑ b, ∑ c, (tri S a b c + 2 * (W a b + W b c + W c a))
        = ∑ a, ∑ b, ∑ c, tri S a b c + 2 * ∑ a, ∑ b, ∑ c, (W a b + W b c + W c a) := by
      simp only [mul_sum, ← sum_add_distrib]
    linarith
  have hE3 : ∑ a, ∑ b, ∑ c, |tri S a b c| ^ 3 ≤ 120 * δ ^ 2 * N ^ 4 := by
    have h1 : ∑ a, ∑ b, ∑ c, |tri S a b c| ^ 3
        ≤ ∑ a, ∑ b, ∑ c, (tri S a b c ^ 3
          + 2 * ((W a b + W b c + W c a) * tri S a b c ^ 2)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => by
        have hx := hX a b c
        have hx0 : 0 ≤ W a b + W b c + W c a := by linarith [hW0 a b, hW0 b c, hW0 c a]
        rcases le_total 0 (tri S a b c) with h | h
        · rw [abs_of_nonneg h]
          have := mul_nonneg hx0 (sq_nonneg (tri S a b c))
          linarith
        · rw [abs_of_nonpos h]
          have := mul_le_mul_of_nonneg_right hx (sq_nonneg (tri S a b c))
          linarith [(by ring : (-tri S a b c) ^ 3 = -tri S a b c * tri S a b c ^ 2),
            (by ring : tri S a b c ^ 3 = -(-tri S a b c * tri S a b c ^ 2))]
    have h3 : ∑ a, ∑ b, ∑ c, (tri S a b c ^ 3
          + 2 * ((W a b + W b c + W c a) * tri S a b c ^ 2))
        = ∑ a, ∑ b, ∑ c, tri S a b c ^ 3
          + 2 * ∑ a, ∑ b, ∑ c, (W a b + W b c + W c a) * tri S a b c ^ 2 := by
      simp only [mul_sum, sum_add_distrib]
    rw [h3, sum_tri_cube hanti] at h1
    linarith
  have hE2 := second_moment hanti hone hN hδ hcon hr hg
  have hCS : (∑ a, ∑ b, ∑ c, tri S a b c ^ 2) ^ 2
      ≤ (∑ a, ∑ b, ∑ c, |tri S a b c|) * ∑ a, ∑ b, ∑ c, |tri S a b c| ^ 3 := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (V × V × V))
      (r := fun p => tri S p.1 p.2.1 p.2.2 ^ 2) (f := fun p => |tri S p.1 p.2.1 p.2.2|)
      (g := fun p => |tri S p.1 p.2.1 p.2.2| ^ 3) (fun p _ => abs_nonneg _)
      (fun p _ => by positivity) (fun p _ => le_of_eq (by
        rw [← sq_abs (tri S p.1 p.2.1 p.2.2)]
        ring))
    simpa only [Fintype.sum_prod_type] using this
  refine numeric hδ hcon ?_
  calc (0.858 * N ^ 4) ^ 2 ≤ (∑ a, ∑ b, ∑ c, tri S a b c ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hE2 2
    _ ≤ _ := hCS
    _ ≤ _ := mul_le_mul hE1 hE3 (by positivity) (by positivity)

open Classical in
noncomputable def signs {V : Type u} (G : Digraph V) (a b : V) : ℝ :=
  if a = b then 0 else if G.Adj a b then 1 else -1

theorem signs_anti {V : Type u} {G : Digraph V} (hG : IsTournament G) (a b : V) :
    signs G a b = -signs G b a := by
  by_cases h : a = b
  · subst h
    simp [signs]
  · have h1 := hG.2 a b h
    by_cases h2 : G.Adj b a <;> simp [signs, h, Ne.symm h, h1, h2]

theorem signs_sq {V : Type u} (G : Digraph V) (a b : V) (h : a ≠ b) : signs G a b ^ 2 = 1 := by
  by_cases h2 : G.Adj a b <;> simp [signs, h, h2]

theorem signs_adj {V : Type u} {G : Digraph V} (hG : IsTournament G) {a b : V}
    (h : G.Adj a b) : signs G a b = 1 := by
  have h1 : a ≠ b := fun h1 => hG.1 a (by rw [← h1] at h; exact h)
  simp [signs, h1, h]

theorem signs_ge {V : Type u} (G : Digraph V) (a b : V) : 0 ≤ 1 + signs G a b := by
  unfold signs
  split_ifs <;> norm_num

theorem dominators_le {V : Type u} [Fintype V] {G : Digraph V} {E : Finset V} {K : ℕ}
    (h : K ≤ (commonDominators G E).ncard) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (M : ℝ) (hM : 0 ≤ M)
    (h1 : ∀ v, (∀ e ∈ E, G.Adj v e) → M ≤ f v) : M * K ≤ ∑ v, f v := by
  classical
  have h2 : commonDominators G E
      = ((univ.filter fun x => ∀ e ∈ E, G.Adj x e : Finset V) : Set V) := by
    ext x
    simp [commonDominators]
  rw [h2, Set.ncard_coe_finset] at h
  calc M * K ≤ M * (univ.filter fun x => ∀ e ∈ E, G.Adj x e).card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h) hM
    _ = ∑ v ∈ univ.filter fun x => ∀ e ∈ E, G.Adj x e, M := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ univ.filter fun x => ∀ e ∈ E, G.Adj x e, f v :=
        sum_le_sum fun v hv => h1 v (mem_filter.1 hv).2
    _ ≤ ∑ v, f v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => hf v

theorem three_case {V : Type u} [Fintype V] {G : Digraph V} (hG : IsTournament G) {K : ℕ}
    (hK : 1 ≤ K) (hc : 3 ≤ Fintype.card V) (h : EveryDominated G 3 K) :
    (Fintype.card V : ℝ) ≤ 4096 * ((Fintype.card V : ℝ) - 8 * K) ^ 3 := by
  classical
  have h2 := halve hG hK hc h
  have h1 := halve hG (by omega) (by omega) h2
  have h0 := halve hG (by omega) (by omega) h1 ∅ card_empty
  have h0' : 2 * (2 * (2 * K + 1) + 1) + 1 ≤ Fintype.card V := by
    have e : commonDominators G ∅ = ((univ : Finset V) : Set V) := by
      ext x
      simp [commonDominators]
    rwa [e, Set.ncard_coe_finset, card_univ] at h0
  have h0r : (8 * K + 7 : ℝ) ≤ Fintype.card V := by
    have : 8 * K + 7 ≤ Fintype.card V := by omega
    exact_mod_cast this
  have ha := signs_ge G
  refine core (signs_anti hG) (signs_sq G) rfl (by linarith) ?_ ?_ ?_
  · intro a
    have h3 := dominators_le (mono_dominated (by omega) h1 {a} (by simp))
      (fun v => 1 + signs G v a) (fun v => ha v a) 2 (by norm_num)
      (fun v hv => by rw [signs_adj hG (hv a (by simp))]; norm_num)
    have e : ∑ v, (1 + signs G v a) = Fintype.card V + colSum (signs G) a := by
      simp [colSum, sum_add_distrib]
    rw [e] at h3
    push_cast at h3
    linarith
  · intro a b
    have h3 := dominators_le (mono_dominated (by omega) h2 {a, b} card_le_two)
      (fun v => (1 + signs G v a) * (1 + signs G v b))
      (fun v => mul_nonneg (ha v a) (ha v b)) 4 (by norm_num)
      (fun v hv => by
        rw [signs_adj hG (hv a (by simp)), signs_adj hG (hv b (by simp))]; norm_num)
    have e : ∑ v, (1 + signs G v a) * (1 + signs G v b)
        = Fintype.card V + colSum (signs G) a + colSum (signs G) b + gram (signs G) a b := by
      calc _ = ∑ v, (1 + signs G v a + signs G v b + signs G v a * signs G v b) :=
            sum_congr rfl fun v _ => by ring
        _ = _ := by simp [colSum, gram, sum_add_distrib]
    rw [e] at h3
    push_cast at h3
    linarith
  · intro a b c
    have h3 := dominators_le (mono_dominated hc h {a, b, c} card_le_three)
      (fun v => (1 + signs G v a) * (1 + signs G v b) * (1 + signs G v c))
      (fun v => mul_nonneg (mul_nonneg (ha v a) (ha v b)) (ha v c)) 8 (by norm_num)
      (fun v hv => by
        rw [signs_adj hG (hv a (by simp)), signs_adj hG (hv b (by simp)),
          signs_adj hG (hv c (by simp))]; norm_num)
    have e : ∑ v, (1 + signs G v a) * (1 + signs G v b) * (1 + signs G v c)
        = Fintype.card V + colSum (signs G) a + colSum (signs G) b + colSum (signs G) c
          + gram (signs G) a b + gram (signs G) b c + gram (signs G) c a
          + tri (signs G) a b c := by
      calc _ = ∑ v, (1 + signs G v a + signs G v b + signs G v c + signs G v a * signs G v b
              + signs G v b * signs G v c + signs G v c * signs G v a
              + signs G v a * signs G v b * signs G v c) :=
            sum_congr rfl fun v _ => by ring
        _ = _ := by simp [colSum, gram, tri, sum_add_distrib]
    rw [e] at h3
    linarith

theorem triple_excess (n N K : ℕ) (hn : 3 ≤ n) (hN : n ≤ N) (hK : 1 ≤ K)
    (G : Digraph (Fin N)) (hG : IsTournament G) (h : EveryDominated G n K) :
    (N : ℤ) ≤ (16 * ((N : ℤ) - 2 ^ n * ((K : ℤ) + 1) + 8)) ^ 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨L, h1, h2, h3⟩ := reduce hG j K hK (by simpa using hN) h
  have h4 := three_case hG h1 (by simp; omega) h3
  rw [Fintype.card_fin] at h4
  have h5 : (N : ℤ) ≤ 4096 * ((N : ℤ) - 8 * L) ^ 3 := by exact_mod_cast h4
  have h6 : (2 : ℤ) ^ (3 + j) * ((K : ℤ) + 1) = 8 * ((L : ℤ) + 1) := by
    have : ((L : ℤ) + 1) = 2 ^ j * ((K : ℤ) + 1) := by exact_mod_cast h2
    rw [this, pow_add]
    ring
  rw [h6]
  calc (N : ℤ) ≤ 4096 * ((N : ℤ) - 8 * L) ^ 3 := h5
    _ = _ := by ring

end Erdos902.TripleExcess
