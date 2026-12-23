import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Erdos612.DiameterCliqueFree

universe u

noncomputable def cubicPot (k x y : ℝ) : ℝ :=
  k / 3 * ((x + 2 * y - 1) * (1 - 2 * x - y) * (x - y)) + x * y * (x - y)

noncomputable def cutPot (k x y : ℝ) : ℝ :=
  if x + y ≤ 6 / 5 then cubicPot k x y else 0

noncomputable def cutWeight (x y : ℝ) : ℝ :=
  if x + y ≤ 6 / 5 then 9 / 2 * (x * y) else 0

theorem cubicPot_swap (k x y : ℝ) : cubicPot k y x = -cubicPot k x y := by
  unfold cubicPot
  ring

theorem disc_nonneg {s e : ℝ} (hs : 1 / 4 ≤ s) (hse : s ≤ 1 + e) (he : 0 ≤ e) (he' : e ≤ 1 / 5) :
    (3 / 2 + 13 / 4 * s + e * s - 2 * s ^ 2) ^ 2 ≤
      18 * s * (2 / 3 + (1 - s) ^ 2 + 2 * e - 3 * e * s + 4 / 3 * e ^ 2) := by
  rcases le_total s (11 / 20) with h | h
  · nlinarith [mul_nonneg he (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg he (sub_nonneg.2 hs)) (sub_nonneg.2 h), sq_nonneg (s - 1 / 2), sq_nonneg (s * (s - 1 / 2)),
      mul_nonneg he he, mul_nonneg (mul_nonneg he he) (sub_nonneg.2 hs)]
  · nlinarith [mul_nonneg he (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hse) (sub_nonneg.2 h),
      mul_nonneg (sub_nonneg.2 he') (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 he') he, mul_nonneg (sub_nonneg.2 he') (sub_nonneg.2 hse),
      mul_nonneg (mul_nonneg (sub_nonneg.2 he') (sub_nonneg.2 hse)) (sub_nonneg.2 h), sq_nonneg (s - 1), sq_nonneg (s * (s - 1)),
      mul_nonneg (mul_nonneg he (sub_nonneg.2 hse)) (sub_nonneg.2 h), sq_nonneg (s - e - 3 / 4), sq_nonneg (s * (s - e - 3 / 4))]

theorem quad_near {g b S m E : ℝ} (hm : 0 ≤ m) (hmE : m ≤ E) (hg : 0 ≤ g)
    (h1 : 0 ≤ g - b + 9 / 2 * S) (h2 : 0 ≤ 2 * g - b) :
    0 ≤ E ^ 2 * g - E * m * b + 9 / 2 * m ^ 2 * S := by
  have ht : 0 ≤ E - m := sub_nonneg.2 hmE
  have e1 : E ^ 2 * g - E * m * b + 9 / 2 * m ^ 2 * S =
      m ^ 2 * (g - b + 9 / 2 * S) + m * (E - m) * (2 * g - b) + (E - m) ^ 2 * g := by ring
  rw [e1]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h1) (mul_nonneg (mul_nonneg hm ht) h2))
    (mul_nonneg (sq_nonneg _) hg)

theorem quad_far {g b S m E : ℝ} (hg : 0 < g) (hd : b ^ 2 ≤ 18 * S * g) :
    0 ≤ E ^ 2 * g - E * m * b + 9 / 2 * m ^ 2 * S := by
  have e1 : 4 * g * (E ^ 2 * g - E * m * b + 9 / 2 * m ^ 2 * S) =
      (2 * g * E - m * b) ^ 2 + m ^ 2 * (18 * S * g - b ^ 2) := by ring
  have h4 : 0 ≤ 4 * g * (E ^ 2 * g - E * m * b + 9 / 2 * m ^ 2 * S) := by
    rw [e1]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hd))
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

theorem small_poly {s e E : ℝ} (hse : s ≤ 1 + e) (he : 0 ≤ e) (he' : e ≤ 1 / 5)
    (hE : 1 + e - s ≤ E) :
    0 ≤ E ^ 2 * (2 / 3 + (1 - s) ^ 2 + 2 * e - 3 * e * s + 4 / 3 * e ^ 2)
      - E * (1 + e - s) * (3 / 2 + 13 / 4 * s + e * s - 2 * s ^ 2) + 9 / 2 * (1 + e - s) ^ 2 * s := by
  rcases le_total s (1 / 4) with h | h
  · have p1 : 0 ≤ e * (1 / 4 - s) := mul_nonneg he (sub_nonneg.2 h)
    refine quad_near (by linarith) hE ?_ ?_ ?_
    · linarith [sq_nonneg (1 - s), sq_nonneg e]
    · linarith [sq_nonneg (s - 1 / 8), sq_nonneg e]
    · linarith [sq_nonneg (s - 1 / 4), sq_nonneg e]
  · refine quad_far ?_ (disc_nonneg h hse he he')
    nlinarith [sq_nonneg (1 - s + 7 / 4 * e), mul_nonneg he (sub_nonneg.2 he'), sq_nonneg e]

theorem big_poly {M e : ℝ} (h1 : 0 ≤ M) (h2 : 0 ≤ 6 / 5 - M) (h3 : 0 ≤ e - 1 / 5)
    (h4 : 0 ≤ 7 / 5 - M - e) :
    0 ≤ 12 * e * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * ((6 / 5 - M) * (e - 1 / 5)))
      - M * (3 / 2 + 9 / 4 * (1 + e - M) + M * (1 + e - M) - (1 + e - M) ^ 2
        + 2 * ((6 / 5 - M) * (e - 1 / 5))) := by
  linarith [(pow_nonneg h4 5), (mul_nonneg (pow_nonneg h3 3) (pow_nonneg h4 2)), (mul_nonneg h2 h3), (mul_nonneg h2 (pow_nonneg h3 2)), (mul_nonneg (mul_nonneg h2 (pow_nonneg h3 2)) (pow_nonneg h4 2)), (mul_nonneg (mul_nonneg h2 (pow_nonneg h3 3)) h4), (mul_nonneg (mul_nonneg (pow_nonneg h2 3) h3) h4), (mul_nonneg (pow_nonneg h2 4) h3), (mul_nonneg h1 h3), (mul_nonneg (mul_nonneg h1 h3) h4), (mul_nonneg (mul_nonneg h1 (pow_nonneg h3 2)) h4), (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (pow_nonneg h3 2)) h4), (mul_nonneg (mul_nonneg h1 (pow_nonneg h2 2)) (pow_nonneg h4 2)), (mul_nonneg (pow_nonneg h1 2) (pow_nonneg h3 3)), (mul_nonneg (pow_nonneg h1 3) h4), (mul_nonneg (pow_nonneg h1 3) h3), (mul_nonneg (mul_nonneg (pow_nonneg h1 3) h2) h3), (pow_nonneg h1 4), (mul_nonneg (pow_nonneg h1 4) h2)]

theorem big_coeff {M e : ℝ} (h1 : 0 ≤ M) (h3 : 0 ≤ e - 1 / 5) (h4 : 0 ≤ 7 / 5 - M - e) :
    0 ≤ 2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * ((6 / 5 - M) * (e - 1 / 5)) := by
  have he : 0 ≤ e := by linarith
  linarith [mul_nonneg he h4, sq_nonneg M, sq_nonneg e]

theorem two_light_core {k L M R e S p E : ℝ} (hk : 12 ≤ k) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (he : 0 < e) (hed : e = L + M + R - 1) (hSd : S = L + R) (hpd : p = L * R) (hEd : E = k * e)
    (hME : M ≤ E) (hLM : L + M ≤ 6 / 5) (hMR : M + R ≤ 6 / 5) :
    0 ≤ E ^ 2 * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * p)
      - E * M * (3 / 2 + 9 / 4 * S + M * S - S ^ 2 + 2 * p) + 9 / 2 * M ^ 2 * S := by
  have hS : 0 ≤ S := by linarith
  have hp : 0 ≤ p := hpd ▸ mul_nonneg hL hR
  have hE : 0 ≤ E := by rw [hEd]; positivity
  have h12 : 12 * e ≤ E := by rw [hEd]; exact mul_le_mul_of_nonneg_right hk he.le
  have hSe : S = 1 + e - M := by linarith
  have hMe : M = 1 + e - S := by linarith
  have pe : 0 ≤ 2 * p * (E * (E - M)) := by
    have := sub_nonneg.2 hME
    positivity
  rcases le_total e (1 / 5) with h | h
  · have hs := small_poly (s := S) (e := e) (E := E) (by linarith) he.le h (by linarith)
    have e1 : E ^ 2 * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * p)
        - E * M * (3 / 2 + 9 / 4 * S + M * S - S ^ 2 + 2 * p) + 9 / 2 * M ^ 2 * S =
        (E ^ 2 * (2 / 3 + (1 - S) ^ 2 + 2 * e - 3 * e * S + 4 / 3 * e ^ 2)
          - E * (1 + e - S) * (3 / 2 + 13 / 4 * S + e * S - 2 * S ^ 2) + 9 / 2 * (1 + e - S) ^ 2 * S)
          + 2 * p * (E * (E - M)) := by rw [hMe]; ring
    rw [e1]
    exact add_nonneg hs pe
  · have h2 : 0 ≤ 6 / 5 - M := by linarith
    have h3 : 0 ≤ e - 1 / 5 := by linarith
    have h4 : 0 ≤ 7 / 5 - M - e := by linarith
    have hq : (6 / 5 - M) * (e - 1 / 5) ≤ p := by
      have := mul_nonneg (sub_nonneg.2 hLM) (sub_nonneg.2 hMR)
      rw [hpd, hed]
      linarith [this]
    have hc := big_coeff hM h3 h4
    have hb := big_poly hM h2 h3 h4
    generalize (6 / 5 - M) * (e - 1 / 5) = q at hq hc hb
    have a1 := mul_nonneg (sub_nonneg.2 h12) hc
    have a2 := mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hME)
    have a3 : 0 ≤ E * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * p)
        - M * (3 / 2 + 9 / 4 * S + M * S - S ^ 2 + 2 * p) := by
      have e2 : E * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * p)
          - M * (3 / 2 + 9 / 4 * S + M * S - S ^ 2 + 2 * p) =
          (E - 12 * e) * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * q)
          + 2 * ((p - q) * (E - M))
          + (12 * e * (2 / 3 + M ^ 2 - e * (1 - M) - 2 / 3 * e ^ 2 + 2 * q)
            - M * (3 / 2 + 9 / 4 * (1 + e - M) + M * (1 + e - M) - (1 + e - M) ^ 2 + 2 * q)) := by
        rw [hSe]; ring
      rw [e2]
      linarith
    have a4 := mul_nonneg hE a3
    have a5 : 0 ≤ 9 / 2 * M ^ 2 * S := by positivity
    linarith

theorem two_light {k L M R : ℝ} (hk : 12 ≤ k) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (he : 0 < L + M + R - 1) (hME : M ≤ k * (L + M + R - 1)) (hLM : L + M ≤ 6 / 5)
    (hMR : M + R ≤ 6 / 5) :
    3 / 2 * M + (9 / 2 * (L * M) + 9 / 2 * (M * R)) / 2 + cubicPot k M R - cubicPot k L M ≤
      k * (L + M + R - 1) + (9 / 2 * (L * M) + 9 / 2 * (M * R)) * (M / (k * (L + M + R - 1))) := by
  have hE : 0 < k * (L + M + R - 1) := by positivity
  have h := two_light_core hk hL hM hR he rfl rfl rfl rfl hME hLM hMR
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hE, ← sub_nonneg]
  refine h.trans_eq ?_
  unfold cubicPot
  ring

theorem one_light {k M R : ℝ} (hk : 18 ≤ k) (hM : 0 ≤ M) (hR : 0 ≤ R) (h : M + R ≤ 6 / 5) :
    3 / 2 * M + 9 / 2 * (M * R) / 2 + cubicPot k M R ≤ k * (R + 1 / 5) := by
  have h1 : 0 ≤ R + 1 / 5 - 1 / 3 * ((M + 2 * R - 1) * (1 - 2 * M - R) * (M - R)) := by
    nlinarith [mul_nonneg hM hR, mul_nonneg hM (sub_nonneg.2 h), mul_nonneg hR (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg hM hR) (sub_nonneg.2 h), mul_nonneg hM (sq_nonneg (M - 3 / 4)),
      mul_nonneg hR (sq_nonneg (R - 1 / 2)), mul_nonneg hR (sq_nonneg (M - 1 / 2)),
      mul_nonneg hM (sq_nonneg (R - 1 / 2)), mul_nonneg hM (sq_nonneg (M + R - 3 / 4)),
      mul_nonneg hR (sq_nonneg (M + R - 3 / 4))]
  have h2 : 0 ≤ 18 * (R + 1 / 5) - 6 * ((M + 2 * R - 1) * (1 - 2 * M - R) * (M - R)) -
      3 / 2 * M - 9 / 4 * (M * R) - M * R * (M - R) := by
    nlinarith [mul_nonneg hM hR, mul_nonneg hM (sub_nonneg.2 h), mul_nonneg hR (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg hM hR) (sub_nonneg.2 h), mul_nonneg hM (sq_nonneg (M - 3 / 4)),
      mul_nonneg hR (sq_nonneg (R - 1 / 2)), mul_nonneg hR (sq_nonneg (M - 1 / 2)),
      mul_nonneg hM (sq_nonneg (R - 1 / 2)), mul_nonneg hM (sq_nonneg (M + R - 3 / 4)),
      mul_nonneg hR (sq_nonneg (M + R - 3 / 4))]
  unfold cubicPot
  linarith [mul_nonneg (sub_nonneg.2 hk) h1]

theorem cubicPot_le {k x y : ℝ} (hk : 18 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 6 / 5) :
    cubicPot k x y + 9 / 2 * (x * y) / 2 ≤ 3 / 2 * k := by
  have h1 : 0 ≤ 3 / 2 - 1 / 3 * ((x + 2 * y - 1) * (1 - 2 * x - y) * (x - y)) := by
    nlinarith [mul_nonneg hx hy, mul_nonneg hx (sub_nonneg.2 h), mul_nonneg hy (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg hx hy) (sub_nonneg.2 h), mul_nonneg hx (sq_nonneg (x - 3 / 4)),
      mul_nonneg hy (sq_nonneg (y - 1 / 2)), mul_nonneg hy (sq_nonneg (x - 1 / 2)),
      mul_nonneg hx (sq_nonneg (y - 1 / 2))]
  have h2 : 0 ≤ 27 - 6 * ((x + 2 * y - 1) * (1 - 2 * x - y) * (x - y)) -
      x * y * (x - y) - 9 / 4 * (x * y) := by
    nlinarith [mul_nonneg hx hy, mul_nonneg hx (sub_nonneg.2 h), mul_nonneg hy (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg hx hy) (sub_nonneg.2 h), mul_nonneg hx (sq_nonneg (x - 3 / 4)),
      mul_nonneg hy (sq_nonneg (y - 1 / 2)), mul_nonneg hy (sq_nonneg (x - 1 / 2)),
      mul_nonneg hx (sq_nonneg (y - 1 / 2))]
  unfold cubicPot
  linarith [mul_nonneg (sub_nonneg.2 hk) h1]

theorem cut_bound {k x y : ℝ} (hk : 18 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |cutPot k x y| + cutWeight x y / 2 ≤ 3 / 2 * k := by
  unfold cutPot cutWeight
  split_ifs with h
  · have h1 := cubicPot_le hk hx hy h
    have h2 := cubicPot_le hk hy hx (by rwa [add_comm y x])
    rw [cubicPot_swap] at h2
    have h3 : |cubicPot k x y| ≤ 3 / 2 * k - 9 / 2 * (x * y) / 2 :=
      abs_le.2 ⟨by linarith [mul_comm x y], by linarith⟩
    linarith
  · simp only [abs_zero]
    linarith

theorem local_ineq {k L M R : ℝ} (hk : 18 ≤ k) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (he : 0 < L + M + R - 1) (hME : M ≤ k * (L + M + R - 1)) :
    3 / 2 * M + (cutWeight L M + cutWeight M R) / 2 + cutPot k M R - cutPot k L M ≤
      k * (L + M + R - 1) +
        (cutWeight L M + cutWeight M R) * (M / (k * (L + M + R - 1))) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hq : 0 ≤ M / (k * (L + M + R - 1)) := div_nonneg hM (mul_pos hk0 he).le
  unfold cutPot cutWeight
  split_ifs with h1 h2 h2
  · exact two_light (by linarith) hL hM hR he hME h1 h2
  · have h3 := one_light hk hM hL (by linarith)
    rw [cubicPot_swap] at h3
    push Not at h2
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2) (mul_nonneg hL hM)) hq
    have h5 : k * (L + 1 / 5) ≤ k * (L + M + R - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    linarith [mul_comm L M]
  · have h3 := one_light hk hM hR h2
    push Not at h1
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2) (mul_nonneg hM hR)) hq
    have h5 : k * (R + 1 / 5) ≤ k * (L + M + R - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    linarith
  · push Not at h1 h2
    simp only [add_zero, zero_div, zero_mul, sub_zero]
    have h3 := mul_le_mul_of_nonneg_right hk he.le
    linarith

theorem sum_excess (m : ℕ) (k c : ℝ) (x : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m + 1), (k * (x i + x (i + 1) + x (i + 2) - 1) - c * x (i + 1)) =
      k * (3 * ∑ i ∈ Finset.range (m + 3), x i - 2 * x 0 - x 1 - x (m + 1) - 2 * x (m + 2) -
        (m + 1)) - c * (∑ i ∈ Finset.range (m + 3), x i - x 0 - x (m + 2)) := by
  have s1 : ∑ i ∈ Finset.range (m + 1), x i =
      ∑ i ∈ Finset.range (m + 3), x i - x (m + 1) - x (m + 2) := by
    rw [Finset.sum_range_succ x (m + 2), Finset.sum_range_succ x (m + 1)]
    ring
  have s2 : ∑ i ∈ Finset.range (m + 1), x (i + 1) =
      ∑ i ∈ Finset.range (m + 3), x i - x 0 - x (m + 2) := by
    rw [Finset.sum_range_succ x (m + 2), Finset.sum_range_succ' x (m + 1)]
    ring
  have s3 : ∑ i ∈ Finset.range (m + 1), x (i + 2) =
      ∑ i ∈ Finset.range (m + 3), x i - x 0 - x 1 := by
    rw [Finset.sum_range_succ' x (m + 2), Finset.sum_range_succ' (fun i => x (i + 1)) (m + 1)]
    simp only [zero_add]
    ring
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [s1, s2, s3]
  push_cast
  ring

theorem sum_bound {m : ℕ} {k c B : ℝ} (hk : 0 < k) (hck : c ≤ 2 * k)
    (A w : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ w a b)
    (hB : ∀ a b, 0 ≤ a → 0 ≤ b → |A a b| + w a b / 2 ≤ B)
    (hloc : ∀ L M R, 0 ≤ L → 0 ≤ M → 0 ≤ R → 0 < L + M + R - 1 →
      M ≤ k * (L + M + R - 1) →
      c * M + (w L M + w M R) / 2 + A M R - A L M ≤
        k * (L + M + R - 1) + (w L M + w M R) * (M / (k * (L + M + R - 1))))
    (he : ∀ i, i ≤ m → 0 < x i + x (i + 1) + x (i + 2) - 1)
    (hone : ∀ i, i ≤ m → x (i + 1) ≤ k * (x i + x (i + 1) + x (i + 2) - 1))
    (htwo : ∀ i, i + 1 ≤ m → x (i + 1) / (x i + x (i + 1) + x (i + 2) - 1) +
      x (i + 2) / (x (i + 1) + x (i + 2) + x (i + 3) - 1) ≤ k) :
    (m : ℝ) + 1 ≤ (3 - c / k) * ∑ i ∈ Finset.range (m + 3), x i + 2 * B / k := by
  have hal : ∀ i, i ≤ m → x (i + 1) / (k * (x i + x (i + 1) + x (i + 2) - 1)) ≤ 1 :=
    fun i hi => (div_le_one (mul_pos hk (he i hi))).2 (hone i hi)
  have key : ∀ j, j ≤ m →
      A (x (j + 1)) (x (j + 2)) - A (x 0) (x 1) - w (x 0) (x 1) / 2 +
        w (x (j + 1)) (x (j + 2)) *
          (1 / 2 - x (j + 1) / (k * (x j + x (j + 1) + x (j + 2) - 1)))
      ≤ ∑ i ∈ Finset.range (j + 1),
          (k * (x i + x (i + 1) + x (i + 2) - 1) - c * x (i + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hloc (x 0) (x 1) (x 2) (hx _) (hx _) (hx _) (he 0 hj) (hone 0 hj)
      have h2 := mul_le_mul_of_nonneg_left (hal 0 hj) (hw (x 0) (x 1) (hx _) (hx _))
      simp only [Finset.sum_range_one, zero_add] at h1 h2 ⊢
      generalize x 1 / (k * (x 0 + x 1 + x 2 - 1)) = q at h1 h2 ⊢
      linarith
    | succ j ih =>
      intro hj
      have h0 := ih (by omega)
      have h1 := hloc (x (j + 1)) (x (j + 2)) (x (j + 3)) (hx _) (hx _) (hx _)
        (he (j + 1) hj) (hone (j + 1) hj)
      have h2 : x (j + 1) / (k * (x j + x (j + 1) + x (j + 2) - 1)) +
          x (j + 2) / (k * (x (j + 1) + x (j + 2) + x (j + 3) - 1)) ≤ 1 := by
        have h3 := htwo j hj
        rw [mul_comm k, mul_comm k, ← div_div, ← div_div, ← add_div]
        exact (div_le_one hk).2 h3
      have h3 := mul_le_mul_of_nonneg_left h2 (hw (x (j + 1)) (x (j + 2)) (hx _) (hx _))
      rw [Finset.sum_range_succ]
      simp only [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl] at h0 h1 ⊢
      generalize x (j + 1) / (k * (x j + x (j + 1) + x (j + 2) - 1)) = q at h0 h3
      generalize x (j + 2) / (k * (x (j + 1) + x (j + 2) + x (j + 3) - 1)) = q' at h1 h3 ⊢
      linarith
  have h1 := key m le_rfl
  have h2 := mul_le_mul_of_nonneg_left (hal m le_rfl)
    (hw (x (m + 1)) (x (m + 2)) (hx _) (hx _))
  generalize x (m + 1) / (k * (x m + x (m + 1) + x (m + 2) - 1)) = q at h1 h2
  have h3 := hB (x 0) (x 1) (hx _) (hx _)
  have h4 := hB (x (m + 1)) (x (m + 2)) (hx _) (hx _)
  have h5 := le_abs_self (A (x 0) (x 1))
  have h6 := neg_abs_le (A (x (m + 1)) (x (m + 2)))
  rw [sum_excess] at h1
  generalize ∑ i ∈ Finset.range (m + 3), x i = S at h1 ⊢
  have h7 : k * ((m : ℝ) + 1) ≤ (3 * k - c) * S + 2 * B := by
    linarith [mul_nonneg (sub_nonneg.2 hck) (add_nonneg (hx 0) (hx (m + 2))),
      mul_nonneg hk.le (hx 1), mul_nonneg hk.le (hx (m + 1))]
  have h8 : (3 - c / k) * S + 2 * B / k = ((3 * k - c) * S + 2 * B) / k := by
    field_simp
  rw [h8, le_div_iff₀ hk]
  linarith

theorem share_sum {m : ℕ} {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hck : c ≤ k)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, i ≤ m → 0 < x i + x (i + 1) + x (i + 2) - 1)
    (hp : ∀ i, i ≤ m → 0 < x i + x (i + 2))
    (hstar : ∀ i, i + 1 ≤ m →
      0 ≤ (k * (x i + x (i + 1) + x (i + 2) - 1) - c * x (i + 1)) *
          (x (i + 2) / (x i + x (i + 2))) +
        (k * (x (i + 1) + x (i + 2) + x (i + 3) - 1) - c * x (i + 2)) *
          (x (i + 1) / (x (i + 1) + x (i + 3)))) :
    (m : ℝ) + 1 ≤ (3 - c / k) * ∑ i ∈ Finset.range (m + 3), x i := by
  have hq : ∀ i, i ≤ m → x (i + 2) / (x i + x (i + 2)) ≤ 1 := fun i hi =>
    (div_le_one (hp i hi)).2 (by linarith [hx i])
  have hq0 : ∀ i, i ≤ m → 0 ≤ x (i + 2) / (x i + x (i + 2)) := fun i hi =>
    div_nonneg (hx _) (hp i hi).le
  have key : ∀ j, j ≤ m →
      (k * (x j + x (j + 1) + x (j + 2) - 1) - c * x (j + 1)) *
          (x (j + 2) / (x j + x (j + 2))) - c * x 1 ≤
        ∑ i ∈ Finset.range (j + 1),
          (k * (x i + x (i + 1) + x (i + 2) - 1) - c * x (i + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := mul_nonneg (mul_nonneg hk.le (he 0 hj).le) (sub_nonneg.2 (hq 0 hj))
      have h2 := mul_nonneg (mul_nonneg hc (hx 1)) (hq0 0 hj)
      simp only [Finset.sum_range_one, zero_add] at h1 h2 ⊢
      generalize x 2 / (x 0 + x 2) = q at h1 h2 ⊢
      linarith
    | succ j ih =>
      intro hj
      have h0 := ih (by omega)
      have h1 := hstar j hj
      have h2 : x (j + 1) / (x (j + 1) + x (j + 3)) = 1 - x (j + 3) / (x (j + 1) + x (j + 3)) := by
        have h3 : 0 < x (j + 1) + x (j + 3) := hp (j + 1) hj
        field_simp
        ring
      rw [h2] at h1
      rw [Finset.sum_range_succ]
      simp only [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl] at h0 h1 ⊢
      generalize x (j + 3) / (x (j + 1) + x (j + 3)) = q at h1 ⊢
      linarith
  have h1 := key m le_rfl
  have h2 := mul_nonneg (mul_nonneg hk.le (he m le_rfl).le) (hq0 m le_rfl)
  have h3 := mul_nonneg (mul_nonneg hc (hx (m + 1))) (sub_nonneg.2 (hq m le_rfl))
  generalize x (m + 2) / (x m + x (m + 2)) = q at h1 h2 h3
  rw [sum_excess] at h1
  generalize ∑ i ∈ Finset.range (m + 3), x i = S at h1 ⊢
  have h7 : k * ((m : ℝ) + 1) ≤ (3 * k - c) * S := by
    linarith [mul_nonneg (sub_nonneg.2 hck) (add_nonneg (hx 0) (hx (m + 2))),
      mul_nonneg (sub_nonneg.2 hck) (add_nonneg (hx 1) (hx (m + 1))),
      mul_nonneg hk.le (add_nonneg (hx 0) (hx (m + 2)))]
  have h8 : (3 - c / k) * S = ((3 * k - c) * S) / k := by
    field_simp
  rw [h8, le_div_iff₀ hk]
  linarith

theorem pair_core {k b c e f : ℝ} (hk1 : 2 ≤ k) (hk2 : k ≤ 17) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hcP : c ≤ 1 + e - b) (hbQ : b ≤ 1 + f - c) (h3 : 3 * b ≤ k * e)
    (hfg : c * e ≤ f * (k * e - b)) :
    b * (k * e - 3 * b) * (1 + e - b) ≤
      (2 * (k * e) - 3 * b) * ((k * e - b) * (1 + f - c)) := by
  have hke : 2 * e ≤ k * e := mul_le_mul_of_nonneg_right hk1 he.le
  have hP : 0 < 1 + e - b := by linarith
  have hQ : 0 < 1 + f - c := by linarith
  have hw : 0 ≤ k * e - 3 * b := by linarith
  have hge : e ≤ k * e - b := by linarith
  have hg : 0 < k * e - b := by linarith
  have h1 : (k * e - b) - (1 + e - b) * (k * e - b - e) ≤ (k * e - b) * (1 + f - c) := by
    have := mul_le_mul_of_nonneg_right hcP (sub_nonneg.2 hge)
    linarith
  rcases le_total b e with h | h
  · have h2 : b * (e - b) ≤ (1 + f - c) * (e - b) :=
      mul_le_mul_of_nonneg_right hbQ (sub_nonneg.2 h)
    have h4 : e * (b * (1 + e - b)) ≤ e * ((k * e - b) * (1 + f - c)) := by
      linarith [mul_le_mul_of_nonneg_left h1 hb.le, mul_le_mul_of_nonneg_left h2 hg.le]
    have h5 := le_of_mul_le_mul_left h4 he
    have h6 : 0 < (k * e - b) * (1 + f - c) := mul_pos hg hQ
    have h7 := mul_le_mul_of_nonneg_left h5 hw
    have h8 : 0 ≤ (k * e) * ((k * e - b) * (1 + f - c)) := by positivity
    linarith
  · have h2 : e * (1 + e - b) ≤ (k * e - b) * (1 + f - c) := by
      have := mul_nonneg hg.le (sub_nonneg.2 h)
      linarith
    have h4 : b * (k * e - 3 * b) ≤ e * (2 * (k * e) - 3 * b) := by
      have h9 : 0 ≤ (k - 2) * (17 - k) := mul_nonneg (by linarith) (by linarith)
      have h10 : 0 ≤ (k - 2) * (17 - k) * (b * b) := by positivity
      have h11 : 0 ≤ k * (2 * (k * e) * e - 3 * b * e - k * b * e + 3 * (b * b)) := by
        nlinarith [sq_nonneg (4 * (k * e) - (3 + k) * b), mul_pos hb hb,
          mul_nonneg (sub_nonneg.2 hk1) (mul_pos hb hb).le]
      have h12 := nonneg_of_mul_nonneg_right h11 (by linarith)
      linarith
    have h5 : e * (b * (k * e - 3 * b) * (1 + e - b)) ≤
        e * ((2 * (k * e) - 3 * b) * ((k * e - b) * (1 + f - c))) := by
      have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb.le hw)
      have h7 := mul_le_mul_of_nonneg_right h4 (mul_pos hg hQ).le
      linarith
    exact le_of_mul_le_mul_left h5 he

theorem pair_half {k b c e f : ℝ} (hk1 : 2 ≤ k) (hk2 : k ≤ 17) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hf : 0 < f) (hcP : c ≤ 1 + e - b) (hbQ : b ≤ 1 + f - c)
    (hr : b * f + c * e ≤ k * e * f) (hlow : k * f ≤ 3 / 2 * c) :
    0 ≤ (k * e - 3 / 2 * b) * (c * (1 + f - c)) + (k * f - 3 / 2 * c) * (b * (1 + e - b)) := by
  have hfg : c * e ≤ f * (k * e - b) := by linarith
  have h3 : 3 * b ≤ k * e := by
    by_contra hcon
    push Not at hcon
    have h4 := mul_le_mul_of_nonneg_right hlow he.le
    have h5 := mul_lt_mul_of_pos_right hcon hf
    linarith
  have hg : 0 < k * e - b := by linarith
  have h1 := mul_le_mul_of_nonneg_left (pair_core hk1 hk2 hb hc he hcP hbQ h3 hfg) hc.le
  have hP : 0 < 1 + e - b := by linarith
  have h2 : (3 * c - 2 * (k * f)) * (k * e - b) ≤ c * (k * e - 3 * b) := by
    have := mul_le_mul_of_nonneg_left hfg (by linarith : 0 ≤ k)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos hb hP).le
  have h5 : 0 ≤ (k * e - b) * ((k * e - 3 / 2 * b) * (c * (1 + f - c)) +
      (k * f - 3 / 2 * c) * (b * (1 + e - b))) := by
    linarith
  exact nonneg_of_mul_nonneg_right h5 hg

theorem pair_share {k a b c d : ℝ} (hk1 : 2 ≤ k) (hk2 : k ≤ 17) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < a + b + c - 1) (hf : 0 < b + c + d - 1)
    (hr : b / (a + b + c - 1) + c / (b + c + d - 1) ≤ k) :
    0 ≤ (k * (a + b + c - 1) - 3 / 2 * b) * (c / (a + c)) +
      (k * (b + c + d - 1) - 3 / 2 * c) * (b / (b + d)) := by
  have hr' : b * (b + c + d - 1) + c * (a + b + c - 1) ≤
      k * (a + b + c - 1) * (b + c + d - 1) := by
    rw [div_add_div _ _ he.ne' hf.ne', div_le_iff₀ (mul_pos he hf)] at hr
    linarith
  have h1 : 0 ≤ (k * (a + b + c - 1) - 3 / 2 * b) * (c * (b + d)) +
      (k * (b + c + d - 1) - 3 / 2 * c) * (b * (a + c)) := by
    have e1 : 1 + (b + c + d - 1) - c = b + d := by ring
    have e2 : 1 + (a + b + c - 1) - b = a + c := by ring
    rcases le_total (k * (b + c + d - 1)) (3 / 2 * c) with h | h
    · have := pair_half hk1 hk2 hb hc he hf (by linarith) (by linarith) hr' h
      rwa [e1, e2] at this
    · rcases le_total (k * (a + b + c - 1)) (3 / 2 * b) with h' | h'
      · have := pair_half hk1 hk2 hc hb hf he (by linarith) (by linarith) (by linarith) h'
        rw [e1, e2] at this
        linarith
      · have h2 := mul_nonneg (sub_nonneg.2 h') (mul_pos hc (add_pos hb hd)).le
        have h3 := mul_nonneg (sub_nonneg.2 h) (mul_pos hb (add_pos ha hc)).le
        linarith
  have hP : 0 < a + c := by linarith
  have hQ : 0 < b + d := by linarith
  have h2 : (k * (a + b + c - 1) - 3 / 2 * b) * (c / (a + c)) +
      (k * (b + c + d - 1) - 3 / 2 * c) * (b / (b + d)) =
      ((k * (a + b + c - 1) - 3 / 2 * b) * (c * (b + d)) +
        (k * (b + c + d - 1) - 3 / 2 * c) * (b * (a + c))) / ((a + c) * (b + d)) := by
    field_simp
  rw [h2]
  exact div_nonneg h1 (mul_pos hP hQ).le

theorem two_layers {x y a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) {p q : ℝ}
    (hp : x ≤ p * a) (hsum : x + y ≤ p * a + q * b) (hpq : p + q ≤ k) :
    x / a + y / b ≤ k := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : x / a ≤ p := (div_le_iff₀ ha).2 hp
  have h2 : y ≤ (k - x / a) * b := by
    have hx : x = x / a * a := by field_simp
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hab),
      mul_nonneg (sub_nonneg.2 hpq) hb.le]
  have h3 : y / b ≤ k - x / a := (div_le_iff₀ hb).2 h2
  linarith

theorem clique_grow {V : Type u} [DecidableEq V] (G : SimpleGraph V) (S K : Finset V)
    (hK : G.IsClique (K : Set V)) :
    ∃ T : Finset V, K ⊆ T ∧ T ⊆ K ∪ S ∧ G.IsClique (T : Set V) ∧
      ∀ w ∈ S, ∃ v ∈ T, ¬ G.Adj v w := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    ((K ∪ S).powerset.filter (fun T => K ⊆ T ∧ G.IsClique (T : Set V))) Finset.card
    ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.subset_union_left,
      Finset.Subset.refl K, hK⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hT hmax
  refine ⟨T, hT.2.1, hT.1, hT.2.2, ?_⟩
  intro w hw
  by_contra hcon
  push Not at hcon
  have hwT : w ∉ T := fun h => G.irrefl (hcon w h)
  have h1 := hmax (insert w T) ⟨Finset.insert_subset (Finset.mem_union_right _ hw) hT.1,
    hT.2.1.trans (Finset.subset_insert _ _), by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hT.2.2, fun b hb _ => (hcon b hb).symm⟩⟩
  rw [Finset.card_insert_of_notMem hwT] at h1
  omega

theorem clique_cover {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k a b : ℕ} (hfree : G.CliqueFree (k + 1)) (U U' : Finset V)
    (ha : ∀ v ∈ U, ((U ∪ U').filter (fun w => ¬ G.Adj v w)).card ≤ a)
    (hb : ∀ v ∈ U', ((U ∪ U').filter (fun w => ¬ G.Adj v w)).card ≤ b) :
    ∃ p q : ℕ, p + q ≤ k ∧ U.card ≤ p * a ∧ (U ∪ U').card ≤ p * a + q * b := by
  obtain ⟨K, -, hKU, hK, hKm⟩ := clique_grow G U ∅ (by simp)
  obtain ⟨T, hKT, hTs, hT, hTm⟩ := clique_grow G U' K hK
  rw [Finset.empty_union] at hKU
  have hcK : (K.biUnion (fun v => (U ∪ U').filter (fun w => ¬ G.Adj v w))).card ≤ K.card * a :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun v hv => ha v (hKU hv))
  have hcT : ((T \ K).biUnion (fun v => (U ∪ U').filter (fun w => ¬ G.Adj v w))).card ≤
      (T \ K).card * b := by
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun v hv => hb v ?_)
    rw [Finset.mem_sdiff] at hv
    exact (Finset.mem_union.1 (hTs hv.1)).resolve_left hv.2
  have hUK : U ⊆ K.biUnion (fun v => (U ∪ U').filter (fun w => ¬ G.Adj v w)) := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hKm w hw
    exact Finset.mem_biUnion.2
      ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_union_left _ hw, hvw⟩⟩
  refine ⟨K.card, (T \ K).card, ?_, (Finset.card_le_card hUK).trans hcK, ?_⟩
  · rw [add_comm, Finset.card_sdiff_add_card_eq_card hKT]
    by_contra h
    exact hfree.mono (show k + 1 ≤ T.card by omega) T ⟨hT, rfl⟩
  · have hs : U ∪ U' ⊆ K.biUnion (fun v => (U ∪ U').filter (fun w => ¬ G.Adj v w)) ∪
        (T \ K).biUnion (fun v => (U ∪ U').filter (fun w => ¬ G.Adj v w)) := by
      intro w hw
      rcases Finset.mem_union.1 hw with h | h
      · exact Finset.mem_union_left _ (hUK h)
      · obtain ⟨v, hv, hvw⟩ := hTm w h
        by_cases hvK : v ∈ K
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2
            ⟨v, hvK, Finset.mem_filter.2 ⟨hw, hvw⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨v, Finset.mem_sdiff.2 ⟨hv, hvK⟩, Finset.mem_filter.2 ⟨hw, hvw⟩⟩)
    exact ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans
      (add_le_add hcK hcT)

noncomputable def distLayer {V : Type u} [Fintype V] (G : SimpleGraph V) (s : V) (i : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist s v = i)

theorem mem_distLayer {V : Type u} [Fintype V] (G : SimpleGraph V) (s v : V) (i : ℕ) :
    v ∈ distLayer G s i ↔ G.dist s v = i := by
  simp [distLayer]

theorem layer_prev {V : Type u} (G : SimpleGraph V) (hconn : G.Connected) (s w : V) {i : ℕ}
    (hw : G.dist s w = i + 1) : ∃ v, G.Adj v w ∧ G.dist s v = i := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w s
  rw [SimpleGraph.dist_comm, hw] at hp
  cases p with
  | nil => simp at hp
  | cons h q =>
    rename_i v
    rw [SimpleGraph.Walk.length_cons] at hp
    refine ⟨v, h.symm, ?_⟩
    have h1 := SimpleGraph.dist_le q
    rw [SimpleGraph.dist_comm] at h1
    have h2 := h.symm.diff_dist_adj (u := s)
    omega

theorem layer_nonempty {V : Type u} (G : SimpleGraph V) (hconn : G.Connected) (s t : V)
    {D : ℕ} (ht : G.dist s t = D) : ∀ j i, i + j = D → ∃ v, G.dist s v = i := by
  intro j
  induction j with
  | zero => exact fun i hi => ⟨t, by omega⟩
  | succ j ih =>
    intro i hi
    obtain ⟨w, hw⟩ := ih (i + 1) (by omega)
    obtain ⟨v, -, hv⟩ := layer_prev G hconn s w hw
    exact ⟨v, hv⟩

theorem far_count {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, d ≤ G.degree v) (s v : V) {i : ℕ}
    (hv : G.dist s v = i + 1) (S : Finset V)
    (hS : ∀ w ∈ S, G.dist s w = i ∨ G.dist s w = i + 1 ∨ G.dist s w = i + 2) :
    (S.filter (fun w => ¬ G.Adj v w)).card + d ≤
      (distLayer G s i).card + (distLayer G s (i + 1)).card + (distLayer G s (i + 2)).card := by
  have hdis : Disjoint (S.filter (fun w => ¬ G.Adj v w)) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact (Finset.mem_filter.1 hw).2 ((G.mem_neighborFinset v w).1 hw')
  have hsub : S.filter (fun w => ¬ G.Adj v w) ∪ G.neighborFinset v ⊆
      distLayer G s i ∪ distLayer G s (i + 1) ∪ distLayer G s (i + 2) := by
    intro w hw
    simp only [Finset.mem_union, mem_distLayer]
    rcases Finset.mem_union.1 hw with h | h
    · have := hS w (Finset.mem_filter.1 h).1
      tauto
    · have := ((G.mem_neighborFinset v w).1 h).diff_dist_adj (u := s)
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := Finset.card_union_le (distLayer G s i ∪ distLayer G s (i + 1)) (distLayer G s (i + 2))
  have h3 := Finset.card_union_le (distLayer G s i) (distLayer G s (i + 1))
  have h4 := hdeg v
  omega

theorem one_layer_ratio {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d : ℕ} (hfree : G.CliqueFree (k + 1))
    (hdeg : ∀ v, d ≤ G.degree v) (s : V) (i : ℕ) :
    (distLayer G s (i + 1)).card ≤ k * ((distLayer G s i).card +
      (distLayer G s (i + 1)).card + (distLayer G s (i + 2)).card - d) := by
  obtain ⟨p, q, hpq, h1, -⟩ := clique_cover G hfree (distLayer G s (i + 1)) ∅
    (a := (distLayer G s i).card + (distLayer G s (i + 1)).card +
      (distLayer G s (i + 2)).card - d) (b := 0)
    (fun v hv => by
      have := far_count G hdeg s v ((mem_distLayer G s v _).1 hv)
        (distLayer G s (i + 1) ∪ ∅) (fun w hw => by
          rw [Finset.union_empty, mem_distLayer] at hw
          omega)
      omega)
    (fun v hv => by simp at hv)
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

theorem two_layer_ratio {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d : ℕ} (hfree : G.CliqueFree (k + 1))
    (hdeg : ∀ v, d ≤ G.degree v) (s : V) (i : ℕ) {a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : (distLayer G s i).card + (distLayer G s (i + 1)).card +
      (distLayer G s (i + 2)).card = a + d)
    (hb : (distLayer G s (i + 1)).card + (distLayer G s (i + 2)).card +
      (distLayer G s (i + 3)).card = b + d) :
    ((distLayer G s (i + 1)).card : ℝ) / a + ((distLayer G s (i + 2)).card : ℝ) / b ≤ k := by
  have hdis : Disjoint (distLayer G s (i + 1)) (distLayer G s (i + 2)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_distLayer] at h1 h2
    omega
  have hA : ∀ S : Finset V, (∀ w ∈ S, G.dist s w = i + 1 ∨ G.dist s w = i + 2) →
      ∀ v ∈ distLayer G s (i + 1), (S.filter (fun w => ¬ G.Adj v w)).card ≤ a := by
    intro S hS v hv
    have := far_count G hdeg s v ((mem_distLayer G s v _).1 hv) S
      (fun w hw => by have := hS w hw; omega)
    omega
  have hB : ∀ S : Finset V, (∀ w ∈ S, G.dist s w = i + 1 ∨ G.dist s w = i + 2) →
      ∀ v ∈ distLayer G s (i + 2), (S.filter (fun w => ¬ G.Adj v w)).card ≤ b := by
    intro S hS v hv
    have := far_count G hdeg s v (i := i + 1) ((mem_distLayer G s v _).1 hv) S
      (fun w hw => by have := hS w hw; omega)
    simp only [show i + 1 + 1 = i + 2 from rfl, show i + 1 + 2 = i + 3 from rfl] at this
    omega
  rcases le_total a b with hab | hab
  · obtain ⟨p, q, hpq, h1, h2⟩ := clique_cover G hfree (distLayer G s (i + 1))
      (distLayer G s (i + 2))
      (hA _ (fun w hw => by simpa [mem_distLayer] using hw))
      (hB _ (fun w hw => by simpa [mem_distLayer] using hw))
    rw [Finset.card_union_of_disjoint hdis] at h2
    exact two_layers (p := p) (q := q) (by exact_mod_cast ha0) (by exact_mod_cast hab)
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast hpq)
  · obtain ⟨p, q, hpq, h1, h2⟩ := clique_cover G hfree (distLayer G s (i + 2))
      (distLayer G s (i + 1))
      (hB _ (fun w hw => by simpa [mem_distLayer, or_comm] using hw))
      (hA _ (fun w hw => by simpa [mem_distLayer, or_comm] using hw))
    rw [Finset.card_union_of_disjoint hdis.symm] at h2
    rw [add_comm]
    exact two_layers (p := p) (q := q) (by exact_mod_cast hb0) (by exact_mod_cast hab)
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast hpq)

theorem sum_layers {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : V)
    {D : ℕ} (hD : ∀ v, G.dist s v ≤ D) :
    ∑ i ∈ Finset.range (D + 1), (distLayer G s i).card = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun v => G.dist s v)
    (t := Finset.range (D + 1)) (fun v _ => by simpa using Nat.lt_succ_of_le (hD v))]
  rfl

theorem bound_layers {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d m : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hconn : G.Connected)
    (hfree : G.CliqueFree (k + 1)) (hdeg : ∀ v, d ≤ G.degree v) (s t : V)
    (ht : G.dist s t = m + 2) (hD : ∀ v, G.dist s v ≤ m + 2) :
    (m : ℝ) + 1 ≤ (3 - 3 / 2 / (k : ℝ)) * ((Fintype.card V : ℝ) / (d : ℝ)) + 3 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hex : ∀ i, i ≤ m → ∃ a : ℕ, 0 < a ∧ (distLayer G s i).card +
      (distLayer G s (i + 1)).card + (distLayer G s (i + 2)).card = a + d := by
    intro i hi
    obtain ⟨v, hv⟩ := layer_nonempty G hconn s t ht (m + 1 - i) (i + 1) (by omega)
    have h1 := far_count G hdeg s v hv {v} (fun w hw => by
      rw [Finset.mem_singleton] at hw
      subst hw
      omega)
    have h2 : 0 < (({v} : Finset V).filter (fun w => ¬ G.Adj v w)).card :=
      Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_singleton_self v, G.irrefl⟩⟩
    refine ⟨(distLayer G s i).card + (distLayer G s (i + 1)).card +
      (distLayer G s (i + 2)).card - d, ?_, ?_⟩ <;> omega
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, ∀ i, x i = ((distLayer G s i).card : ℝ) / d :=
    ⟨_, fun _ => rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by
    rw [hxdef]
    positivity
  have hpos : ∀ i, i ≤ m + 2 → 0 < x i := fun i hi => by
    obtain ⟨v, hv⟩ := layer_nonempty G hconn s t ht (m + 2 - i) i (by omega)
    have h1 : 0 < (distLayer G s i).card := Finset.card_pos.2 ⟨v, (mem_distLayer G s v i).2 hv⟩
    have h2 : (0 : ℝ) < ((distLayer G s i).card : ℝ) := by exact_mod_cast h1
    rw [hxdef]
    positivity
  have hred : ∀ i a : ℕ, (distLayer G s i).card + (distLayer G s (i + 1)).card +
      (distLayer G s (i + 2)).card = a + d →
      x i + x (i + 1) + x (i + 2) - 1 = (a : ℝ) / d := by
    intro i a h
    have h' : ((distLayer G s i).card : ℝ) + ((distLayer G s (i + 1)).card : ℝ) +
      ((distLayer G s (i + 2)).card : ℝ) = a + d := by exact_mod_cast h
    rw [hxdef, hxdef, hxdef, ← add_div, ← add_div, h', add_div, div_self hd0.ne']
    ring
  have he : ∀ i, i ≤ m → 0 < x i + x (i + 1) + x (i + 2) - 1 := fun i hi => by
    obtain ⟨a, ha0, ha⟩ := hex i hi
    rw [hred i a ha]
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    positivity
  have hone : ∀ i, i ≤ m → x (i + 1) ≤ k * (x i + x (i + 1) + x (i + 2) - 1) := fun i hi => by
    obtain ⟨a, ha0, ha⟩ := hex i hi
    rw [hred i a ha, ← mul_div_assoc, hxdef]
    have h1 := one_layer_ratio G hfree hdeg s i
    rw [ha, Nat.add_sub_cancel] at h1
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hd0.le
  have htwo : ∀ i, i + 1 ≤ m → x (i + 1) / (x i + x (i + 1) + x (i + 2) - 1) +
      x (i + 2) / (x (i + 1) + x (i + 2) + x (i + 3) - 1) ≤ k := fun i hi => by
    obtain ⟨a, ha0, ha⟩ := hex i (by omega)
    obtain ⟨b, hb0, hb⟩ := hex (i + 1) hi
    have hr : x (i + 1) + x (i + 2) + x (i + 3) - 1 = (b : ℝ) / d := hred (i + 1) b hb
    rw [hred i a ha, hr, hxdef, hxdef, div_div_div_cancel_right₀ hd0.ne',
      div_div_div_cancel_right₀ hd0.ne']
    exact two_layer_ratio G hfree hdeg s i ha0 hb0 ha hb
  have hsum : ∑ i ∈ Finset.range (m + 3), x i = (Fintype.card V : ℝ) / d := by
    simp only [hxdef]
    rw [← Finset.sum_div, ← sum_layers G s hD]
    push_cast
    rfl
  rw [← hsum]
  rcases Nat.lt_or_ge k 18 with h | h
  · have hk17 : (k : ℝ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ h
    have h1 := share_sum (m := m) (c := 3 / 2) hk0 (by norm_num) (by linarith) x hx he
      (fun i hi => add_pos (hpos i (by omega)) (hpos (i + 2) (by omega)))
      (fun i hi => pair_share hk2 hk17 (hpos i (by omega)) (hpos (i + 1) (by omega))
        (hpos (i + 2) (by omega)) (hpos (i + 3) (by omega)) (he i (by omega)) (he (i + 1) hi)
        (htwo i hi))
    linarith
  · have hk18 : (18 : ℝ) ≤ k := by exact_mod_cast h
    have h1 := sum_bound (m := m) (c := 3 / 2) (B := 3 / 2 * k) hk0 (by linarith)
      (cutPot k) cutWeight x hx
      (fun a b ha hb => by
        unfold cutWeight
        split_ifs
        · positivity
        · exact le_rfl)
      (fun a b ha hb => cut_bound hk18 ha hb)
      (fun L M R hL hM hR he hME => local_ineq hk18 hL hM hR he hME) he hone htwo
    have h2 : 2 * (3 / 2 * (k : ℝ)) / k = 3 := by
      field_simp
    rwa [h2] at h1

theorem diameter_cliqueFree_upper_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hconn : G.Connected)
    (hfree : G.CliqueFree (k + 1)) (hdeg : ∀ v, d ≤ G.degree v) :
    (G.diam : ℝ) ≤ (3 - 3 / (2 * (k : ℝ))) * ((Fintype.card V : ℝ) / (d : ℝ)) + 4 := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hX : 0 ≤ (Fintype.card V : ℝ) / (d : ℝ) := by positivity
  have hc : 3 / (2 * (k : ℝ)) ≤ 3 := div_le_self (by norm_num) (by linarith)
  obtain ⟨s, t, hst⟩ := G.exists_dist_eq_diam
  have hD : ∀ v, G.dist s v ≤ G.diam := fun v =>
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hconn)
  generalize G.diam = D at hst hD ⊢
  rcases Nat.lt_or_ge D 2 with h | h
  · have h1 : (D : ℝ) ≤ 4 := by exact_mod_cast (by omega : D ≤ 4)
    linarith [mul_nonneg (sub_nonneg.2 hc) hX]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h3 := bound_layers G hk hd hconn hfree hdeg s t hst hD
    rw [div_div] at h3
    push_cast
    linarith

end Erdos612.DiameterCliqueFree
