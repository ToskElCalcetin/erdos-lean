import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

open MeasureTheory Metric Set
open scoped Real

namespace Erdos103.DiameterLowerBound

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def UnitSeparated (A : Finset Plane) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q

noncomputable def area (K : Set Plane) : ℝ := (volume K).toReal

noncomputable def perimeter (K : Set Plane) : ℝ :=
  (Measure.hausdorffMeasure 1 (frontier K)).toReal

structure IsDelaunayTriangulation (A : Finset Plane) (T : Finset (Finset Plane)) : Prop where
  subset : ∀ t ∈ T, t ⊆ A
  card_eq : ∀ t ∈ T, t.card = 3
  nondegenerate : ∀ t ∈ T, (interior (convexHull ℝ (t : Set Plane))).Nonempty
  face_to_face : ∀ s ∈ T, ∀ t ∈ T,
    convexHull ℝ (s : Set Plane) ∩ convexHull ℝ (t : Set Plane)
      = convexHull ℝ ((s ∩ t : Finset Plane) : Set Plane)
  covers : (⋃ t ∈ T, convexHull ℝ (t : Set Plane)) = convexHull ℝ (A : Set Plane)
  empty_disc : ∀ t ∈ T, ∃ z : Plane, ∃ R : ℝ,
    (∀ p ∈ t, dist p z = R) ∧ ∀ p ∈ A, R ≤ dist p z

def DelaunayExistence : Prop :=
  ∀ A : Finset Plane, (interior (convexHull ℝ (A : Set Plane))).Nonempty →
    ∃ T : Finset (Finset Plane), IsDelaunayTriangulation A T

def CauchyPerimeterBound : Prop :=
  ∀ K : Set Plane, Convex ℝ K → IsCompact K → (interior K).Nonempty →
    perimeter K ≤ π * diam K

def BonnesenInequality : Prop :=
  ∀ K : Set Plane, Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ x y : Plane, ∃ r R : ℝ, 0 < r ∧ closedBall x r ⊆ K ∧ K ⊆ closedBall y R ∧
      π ^ 2 * (R - r) ^ 2 ≤ perimeter K ^ 2 - 4 * π * area K

section

open Real MeasureTheory Set

noncomputable def dz (x : ℝ) : ℝ := ‖(x : AddCircle (π / 3))‖

theorem dz_nonneg (x : ℝ) : 0 ≤ dz x := norm_nonneg _

theorem dz_le_abs (x : ℝ) : dz x ≤ |x| := by
  have h := AddCircle.norm_eq (π / 3) (x := x)
  rw [dz, h]
  have := round_le ((π / 3)⁻¹ * x) 0
  have hp : (0 : ℝ) < π / 3 := by positivity
  have e1 : x - round ((π / 3)⁻¹ * x) * (π / 3) = (π / 3) * ((π / 3)⁻¹ * x - round ((π / 3)⁻¹ * x)) := by
    field_simp
  have e2 : |x| = (π / 3) * |(π / 3)⁻¹ * x| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hp)]; field_simp
  rw [e1, abs_mul, abs_of_pos hp, e2]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  simpa using this

theorem dz_add_int (x : ℝ) (k : ℤ) : dz (x + k * (π / 3)) = dz x := by
  have : ((k * (π / 3) : ℝ) : AddCircle (π / 3)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
  rw [dz, dz, AddCircle.coe_add, this, add_zero]

theorem dz_le_sub (x : ℝ) (k : ℤ) : dz x ≤ |x - k * (π / 3)| := by
  have h := dz_add_int x (-k)
  rw [← h]
  refine (dz_le_abs _).trans (le_of_eq ?_)
  push_cast; ring_nf

theorem dz_le (x : ℝ) : dz x ≤ π / 6 := by
  have hp : (π / 3) ≠ 0 := by positivity
  have h := AddCircle.norm_le_half_period (π / 3) (x := (x : AddCircle (π / 3))) hp
  rw [abs_of_pos (by positivity)] at h
  rw [dz]; linarith

theorem dz_neg (x : ℝ) : dz (-x) = dz x := by
  rw [dz, dz, AddCircle.coe_neg, norm_neg]

theorem dz_add_le (x y : ℝ) : dz (x + y) ≤ dz x + dz y := by
  rw [dz, dz, dz, AddCircle.coe_add]; exact norm_add_le _ _

theorem dz_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) : dz (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dz (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dz]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dz_add_le _ _).trans (by linarith)

theorem sqrt3_bounds : (1.73205 : ℝ) < √3 ∧ √3 < 1.73206 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem obtuse_bound {a b c γ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (h1 : π / 2 ≤ γ)
    (h2 : γ ≤ π) (hl : c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * cos γ) :
    c * (π - γ) ≤ 13 * (a * b * sin γ / √3 - (a + b - c) / 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, γ = π - s := ⟨π - γ, by ring⟩
  rw [cos_pi_sub] at hl
  rw [sin_pi_sub]
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ π / 2 := by linarith
  have hsin := Real.mul_le_sin hs0 hs1
  have hcos0 : 0 ≤ cos s := cos_nonneg_of_mem_Icc ⟨by linarith, hs1⟩
  have hsin0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [pi_pos])
  have hsc := sin_sq_add_cos_sq s
  have h1s : 1 - cos s ≤ sin s := by nlinarith [cos_le_one s, sin_le_one s]
  have hab : 1 ≤ a * b := by nlinarith
  have hc14 : 1.4 ≤ c := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a * b) hcos0]
  have hcab : c ≤ a + b := by nlinarith [cos_le_one s, mul_nonneg (by linarith : (0:ℝ) ≤ a * b) (by linarith [cos_le_one s] : (0:ℝ) ≤ 1 - cos s)]
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  have hs' : 0.63 * s ≤ sin s := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs0) hsin
    rw [le_div_iff₀ hpi0]; linarith
  have hk : (a + b - c) * (a + b + c) = 2 * (a * b) * (1 - cos s) := by linarith [hl]
  have hk2 : (a + b - c) / 2 ≤ a * b * sin s / 3.4 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have h5 : (a + b - c) * 3.4 ≤ (a + b - c) * (a + b + c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 2 * (a * b) * (1 - cos s) ≤ 2 * (a * b) * sin s :=
      mul_le_mul_of_nonneg_left h1s (by linarith)
    linarith
  have hk3 : 0.577 * (a * b * sin s) ≤ a * b * sin s / √3 := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ a * b * sin s := by positivity
    nlinarith [sqrt3_bounds.2]
  have hk4 : c ≤ 2 * (a * b) := by nlinarith
  have hk5 : c * s ≤ 2 * (a * b) * s := mul_le_mul_of_nonneg_right hk4 hs0
  have hk6 : a * b * (0.63 * s) ≤ a * b * sin s := mul_le_mul_of_nonneg_left hs' (by linarith)
  have e : π - (π - s) = s := by ring
  rw [e]
  nlinarith

theorem flat_bound {a b c γ E : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hE0 : 0 ≤ E) (hE : E ≤ π / 6)
    (hs : √3 / 2 ≤ sin γ) (hR : c < 2 * sin γ) :
    c * E ≤ 13 * (a * b * sin γ / √3 - 1 / 2) + 1 := by
  have hab : 1 ≤ a * b := by nlinarith
  have h3 := sqrt3_bounds
  have hpi := pi_lt_d2
  have hs1 := sin_le_one γ
  have h1 : sin γ / √3 ≤ a * b * sin γ / √3 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have h2 : 1 / 2 ≤ sin γ / √3 := by rw [le_div_iff₀ (by positivity)]; linarith
  by_cases hc : c ≤ 1.9
  · have : c * E ≤ 1.9 * (3.15 / 6) := by nlinarith
    norm_num at this ⊢
    nlinarith
  · push Not at hc
    have h4 : 0.5484 ≤ sin γ / √3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : c * E ≤ 2 * (3.15 / 6) := by nlinarith
    norm_num at this ⊢
    nlinarith

theorem core_small {x z E : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 12) (h1 : x ≤ 2 * z) (h2 : z ≤ 2 * x)
    (hE1 : E ≤ 2 * x) :
    E ≤ 3.752 * (cos (2 * z - x) - cos x + √3 * sin x) := by
  have h3 := sqrt3_bounds
  have hpi := pi_lt_d2
  have hpi' := pi_gt_d2
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have e1 : cos (3 * x) ≤ cos (2 * z - x) := by
    rw [← cos_abs (2 * z - x)]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]; constructor <;> linarith
  have e2 : cos (3 * x) - cos x = -2 * sin (2 * x) * sin x := by
    have := cos_sub_cos (3 * x) x
    rw [this]; ring_nf
  have e3 : sin (2 * x) ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have e4 : 0.98 * x ≤ sin x := by
    rcases hx0.eq_or_lt with h | h
    · simp [← h]
    · have := sin_gt_sub_cube h
      have h5 : x ^ 2 ≤ 0.08 := by nlinarith
      have h6 : x ^ 3 ≤ 0.08 * x := by nlinarith
      linarith
  have e6 : sin (2 * x) * sin x ≤ 1 / 2 * sin x := mul_le_mul_of_nonneg_right e3 hsx
  have e5 : 0.732 * sin x ≤ cos (2 * z - x) - cos x + √3 * sin x := by
    have : 1.732 * sin x ≤ √3 * sin x := mul_le_mul_of_nonneg_right (by linarith) hsx
    linarith
  linarith

theorem core_mid {x z E : ℝ} (hx12 : π / 12 < x) (hx : x ≤ π / 6) (h1 : x ≤ 2 * z)
    (hz : z ≤ π / 6) (hE2 : E ≤ π / 6) :
    E ≤ 3.752 * (cos (2 * z - x) - cos x + √3 * sin x) := by
  have h3 := sqrt3_bounds
  have hpi := pi_lt_d2
  have hpi' := pi_gt_d2
  have e1 : cos (π / 3 - x) ≤ cos (2 * z - x) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cos_sub, cos_pi_div_three, sin_pi_div_three] at e1
  have e2 : 0.2585 ≤ sin x := by
    have := sin_gt_sub_cube (x := π / 12) (by positivity)
    have h6 : sin (π / 12) ≤ sin x := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx12.le
    have h7 : (π / 12) ^ 3 ≤ 0.0182 := by
      have : π / 12 ≤ 0.2625 := by linarith
      calc (π / 12) ^ 3 ≤ 0.2625 ^ 3 := by gcongr
        _ ≤ _ := by norm_num
    linarith
  have e4 : cos x ≤ 0.967 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have := sin_sq_add_cos_sq x
    nlinarith
  have : 1.732 * sin x ≤ √3 * sin x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem core_half {z : ℝ} (hz : π / 6 < z) (hz2 : z ≤ π / 3) (hc : -1 / 5 ≤ cos (π / 3 + z)) :
    0.2588 ≤ sin (z / 2) ∧ sin (z / 2) ≤ 0.355 := by
  have h3 := sqrt3_bounds
  have hpi := pi_lt_d2
  have hpi' := pi_gt_d2
  have e5 : cos z = 1 - 2 * sin (z / 2) ^ 2 := by
    have := cos_two_mul (z / 2)
    have h8 := sin_sq_add_cos_sq (z / 2)
    have h9 : 2 * (z / 2) = z := by ring
    rw [h9] at this; linarith
  have hγ0 : cos (π / 3 + z) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hγs : 0.9797 ≤ sin (π / 3 + z) := by
    have h8 := sin_sq_add_cos_sq (π / 3 + z)
    have h9 : 0 ≤ sin (π / 3 + z) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine le_of_sq_le_sq ?_ h9
    have : cos (π / 3 + z) ^ 2 ≤ 1 / 25 := by nlinarith
    norm_num at this ⊢
    linarith
  have e6 : cos z = 1 / 2 * cos (π / 3 + z) + √3 / 2 * sin (π / 3 + z) := by
    have h8 : z = (π / 3 + z) - π / 3 := by ring
    conv_lhs => rw [h8]
    rw [cos_sub, cos_pi_div_three, sin_pi_div_three]; ring
  have e7 : cos z ≤ √3 / 2 := by
    rw [← cos_pi_div_six]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hz.le
  have hs0 : 0 ≤ sin (z / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcz : 0.748 ≤ cos z := by
    have : 1.732 * 0.9797 ≤ √3 * sin (π / 3 + z) := by gcongr; linarith
    linarith
  constructor
  · refine le_of_sq_le_sq ?_ hs0
    norm_num; linarith
  · refine le_of_sq_le_sq ?_ (by norm_num)
    norm_num; linarith

theorem core_poly {s : ℝ} (h1 : 0.2588 ≤ s) (h2 : s ≤ 0.355) :
    0.1415 ≤ s * (1.73205 - 4 * s + 2 * s ^ 3) := by
  have h8 : 0.4624 * s ^ 2 - 0.02674 ≤ 2 * s ^ 4 := by nlinarith [sq_nonneg (s ^ 2 - 0.1156)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem core_big {x z E : ℝ} (hx : x ≤ π / 6) (h1 : x ≤ 2 * z) (h2 : z ≤ 2 * x)
    (hz : π / 6 < z) (hc : -1 / 5 ≤ cos (π / 3 + z)) (hE2 : E ≤ π / 6) :
    E ≤ 3.752 * (cos (2 * z - x) - cos x + √3 * sin x) := by
  have h3 := sqrt3_bounds
  have hpi := pi_lt_d2
  have hpi' := pi_gt_d2
  have e1 : cos (3 * (z / 2)) ≤ cos (2 * z - x) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have e2 : sin (π / 6 - x) ≤ sin (π / 6 - z / 2) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [sin_sub, sin_sub, cos_pi_div_six, sin_pi_div_six] at e2
  have e3 : cos (3 * (z / 2)) - cos (z / 2) = -2 * sin z * sin (z / 2) := by
    have := cos_sub_cos (3 * (z / 2)) (z / 2)
    rw [this]; ring_nf
  have e4 : sin z = 2 * sin (z / 2) * cos (z / 2) := by rw [← sin_two_mul]; ring_nf
  obtain ⟨hs2, hs1⟩ := core_half hz (by linarith) hc
  have h8 := sin_sq_add_cos_sq (z / 2)
  generalize sin (z / 2) = s at *
  generalize cos (z / 2) = t at *
  have hc1 : t ≤ 1 - s ^ 2 / 2 := by
    refine le_of_sq_le_sq ?_ (by nlinarith)
    nlinarith [sq_nonneg (s ^ 2)]
  have hq := core_poly hs2 hs1
  have h9 : s * s * t ≤ s * s * (1 - s ^ 2 / 2) := mul_le_mul_of_nonneg_left hc1 (by positivity)
  have h10 : 1.73205 * s ≤ √3 * s := mul_le_mul_of_nonneg_right h3.1.le (by linarith)
  rw [e4] at e3
  have h11 : 0.1415 ≤ cos (2 * z - x) - cos x + √3 * sin x := by
    have e7 : s * (1.73205 - 4 * s + 2 * s ^ 3) = 1.73205 * s - 4 * (s * s * (1 - s ^ 2 / 2)) := by ring
    have e8 : -2 * (2 * s * t) * s = -4 * (s * s * t) := by ring
    rw [e8] at e3
    rw [e7] at hq
    linarith
  linarith

theorem core_bound {x z E : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 6) (h1 : x ≤ 2 * z) (h2 : z ≤ 2 * x)
    (hc : -1 / 5 ≤ cos (π / 3 + z)) (hE1 : E ≤ 2 * x) (hE2 : E ≤ π / 6) :
    E ≤ 3.752 * (cos (2 * z - x) - cos x + √3 * sin x) := by
  by_cases hx12 : x ≤ π / 12
  · exact core_small hx0 hx12 h1 h2 hE1
  · push Not at hx12
    by_cases hz : z ≤ π / 6
    · exact core_mid hx12 hx h1 hz hE2
    · exact core_big hx h1 h2 (not_le.1 hz) hc hE2

theorem nonflat_bound {a b c α β γ E : ℝ} (ha : 1 ≤ a) (hα : 0 < α) (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (hsum : α + β + γ = π) {ρ : ℝ} (ea : a = ρ * sin α) (eb : b = ρ * sin β) (ec : c = ρ * sin γ)
    (hR : ρ ≤ 2) (hγ : -1 / 5 ≤ cos γ) (hE0 : 0 ≤ E)
    (hE : E ≤ π / 6) (hE1 : E ≤ max (π / 3 - α) (γ - π / 3)) :
    c * E ≤ 13 * (a * b * sin γ / √3 - 1 / 2) := by
  have h3 := sqrt3_bounds
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpi := pi_pos
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hα6 : π / 6 ≤ α := by
    by_contra h
    push Not at h
    have : sin α < 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h
    nlinarith
  have key : E ≤ 3.752 * (cos (β - γ) - cos (π / 3 - α) + √3 * sin (π / 3 - α)) := by
    have := core_bound (x := π / 3 - α) (z := γ - π / 3) (E := E) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring_nf; ring_nf at hγ; exact hγ)
      (hE1.trans (max_le (by linarith) (by linarith))) hE
    have e : 2 * (γ - π / 3) - (π / 3 - α) = -(β - γ) := by linarith
    rwa [e, cos_neg] at this
  have e1 : cos (β - γ) = cos β * cos γ + sin β * sin γ := cos_sub _ _
  have e2 : -cos α = cos β * cos γ - sin β * sin γ := by
    rw [← cos_add, ← cos_pi_sub]; congr 1; linarith
  have e3 : -cos (π / 3 - α) + √3 * sin (π / 3 - α) = cos α - √3 * sin α := by
    rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]; linear_combination (1 / 2 * cos α) * h33
  have key2 : E ≤ 3.752 * (2 * (sin β * sin γ) - √3 * sin α) := by
    have : cos (β - γ) - cos (π / 3 - α) + √3 * sin (π / 3 - α) = 2 * (sin β * sin γ) - √3 * sin α := by
      linarith
    rwa [this] at key
  set A := sin β * sin γ with hA
  have hA0 : 0 < A := mul_pos hsβ hsγ
  have hpos : 0 ≤ 2 * A - √3 * sin α := by nlinarith
  have key3 : √3 * (sin γ * E) ≤ 13 * (A - √3 / 2 * sin α) := by
    have h5 : sin γ * E ≤ 1 * E := mul_le_mul_of_nonneg_right (sin_le_one γ) hE0
    have h6 : √3 * (sin γ * E) ≤ 1.73206 * (3.752 * (2 * A - √3 * sin α)) := by
      refine mul_le_mul h3.2.le (by linarith) (by positivity) (by norm_num)
    linarith
  have hρ : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith
  set l := ρ * sin α with hl
  have hl1 : 1 ≤ l := by rw [← ea]; exact ha
  have e5 : a * b * sin γ / √3 = ρ * l * A / √3 := by rw [ea, eb]; ring
  rw [e5, ec]
  have h7 : √3 * (l * (sin γ * E)) ≤ 13 * (l ^ 2 * A - √3 / 2 * sin α) := by
    have hC : √3 * (sin γ * E) ≤ 13 * A := by
      have : 0 ≤ √3 / 2 * sin α := by positivity
      linarith
    have hC0 : 0 ≤ √3 * (sin γ * E) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) hA0.le, mul_nonneg (sub_nonneg.2 hl1) (mul_nonneg (by linarith : (0:ℝ) ≤ l) hA0.le),
      mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hC)]
  have h8 : sin α * (√3 * (ρ * sin γ * E)) ≤ sin α * (13 * (ρ * l * A - √3 / 2)) := by
    calc sin α * (√3 * (ρ * sin γ * E)) = √3 * (l * (sin γ * E)) := by rw [hl]; ring
      _ ≤ _ := h7
      _ = sin α * (13 * (ρ * l * A - √3 / 2)) := by rw [hl]; ring
  have h9 := le_of_mul_le_mul_left h8 hsα
  have h10 : √3 * (13 * (ρ * l * A / √3 - 1 / 2)) = 13 * (ρ * l * A - √3 / 2) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < √3)
  rw [h10]; exact h9

theorem one_charge {f p q X : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hf : 12 / 5 ≤ f ^ 2)
    (hY : 2 / 5 * (p * q) ≤ p ^ 2 + q ^ 2 - f ^ 2)
    (hX : 4 * X ^ 2 = 4 * (p * q) ^ 2 - (p ^ 2 + q ^ 2 - f ^ 2) ^ 2)
    (hR : (f * (p * q)) ^ 2 ≤ 4 * X ^ 2) : 3 / 2 ≤ X ^ 2 := by
  obtain ⟨Y, hYd⟩ : ∃ Y, p ^ 2 + q ^ 2 - f ^ 2 = 2 * Y := ⟨(p ^ 2 + q ^ 2 - f ^ 2) / 2, by ring⟩
  rw [hYd] at hX hY
  have hQ1 : 1 ≤ p * q := by nlinarith
  have hpq : p ^ 2 + q ^ 2 ≤ 1 + (p * q) ^ 2 := by nlinarith [mul_nonneg (by nlinarith : (0:ℝ) ≤ p ^ 2 - 1) (by nlinarith : (0:ℝ) ≤ q ^ 2 - 1)]
  have h1 : 12 / 5 * (p * q) ^ 2 ≤ 4 * X ^ 2 := by
    refine le_trans ?_ hR
    rw [mul_pow f (p * q) 2]; exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)
  generalize p * q = Q at *
  have h2 : 7 / 5 + 2 * Y ≤ Q ^ 2 := by linarith
  by_cases hY1 : 1 ≤ Y
  · nlinarith
  · push Not at hY1
    nlinarith

theorem two_charge {F G u X : ℝ} (hF : 12 / 5 ≤ F) (hG : 12 / 5 ≤ G) (hF4 : F < 4) (hG4 : G < 4)
    (hu : 1 ≤ u) (hu4 : u < 4) (hX : 4 * X ^ 2 = 4 * (F * G) - (F + G - u) ^ 2) : 2.15 ≤ X ^ 2 := by
  rcases le_total F G with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hu) (by linarith : (0:ℝ) ≤ 2 * (F + G) - u - 1), mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ 8 / 5 - (G - F))]
  · nlinarith [mul_nonneg (sub_nonneg.2 hu) (by linarith : (0:ℝ) ≤ 2 * (F + G) - u - 1), mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ 8 / 5 - (F - G))]

end

section

open Real MeasureTheory Set

def cr (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

def ip (a b : Plane) : ℝ := a 0 * b 0 + a 1 * b 1

noncomputable def dir (φ : ℝ) : Plane := !₂[cos φ, sin φ]

@[simp] theorem dir_zero (φ : ℝ) : dir φ 0 = cos φ := by simp [dir]
@[simp] theorem dir_one (φ : ℝ) : dir φ 1 = sin φ := by simp [dir]

theorem pext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

theorem dsq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem inner_eq (a b : Plane) : inner ℝ a b = ip a b := by
  rw [ip, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

theorem dir_ne (φ : ℝ) : dir φ ≠ 0 := by
  intro h
  have h0 : cos φ = 0 := by rw [← dir_zero, h]; rfl
  have h1 : sin φ = 0 := by rw [← dir_one, h]; rfl
  have := sin_sq_add_cos_sq φ
  rw [h0, h1] at this; norm_num at this

theorem exists_dir {x : Plane} (hx : x ≠ 0) : ∃ a θ : ℝ, 0 < a ∧ x = a • dir θ := by
  have hz : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h
    exact hx (pext (congrArg Complex.re h) (congrArg Complex.im h))
  refine ⟨‖(⟨x 0, x 1⟩ : ℂ)‖, Complex.arg ⟨x 0, x 1⟩, norm_pos_iff.2 hz, pext ?_ ?_⟩
  · rw [PiLp.smul_apply, dir_zero, smul_eq_mul, Complex.norm_mul_cos_arg]
  · rw [PiLp.smul_apply, dir_one, smul_eq_mul, Complex.norm_mul_sin_arg]

theorem countable_cr {x : Plane} (hx : x ≠ 0) : {φ : ℝ | cr x (dir φ) = 0}.Countable := by
  obtain ⟨a, θ, ha, rfl⟩ := exists_dir hx
  refine ((countable_range (fun n : ℤ => θ + n * π))).mono ?_
  intro φ hφ
  simp only [mem_setOf_eq, cr, PiLp.smul_apply, dir_zero, dir_one, smul_eq_mul] at hφ
  have h : sin (φ - θ) = 0 := by
    rw [sin_sub]
    have : a * (sin φ * cos θ - cos φ * sin θ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨n, by simp only; linarith⟩

theorem tri_mem {v p q x : Plane} : x ∈ convexHull ℝ ({v, p, q} : Set Plane) ↔
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = v + s • (p - v) + t • (q - v) := by
  rw [convexHull_insert (by simp), convexHull_pair]
  simp only [convexJoin_singleton_left, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, rfl⟩
    refine ⟨d * a, d * b, by positivity, by positivity, by nlinarith, ?_⟩
    have h1 : c = 1 - d := by linarith
    have h2 : a = 1 - b := by linarith
    subst h1 h2
    apply pext <;> simp <;> ring
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg hs ht) with h | h
    · have h1 : s = 0 := by linarith
      have h2 : t = 0 := by linarith
      subst h1 h2
      exact ⟨p, left_mem_segment _ _ _, by simpa using left_mem_segment ℝ v p⟩
    · refine ⟨(s / (s + t)) • p + (t / (s + t)) • q, ⟨s / (s + t), t / (s + t), by positivity,
        by positivity, by field_simp, rfl⟩, 1 - (s + t), s + t, by linarith, h.le, by ring, ?_⟩
      apply pext <;> simp <;> field_simp <;> ring

theorem cr_comb (x y d : Plane) (h : cr x y ≠ 0) :
    d = (cr d y / cr x y) • x + (cr x d / cr x y) • y := by
  apply pext <;> simp <;> field_simp <;> simp only [cr] <;> ring

theorem cr_ne_of_interior {v p q : Plane}
    (h : (interior (convexHull ℝ ({v, p, q} : Set Plane))).Nonempty) : cr (p - v) (q - v) ≠ 0 := by
  intro h0
  obtain ⟨n, hn, h1, h2⟩ : ∃ n : Plane, n ≠ 0 ∧ ip n (p - v) = 0 ∧ ip n (q - v) = 0 := by
    by_cases hp : p - v = 0
    · by_cases hq : q - v = 0
      · exact ⟨dir 0, dir_ne _, by simp [hp, ip], by simp [hq, ip]⟩
      · refine ⟨!₂[-(q - v) 1, (q - v) 0], ?_, by simp [hp, ip], by simp [ip]; ring⟩
        intro h; apply hq
        have h3 := congrArg (fun x : Plane => x 0) h
        have h4 := congrArg (fun x : Plane => x 1) h
        simp at h3 h4
        apply pext <;> simp <;> linarith
    · refine ⟨!₂[-(p - v) 1, (p - v) 0], ?_, by simp [ip]; ring, ?_⟩
      · intro h; apply hp
        have h3 := congrArg (fun x : Plane => x 0) h
        have h4 := congrArg (fun x : Plane => x 1) h
        simp at h3 h4
        apply pext <;> simp <;> linarith
      · simp only [cr] at h0; simp [ip]; simp at h0; linarith
  have hsub : ∀ x ∈ convexHull ℝ ({v, p, q} : Set Plane), ip n (x - v) = 0 := by
    intro x hx
    obtain ⟨s, t, -, -, -, rfl⟩ := tri_mem.1 hx
    simp [ip] at h1 h2 ⊢; linear_combination s * h1 + t * h2
  obtain ⟨x, hx⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hy : x + (ε / 2 / ‖n‖) • n ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp; linarith
  have h3 := hsub _ (interior_subset hx)
  have h4 := hsub _ (interior_subset (hb hy))
  have h5 : (ε / 2 / ‖n‖) * ip n n = 0 := by
    generalize ε / 2 / ‖n‖ = μ at *
    simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3 h4 ⊢
    linear_combination h4 - h3
  have h6 : ip n n = 0 := (mul_eq_zero.1 h5).resolve_left (by positivity)
  apply hn
  simp only [ip] at h6
  apply pext
  · simp; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
  · simp; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]

def Dirs (S : Set Plane) (v : Plane) : Set ℝ := {φ | ∃ ε : ℝ, 0 < ε ∧ v + ε • dir φ ∈ S}

theorem mem_dirs_tri {v p q : Plane} (h : 0 < cr (p - v) (q - v)) {φ : ℝ} :
    φ ∈ Dirs (convexHull ℝ ({v, p, q} : Set Plane)) v ↔
      0 ≤ cr (p - v) (dir φ) ∧ 0 ≤ cr (dir φ) (q - v) := by
  constructor
  · rintro ⟨ε, hε, hx⟩
    obtain ⟨s, t, hs, ht, -, he⟩ := tri_mem.1 hx
    have he' : ε • dir φ = s • (p - v) + t • (q - v) := by
      rw [add_assoc] at he; exact add_left_cancel he
    have e0 : ε * dir φ 0 = s * (p - v) 0 + t * (q - v) 0 := by
      have := congrArg (fun x : Plane => x 0) he'; simpa using this
    have e1 : ε * dir φ 1 = s * (p - v) 1 + t * (q - v) 1 := by
      have := congrArg (fun x : Plane => x 1) he'; simpa using this
    constructor
    · refine le_of_mul_le_mul_left ?_ hε
      have : ε * cr (p - v) (dir φ) = t * cr (p - v) (q - v) := by
        simp only [cr]; linear_combination (p - v) 0 * e1 - (p - v) 1 * e0
      rw [this, mul_zero]; positivity
    · refine le_of_mul_le_mul_left ?_ hε
      have : ε * cr (dir φ) (q - v) = s * cr (p - v) (q - v) := by
        simp only [cr]; linear_combination (q - v) 1 * e0 - (q - v) 0 * e1
      rw [this, mul_zero]; positivity
  · rintro ⟨h1, h2⟩
    set X := cr (p - v) (q - v) with hX
    set s := cr (dir φ) (q - v) / X with hs
    set t := cr (p - v) (dir φ) / X with ht
    have hs0 : 0 ≤ s := by positivity
    have ht0 : 0 ≤ t := by positivity
    have h1st : (0 : ℝ) < 1 / (1 + s + t) := by positivity
    refine ⟨1 / (1 + s + t), h1st, tri_mem.2 ⟨1 / (1 + s + t) * s, 1 / (1 + s + t) * t,
      by positivity, by positivity, ?_, ?_⟩⟩
    · field_simp; linarith
    · have e : dir φ = s • (p - v) + t • (q - v) := cr_comb (p - v) (q - v) (dir φ) h.ne'
      rw [e, smul_add, smul_smul, smul_smul, ← add_assoc v]

theorem isClosed_dirs_tri {v p q : Plane} (h : 0 < cr (p - v) (q - v)) :
    IsClosed (Dirs (convexHull ℝ ({v, p, q} : Set Plane)) v) := by
  have : Dirs (convexHull ℝ ({v, p, q} : Set Plane)) v =
      {φ | 0 ≤ cr (p - v) (dir φ)} ∩ {φ | 0 ≤ cr (dir φ) (q - v)} := by
    ext φ; exact mem_dirs_tri h
  rw [this]
  refine IsClosed.inter (isClosed_le continuous_const ?_) (isClosed_le continuous_const ?_)
  · simp only [cr, dir_zero, dir_one]; fun_prop
  · simp only [cr, dir_zero, dir_one]; fun_prop

noncomputable def meas (S : Set ℝ) : ℝ := ∫ φ in (-π)..π, S.indicator (fun _ => (1 : ℝ)) φ

theorem dir_add_two_pi (φ : ℝ) : dir (φ + 2 * π) = dir φ := by
  apply pext <;> simp

theorem dirs_periodic (S : Set Plane) (v : Plane) (φ : ℝ) :
    φ + 2 * π ∈ Dirs S v ↔ φ ∈ Dirs S v := by
  simp only [Dirs, mem_setOf_eq, dir_add_two_pi]

theorem meas_shift {S : Set ℝ} (hS : ∀ φ, φ + 2 * π ∈ S ↔ φ ∈ S) (θ : ℝ) :
    meas {φ | φ + θ ∈ S} = meas S := by
  have hper : Function.Periodic (S.indicator (fun _ => (1 : ℝ))) (2 * π) := by
    intro φ
    by_cases h : φ ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hS φ).2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hS φ).1 h'))]
  have h1 := hper.intervalIntegral_add_eq (-π + θ) (-π)
  have h2 : ∫ φ in (-π)..π, S.indicator (fun _ => (1 : ℝ)) (φ + θ) =
      ∫ φ in (-π + θ)..(π + θ), S.indicator (fun _ => (1 : ℝ)) φ :=
    intervalIntegral.integral_comp_add_right _ θ
  rw [meas, meas]
  have e1 : -π + θ + 2 * π = π + θ := by ring
  have e2 : -π + 2 * π = π := by ring
  rw [e1, e2] at h1
  rw [← h1, ← h2]
  rfl

theorem meas_Icc {S : Set ℝ} {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ π)
    (hS : ∀ φ ∈ Ioc (-π) π, φ ∈ S ↔ φ ∈ Icc 0 ψ) : meas S = ψ := by
  have hpi := pi_pos
  have e : ∫ φ in (-π)..π, S.indicator (fun _ => (1 : ℝ)) φ =
      ∫ φ in (-π)..π, (Icc 0 ψ).indicator (fun _ => (1 : ℝ)) φ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun φ hφ => ?_)
    rw [uIoc_of_le (by linarith)] at hφ
    by_cases h : φ ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hS φ hφ).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hS φ hφ).2 h'))]
  rw [meas, e, intervalIntegral.integral_of_le (by linarith),
    setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  have : Ioc (-π) π ∩ Icc 0 ψ = Icc 0 ψ := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Icc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
  rw [this]
  simp [h0]

theorem meas_cone {a b θ ψ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < ψ) (h1 : ψ < π) :
    meas {φ | 0 ≤ cr (a • dir θ) (dir φ) ∧ 0 ≤ cr (dir φ) (b • dir (θ + ψ))} = ψ := by
  rw [← meas_shift (θ := θ)]
  · refine meas_Icc h0.le h1.le ?_
    intro φ hφ
    have e1 : cr (a • dir θ) (dir (φ + θ)) = a * sin φ := by
      simp only [cr, PiLp.smul_apply, dir_zero, dir_one, smul_eq_mul]
      have : φ = (φ + θ) - θ := by ring
      conv_rhs => rw [this, sin_sub]
      ring
    have e2 : cr (dir (φ + θ)) (b • dir (θ + ψ)) = b * sin (ψ - φ) := by
      simp only [cr, PiLp.smul_apply, dir_zero, dir_one, smul_eq_mul]
      have : ψ - φ = (θ + ψ) - (φ + θ) := by ring
      rw [this, sin_sub (θ + ψ) (φ + θ)]
      ring
    simp only [mem_setOf_eq, e1, e2, mem_Icc]
    constructor
    · rintro ⟨h2, h3⟩
      have h2' : 0 ≤ sin φ := nonneg_of_mul_nonneg_right h2 ha
      have h3' : 0 ≤ sin (ψ - φ) := nonneg_of_mul_nonneg_right h3 hb
      constructor
      · by_contra h; push Not at h
        exact absurd h2' (not_le.2 (sin_neg_of_neg_of_neg_pi_lt h hφ.1))
      · by_contra h; push Not at h
        exact absurd h3' (not_le.2 (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hφ.2])))
    · rintro ⟨h2, h3⟩
      exact ⟨mul_nonneg ha.le (sin_nonneg_of_nonneg_of_le_pi h2 hφ.2),
        mul_nonneg hb.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  · intro φ
    simp only [mem_setOf_eq, dir_add_two_pi]

theorem norm_smul_dir {a : ℝ} (ha : 0 < a) (θ : ℝ) : ‖a • dir θ‖ = a := by
  rw [norm_smul, Real.norm_of_nonneg ha.le, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

theorem cos_sin_angle (v p q : Plane) :
    dist p v * dist q v * cos (EuclideanGeometry.angle p v q) = ip (p - v) (q - v) ∧
    dist p v * dist q v * sin (EuclideanGeometry.angle p v q) = |cr (p - v) (q - v)| := by
  have h1 : dist p v * dist q v * cos (EuclideanGeometry.angle p v q) = ip (p - v) (q - v) := by
    rw [EuclideanGeometry.angle, ← inner_eq, dist_eq_norm, dist_eq_norm, mul_comm]
    exact InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _
  refine ⟨h1, ?_⟩
  have h2 := EuclideanGeometry.angle_nonneg p v q
  have h3 := EuclideanGeometry.angle_le_pi p v q
  have h4 : 0 ≤ sin (EuclideanGeometry.angle p v q) := sin_nonneg_of_nonneg_of_le_pi h2 h3
  rw [← abs_of_nonneg (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) h4 :
    0 ≤ dist p v * dist q v * sin (EuclideanGeometry.angle p v q)), ← sq_eq_sq_iff_abs_eq_abs]
  have h5 := sin_sq_add_cos_sq (EuclideanGeometry.angle p v q)
  have h6 : (dist p v * dist q v) ^ 2 = ip (p - v) (q - v) ^ 2 + cr (p - v) (q - v) ^ 2 := by
    rw [mul_pow, dsq, dsq]; simp only [ip, cr, PiLp.sub_apply]; ring
  rw [← h1] at h6
  linear_combination h6 - (dist p v * dist q v) ^ 2 * h5 + 2 * (dist p v * dist q v) ^ 2 * h5 - (dist p v * dist q v) ^ 2 * h5 + (dist p v * dist q v) ^ 2 * h5

theorem meas_dirs_tri {v p q : Plane} (h : 0 < cr (p - v) (q - v)) :
    meas (Dirs (convexHull ℝ ({v, p, q} : Set Plane)) v) = EuclideanGeometry.angle p v q := by
  have hp : p - v ≠ 0 := by rintro h'; rw [h'] at h; simp [cr] at h
  have hq : q - v ≠ 0 := by rintro h'; rw [h'] at h; simp [cr] at h
  obtain ⟨a, θ, ha, ep⟩ := exists_dir hp
  obtain ⟨b, η, hb, eq⟩ := exists_dir hq
  obtain ⟨hc, hs⟩ := cos_sin_angle v p q
  set ψ := EuclideanGeometry.angle p v q with hψ
  have ea : dist p v = a := by rw [dist_eq_norm, ep, norm_smul_dir ha]
  have eb : dist q v = b := by rw [dist_eq_norm, eq, norm_smul_dir hb]
  rw [abs_of_pos h] at hs
  rw [ea, eb, ep, eq] at hc hs
  have hab : 0 < a * b := mul_pos ha hb
  have hc' : cos ψ = cos θ * cos η + sin θ * sin η := by
    refine mul_left_cancel₀ hab.ne' ?_
    rw [hc]; simp [ip]; ring
  have hs' : sin ψ = cos θ * sin η - sin θ * cos η := by
    refine mul_left_cancel₀ hab.ne' ?_
    rw [hs]; simp [cr]; ring
  have hsp : 0 < sin ψ := by
    rw [ep, eq] at h
    rw [← hs] at h
    exact pos_of_mul_pos_right h hab.le
  have h0 : 0 < ψ := by
    refine (EuclideanGeometry.angle_nonneg p v q).lt_of_ne ?_
    intro h'; rw [← hψ] at h'; rw [← h'] at hsp; simp at hsp
  have h1 : ψ < π := by
    refine (EuclideanGeometry.angle_le_pi p v q).lt_of_ne ?_
    intro h'; rw [← hψ] at h'; rw [h'] at hsp; simp at hsp
  have ed : dir η = dir (θ + ψ) := by
    have h5 := sin_sq_add_cos_sq θ
    apply pext
    · simp only [dir_zero, cos_add, hc', hs']; linear_combination (-cos η) * h5
    · simp only [dir_one, sin_add, hc', hs']; linear_combination (-sin η) * h5
  have : Dirs (convexHull ℝ ({v, p, q} : Set Plane)) v =
      {φ | 0 ≤ cr (a • dir θ) (dir φ) ∧ 0 ≤ cr (dir φ) (b • dir (θ + ψ))} := by
    ext φ; rw [mem_dirs_tri h, ep, eq, ed]; rfl
  rw [this, meas_cone ha hb h0 h1]

end

section

open Real MeasureTheory Set

abbrev ch (A : Finset Plane) : Set Plane := convexHull ℝ (A : Set Plane)

theorem ch_tri (v p q : Plane) : ch {v, p, q} = convexHull ℝ ({v, p, q} : Set Plane) := by
  rw [ch]; congr 1; simp

theorem ch_closed (A : Finset Plane) : IsClosed (ch A) := A.finite_toSet.isClosed_convexHull ℝ

theorem ch_convex (A : Finset Plane) : Convex ℝ (ch A) := convex_convexHull ℝ _

theorem cr_rot (v p q : Plane) : cr (q - p) (v - p) = cr (p - v) (q - v) := by
  simp only [cr, PiLp.sub_apply]; ring

theorem cr_rot' (v p q : Plane) : cr (v - q) (p - q) = cr (p - v) (q - v) := by
  simp only [cr, PiLp.sub_apply]; ring

theorem cr_pos_ne {v p q : Plane} (h : 0 < cr (p - v) (q - v)) : p ≠ v ∧ q ≠ v ∧ p ≠ q := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [cr] at h
  linarith

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem IsDelaunayTriangulation.data (hT : IsDelaunayTriangulation A T) {t : Finset Plane}
    (ht : t ∈ T) {v : Plane} (hv : v ∈ t) :
    ∃ p q, t = {v, p, q} ∧ 0 < cr (p - v) (q - v) := by
  have h1 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hT.card_eq t ht]
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1 h1
  have h2 : t = {v, p, q} := by rw [← Finset.insert_erase hv, he]
  have h3 := hT.nondegenerate t ht
  have h4 : ((t : Finset Plane) : Set Plane) = {v, p, q} := by rw [h2]; simp
  rw [h4] at h3
  rcases (cr_ne_of_interior h3).lt_or_gt with h | h
  · refine ⟨q, p, by rw [h2, Finset.pair_comm], ?_⟩
    simp only [cr] at h ⊢; linarith
  · exact ⟨p, q, h2, h⟩

theorem cr_ray (y v d : Plane) (δ : ℝ) : cr y (v + δ • d - v) = δ * cr y d := by
  simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem segment_cr {p q x : Plane} (hx : x ∈ segment ℝ p q) : cr (q - p) (x - p) = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  have : a = 1 - b := by linarith
  subst this
  simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem IsDelaunayTriangulation.mem_of (hT : IsDelaunayTriangulation A T) {t t' : Finset Plane}
    (ht : t ∈ T) (ht' : t' ∈ T) {v p q x : Plane} (h : t = {v, p, q}) (hx : x ∈ ch t)
    (hx' : x ∈ ch t') (hne : cr (q - p) (x - p) ≠ 0) : v ∈ t' := by
  by_contra hv
  have h1 : x ∈ ch (t ∩ t') := by
    rw [ch, ← hT.face_to_face t ht t' ht']; exact ⟨hx, hx'⟩
  have h2 : ((t ∩ t' : Finset Plane) : Set Plane) ⊆ {p, q} := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_inter, h] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
    rcases hy1 with rfl | hy1 | hy1
    · exact absurd hy2 hv
    · exact Or.inl hy1
    · exact Or.inr hy1
  have h3 := convexHull_mono (𝕜 := ℝ) h2 h1
  rw [convexHull_pair] at h3
  exact hne (segment_cr h3)

theorem IsDelaunayTriangulation.eq_of_dirs (hT : IsDelaunayTriangulation A T) {t t' : Finset Plane}
    (ht : t ∈ T) (ht' : t' ∈ T) {v : Plane} (hv : v ∈ t) (hv' : v ∈ t') {φ : ℝ}
    (hφ : ∀ w ∈ A, w ≠ v → cr (w - v) (dir φ) ≠ 0)
    (h : φ ∈ Dirs (ch t) v) (h' : φ ∈ Dirs (ch t') v) : t = t' := by
  obtain ⟨ε, hε, h1⟩ := h
  obtain ⟨ε', hε', h1'⟩ := h'
  have small : ∀ {s : Finset Plane} {e δ : ℝ}, v ∈ s → 0 < e → 0 < δ → δ ≤ e →
      v + e • dir φ ∈ ch s → v + δ • dir φ ∈ ch s := by
    intro s e δ hs he hδ hle hm
    have hv0 : v ∈ ch s := subset_convexHull ℝ _ hs
    have := (ch_convex s).add_smul_sub_mem hv0 hm (t := δ / e) ⟨by positivity, by rw [div_le_one he]; exact hle⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ he.ne'] at this
  have hδ : 0 < min ε ε' := lt_min hε hε'
  have h2 := small hv hε hδ (min_le_left _ _) h1
  have h2' := small hv' hε' hδ (min_le_right _ _) h1'
  obtain ⟨p, q, he, hX⟩ := hT.data ht hv
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  have hpA : p ∈ A := hT.subset t ht (by rw [he]; simp)
  have hqA : q ∈ A := hT.subset t ht (by rw [he]; simp)
  have hp' : p ∈ t' := by
    refine hT.mem_of ht ht' (v := p) (p := v) (q := q) (by rw [he, Finset.insert_comm]) h2 h2' ?_
    rw [cr_ray]; exact mul_ne_zero hδ.ne' (hφ q hqA hq)
  have hq' : q ∈ t' := by
    refine hT.mem_of ht ht' (v := q) (p := v) (q := p) (by rw [he]; ext; simp; tauto) h2 h2' ?_
    rw [cr_ray]; exact mul_ne_zero hδ.ne' (hφ p hpA hp)
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hT.card_eq t ht, hT.card_eq t' ht'])
  rw [he]
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

theorem IsDelaunayTriangulation.opposite (hT : IsDelaunayTriangulation A T) {t t' : Finset Plane}
    (ht : t ∈ T) (ht' : t' ∈ T) {v v' p q : Plane} (h : t = {v, p, q}) (h' : t' = {v', p, q})
    (hX : 0 < cr (q - p) (v - p)) (hX' : 0 < cr (q - p) (v' - p)) : t = t' := by
  obtain ⟨μ, ν, hν, hc⟩ : ∃ μ ν : ℝ, 0 < ν ∧ v' - p = μ • (q - p) + ν • (v - p) :=
    ⟨_, _, by positivity, cr_comb (q - p) (v - p) (v' - p) hX.ne'⟩
  have hc0 := congrArg (fun x : Plane => x 0) hc
  have hc1 := congrArg (fun x : Plane => x 1) hc
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
  set M := 1 + |μ| + ν with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg μ; linarith
  set ε := 1 / (2 * M) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : ε * M = 1 / 2 := by rw [hε]; field_simp
  have hx' : p + (1 / 2 - ε / 2) • (q - p) + ε • (v' - p) ∈ ch t' := by
    rw [h', show ({v', p, q} : Finset Plane) = {p, q, v'} by ext; simp; tauto, ch_tri]
    have : ε * 1 ≤ ε * M := mul_le_mul_of_nonneg_left hM1 hε0.le
    exact tri_mem.2 ⟨_, _, by linarith, hε0.le, by linarith, rfl⟩
  have hμ := neg_abs_le μ
  have hμ' := le_abs_self μ
  have hx : p + (1 / 2 - ε / 2) • (q - p) + ε • (v' - p) ∈ ch t := by
    rw [h, show ({v, p, q} : Finset Plane) = {p, q, v} by ext; simp; tauto, ch_tri]
    refine tri_mem.2 ⟨1 / 2 - ε / 2 + ε * μ, ε * ν, ?_, by positivity, ?_, ?_⟩
    · have h1 : ε * (-μ) ≤ ε * |μ| := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have h2 : 0 < ε * ν := by positivity
      nlinarith
    · have h1 : ε * μ ≤ ε * |μ| := mul_le_mul_of_nonneg_left hμ' hε0.le
      nlinarith
    · apply pext
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ε * hc0
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ε * hc1
  have hv : v ∈ t' := by
    refine hT.mem_of ht ht' h hx hx' ?_
    have : cr (q - p) (p + (1 / 2 - ε / 2) • (q - p) + ε • (v' - p) - p) = ε * cr (q - p) (v' - p) := by
      simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; positivity
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hT.card_eq t ht, hT.card_eq t' ht'])
  rw [h]
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact hv
  · rw [h']; simp
  · rw [h']; simp

theorem IsDelaunayTriangulation.ray (hT : IsDelaunayTriangulation A T) {x d : Plane}
    (hx : x ∈ ch A) {ε : ℝ} (hε : 0 < ε) (h : x + ε • d ∈ ch A) :
    ∃ t ∈ T, x ∈ ch t ∧ ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ ch t := by
  classical
  let y : ℕ → ℝ := fun k => ε * (1 / ((k : ℝ) + 1))
  have hy0 : ∀ k, 0 < y k := fun k => by positivity
  have hyl : Filter.Tendsto y Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
    simpa [y] using this
  have hyK : ∀ k, x + y k • d ∈ ch A := by
    intro k
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have := (ch_convex A).add_smul_sub_mem hx h (t := 1 / ((k : ℝ) + 1)) ⟨by positivity, h1⟩
    rwa [add_sub_cancel_left, smul_smul, mul_comm] at this
  have hl : Filter.Tendsto (fun k => x + y k • d) Filter.atTop (nhds x) := by
    have := (hyl.smul_const d).const_add x
    simpa using this
  obtain ⟨t, ht, hf⟩ : ∃ t ∈ T, ∃ᶠ k in Filter.atTop, x + y k • d ∈ ch t := by
    by_contra hno
    push Not at hno
    have h1 : ∀ᶠ k in Filter.atTop, ∀ t ∈ T, x + y k • d ∉ ch t := by
      rw [Filter.eventually_all_finset]
      intro t ht
      exact hno t ht
    obtain ⟨k, hk⟩ := h1.exists
    have h2 := hyK k
    rw [ch, ← hT.covers] at h2
    simp only [mem_iUnion, exists_prop] at h2
    obtain ⟨t, ht, h3⟩ := h2
    exact hk t ht h3
  refine ⟨t, ht, ?_, ?_⟩
  · exact (ch_closed t).mem_of_frequently_of_tendsto hf hl
  · obtain ⟨k, hk⟩ := hf.exists
    exact ⟨y k, hy0 k, hk⟩

theorem IsDelaunayTriangulation.mem_vertex (hT : IsDelaunayTriangulation A T) {t : Finset Plane}
    (ht : t ∈ T) {v : Plane} (hv : v ∈ A) (h : v ∈ ch t) : v ∈ t := by
  obtain ⟨z, R, hR, hout⟩ := hT.empty_disc t ht
  obtain ⟨c, hc⟩ : t.Nonempty := by rw [← Finset.card_pos, hT.card_eq t ht]; norm_num
  obtain ⟨p, q, he, hX⟩ := hT.data ht hc
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  rw [he, ch_tri] at h
  obtain ⟨s, r, hs, hr, hsr, hv'⟩ := tri_mem.1 h
  have e1 := hR c hc
  have e2 := hR p (by rw [he]; simp)
  have e3 := hR q (by rw [he]; simp)
  have hR0 : 0 ≤ R := by rw [← e1]; exact dist_nonneg
  have e4 : R ^ 2 ≤ dist v z ^ 2 := pow_le_pow_left₀ hR0 (hout v hv) 2
  have key : dist v z ^ 2 = R ^ 2 - (s * (1 - s - r) * dist p c ^ 2 + r * (1 - s - r) * dist q c ^ 2
      + s * r * dist p q ^ 2) := by
    have f1 : dist c z ^ 2 = R ^ 2 := by rw [e1]
    have f2 : dist p z ^ 2 = R ^ 2 := by rw [e2]
    have f3 : dist q z ^ 2 = R ^ 2 := by rw [e3]
    rw [dsq] at f1 f2 f3
    rw [dsq, dsq, dsq, dsq, hv']
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - s - r) * f1 + s * f2 + r * f3
  have d1 : 0 < dist p c ^ 2 := by have := dist_pos.2 hp; positivity
  have d2 : 0 < dist q c ^ 2 := by have := dist_pos.2 hq; positivity
  have d3 : 0 < dist p q ^ 2 := by have := dist_pos.2 hpq; positivity
  have hu : 0 ≤ 1 - s - r := by linarith
  have g1 : 0 ≤ s * (1 - s - r) * dist p c ^ 2 := by positivity
  have g2 : 0 ≤ r * (1 - s - r) * dist q c ^ 2 := by positivity
  have g3 : 0 ≤ s * r * dist p q ^ 2 := by positivity
  have k1 : s * (1 - s - r) = 0 := by
    have : s * (1 - s - r) * dist p c ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d1.ne'
  have k2 : r * (1 - s - r) = 0 := by
    have : r * (1 - s - r) * dist q c ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d2.ne'
  have k3 : s * r = 0 := by
    have : s * r * dist p q ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d3.ne'
  rw [he]
  rcases mul_eq_zero.1 k3 with h0 | h0
  · rw [h0] at k2 hv'
    rcases mul_eq_zero.1 k2 with h1 | h1
    · rw [h1] at hv'; simp [hv']
    · have : r = 1 := by linarith
      rw [this] at hv'; simp [hv']
  · rw [h0] at k1 hv'
    rcases mul_eq_zero.1 k1 with h1 | h1
    · rw [h1] at hv'; simp [hv']
    · have : s = 1 := by linarith
      rw [this] at hv'; simp [hv']

theorem tri_side {v p q x : Plane} (h : 0 < cr (p - v) (q - v))
    (hx : x ∈ convexHull ℝ ({v, p, q} : Set Plane)) : 0 ≤ cr (q - p) (x - p) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_mem.1 hx
  have : cr (q - p) (v + s • (p - v) + t • (q - v) - p) = (1 - s - t) * cr (p - v) (q - v) := by
    simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]; exact mul_nonneg (by linarith) h.le

theorem IsDelaunayTriangulation.second (hT : IsDelaunayTriangulation A T) {t : Finset Plane}
    (ht : t ∈ T) {v p q x : Plane} (h : t = {v, p, q}) (hX : 0 < cr (p - v) (q - v))
    (hx : x ∈ openSegment ℝ p q) (hi : x ∈ interior (ch A)) :
    ∃ t' ∈ T, t' ≠ t ∧ p ∈ t' ∧ q ∈ t' := by
  have hxt : x ∈ ch t := by
    rw [h]
    refine segment_subset_convexHull (𝕜 := ℝ) ?_ ?_ (openSegment_subset_segment ℝ p q hx) <;> simp
  obtain ⟨ε, hε, hm⟩ : ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - v) ∈ ch A := by
    have hc : Filter.Tendsto (fun e : ℝ => x + e • (x - v)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      have : Continuous (fun e : ℝ => x + e • (x - v)) := by fun_prop
      have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h1
    have h1 := hc.eventually (mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨e, he1, he2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨e, he2, he1⟩
  obtain ⟨t', ht', hx', δ, hδ, hm'⟩ := hT.ray (interior_subset hi) hε hm
  obtain ⟨a, b, ha, hb, hab, hxe⟩ := hx
  have ha' : a = 1 - b := by linarith
  have hp : p ∈ t' := by
    refine hT.mem_of ht ht' (v := p) (p := v) (q := q) (by rw [h, Finset.insert_comm]) hxt hx' ?_
    have : cr (q - v) (x - v) = -(a * cr (p - v) (q - v)) := by
      rw [← hxe, ha']; simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; have := mul_pos ha hX; linarith
  have hq : q ∈ t' := by
    refine hT.mem_of ht ht' (v := q) (p := v) (q := p) (by rw [h]; ext; simp; tauto) hxt hx' ?_
    have : cr (p - v) (x - v) = b * cr (p - v) (q - v) := by
      rw [← hxe, ha']; simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; positivity
  refine ⟨t', ht', ?_, hp, hq⟩
  rintro rfl
  rw [h, ch_tri] at hm'
  have h1 := tri_side hX hm'
  have : cr (q - p) (x + δ • (x - v) - p) = -(δ * cr (p - v) (q - v)) := by
    rw [← hxe, ha']; simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this] at h1
  have := mul_pos hδ hX
  linarith

end

end

section

open Real MeasureTheory Set

def nrm (A : Finset Plane) (v : Plane) : Set ℝ := {φ | ∀ w ∈ A, ip (w - v) (dir φ) ≤ 0}

noncomputable def chi (S : Set ℝ) (φ : ℝ) : ℝ := S.indicator (fun _ => (1 : ℝ)) φ

theorem chi_mem {S : Set ℝ} {φ : ℝ} (h : φ ∈ S) : chi S φ = 1 := indicator_of_mem h _

theorem chi_not {S : Set ℝ} {φ : ℝ} (h : φ ∉ S) : chi S φ = 0 := indicator_of_notMem h _

theorem dir_add_pi (φ : ℝ) : dir (φ + π) = -dir φ := by apply pext <;> simp

theorem ip_dir_add (y : Plane) (φ : ℝ) : ip y (dir (φ + π / 2)) = cr (dir φ) y := by
  simp [ip, cr, cos_add_pi_div_two, sin_add_pi_div_two]; ring

theorem ip_dir_sub (y : Plane) (φ : ℝ) : ip y (dir (φ + -(π / 2))) = -cr (dir φ) y := by
  rw [← sub_eq_add_neg]
  simp [ip, cr, cos_sub_pi_div_two, sin_sub_pi_div_two]; ring

theorem dir_sq (φ : ℝ) : dir φ 0 ^ 2 + dir φ 1 ^ 2 = 1 := by simp

theorem not_flat {S : Set Plane} (h : (interior S).Nonempty) {n : Plane} (hn : n ≠ 0) (v : Plane) :
    ∃ x ∈ S, ip n (x - v) ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hy : x + (ε / 2 / ‖n‖) • n ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp; linarith
  have h3 := hno _ (interior_subset hx)
  have h4 := hno _ (interior_subset (hb hy))
  have h5 : (ε / 2 / ‖n‖) * ip n n = 0 := by
    generalize ε / 2 / ‖n‖ = μ at *
    simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3 h4 ⊢
    linear_combination h4 - h3
  have h6 : ip n n = 0 := (mul_eq_zero.1 h5).resolve_left (by positivity)
  apply hn
  simp only [ip] at h6
  apply pext
  · simp; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
  · simp; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]

theorem ch_le {A : Finset Plane} {n v : Plane} (h : ∀ w ∈ A, ip n (w - v) ≤ 0) {x : Plane}
    (hx : x ∈ ch A) : ip n (x - v) ≤ 0 := by
  have hc : Convex ℝ {x : Plane | ip n (x - v) ≤ 0} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq] at hx hy ⊢
    have e : ip n (a • x + b • y - v) = a * ip n (x - v) + b * ip n (y - v) := by
      have : a = 1 - b := by linarith
      subst this
      simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; nlinarith
  exact convexHull_min (t := {x : Plane | ip n (x - v) ≤ 0}) (fun w hw => h w hw) hc hx

theorem exists_vertex {A : Finset Plane} (h : (interior (ch A)).Nonempty) {n : Plane} (hn : n ≠ 0)
    (v : Plane) : ∃ w ∈ A, ip n (w - v) ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx, hne⟩ := not_flat h hn v
  have h1 := ch_le (fun w hw => (hno w hw).le) hx
  have h2 := ch_le (n := -n) (v := v) (fun w hw => by
    have := hno w hw
    simp only [ip, PiLp.neg_apply] at this ⊢; linarith) hx
  apply hne
  simp only [ip, PiLp.neg_apply] at h1 h2 ⊢; linarith

theorem support {A : Finset Plane} (h : (interior (ch A)).Nonempty) {v : Plane}
    (hv : v ∉ interior (ch A)) : ∃ n : Plane, n ≠ 0 ∧ ∀ w ∈ ch A, ip n (w - v) ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (ch_convex A).interior isOpen_interior hv
  have h1 : ∀ x : Plane, ip ((InnerProductSpace.toDual ℝ Plane).symm f) x = f x := by
    intro x; rw [← inner_eq, InnerProductSpace.toDual_symm_apply]
  refine ⟨(InnerProductSpace.toDual ℝ Plane).symm f, ?_, ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := h
    have h2 := hf a ha
    rw [← h1, ← h1, h0] at h2
    simp [ip] at h2
  · intro w hw
    rw [h1, map_sub, sub_nonpos]
    have h2 : w ∈ closure (interior (ch A)) := by
      rw [(ch_convex A).closure_interior_eq_closure_of_nonempty_interior h]
      exact subset_closure hw
    exact closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const) h2

theorem only_vertex {A : Finset Plane} {v : Plane} {φ : ℝ} (h : ∀ w ∈ A, w ≠ v → 0 < cr (dir φ) (w - v))
    {x : Plane} (hx : x ∈ ch A) (h0 : cr (dir φ) (x - v) = 0) : x = v := by
  have hc : Convex ℝ {x : Plane | x = v ∨ 0 < cr (dir φ) (x - v)} := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    have e : cr (dir φ) (a • x + b • y - v) = a * cr (dir φ) (x - v) + b * cr (dir φ) (y - v) := by
      have : a = 1 - b := by linarith
      subst this
      simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp only [mem_setOf_eq] at hx hy ⊢
    have h0 : cr (dir φ) (v - v) = 0 := by simp [cr]
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · left; rw [← add_smul, hab, one_smul]
      · right; rw [e, h0]; have := mul_pos hb hy; linarith
    · rcases hy with rfl | hy
      · right; rw [e, h0]; have := mul_pos ha hx; linarith
      · right; rw [e]; have := mul_pos ha hx; have := mul_pos hb hy; linarith
  have h1 : x ∈ {x : Plane | x = v ∨ 0 < cr (dir φ) (x - v)} := by
    refine convexHull_min ?_ hc hx
    intro w hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · exact Or.inr (h w hw hwv)
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h0 h1.ne'

theorem crossing {A : Finset Plane} {v p q : Plane} {φ : ℝ} (hp : p ∈ A) (hq : q ∈ A)
    (h1 : 0 < cr (dir φ) (p - v)) (h2 : cr (dir φ) (q - v) < 0) :
    φ ∈ Dirs (ch A) v ∨ φ + π ∈ Dirs (ch A) v ∨ cr (p - v) (q - v) = 0 := by
  set c := cr (dir φ) (p - v) with hc
  set e := cr (dir φ) (q - v) with he
  have hce : 0 < c - e := by linarith
  have hab : -e / (c - e) + c / (c - e) = 1 := by field_simp; ring
  have hy : (-e / (c - e)) • p + (c / (c - e)) • q ∈ ch A :=
    ch_convex A (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
      (div_nonneg (by linarith) hce.le) (div_nonneg h1.le hce.le) hab
  have hd := dir_sq φ
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, (-e / (c - e)) • p + (c / (c - e)) • q = v + μ • dir φ := by
    refine ⟨ip (dir φ) ((-e / (c - e)) • p + (c / (c - e)) • q - v), ?_⟩
    have h0 : cr (dir φ) ((-e / (c - e)) • p + (c / (c - e)) • q - v) = 0 := by
      have e1 : cr (dir φ) ((-e / (c - e)) • p + (c / (c - e)) • q - v) =
          -e / (c - e) * c + c / (c - e) * e := by
        have h3 : -e / (c - e) = 1 - c / (c - e) := by linarith
        rw [h3, hc, he]
        simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e1]; field_simp; ring
    generalize (-e / (c - e)) • p + (c / (c - e)) • q = y at *
    apply pext
    · simp only [cr, ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      linear_combination (-(y 0 - v 0)) * hd - (dir φ 1) * h0
    · simp only [cr, ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      linear_combination (-(y 1 - v 1)) * hd + (dir φ 0) * h0
  rw [hμ] at hy
  rcases lt_trichotomy μ 0 with h | h | h
  · right; left
    refine ⟨-μ, by linarith, ?_⟩
    rw [dir_add_pi, smul_neg, neg_smul, neg_neg]; exact hy
  · right; right
    rw [h, zero_smul, add_zero] at hμ
    have k0 := congrArg (fun x : Plane => x 0) hμ
    have k1 := congrArg (fun x : Plane => x 1) hμ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at k0 k1
    have ha : -e / (c - e) ≠ 0 := (div_pos (by linarith) hce).ne'
    have h3 : c / (c - e) = 1 - -e / (c - e) := by linarith
    rw [h3] at k0 k1
    refine (mul_eq_zero.1 (?_ : -e / (c - e) * cr (p - v) (q - v) = 0)).resolve_left ha
    simp only [cr, PiLp.sub_apply]
    linear_combination (q 1 - v 1) * k0 - (q 0 - v 0) * k1
  · left; exact ⟨μ, h, hy⟩

theorem four {A : Finset Plane} (hi : (interior (ch A)).Nonempty) {v : Plane} (hv : v ∈ A) {φ : ℝ}
    (hφ : ∀ w ∈ A, w ≠ v → cr (w - v) (dir φ) ≠ 0) [Decidable (v ∈ interior (ch A))] :
    chi (Dirs (ch A) v) φ + chi (Dirs (ch A) v) (φ + π) + chi (nrm A v) (φ + π / 2)
      + chi (nrm A v) (φ + -(π / 2)) = if v ∈ interior (ch A) then 2 else 1 := by
  have hvK : v ∈ ch A := subset_convexHull ℝ _ hv
  split_ifs with hin
  · have hall : ∀ ψ, ψ ∈ Dirs (ch A) v := by
      intro ψ
      have hc : Filter.Tendsto (fun e : ℝ => v + e • dir ψ) (nhdsWithin 0 (Ioi 0)) (nhds v) := by
        have : Continuous (fun e : ℝ => v + e • dir ψ) := by fun_prop
        have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h1
      have h1 := hc.eventually (mem_interior_iff_mem_nhds.1 hin)
      obtain ⟨e, he1, he2⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨e, he2, he1⟩
    have hnone : ∀ ψ, ψ ∉ nrm A v := by
      intro ψ hψ
      obtain ⟨ε, hε, hm⟩ := hall ψ
      have := ch_le (n := dir ψ) (v := v) (fun w hw => by
        have := hψ w hw; simp only [ip] at this ⊢; linarith) hm
      have hd := dir_sq ψ
      have e : ip (dir ψ) (v + ε • dir ψ - v) = ε := by
        simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ε * hd
      linarith
    rw [chi_mem (hall _), chi_mem (hall _), chi_not (hnone _), chi_not (hnone _)]; norm_num
  · have hφ' : ∀ w ∈ A, w ≠ v → cr (dir φ) (w - v) ≠ 0 := by
      intro w hw hwv h; apply hφ w hw hwv; simp only [cr] at h ⊢; linarith
    have h00 : cr (dir φ) (v - v) = 0 := by simp [cr]
    have n1 : φ + π / 2 ∈ nrm A v ↔ ∀ w ∈ A, cr (dir φ) (w - v) ≤ 0 := by
      simp only [nrm, mem_setOf_eq, ip_dir_add]
    have n2 : φ + -(π / 2) ∈ nrm A v ↔ ∀ w ∈ A, 0 ≤ cr (dir φ) (w - v) := by
      simp only [nrm, mem_setOf_eq, ip_dir_sub, neg_nonpos]
    have hcrpi : ∀ y, cr (dir (φ + π)) y = -cr (dir φ) y := by
      intro y; rw [dir_add_pi]; simp only [cr, PiLp.neg_apply]; ring
    obtain ⟨w0, hw0, hw0v⟩ := exists_vertex hi (dir_ne (φ + π / 2)) v
    have hw0' : cr (dir φ) (w0 - v) ≠ 0 := by
      rw [← ip_dir_add]; intro h; apply hw0v; simp only [ip] at h ⊢; linarith
    have key : ∀ ψ : ℝ, (∀ y, cr (dir ψ) y = cr (dir φ) y ∨ cr (dir ψ) y = -cr (dir φ) y) →
        ((∀ w ∈ A, cr (dir φ) (w - v) ≤ 0) ∨ (∀ w ∈ A, 0 ≤ cr (dir φ) (w - v))) →
        ψ ∉ Dirs (ch A) v := by
      rintro ψ hψ hs ⟨ε, hε, hm⟩
      have h0 : cr (dir φ) (dir ψ) = 0 := by
        have h1 := hψ (dir ψ)
        have h2 : cr (dir ψ) (dir ψ) = 0 := by simp only [cr]; ring
        rcases h1 with h1 | h1 <;> linarith
      have h3 : v + ε • dir ψ = v := by
        rcases hs with hs | hs
        · refine only_vertex (φ := φ + π) (fun w hw hwv => ?_) hm ?_
          · rw [hcrpi]; have := (hs w hw).lt_of_ne (hφ' w hw hwv); linarith
          · rw [hcrpi, cr_ray, h0]; simp
        · refine only_vertex (φ := φ) (fun w hw hwv => ?_) hm ?_
          · exact (hs w hw).lt_of_ne' (hφ' w hw hwv)
          · rw [cr_ray, h0]; simp
      have h4 : ε • dir ψ = 0 := by simpa using h3
      rcases smul_eq_zero.1 h4 with h5 | h5
      · linarith
      · exact dir_ne ψ h5
    have k1 : ∀ y, cr (dir φ) y = cr (dir φ) y ∨ cr (dir φ) y = -cr (dir φ) y := fun y => Or.inl rfl
    have k2 : ∀ y, cr (dir (φ + π)) y = cr (dir φ) y ∨ cr (dir (φ + π)) y = -cr (dir φ) y :=
      fun y => Or.inr (hcrpi y)
    by_cases hP : ∀ w ∈ A, cr (dir φ) (w - v) ≤ 0
    · have hM : ¬ ∀ w ∈ A, 0 ≤ cr (dir φ) (w - v) := fun h => hw0' (le_antisymm (hP _ hw0) (h _ hw0))
      rw [chi_mem (n1.2 hP), chi_not (mt n2.1 hM), chi_not (key _ k1 (Or.inl hP)),
        chi_not (key _ k2 (Or.inl hP))]; norm_num
    · by_cases hM : ∀ w ∈ A, 0 ≤ cr (dir φ) (w - v)
      · rw [chi_not (mt n1.1 hP), chi_mem (n2.2 hM), chi_not (key _ k1 (Or.inr hM)),
          chi_not (key _ k2 (Or.inr hM))]; norm_num
      · rw [chi_not (mt n1.1 hP), chi_not (mt n2.1 hM)]
        push Not at hP hM
        obtain ⟨p, hp, hpc⟩ := hP
        obtain ⟨q, hq, hqc⟩ := hM
        obtain ⟨n, hn, hsup⟩ := support hi hin
        have hd := dir_sq φ
        have hone : ¬ (φ ∈ Dirs (ch A) v ∧ φ + π ∈ Dirs (ch A) v) := by
          rintro ⟨⟨ε, hε, h1⟩, ⟨δ, hδ, h2⟩⟩
          have f1 := hsup _ h1
          have f2 := hsup _ h2
          have g1 : ip n (v + ε • dir φ - v) = ε * ip n (dir φ) := by
            simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have g2 : ip n (v + δ • dir (φ + π) - v) = -(δ * ip n (dir φ)) := by
            rw [dir_add_pi]
            simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
          rw [g1] at f1; rw [g2] at f2
          have f3 : ip n (dir φ) = 0 := by
            refine le_antisymm ?_ ?_
            · by_contra h; push Not at h; have := mul_pos hε h; linarith
            · by_contra h; push Not at h; have := mul_neg_of_pos_of_neg hδ h; linarith
          have f4 : ∀ y, ip n y = cr (dir φ) n * cr (dir φ) y := by
            intro y
            simp only [ip, cr] at f3 ⊢
            linear_combination (-(n 0 * y 0 + n 1 * y 1)) * hd + (dir φ 0 * y 0 + dir φ 1 * y 1) * f3
          have f5 := hsup p (subset_convexHull ℝ _ hp)
          have f6 := hsup q (subset_convexHull ℝ _ hq)
          rw [f4] at f5 f6
          have f7 : cr (dir φ) n = 0 := by
            refine le_antisymm ?_ ?_
            · by_contra h; push Not at h; have := mul_pos h hpc; linarith
            · by_contra h; push Not at h; have := mul_pos_of_neg_of_neg h hqc; linarith
          have f8 := f4 n
          rw [f7] at f8
          simp only [ip] at f8
          apply hn
          apply pext
          · simp; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
          · simp; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
        have hsome : φ ∈ Dirs (ch A) v ∨ φ + π ∈ Dirs (ch A) v := by
          rcases crossing hp hq hpc hqc with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · have hpq : (!₂[-(p - q) 1, (p - q) 0] : Plane) ≠ 0 := by
              intro h0
              have h3 := congrArg (fun x : Plane => x 0) h0
              have h4 := congrArg (fun x : Plane => x 1) h0
              simp at h3 h4
              have : p = q := by apply pext <;> linarith
              rw [this] at hpc; linarith
            obtain ⟨w, hw, hwne⟩ := exists_vertex hi hpq v
            have hwne' : cr (p - q) (w - v) ≠ 0 := by
              intro h0; apply hwne; simp [ip]; simp [cr] at h0; linarith
            have hwv : w ≠ v := by rintro rfl; simp [cr] at hwne'
            rcases lt_or_gt_of_ne (hφ' w hw hwv) with hs | hs
            · rcases crossing hp hw hpc hs with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr h1
              · exfalso; apply hwne'
                have e1 : cr (p - q) (w - v) = cr (p - v) (w - v) - cr (q - v) (w - v) := by
                  simp only [cr, PiLp.sub_apply]; ring
                have e2 : cr (dir φ) (p - v) * cr (q - v) (w - v) = 0 := by
                  have : cr (dir φ) (p - v) * cr (q - v) (w - v) =
                    cr (dir φ) (q - v) * cr (p - v) (w - v) - cr (dir φ) (w - v) * cr (p - v) (q - v) := by
                    simp only [cr, PiLp.sub_apply]; ring
                  rw [this, h1, h]; ring
                rw [e1, h1, (mul_eq_zero.1 e2).resolve_left hpc.ne']; ring
            · rcases crossing hw hq hs hqc with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr h1
              · exfalso; apply hwne'
                have e1 : cr (p - q) (w - v) = cr (p - v) (w - v) + cr (w - v) (q - v) := by
                  simp only [cr, PiLp.sub_apply]; ring
                have e2 : cr (dir φ) (q - v) * cr (p - v) (w - v) = 0 := by
                  have : cr (dir φ) (q - v) * cr (p - v) (w - v) =
                    cr (dir φ) (w - v) * cr (p - v) (q - v) - cr (dir φ) (p - v) * cr (w - v) (q - v) := by
                    simp only [cr, PiLp.sub_apply]; ring
                  rw [this, h1, h]; ring
                rw [e1, h1, (mul_eq_zero.1 e2).resolve_left hqc.ne]; ring
        rcases hsome with h | h
        · rw [chi_mem h, chi_not (fun h' => hone ⟨h, h'⟩)]; norm_num
        · rw [chi_mem h, chi_not (fun h' => hone ⟨h', h⟩)]; norm_num

end

section

open Real MeasureTheory Set

noncomputable def ang (t : Finset Plane) (v : Plane) : ℝ := meas (Dirs (ch t) v)

noncomputable def turn (A : Finset Plane) (v : Plane) : ℝ := meas (nrm A v)

theorem int_chi {S : Set ℝ} (hS : MeasurableSet S) (θ a b : ℝ) :
    IntervalIntegrable (fun φ => chi S (φ + θ)) volume a b := by
  have h : MeasurableSet {φ : ℝ | φ + θ ∈ S} := (measurable_add_const θ) hS
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1 : ℝ)) (by simp)).indicator h

theorem nrm_closed (A : Finset Plane) (v : Plane) : IsClosed (nrm A v) := by
  have : nrm A v = ⋂ w ∈ A, {φ | ip (w - v) (dir φ) ≤ 0} := by ext; simp [nrm]
  rw [this]
  refine isClosed_biInter fun w _ => isClosed_le ?_ continuous_const
  simp only [ip, dir_zero, dir_one]; fun_prop

theorem nrm_periodic (A : Finset Plane) (v : Plane) (φ : ℝ) : φ + 2 * π ∈ nrm A v ↔ φ ∈ nrm A v := by
  simp only [nrm, mem_setOf_eq, dir_add_two_pi]

theorem int_shift {S : Set ℝ} (hS : ∀ φ, φ + 2 * π ∈ S ↔ φ ∈ S) (θ : ℝ) :
    ∫ φ in (-π)..π, chi S (φ + θ) = meas S := meas_shift hS θ

theorem int_zero (S : Set ℝ) : ∫ φ in (-π)..π, chi S φ = meas S := rfl

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem IsDelaunayTriangulation.dirs_closed (hT : IsDelaunayTriangulation A T) {t : Finset Plane}
    (ht : t ∈ T) {v : Plane} (hv : v ∈ t) : IsClosed (Dirs (ch t) v) := by
  obtain ⟨p, q, he, hX⟩ := hT.data ht hv
  rw [he, ch_tri]; exact isClosed_dirs_tri hX

theorem IsDelaunayTriangulation.sum_chi (hT : IsDelaunayTriangulation A T) {v : Plane} (hv : v ∈ A)
    {φ : ℝ} (hφ : ∀ w ∈ A, w ≠ v → cr (w - v) (dir φ) ≠ 0) :
    ∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) φ = chi (Dirs (ch A) v) φ := by
  have hvK : v ∈ ch A := subset_convexHull ℝ _ hv
  by_cases h : φ ∈ Dirs (ch A) v
  · obtain ⟨ε, hε, hm⟩ := h
    obtain ⟨t, ht, hvt, δ, hδ, hm'⟩ := hT.ray hvK hε hm
    have hvt' := hT.mem_vertex ht hv hvt
    have h1 : φ ∈ Dirs (ch t) v := ⟨δ, hδ, hm'⟩
    have h0 : φ ∈ Dirs (ch A) v := ⟨ε, hε, hm⟩
    rw [chi_mem h0, Finset.sum_eq_single t, chi_mem h1]
    · intro s hs hst
      rw [Finset.mem_filter] at hs
      exact chi_not fun h2 => hst (hT.eq_of_dirs hs.1 ht hs.2 hvt' hφ h2 h1)
    · intro h2; exact absurd (Finset.mem_filter.2 ⟨ht, hvt'⟩) h2
  · rw [chi_not h]
    refine Finset.sum_eq_zero fun t ht => chi_not ?_
    rw [Finset.mem_filter] at ht
    rintro ⟨ε, hε, hm⟩
    exact h ⟨ε, hε, convexHull_mono (Finset.coe_subset.2 (hT.subset t ht.1)) hm⟩

theorem good_ae (A : Finset Plane) (v : Plane) :
    ∀ᵐ φ : ℝ, ∀ w ∈ A, w ≠ v → cr (w - v) (dir φ) ≠ 0 := by
  have h : (⋃ w ∈ A.filter (· ≠ v), {φ : ℝ | cr (w - v) (dir φ) = 0}).Countable := by
    refine Set.Countable.biUnion (Finset.countable_toSet _) fun w hw => ?_
    exact countable_cr (sub_ne_zero.2 (Finset.mem_filter.1 hw).2)
  filter_upwards [h.ae_notMem volume] with φ hφ w hw hwv h0
  exact hφ (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hw, hwv⟩)) h0)

open Classical in
theorem IsDelaunayTriangulation.angle_sum (hT : IsDelaunayTriangulation A T)
    (hi : (interior (ch A)).Nonempty) {v : Plane} (hv : v ∈ A) :
    ∑ t ∈ T with v ∈ t, ang t v + turn A v = if v ∈ interior (ch A) then 2 * π else π := by
  have hpi := pi_pos
  set c : ℝ := if v ∈ interior (ch A) then 2 else 1 with hc
  have hae : ∀ᵐ φ : ℝ, (∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) (φ + 0)) +
      (∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) (φ + π)) + chi (nrm A v) (φ + π / 2) +
      chi (nrm A v) (φ + -(π / 2)) = c := by
    filter_upwards [good_ae A v] with φ hφ
    have hφ' : ∀ w ∈ A, w ≠ v → cr (w - v) (dir (φ + π)) ≠ 0 := by
      intro w hw hwv h; apply hφ w hw hwv
      rw [dir_add_pi] at h; simp only [cr, PiLp.neg_apply] at h ⊢; linarith
    rw [add_zero, hT.sum_chi hv hφ, hT.sum_chi hv hφ', four hi hv hφ]
  have hint : ∫ φ in (-π)..π, ((∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) (φ + 0)) +
      (∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) (φ + π)) + chi (nrm A v) (φ + π / 2) +
      chi (nrm A v) (φ + -(π / 2))) = 2 * π * c := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c) (hae.mono fun φ h _ => h),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have I1 : ∀ θ, ∀ t ∈ T.filter (v ∈ ·), IntervalIntegrable (fun φ => chi (Dirs (ch t) v) (φ + θ))
      volume (-π) π := fun θ t ht =>
    int_chi (hT.dirs_closed (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2).measurableSet _ _ _
  have I2 : ∀ θ, IntervalIntegrable (fun φ => ∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) (φ + θ))
      volume (-π) π := fun θ => by
    have := IntervalIntegrable.sum _ (I1 θ)
    simpa only [Finset.sum_fn] using this
  have I3 : ∀ θ, IntervalIntegrable (fun φ => chi (nrm A v) (φ + θ)) volume (-π) π :=
    fun θ => int_chi (nrm_closed A v).measurableSet _ _ _
  have S1 : ∀ θ, ∫ φ in (-π)..π, ∑ t ∈ T with v ∈ t, chi (Dirs (ch t) v) (φ + θ) =
      ∑ t ∈ T with v ∈ t, ang t v := by
    intro θ
    rw [intervalIntegral.integral_finsetSum (I1 θ)]
    exact Finset.sum_congr rfl fun t _ => int_shift (dirs_periodic _ _) θ
  rw [intervalIntegral.integral_add (((I2 0).add (I2 π)).add (I3 _)) (I3 _),
    intervalIntegral.integral_add ((I2 0).add (I2 π)) (I3 _),
    intervalIntegral.integral_add (I2 0) (I2 π), S1, S1, int_shift (nrm_periodic A v),
    int_shift (nrm_periodic A v)] at hint
  rw [show meas (nrm A v) = turn A v from rfl] at hint
  rw [hc] at hint
  split_ifs at hint ⊢ <;> linarith

theorem chi_total (hA : A.Nonempty) : ∀ᵐ φ : ℝ, ∑ v ∈ A, chi (nrm A v) φ = 1 := by
  classical
  have h : (⋃ x ∈ (A ×ˢ A).filter (fun x => x.1 ≠ x.2),
      {φ : ℝ | cr (!₂[(x.1 - x.2) 1, -(x.1 - x.2) 0] : Plane) (dir φ) = 0}).Countable := by
    refine Set.Countable.biUnion (Finset.countable_toSet _) fun x hx => ?_
    refine countable_cr fun h0 => (Finset.mem_filter.1 hx).2 ?_
    have h3 := congrArg (fun x : Plane => x 0) h0
    have h4 := congrArg (fun x : Plane => x 1) h0
    simp at h3 h4
    apply pext <;> linarith
  filter_upwards [h.ae_notMem volume] with φ hφ
  obtain ⟨v, hv, hmax⟩ := A.exists_max_image (fun w => ip w (dir φ)) hA
  have hsub : ∀ a b : Plane, ip (a - b) (dir φ) = ip a (dir φ) - ip b (dir φ) := by
    intro a b; simp only [ip, PiLp.sub_apply]; ring
  have h1 : φ ∈ nrm A v := fun w hw => by rw [hsub]; have := hmax w hw; linarith
  rw [Finset.sum_eq_single_of_mem v hv, chi_mem h1]
  intro w hw hwv
  refine chi_not fun h2 => hφ ?_
  refine mem_biUnion (x := (w, v)) (Finset.mem_coe.2 (Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨hw, hv⟩, hwv⟩)) ?_
  have h3 := h1 w hw
  have h4 := h2 v hv
  have h5 : ip (w - v) (dir φ) = 0 := by rw [hsub] at h3 h4 ⊢; linarith
  simp only [mem_setOf_eq]
  rw [← h5]; simp [cr, ip]; ring

theorem turn_total (hA : A.Nonempty) : ∑ v ∈ A, turn A v = 2 * π := by
  have hae := chi_total hA
  have h2 : ∫ φ in (-π)..π, ∑ v ∈ A, chi (nrm A v) (φ + 0) = 2 * π := by
    simp only [add_zero]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) (hae.mono fun φ h _ => h),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_finsetSum fun v _ => int_chi (nrm_closed A v).measurableSet _ _ _] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun v _ => (int_shift (nrm_periodic A v) 0).symm

theorem ang_tri {t : Finset Plane} {v p q : Plane} (h : t = {v, p, q})
    (hX : 0 < cr (p - v) (q - v)) : ang t v = EuclideanGeometry.angle p v q ∧
      ang t p = EuclideanGeometry.angle q p v ∧ ang t q = EuclideanGeometry.angle v q p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ang, h, ch_tri, meas_dirs_tri hX]
  · rw [ang, h, show ({v, p, q} : Finset Plane) = {p, q, v} by ext; simp; tauto, ch_tri,
      meas_dirs_tri (by rw [cr_rot]; exact hX)]
  · rw [ang, h, show ({v, p, q} : Finset Plane) = {q, v, p} by ext; simp; tauto, ch_tri,
      meas_dirs_tri (by rw [cr_rot']; exact hX)]

theorem sum_tri {t : Finset Plane} {v p q : Plane} (h : t = {v, p, q})
    (hX : 0 < cr (p - v) (q - v)) (f : Plane → ℝ) : ∑ u ∈ t, f u = f v + f p + f q := by
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  rw [h, Finset.sum_insert (by simp [hp.symm, hq.symm]), Finset.sum_pair hpq]; ring

theorem IsDelaunayTriangulation.tri_sum (hT : IsDelaunayTriangulation A T) {t : Finset Plane}
    (ht : t ∈ T) : ∑ v ∈ t, ang t v = π := by
  obtain ⟨v, hv⟩ : t.Nonempty := by rw [← Finset.card_pos, hT.card_eq t ht]; norm_num
  obtain ⟨p, q, h, hX⟩ := hT.data ht hv
  obtain ⟨h1, h2, h3⟩ := ang_tri h hX
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  rw [sum_tri h hX, h1, h2, h3]
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := p) (p₂ := v) q hp.symm
  linarith

open Classical in
theorem IsDelaunayTriangulation.count (hT : IsDelaunayTriangulation A T)
    (hi : (interior (ch A)).Nonempty) :
    (T.card : ℝ) + 2 = 2 * A.card - (A.filter (· ∉ interior (ch A))).card := by
  have hA : A.Nonempty := by
    obtain ⟨w, hw, _⟩ := exists_vertex hi (dir_ne 0) 0
    exact ⟨w, hw⟩
  have h1 : ∑ v ∈ A, (∑ t ∈ T with v ∈ t, ang t v + turn A v) =
      ∑ v ∈ A, if v ∈ interior (ch A) then 2 * π else π :=
    Finset.sum_congr rfl fun v hv => hT.angle_sum hi hv
  rw [Finset.sum_add_distrib, turn_total hA] at h1
  have h2 : ∑ v ∈ A, ∑ t ∈ T with v ∈ t, ang t v = ∑ t ∈ T, ∑ v ∈ t, ang t v := by
    refine Finset.sum_comm' ?_
    intro v t
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hT.subset t h.2 h.1, h.2, h.1⟩⟩
  rw [h2, Finset.sum_congr rfl fun t ht => hT.tri_sum ht, Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : ∑ v ∈ A, (if v ∈ interior (ch A) then 2 * π else π) =
      2 * π * A.card - π * (A.filter (· ∉ interior (ch A))).card := by
    have : ∀ v ∈ A, (if v ∈ interior (ch A) then 2 * π else π) =
        2 * π - π * (if v ∉ interior (ch A) then 1 else 0) := by
      intro v _; split_ifs <;> first | (exfalso; tauto) | ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]; ring
  rw [h3] at h1
  have hpi := pi_pos
  refine mul_left_cancel₀ hpi.ne' ?_
  linarith

end

end

section

open Real MeasureTheory Set

abbrev Flag := (_ : Finset Plane) × Plane

def flags (T : Finset (Finset Plane)) : Finset Flag := T.sigma fun t => t

open Classical in
noncomputable def side (x : Flag) : Finset Plane := x.1.erase x.2

open Classical in
noncomputable def fib (T : Finset (Finset Plane)) (e : Finset Plane) : Finset Flag :=
  (flags T).filter fun x => side x = e

open Classical in
noncomputable def bd (T : Finset (Finset Plane)) : Finset Flag :=
  (flags T).filter fun x => (fib T (side x)).card = 1

theorem mem_flags {T : Finset (Finset Plane)} {x : Flag} : x ∈ flags T ↔ x.1 ∈ T ∧ x.2 ∈ x.1 :=
  Finset.mem_sigma

theorem mem_fib {T : Finset (Finset Plane)} {x : Flag} {e : Finset Plane} :
    x ∈ fib T e ↔ x ∈ flags T ∧ side x = e := by
  classical
  simp [fib]

theorem mem_bd {T : Finset (Finset Plane)} {x : Flag} :
    x ∈ bd T ↔ x ∈ flags T ∧ (fib T (side x)).card = 1 := by
  classical
  simp [bd]

theorem mem_sub {t s : Finset Plane} {v p q x : Plane} (h : t = {v, p, q}) (hs : s ⊆ t)
    (hx : x ∈ ch s) (hne : cr (q - p) (x - p) ≠ 0) : v ∈ s := by
  by_contra hv
  have h2 : ((s : Finset Plane) : Set Plane) ⊆ {p, q} := by
    intro y hy
    have hy1 := hs (Finset.mem_coe.1 hy)
    rw [h] at hy1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
    rcases hy1 with rfl | hy1 | hy1
    · exact absurd hy hv
    · exact Or.inl hy1
    · exact Or.inr hy1
  have h3 := convexHull_mono (𝕜 := ℝ) h2 hx
  rw [convexHull_pair] at h3
  exact hne (segment_cr h3)

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem IsDelaunayTriangulation.flag (hT : IsDelaunayTriangulation A T) {x : Flag}
    (hx : x ∈ flags T) : ∃ p q, x.1 = {x.2, p, q} ∧ side x = {p, q} ∧ 0 < cr (p - x.2) (q - x.2) := by
  classical
  obtain ⟨h1, h2⟩ := mem_flags.1 hx
  obtain ⟨p, q, h, hX⟩ := hT.data h1 h2
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  refine ⟨p, q, h, ?_, hX⟩
  rw [side, h, Finset.erase_insert (by simp [hp.symm, hq.symm])]

theorem IsDelaunayTriangulation.flag_of (hT : IsDelaunayTriangulation A T) {x : Flag}
    (hx : x ∈ flags T) {p q : Plane} (h : side x = {p, q}) :
    x.1 = {x.2, p, q} ∧ cr (q - p) (x.2 - p) ≠ 0 := by
  classical
  obtain ⟨h1, h2⟩ := mem_flags.1 hx
  have h3 : x.1 = {x.2, p, q} := by rw [← h, side, Finset.insert_erase h2]
  refine ⟨h3, ?_⟩
  rw [cr_rot]
  have h4 := hT.nondegenerate _ h1
  rw [h3] at h4
  refine cr_ne_of_interior ?_
  simpa using h4

theorem side_card (hT : IsDelaunayTriangulation A T) {x : Flag} (hx : x ∈ flags T) :
    (side x).card = 2 := by
  classical
  obtain ⟨h1, h2⟩ := mem_flags.1 hx
  rw [side, Finset.card_erase_of_mem h2, hT.card_eq _ h1]

theorem flag_ext {x y : Flag} (hx : x ∈ flags T) (hy : y ∈ flags T) (h : side x = side y)
    (h1 : x.1 = y.1) : x = y := by
  classical
  obtain ⟨-, h2⟩ := mem_flags.1 hx
  obtain ⟨-, h3⟩ := mem_flags.1 hy
  obtain ⟨t, u⟩ := x
  obtain ⟨t', u'⟩ := y
  simp only at h1 h2 h3
  subst h1
  congr 1
  by_contra hne
  have h4 : u ∈ side ⟨t, u'⟩ := Finset.mem_erase.2 ⟨hne, h2⟩
  rw [← h] at h4
  exact (Finset.mem_erase.1 h4).1 rfl

theorem IsDelaunayTriangulation.opp_sign (hT : IsDelaunayTriangulation A T) {x y : Flag}
    (hx : x ∈ flags T) (hy : y ∈ flags T) (hne : x ≠ y) {p q : Plane} (h1 : side x = {p, q})
    (h2 : side y = {p, q}) : cr (q - p) (x.2 - p) * cr (q - p) (y.2 - p) < 0 := by
  obtain ⟨e1, c1⟩ := hT.flag_of hx h1
  obtain ⟨e2, c2⟩ := hT.flag_of hy h2
  have hx1 := (mem_flags.1 hx).1
  have hy1 := (mem_flags.1 hy).1
  have swap : ∀ v : Plane, cr (p - q) (v - q) = -cr (q - p) (v - p) := by
    intro v; simp only [cr, PiLp.sub_apply]; ring
  rcases lt_or_gt_of_ne c1 with c1 | c1 <;> rcases lt_or_gt_of_ne c2 with c2 | c2
  · exfalso; apply hne
    refine flag_ext hx hy (h1.trans h2.symm) ?_
    refine hT.opposite hx1 hy1 (v := x.2) (v' := y.2) (p := q) (q := p) ?_ ?_ ?_ ?_
    · rw [e1, Finset.pair_comm]
    · rw [e2, Finset.pair_comm]
    · rw [swap]; linarith
    · rw [swap]; linarith
  · exact mul_neg_of_neg_of_pos c1 c2
  · exact mul_neg_of_pos_of_neg c1 c2
  · exfalso; apply hne
    exact flag_ext hx hy (h1.trans h2.symm) (hT.opposite hx1 hy1 e1 e2 c1 c2)

theorem IsDelaunayTriangulation.fib_le (hT : IsDelaunayTriangulation A T) (e : Finset Plane) :
    (fib T e).card ≤ 2 := by
  classical
  rcases (fib T e).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · obtain ⟨hx1, hx2⟩ := mem_fib.1 hx
    obtain ⟨p, q, -, he, -⟩ := hT.flag hx1
    rw [hx2] at he
    have : (fib T e).card ≤ (Finset.univ : Finset Bool).card := by
      refine Finset.card_le_card_of_injOn (fun y => decide (0 < cr (q - p) (y.2 - p)))
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro y hy z hz hyz
      obtain ⟨hy1, hy2⟩ := mem_fib.1 (Finset.mem_coe.1 hy)
      obtain ⟨hz1, hz2⟩ := mem_fib.1 (Finset.mem_coe.1 hz)
      by_contra hne
      have := hT.opp_sign hy1 hz1 hne (hy2.trans he) (hz2.trans he)
      simp only [decide_eq_decide] at hyz
      rcases mul_neg_iff.1 this with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd (hyz.1 h3) (by linarith)
      · exact absurd (hyz.2 h4) (by linarith)
    simpa using this

theorem fib_pos {x : Flag} (hx : x ∈ flags T) : x ∈ fib T (side x) := mem_fib.2 ⟨hx, rfl⟩

theorem IsDelaunayTriangulation.other (hT : IsDelaunayTriangulation A T) {x : Flag}
    (hx : x ∈ flags T) (hb : x ∉ bd T) : ∃ y ∈ flags T, y ≠ x ∧ side y = side x := by
  have h1 := hT.fib_le (side x)
  have h2 : 0 < (fib T (side x)).card := Finset.card_pos.2 ⟨x, fib_pos hx⟩
  have h3 : (fib T (side x)).card ≠ 1 := fun h => hb (mem_bd.2 ⟨hx, h⟩)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < (fib T (side x)).card) x
  exact ⟨y, (mem_fib.1 hy).1, hyx, (mem_fib.1 hy).2⟩

theorem bd_unique {x y : Flag} (hx : x ∈ bd T) (hy : y ∈ flags T) (h : side y = side x) : y = x := by
  obtain ⟨h1, h2⟩ := mem_bd.1 hx
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h2
  have h3 := fib_pos h1
  have h4 : y ∈ fib T (side x) := mem_fib.2 ⟨hy, h⟩
  rw [hz, Finset.mem_singleton] at h3 h4
  rw [h3, h4]

theorem IsDelaunayTriangulation.bd_frontier (hT : IsDelaunayTriangulation A T) {x : Flag}
    (hx : x ∈ bd T) {p q z : Plane} (h : side x = {p, q}) (hz : z ∈ openSegment ℝ p q) :
    z ∈ frontier (ch A) := by
  classical
  have hxf := (mem_bd.1 hx).1
  obtain ⟨p', q', e, he, hX⟩ := hT.flag hxf
  have hz' : z ∈ openSegment ℝ p' q' := by
    have h1 : ({p, q} : Finset Plane) = {p', q'} := h.symm.trans he
    have h2 : ({p, q} : Set Plane) = {p', q'} := by
      have := congrArg (fun s : Finset Plane => (s : Set Plane)) h1
      simpa using this
    rcases Set.pair_eq_pair_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · rw [openSegment_symm]; exact hz
  have hxt := (mem_flags.1 hxf).1
  have hzA : z ∈ ch A := by
    refine convexHull_mono (Finset.coe_subset.2 (hT.subset _ hxt)) ?_
    refine segment_subset_convexHull (𝕜 := ℝ) ?_ ?_ (openSegment_subset_segment ℝ p' q' hz') <;>
      · rw [e]; simp
  rw [(ch_closed A).frontier_eq]
  refine ⟨hzA, fun hi => ?_⟩
  obtain ⟨t', ht', hne, hp, hq⟩ := hT.second hxt e hX hz' hi
  obtain ⟨-, -, hpq⟩ := cr_pos_ne hX
  have h2 : ((t'.erase p').erase q').card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩), Finset.card_erase_of_mem hp,
      hT.card_eq _ ht']
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h2
  have hu1 : u ∈ (t'.erase p').erase q' := by rw [hu]; simp
  simp only [Finset.mem_erase] at hu1
  have h3 : t' = {u, p', q'} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hu1.2.2
      · exact hp
      · exact hq
    · rw [hT.card_eq _ ht', Finset.card_insert_of_notMem (by simp [hu1.1, hu1.2.1]), Finset.card_pair hpq]
  have hy : (⟨t', u⟩ : Flag) ∈ flags T := mem_flags.2 ⟨ht', hu1.2.2⟩
  have h4 : side (⟨t', u⟩ : Flag) = side x := by
    rw [he, side]; simp only
    rw [h3, Finset.erase_insert (by simp [hu1.1, hu1.2.1])]
  have h5 := bd_unique hx hy h4
  exact hne (congrArg (fun y : Flag => y.1) h5)

theorem outer {n y z : Plane} (hy : ip n y ≤ 0) (hz : ip n z ≤ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hn : n ≠ 0) (h : cr y z < 0) :
    cr n y / (|cr n y| + -ip n y) < cr n z / (|cr n z| + -ip n z) := by
  have nn : 0 < n 0 ^ 2 + n 1 ^ 2 := by
    by_contra h0
    apply hn
    apply pext
    · simp; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    · simp; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have pos : ∀ w : Plane, ip n w ≤ 0 → w ≠ 0 → 0 < |cr n w| + -ip n w := by
    intro w hw hw0
    by_contra hle
    push Not at hle
    have h1 := abs_nonneg (cr n w)
    have h2 : |cr n w| = 0 := by linarith
    have h3 : ip n w = 0 := by linarith
    have h4 := abs_eq_zero.1 h2
    apply hw0
    simp only [cr, ip] at h3 h4
    have f0 : (n 0 ^ 2 + n 1 ^ 2) * w 0 = 0 := by linear_combination n 0 * h3 - n 1 * h4
    have f1 : (n 0 ^ 2 + n 1 ^ 2) * w 1 = 0 := by linear_combination n 1 * h3 + n 0 * h4
    apply pext
    · simpa using (mul_eq_zero.1 f0).resolve_left nn.ne'
    · simpa using (mul_eq_zero.1 f1).resolve_left nn.ne'
  rw [div_lt_div_iff₀ (pos y hy hy0) (pos z hz hz0)]
  have key : 0 < cr n z * -ip n y - cr n y * -ip n z := by
    have : cr n z * -ip n y - cr n y * -ip n z = -((n 0 ^ 2 + n 1 ^ 2) * cr y z) := by
      simp only [cr, ip]; ring
    rw [this]; have := mul_neg_of_pos_of_neg nn h; linarith
  have hY : 0 ≤ -ip n y := by linarith
  have hZ : 0 ≤ -ip n z := by linarith
  generalize cr n y = a at *
  generalize cr n z = b at *
  generalize -ip n y = Y at *
  generalize -ip n z = Z at *
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3]
  · nlinarith
  · exfalso; nlinarith [mul_nonneg h2 hZ, mul_nonpos_of_nonpos_of_nonneg h4.le hY]
  · nlinarith [mul_nonneg h4 (by linarith : (0:ℝ) ≤ -a)]
  · nlinarith

end

end

section

open Real MeasureTheory Set

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem IsDelaunayTriangulation.exists_bd (hT : IsDelaunayTriangulation A T)
    (hi : (interior (ch A)).Nonempty) {v : Plane} (hv : v ∈ A) (hb : v ∉ interior (ch A)) :
    ∃ x ∈ bd T, v ∈ side x := by
  classical
  obtain ⟨n, hn, hsup⟩ := support hi hb
  have hs : ∀ w ∈ A, ip n (w - v) ≤ 0 := fun w hw => hsup w (subset_convexHull ℝ _ hw)
  set P := A.filter fun p => p ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ p ∈ t with hP
  have hPne : P.Nonempty := by
    have hvK : v ∈ ch A := subset_convexHull ℝ _ hv
    rw [ch, ← hT.covers] at hvK
    simp only [mem_iUnion, exists_prop] at hvK
    obtain ⟨t, ht, hvt⟩ := hvK
    have hvt' := hT.mem_vertex ht hv hvt
    obtain ⟨p, q, he, hX⟩ := hT.data ht hvt'
    have hpt : p ∈ t := by rw [he]; simp
    exact ⟨p, Finset.mem_filter.2 ⟨hT.subset t ht hpt, (cr_pos_ne hX).1, t, ht, hvt', hpt⟩⟩
  obtain ⟨p, hp, hmax⟩ := P.exists_max_image
    (fun w => cr n (w - v) / (|cr n (w - v)| + -ip n (w - v))) hPne
  obtain ⟨hpA, hpv, t, ht, hvt, hpt⟩ := Finset.mem_filter.1 hp
  have noOuter : ∀ t' ∈ T, ∀ q, v ∈ t' → q ∈ t' → q ≠ v → ¬ cr (p - v) (q - v) < 0 := by
    intro t' ht' q hvt' hqt' hqv hneg
    have hqA := hT.subset t' ht' hqt'
    have hq : q ∈ P := Finset.mem_filter.2 ⟨hqA, hqv, t', ht', hvt', hqt'⟩
    have h1 := hmax q hq
    have h2 := outer (hs p hpA) (hs q hqA) (sub_ne_zero.2 hpv) (sub_ne_zero.2 hqv) hn hneg
    exact absurd h1 (not_le.2 h2)
  obtain ⟨p', q', he, hX⟩ := hT.data ht hvt
  obtain ⟨q, hq⟩ : ∃ q, t = {q, v, p} := by
    rw [he] at hpt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
    rcases hpt with h | h | h
    · exact absurd h hpv
    · exact ⟨q', by rw [he, h]; ext; simp; tauto⟩
    · exact ⟨p', by rw [he, h]; ext; simp; tauto⟩
  have hqt : q ∈ t := by rw [hq]; simp
  have hx : (⟨t, q⟩ : Flag) ∈ flags T := mem_flags.2 ⟨ht, hqt⟩
  have hc := hT.card_eq t ht
  have hqn : q ≠ v ∧ q ≠ p := by
    rw [hq] at hc
    constructor
    · rintro rfl; simp at hc; have := Finset.card_le_two (a := q) (b := p); omega
    · rintro rfl
      have : ({q, v, q} : Finset Plane) = {v, q} := by ext; simp
      rw [this] at hc; have := Finset.card_le_two (a := v) (b := q); omega
  have hsx : side (⟨t, q⟩ : Flag) = {v, p} := by
    rw [side]; simp only
    rw [hq, Finset.erase_insert (by simp [hqn.1, hqn.2])]
  refine ⟨⟨t, q⟩, ?_, by rw [hsx]; simp⟩
  by_contra hnb
  obtain ⟨y, hy, hyne, hys⟩ := hT.other hx hnb
  have h1 := hT.opp_sign hx hy hyne.symm hsx (hys.trans hsx)
  obtain ⟨e2, -⟩ := hT.flag_of hy (hys.trans hsx)
  obtain ⟨hy1, hy2⟩ := mem_flags.1 hy
  have hy2v : y.2 ≠ v := by
    intro h
    have h3 : v ∈ side y := by rw [hys, hsx]; simp
    rw [side, h] at h3; exact (Finset.mem_erase.1 h3).1 rfl
  have h2 := noOuter t ht q hvt hqt hqn.1
  have h3 := noOuter y.1 hy1 y.2 (by rw [e2]; simp) hy2 hy2v
  simp only at h1
  push Not at h2 h3
  have := mul_nonneg h2 h3
  linarith

theorem IsDelaunayTriangulation.bd_vertex (hT : IsDelaunayTriangulation A T)
    (hi : (interior (ch A)).Nonempty) {v : Plane} (hv : v ∈ A) (hb : v ∉ interior (ch A)) :
    2 ≤ ((bd T).filter fun x => v ∈ side x).card := by
  classical
  set F := (flags T).filter fun x => v ∈ side x with hF
  have h1 : Even F.card := by
    have : F.card = ∑ t ∈ T, if v ∈ t then 2 else 0 := by
      rw [hF, Finset.card_filter, flags, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun t ht => ?_
      split_ifs with h
      · rw [← Finset.card_filter]
        have h2 : (t.filter fun u => v ∈ side ⟨t, u⟩) = t.erase v := by
          ext u; simp only [Finset.mem_filter, side, Finset.mem_erase]; tauto
        rw [h2, Finset.card_erase_of_mem h, hT.card_eq t ht]
      · refine Finset.sum_eq_zero fun u _ => if_neg fun h' => h (Finset.mem_erase.1 h').2
    rw [this]
    exact Finset.even_sum _ fun t _ => by split_ifs <;> simp
  set G := F.filter fun x => x ∉ bd T with hG
  have h2 : Even G.card := by
    rw [Finset.card_eq_sum_card_image side G]
    refine Finset.even_sum _ fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx3, hx4⟩ := Finset.mem_filter.1 hx1
    have h3 : G.filter (fun y => side y = side x) = fib T (side x) := by
      ext y
      simp only [hG, hF, Finset.mem_filter, mem_fib]
      constructor
      · exact fun h => ⟨h.1.1.1, h.2⟩
      · rintro ⟨h, h'⟩
        refine ⟨⟨⟨h, by rw [h']; exact hx4⟩, fun hyb => hx2 ?_⟩, h'⟩
        rw [mem_bd] at hyb ⊢
        exact ⟨hx3, by rw [← h']; exact hyb.2⟩
    rw [h3]
    have h4 := hT.fib_le (side x)
    have h5 : 0 < (fib T (side x)).card := Finset.card_pos.2 ⟨x, fib_pos hx3⟩
    have h6 : (fib T (side x)).card ≠ 1 := fun h => hx2 (mem_bd.2 ⟨hx3, h⟩)
    have h7 : (fib T (side x)).card = 2 := by omega
    rw [h7]; exact even_two
  have h3 : (F.filter fun x => x ∈ bd T).card + G.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (p := fun x => x ∈ bd T)
  have h4 : (F.filter fun x => x ∈ bd T) = (bd T).filter fun x => v ∈ side x := by
    ext x; simp only [hF, Finset.mem_filter, mem_bd]; tauto
  rw [h4] at h3
  obtain ⟨x, hx, hvx⟩ := hT.exists_bd hi hv hb
  have h5 : 0 < ((bd T).filter fun x => v ∈ side x).card :=
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hvx⟩⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  omega

open Classical in
theorem IsDelaunayTriangulation.vertices_le (hT : IsDelaunayTriangulation A T)
    (hi : (interior (ch A)).Nonempty) :
    (A.filter (· ∉ interior (ch A))).card ≤ (bd T).card := by
  have h1 : (A.filter (· ∉ interior (ch A))).card * 2 ≤
      ∑ v ∈ A with v ∉ interior (ch A), ((bd T).filter fun x => v ∈ side x).card := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    exact hT.bd_vertex hi (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
  have h2 : ∑ v ∈ A with v ∉ interior (ch A), ((bd T).filter fun x => v ∈ side x).card ≤
      ∑ x ∈ bd T, (side x).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
  have h3 : ∑ x ∈ bd T, (side x).card = (bd T).card * 2 := by
    rw [Finset.sum_congr rfl fun x hx => side_card hT (mem_bd.1 hx).1, Finset.sum_const, smul_eq_mul]
  omega

theorem IsDelaunayTriangulation.euler (hT : IsDelaunayTriangulation A T)
    (hi : (interior (ch A)).Nonempty) :
    (A.card : ℝ) ≤ (T.card : ℝ) / 2 + ((bd T).card : ℝ) / 2 + 1 := by
  classical
  have h1 := hT.count hi
  have h2 : ((A.filter (· ∉ interior (ch A))).card : ℝ) ≤ (bd T).card := by
    exact_mod_cast hT.vertices_le hi
  linarith

end

end

section

open Real MeasureTheory Set

noncomputable def dbl (t : Finset Plane) : ℝ := 2 * (volume (ch t)).toReal

noncomputable def len (x : Flag) : ℝ := Metric.diam (side x : Set Plane)

theorem half_square : (volume {x : Plane | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}) = ENNReal.ofReal (1 / 2) := by
  have hR : volume (regionBetween (fun _ => (0 : ℝ)) (fun x => 1 - x) (Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral (by simp)
      ((by fun_prop : Continuous fun x : ℝ => 1 - x).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo (fun x hx => by linarith [hx.2])]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [Pi.sub_apply, sub_zero]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp; norm_num
  have hm : MeasurableSet (regionBetween (fun _ => (0 : ℝ)) (fun x => 1 - x) (Ioo (0 : ℝ) 1)) :=
    measurableSet_regionBetween measurable_const (by fun_prop) measurableSet_Ioo
  rw [← hR, ← (volume_preserving_finTwoArrow ℝ).measure_preimage hm.nullMeasurableSet,
    ← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      ((MeasurableEquiv.finTwoArrow.measurable hm).nullMeasurableSet)]
  congr 1
  ext x
  simp only [regionBetween, mem_setOf_eq, mem_preimage, mem_Ioo, MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.piFinTwo_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, by linarith⟩

theorem compact_vol {K : Set Plane} (hK : IsCompact K) : volume K ≠ ⊤ := hK.measure_lt_top.ne

theorem ch_compact (A : Finset Plane) : IsCompact (ch A) := A.finite_toSet.isCompact_convexHull ℝ

theorem dbl_ge {t : Finset Plane} {v p q : Plane} (h : t = {v, p, q})
    (hX : 0 < cr (p - v) (q - v)) : cr (p - v) (q - v) ≤ dbl t := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![(p - v) 0, (q - v) 0; (p - v) 1, (q - v) 1] with hM
  set f := Matrix.toEuclideanLin M with hf
  have hdet : LinearMap.det f = cr (p - v) (q - v) := by
    rw [hf, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hM, Matrix.det_fin_two]
    simp [cr]; ring
  have happ : ∀ x : Plane, f x = x 0 • (p - v) + x 1 • (q - v) := by
    intro x
    apply pext <;>
      simp [hf, hM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h1 : volume (f '' {x : Plane | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}) ≤ volume (ch t) := by
    rw [← measure_preimage_add volume v (ch t)]
    refine measure_mono ?_
    rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    rw [mem_preimage, h, ch_tri, happ]
    exact tri_mem.2 ⟨x 0, x 1, h1.le, h2.le, h3.le, (add_assoc _ _ _).symm⟩
  rw [Measure.addHaar_image_linearMap, hdet, abs_of_pos hX, half_square,
    ← ENNReal.ofReal_mul hX.le] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal (compact_vol (ch_compact t))).1 h1
  rw [dbl]; linarith

theorem small_interior {s : Finset Plane} (hs : s.card ≤ 2) : ¬ (interior (ch s)).Nonempty := by
  intro h
  rcases Nat.lt_or_ge s.card 2 with h1 | h1
  · have h2 : s.card ≤ 1 := by omega
    obtain ⟨w, hw, _⟩ := exists_vertex h (dir_ne 0) 0
    obtain ⟨w', hw', hne⟩ := exists_vertex h (dir_ne 0) w
    rw [Finset.card_le_one.1 h2 w' hw' w hw] at hne
    simp [ip] at hne
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (le_antisymm hs h1)
    have hn : (!₂[-(a - b) 1, (a - b) 0] : Plane) ≠ 0 := by
      intro h0
      have h3 := congrArg (fun x : Plane => x 0) h0
      have h4 := congrArg (fun x : Plane => x 1) h0
      simp at h3 h4
      apply hab; apply pext <;> linarith
    obtain ⟨w, hw, hne⟩ := exists_vertex h hn b
    apply hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp [ip]; ring
    · simp [ip]

theorem flat_null {s : Finset Plane} (hs : ¬ (interior (ch s)).Nonempty) : volume (ch s) = 0 := by
  have h1 := (ch_convex s).addHaar_frontier volume
  rwa [(ch_closed s).frontier_eq, not_nonempty_iff_eq_empty.1 hs, sdiff_empty] at h1

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem IsDelaunayTriangulation.area_sum (hT : IsDelaunayTriangulation A T) :
    ∑ t ∈ T, dbl t ≤ 2 * (volume (ch A)).toReal := by
  classical
  have h1 : volume (⋃ t ∈ T, ch t) = ∑ t ∈ T, volume (ch t) := by
    refine measure_biUnion_finset₀ ?_ fun t _ => (ch_closed t).measurableSet.nullMeasurableSet
    intro s hs t ht hst
    rw [Function.onFun, AEDisjoint, hT.face_to_face s hs t ht]
    refine flat_null (small_interior ?_)
    have h2 := hT.card_eq s hs
    have h3 := hT.card_eq t ht
    have h4 := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := t))
    by_contra h5
    have h6 : (s ∩ t).card = 3 := by omega
    have h7 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s) (s₂ := t)) (by omega)
    have h8 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s) (s₂ := t)) (by omega)
    exact hst (h7.symm.trans h8)
  rw [show (⋃ t ∈ T, ch t) = ch A from hT.covers] at h1
  rw [h1, ENNReal.toReal_sum fun t _ => compact_vol (ch_compact t), Finset.mul_sum]
  rfl

theorem IsDelaunayTriangulation.bd_disjoint (hT : IsDelaunayTriangulation A T) {x y : Flag}
    (hx : x ∈ bd T) (hy : y ∈ flags T) {z : Plane} (h1 : z ∈ ch (side x) \ (side x : Set Plane))
    (h2 : z ∈ ch (side y) \ (side y : Set Plane)) : x = y := by
  classical
  have hxf := (mem_bd.1 hx).1
  have sub : ∀ {x y : Flag}, x ∈ flags T → y ∈ flags T → z ∈ ch (side x) \ (side x : Set Plane) →
      z ∈ ch (side y) → ∀ u ∈ side x, u ∈ y.1 ∧ (side y ⊆ x.1 → u ∈ side y) := by
    intro x y hx hy h1 h2 u hu
    obtain ⟨p, q, e, he, hX⟩ := hT.flag hx
    obtain ⟨h1, h1'⟩ := h1
    obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
    have hxt : z ∈ ch x.1 := convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) h1
    have hyt : z ∈ ch y.1 := convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) h2
    have hz : z ∈ openSegment ℝ p q := by
      rw [he, ch] at h1
      rw [he] at h1'
      simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, mem_insert_iff,
        mem_singleton_iff, not_or] at h1 h1'
      exact mem_openSegment_of_ne_left_right (Ne.symm h1'.1) (Ne.symm h1'.2) h1
    obtain ⟨a, b, ha, hb, hab, hze⟩ := hz
    have ha' : a = 1 - b := by linarith
    have c1 : cr (q - x.2) (z - x.2) ≠ 0 := by
      have : cr (q - x.2) (z - x.2) = -(a * cr (p - x.2) (q - x.2)) := by
        rw [← hze, ha']; simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; have := mul_pos ha hX; linarith
    have c2 : cr (p - x.2) (z - x.2) ≠ 0 := by
      have : cr (p - x.2) (z - x.2) = b * cr (p - x.2) (q - x.2) := by
        rw [← hze, ha']; simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; positivity
    have e1 : x.1 = {p, x.2, q} := by rw [e, Finset.insert_comm]
    have e2 : x.1 = {q, x.2, p} := by rw [e]; ext; simp; tauto
    have hx1 := (mem_flags.1 hx).1
    have hy1 := (mem_flags.1 hy).1
    rw [he] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨hT.mem_of hx1 hy1 e1 hxt hyt c1, fun hs => mem_sub e1 hs h2 c1⟩
    · exact ⟨hT.mem_of hx1 hy1 e2 hxt hyt c2, fun hs => mem_sub e2 hs h2 c2⟩
  have h3 : side y ⊆ x.1 := fun u hu => (sub hy hxf h2 h1.1 u hu).1
  have h4 : side x ⊆ side y := fun u hu => (sub hxf hy h1 h2.1 u hu).2 h3
  have h5 := Finset.eq_of_subset_of_card_le h4 (by rw [side_card hT hxf, side_card hT hy])
  exact (bd_unique hx hy h5.symm).symm

theorem IsDelaunayTriangulation.perimeter_sum (hT : IsDelaunayTriangulation A T)
    (hfin : Measure.hausdorffMeasure 1 (frontier (ch A)) ≠ ⊤) :
    ∑ x ∈ bd T, len x ≤ (Measure.hausdorffMeasure 1 (frontier (ch A))).toReal := by
  classical
  have : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane one_pos
  have h1 : ∀ x ∈ bd T, Measure.hausdorffMeasure 1 (ch (side x) \ (side x : Set Plane)) =
      ENNReal.ofReal (len x) := by
    intro x hx
    obtain ⟨p, q, e, he, hX⟩ := hT.flag (mem_bd.1 hx).1
    rw [measure_sdiff_null ((side x).finite_toSet.measure_zero _), len, he, ch]
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    rw [hausdorffMeasure_segment, Metric.diam_pair, edist_dist]
  have h2 : Measure.hausdorffMeasure 1 (⋃ x ∈ bd T, ch (side x) \ (side x : Set Plane)) =
      ∑ x ∈ bd T, Measure.hausdorffMeasure 1 (ch (side x) \ (side x : Set Plane)) := by
    refine measure_biUnion_finset ?_ fun x _ =>
      (ch_closed _).measurableSet.diff (side x).finite_toSet.measurableSet
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    exact hxy (hT.bd_disjoint hx (mem_bd.1 hy).1 h1 h2)
  have h3 : (⋃ x ∈ bd T, ch (side x) \ (side x : Set Plane)) ⊆ frontier (ch A) := by
    refine iUnion₂_subset fun x hx z hz => ?_
    obtain ⟨p, q, e, he, hX⟩ := hT.flag (mem_bd.1 hx).1
    refine hT.bd_frontier hx he ?_
    obtain ⟨h1, h1'⟩ := hz
    rw [he, ch] at h1
    rw [he] at h1'
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, mem_insert_iff,
      mem_singleton_iff, not_or] at h1 h1'
    exact mem_openSegment_of_ne_left_right (Ne.symm h1'.1) (Ne.symm h1'.2) h1
  have h4 := measure_mono (μ := Measure.hausdorffMeasure 1) h3
  rw [h2, Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (f := len) fun x _ => Metric.diam_nonneg] at h4
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h4

end

end

section

open Real MeasureTheory Set

theorem pencil {p q z : Plane} {R : ℝ} (hp : dist p z = R) (hq : dist q z = R) (hpq : p ≠ q) :
    ∃ l : ℝ, (∀ w, dist w z ^ 2 = R ^ 2 + ip (p - w) (q - w) - 2 * l * cr (q - p) (w - p)) ∧
      R ^ 2 = dist p q ^ 2 * (1 / 4 + l ^ 2) := by
  have h1 : dist p z ^ 2 = R ^ 2 := by rw [hp]
  have h2 : dist q z ^ 2 = R ^ 2 := by rw [hq]
  have hD : 0 < dist p q ^ 2 := by have := dist_pos.2 hpq; positivity
  rw [dsq] at h1 h2
  rw [dsq] at hD
  set D := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 with hDd
  set l := cr (q - p) (z - p) / D with hl
  have hlD : l * D = cr (q - p) (z - p) := by rw [hl]; field_simp
  simp only [cr, PiLp.sub_apply] at hlD
  have e0 : z 0 = (p 0 + q 0) / 2 - l * (q 1 - p 1) := by
    refine mul_left_cancel₀ hD.ne' ?_
    linear_combination (q 1 - p 1) * hlD + ((q 0 - p 0) / 2) * h1 - ((q 0 - p 0) / 2) * h2
      + (z 0) * hDd - (p 0 + q 0) / 2 * hDd
  have e1 : z 1 = (p 1 + q 1) / 2 + l * (q 0 - p 0) := by
    refine mul_left_cancel₀ hD.ne' ?_
    linear_combination (-(q 0 - p 0)) * hlD + ((q 1 - p 1) / 2) * h1 - ((q 1 - p 1) / 2) * h2
      + (z 1) * hDd - (p 1 + q 1) / 2 * hDd
  refine ⟨l, fun w => ?_, ?_⟩
  · rw [dsq, ← h1]
    simp only [ip, cr, PiLp.sub_apply]
    rw [e0, e1]; ring
  · rw [dsq, ← h1, e0, e1]; ring

theorem circ {v p q z : Plane} {R : ℝ} (hv : dist v z = R) (hp : dist p z = R) (hq : dist q z = R)
    (hpq : p ≠ q) :
    4 * cr (p - v) (q - v) ^ 2 * R ^ 2 = (dist p v * dist q v * dist p q) ^ 2 := by
  obtain ⟨l, h1, h2⟩ := pencil hp hq hpq
  have h3 := h1 v
  rw [hv, cr_rot] at h3
  have h4 : ip (p - v) (q - v) = 2 * l * cr (p - v) (q - v) := by linarith
  have h5 : (dist p v * dist q v) ^ 2 = ip (p - v) (q - v) ^ 2 + cr (p - v) (q - v) ^ 2 := by
    rw [mul_pow, dsq, dsq]; simp only [ip, cr, PiLp.sub_apply]; ring
  rw [mul_pow, h5, h4, h2]; ring

theorem center_mem {v p q z : Plane} {R : ℝ} (hv : dist v z = R) (hp : dist p z = R)
    (hq : dist q z = R) (hX : 0 < cr (p - v) (q - v)) (h1 : 0 ≤ ip (p - v) (q - v))
    (h2 : 0 ≤ ip (q - p) (v - p)) (h3 : 0 ≤ ip (v - q) (p - q)) :
    z ∈ convexHull ℝ ({v, p, q} : Set Plane) := by
  have e1 : dist v z ^ 2 = R ^ 2 := by rw [hv]
  have e2 : dist p z ^ 2 = R ^ 2 := by rw [hp]
  have e3 : dist q z ^ 2 = R ^ 2 := by rw [hq]
  rw [dsq] at e1 e2 e3
  have hX0 := hX.ne'
  have f1 : cr (z - v) (q - v) * (2 * cr (p - v) (q - v)) = dist q v ^ 2 * ip (q - p) (v - p) := by
    rw [dsq]; simp only [ip, cr, PiLp.sub_apply]
    linear_combination (-((q 0 - v 0) ^ 2 + (q 1 - v 1) ^ 2)) * (e2 - e1) +
      ((p 0 - v 0) * (q 0 - v 0) + (p 1 - v 1) * (q 1 - v 1)) * (e3 - e1)
  have f2 : cr (p - v) (z - v) * (2 * cr (p - v) (q - v)) = dist p v ^ 2 * ip (v - q) (p - q) := by
    rw [dsq]; simp only [ip, cr, PiLp.sub_apply]
    linear_combination (-((p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2)) * (e3 - e1) +
      ((p 0 - v 0) * (q 0 - v 0) + (p 1 - v 1) * (q 1 - v 1)) * (e2 - e1)
  have f3 : (cr (p - v) (q - v) - cr (z - v) (q - v) - cr (p - v) (z - v)) * (2 * cr (p - v) (q - v)) =
      dist p q ^ 2 * ip (p - v) (q - v) := by
    have : dist p q ^ 2 * ip (p - v) (q - v) = 2 * cr (p - v) (q - v) ^ 2 -
        dist q v ^ 2 * ip (q - p) (v - p) - dist p v ^ 2 * ip (v - q) (p - q) := by
      rw [dsq, dsq, dsq]; simp only [ip, cr, PiLp.sub_apply]; ring
    rw [this, ← f1, ← f2]; ring
  have h2X : 0 < 2 * cr (p - v) (q - v) := by linarith
  have g1 : 0 ≤ cr (z - v) (q - v) := nonneg_of_mul_nonneg_left (by rw [f1]; positivity) h2X
  have g2 : 0 ≤ cr (p - v) (z - v) := nonneg_of_mul_nonneg_left (by rw [f2]; positivity) h2X
  have g3 : 0 ≤ cr (p - v) (q - v) - cr (z - v) (q - v) - cr (p - v) (z - v) :=
    nonneg_of_mul_nonneg_left (by rw [f3]; positivity) h2X
  refine tri_mem.2 ⟨cr (z - v) (q - v) / cr (p - v) (q - v), cr (p - v) (z - v) / cr (p - v) (q - v),
    by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, div_le_one hX]; linarith
  · rw [add_assoc, ← cr_comb _ _ _ hX0, add_sub_cancel]

def Big (A t : Finset Plane) : Prop :=
  ∃ z : Plane, ∃ R : ℝ, 1 ≤ R ∧ (∀ p ∈ t, dist p z = R) ∧ ∀ p ∈ A, R ≤ dist p z

noncomputable def dot (x : Flag) : ℝ := (∑ u ∈ side x, dist u x.2 ^ 2 - len x ^ 2) / 2

noncomputable def prd (x : Flag) : ℝ := ∏ u ∈ side x, dist u x.2

def Flat (x : Flag) : Prop := dot x < -(1 / 5) * prd x

theorem side_vals {x : Flag} {p q : Plane} (h : side x = {p, q}) (hpq : p ≠ q) :
    len x = dist p q ∧ prd x = dist p x.2 * dist q x.2 ∧ dot x = ip (p - x.2) (q - x.2) := by
  classical
  have h1 : len x = dist p q := by
    rw [len, h]; simp [Metric.diam_pair]
  refine ⟨h1, ?_, ?_⟩
  · rw [prd, h, Finset.prod_pair hpq]
  · rw [dot, h1, h, Finset.sum_pair hpq, dsq, dsq, dsq]
    simp only [ip, PiLp.sub_apply]; ring

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem nb_ineq {t t' : Finset Plane} {v v' p q z : Plane} {R : ℝ} (ht : t = {v, p, q})
    (hz : ∀ u ∈ t, dist u z = R) (hv' : R ≤ dist v' z) (hR : 0 ≤ R) (hpq : p ≠ q) :
    ∃ l : ℝ, ip (p - v) (q - v) = 2 * l * cr (q - p) (v - p) ∧
      2 * l * cr (q - p) (v' - p) ≤ ip (p - v') (q - v') ∧ R ^ 2 = dist p q ^ 2 * (1 / 4 + l ^ 2) := by
  obtain ⟨l, h1, h2⟩ := pencil (hz p (by rw [ht]; simp)) (hz q (by rw [ht]; simp)) hpq
  refine ⟨l, ?_, ?_, h2⟩
  · have h3 := h1 v
    rw [hz v (by rw [ht]; simp)] at h3; linarith
  · have h3 := h1 v'
    have h4 := pow_le_pow_left₀ hR hv' 2
    linarith

theorem disc_nonneg {t : Finset Plane} {z : Plane} {R : ℝ} {v : Plane} (hv : v ∈ t)
    (hz : ∀ u ∈ t, dist u z = R) : 0 ≤ R := by rw [← hz v hv]; exact dist_nonneg

theorem IsDelaunayTriangulation.big_nb (hT : IsDelaunayTriangulation A T) {x y : Flag}
    (hx : x ∈ flags T) (hy : y ∈ flags T) (hne : x ≠ y) (hs : side y = side x) (hb : Big A x.1)
    (hd : dot x < 0) : Big A y.1 ∧ 0 < dot y := by
  obtain ⟨p, q, e, he, hX⟩ := hT.flag hx
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  obtain ⟨e', c'⟩ := hT.flag_of hy (hs.trans he)
  have hsgn := hT.opp_sign hx hy hne he (hs.trans he)
  obtain ⟨hx1, hx2⟩ := mem_flags.1 hx
  obtain ⟨hy1, hy2⟩ := mem_flags.1 hy
  obtain ⟨z, R, hR, hz, hout⟩ := hb
  obtain ⟨z', R', hz', hout'⟩ := hT.empty_disc _ hy1
  obtain ⟨l, h1, h2, h3⟩ := nb_ineq (t' := y.1) e hz (hout _ (hT.subset _ hy1 hy2)) (by linarith) hpq
  obtain ⟨l', h1', h2', h3'⟩ := nb_ineq (t' := x.1) e' hz' (hout' _ (hT.subset _ hx1 hx2))
    (disc_nonneg hy2 hz') hpq
  rw [(side_vals he hpq).2.2] at hd
  rw [(side_vals (hs.trans he) hpq).2.2]
  rw [cr_rot] at h1 h2' hsgn
  have hl : l < 0 := by
    by_contra h; push Not at h
    have := mul_nonneg h hX.le
    linarith
  have hY : cr (q - p) (y.2 - p) < 0 := by
    by_contra h; push Not at h
    have := mul_nonneg hX.le h; linarith
  have hd' : 0 < ip (p - y.2) (q - y.2) := by
    have := mul_pos_of_neg_of_neg hl hY; linarith
  refine ⟨⟨z', R', ?_, hz', hout'⟩, hd'⟩
  have hll : l' ≤ l := by
    refine le_of_mul_le_mul_right ?_ hX
    linarith
  have hsq : l ^ 2 ≤ l' ^ 2 := by nlinarith
  have hR2 : R ^ 2 ≤ R' ^ 2 := by
    rw [h3, h3']; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hR.trans (le_of_sq_le_sq hR2 (disc_nonneg hy2 hz'))

theorem IsDelaunayTriangulation.flat_nb (hT : IsDelaunayTriangulation A T) {x y : Flag}
    (hx : x ∈ flags T) (hy : y ∈ flags T) (hne : x ≠ y) (hs : side y = side x) (hf : Flat x) :
    1 / 5 * prd y ≤ dot y ∧ 0 < dot y := by
  obtain ⟨p, q, e, he, hX⟩ := hT.flag hx
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  have hsgn := hT.opp_sign hx hy hne he (hs.trans he)
  obtain ⟨hx1, hx2⟩ := mem_flags.1 hx
  obtain ⟨hy1, hy2⟩ := mem_flags.1 hy
  obtain ⟨z, R, hz, hout⟩ := hT.empty_disc _ hx1
  obtain ⟨l, h1, h2, h3⟩ := nb_ineq (t' := y.1) e hz (hout _ (hT.subset _ hy1 hy2))
    (disc_nonneg hx2 hz) hpq
  rw [Flat] at hf
  have hPx : 0 ≤ prd x := Finset.prod_nonneg fun _ _ => dist_nonneg
  have hPy : 0 ≤ prd y := Finset.prod_nonneg fun _ _ => dist_nonneg
  have lag : ∀ v : Plane, (dist p v * dist q v) ^ 2 =
      ip (p - v) (q - v) ^ 2 + cr (q - p) (v - p) ^ 2 := by
    intro v; rw [mul_pow, dsq, dsq]; simp only [ip, cr, PiLp.sub_apply]; ring
  have lx := lag x.2
  have ly := lag y.2
  rw [← (side_vals he hpq).2.1] at lx
  rw [← (side_vals (hs.trans he) hpq).2.1] at ly
  rw [(side_vals he hpq).2.2] at hf
  rw [(side_vals (hs.trans he) hpq).2.2]
  have hX' : 0 < cr (q - p) (x.2 - p) := by rw [cr_rot]; exact hX
  have hY : cr (q - p) (y.2 - p) < 0 := by
    by_contra h; push Not at h
    have := mul_nonneg hX'.le h; linarith
  rw [h1] at hf lx
  generalize cr (q - p) (x.2 - p) = X at *
  generalize cr (q - p) (y.2 - p) = Y at *
  generalize ip (p - y.2) (q - y.2) = N at *
  generalize prd x = P at *
  generalize prd y = Q at *
  have hl : l < 0 := by
    by_contra h; push Not at h
    have := mul_nonneg h hX'.le; linarith
  have hN : 0 < N := by have := mul_pos_of_neg_of_neg hl hY; linarith
  refine ⟨?_, hN⟩
  have k1 : P ^ 2 ≤ 25 * (2 * l * X) ^ 2 := by nlinarith
  have k2 : 1 ≤ 96 * l ^ 2 := by
    have : X ^ 2 * 1 ≤ X ^ 2 * (96 * l ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have k3 : (2 * l * Y) ^ 2 ≤ N ^ 2 := by
    have : 0 ≤ 2 * l * Y := by have := mul_pos_of_neg_of_neg hl hY; linarith
    exact pow_le_pow_left₀ this h2 2
  have k4 : Y ^ 2 ≤ 24 * N ^ 2 := by
    have : Y ^ 2 * 1 ≤ Y ^ 2 * (96 * l ^ 2) := mul_le_mul_of_nonneg_left k2 (sq_nonneg _)
    nlinarith
  have k5 : Q ^ 2 ≤ (5 * N) ^ 2 := by nlinarith
  have := le_of_sq_le_sq k5 (by linarith)
  linarith

end

end

section

open Real MeasureTheory Set

def Nb (T : Finset (Finset Plane)) (x y : Flag) : Prop := y ∈ flags T ∧ y ≠ x ∧ side y = side x

noncomputable def wt (x : Flag) : ℝ := (len x - 1) / 2

open Classical in
noncomputable def tr (A : Finset Plane) (T : Finset (Finset Plane)) (x : Flag) : ℝ :=
  if Big A x.1 then (if dot x < 0 then wt x else -wt x)
  else if x ∈ bd T ∨ ∃ y, Nb T x y ∧ Big A y.1 then wt x
  else if Flat x then 1 / 13
  else if ∃ y, Nb T x y ∧ Flat y then -(1 / 13) else 0

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem IsDelaunayTriangulation.wt_nonneg (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    {x : Flag} (hx : x ∈ flags T) : 0 ≤ wt x := by
  obtain ⟨p, q, e, he, hX⟩ := hT.flag hx
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  have hs := hT.subset _ (mem_flags.1 hx).1
  have := hA p (hs (by rw [e]; simp)) q (hs (by rw [e]; simp)) hpq
  rw [wt, (side_vals he hpq).1]; linarith

theorem wt_eq {x y : Flag} (h : side y = side x) : wt y = wt x := by
  rw [wt, wt, len, len, h]

theorem tr_bd (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A) {x : Flag} (hx : x ∈ bd T) :
    tr A T x ≤ wt x := by
  have h0 := hT.wt_nonneg hA (mem_bd.1 hx).1
  rw [tr]
  split_ifs <;> first | exact le_rfl | linarith | (exfalso; tauto)

theorem flat_not_dot {x : Flag} (h : 0 < dot x) : ¬ Flat x := by
  have : 0 ≤ prd x := Finset.prod_nonneg fun _ _ => dist_nonneg
  rw [Flat]; linarith

theorem tr_pair (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A) {x y : Flag}
    (hx : x ∈ flags T) (hy : y ∈ flags T) (hne : x ≠ y) (hs : side y = side x)
    (hcard : fib T (side x) = {x, y}) : tr A T x + tr A T y ≤ 0 := by
  have h0 := hT.wt_nonneg hA hx
  have hw := wt_eq hs
  have hc2 : (fib T (side x)).card = 2 := by rw [hcard, Finset.card_pair hne]
  have hxb : x ∉ bd T := fun h => by have := (mem_bd.1 h).2; omega
  have hyb : y ∉ bd T := fun h => by have := (mem_bd.1 h).2; rw [hs] at this; omega
  have only : ∀ {x y : Flag}, fib T (side x) = {x, y} → ∀ u, Nb T x u → u = y := by
    intro x y h u hu
    have : u ∈ fib T (side x) := mem_fib.2 ⟨hu.1, hu.2.2⟩
    rw [h] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hu.2.1
  have ox := only hcard
  have oy := only (x := y) (y := x) (by rw [hs, hcard, Finset.pair_comm])
  have nxy : Nb T x y := ⟨hy, hne.symm, hs⟩
  have nyx : Nb T y x := ⟨hx, hne, hs.symm⟩
  have ex : ∀ P : Flag → Prop, (∃ u, Nb T x u ∧ P u) ↔ P y :=
    fun P => ⟨fun ⟨u, h1, h2⟩ => ox u h1 ▸ h2, fun h => ⟨y, nxy, h⟩⟩
  have ey : ∀ P : Flag → Prop, (∃ u, Nb T y u ∧ P u) ↔ P x :=
    fun P => ⟨fun ⟨u, h1, h2⟩ => oy u h1 ▸ h2, fun h => ⟨x, nyx, h⟩⟩
  rw [tr, tr, ex fun u => Big A u.1, ey fun u => Big A u.1, ex Flat, ey Flat, hw]
  have b1 := hT.big_nb hx hy hne hs
  have b2 := hT.big_nb hy hx hne.symm hs.symm
  have f1 := hT.flat_nb hx hy hne hs
  have f2 := hT.flat_nb hy hx hne.symm hs.symm
  by_cases hbx : Big A x.1 <;> by_cases hby : Big A y.1
  · simp only [hbx, hby, if_true]
    split_ifs with h1 h2 h2
    · have := (b1 hbx h1).2; linarith
    · linarith
    · linarith
    · linarith
  · have h1 : ¬ dot x < 0 := fun h => hby (b1 hbx h).1
    simp only [hbx, hby, h1, if_true, if_false, or_true]; linarith
  · have h1 : ¬ dot y < 0 := fun h => hbx (b2 hby h).1
    simp only [hbx, hby, h1, if_true, if_false, or_true]; linarith
  · simp only [hbx, hby, hxb, hyb, if_false, or_false]
    by_cases g1 : Flat x <;> by_cases g2 : Flat y
    · exact absurd g2 (flat_not_dot (f1 g1).2)
    · simp only [g1, g2, if_true, if_false]; linarith
    · simp only [g1, g2, if_true, if_false]; linarith
    · simp only [g1, g2, if_false]; linarith

theorem tr_sum (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A) :
    ∑ x ∈ flags T, tr A T x ≤ ∑ x ∈ bd T, wt x := by
  classical
  have h1 : ∑ x ∈ bd T, wt x = ∑ x ∈ flags T, if x ∈ bd T then wt x else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨(mem_bd.1 h).1, h⟩, fun h => h.2⟩
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := side) (t := (flags T).image side)
      (fun x hx => Finset.mem_image_of_mem _ hx),
    ← Finset.sum_fiberwise_of_maps_to (g := side) (t := (flags T).image side)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  have h2 : (flags T).filter (fun y => side y = side x) = fib T (side x) := by
    ext y; simp only [Finset.mem_filter, mem_fib]
  rw [h2]
  by_cases hb : x ∈ bd T
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (mem_bd.1 hb).2
    have h3 := fib_pos hx
    rw [hz, Finset.mem_singleton] at h3
    rw [hz, ← h3, Finset.sum_singleton, Finset.sum_singleton, if_pos hb]
    exact tr_bd hT hA hb
  · obtain ⟨y, hy, hyx, hs⟩ := hT.other hx hb
    have h3 : fib T (side x) = {x, y} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact fib_pos hx
        · exact mem_fib.2 ⟨hy, hs⟩
      · rw [Finset.card_pair hyx.symm]; exact hT.fib_le _
    have h4 : y ∉ bd T := fun h => by
      have h5 := (mem_bd.1 h).2
      rw [hs, h3, Finset.card_pair hyx.symm] at h5; omega
    rw [h3, Finset.sum_pair hyx.symm, Finset.sum_pair hyx.symm, if_neg hb, if_neg h4, add_zero]
    exact tr_pair hT hA hx hy hyx.symm hs h3

end

end

section

open Real MeasureTheory Set

structure Tri (a b c α β γ X : ℝ) : Prop where
  ha : 1 ≤ a
  hb : 1 ≤ b
  hc : 1 ≤ c
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  sum : α + β + γ = π
  hX : 0 < X
  sα : b * c * sin α = X
  sβ : c * a * sin β = X
  sγ : a * b * sin γ = X
  lα : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * cos α
  lβ : b ^ 2 = c ^ 2 + a ^ 2 - 2 * c * a * cos β
  lγ : c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * cos γ

def Bd (a b c α β γ M : ℝ) : Prop :=
  ∀ s θ : ℝ, (s = a ∨ s = b ∨ s = c) → (θ = α ∨ θ = β ∨ θ = γ) → s * dz θ ≤ M

section

variable {a b c α β γ X M R : ℝ}

theorem Tri.rot (h : Tri a b c α β γ X) : Tri b c a β γ α X :=
  ⟨h.hb, h.hc, h.ha, h.hβ, h.hγ, h.hα, by have := h.sum; linarith, h.hX, h.sβ, h.sγ, h.sα, h.lβ, h.lγ, h.lα⟩

theorem Tri.swap (h : Tri a b c α β γ X) : Tri b a c β α γ X :=
  ⟨h.hb, h.ha, h.hc, h.hβ, h.hα, h.hγ, by have := h.sum; linarith, h.hX,
    by rw [← h.sβ]; ring, by rw [← h.sα]; ring, by rw [← h.sγ]; ring,
    by rw [h.lβ]; ring, by rw [h.lα]; ring, by rw [h.lγ]; ring⟩

theorem Bd.rot (h : Bd b c a β γ α M) : Bd a b c α β γ M :=
  fun s θ hs hθ => h s θ (by tauto) (by tauto)

theorem Bd.swap (h : Bd b a c β α γ M) : Bd a b c α β γ M :=
  fun s θ hs hθ => h s θ (by tauto) (by tauto)

theorem Tri.sin_le (h : Tri a b c α β γ X) (h1 : α ≤ γ) : a ≤ c := by
  have h2 : sin α ≤ sin γ := by
    have hs := h.sum
    have := h.hα; have := h.hβ; have := h.hγ
    have e : sin γ - sin α = 2 * sin ((γ - α) / 2) * cos ((γ + α) / 2) := Real.sin_sub_sin γ α
    have e1 : 0 ≤ sin ((γ - α) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have e2 : 0 ≤ cos ((γ + α) / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e1) e2
    linarith
  have hb := h.hb
  have hc := h.hc
  have ha := h.ha
  have hb0 : 0 < b := by linarith
  have e1 : b * (c * sin α) = b * (a * sin γ) := by have := h.sα; have := h.sγ; linarith
  have e2 := mul_left_cancel₀ hb0.ne' e1
  have hsα : 0 < sin α := by
    by_contra hle; push Not at hle
    have := mul_nonneg (by positivity : 0 ≤ b * c) (by linarith : 0 ≤ -sin α)
    have := h.sα; have := h.hX; linarith
  by_contra hlt; push Not at hlt
  have h3 : c * sin α < a * sin α := mul_lt_mul_of_pos_right hlt hsα
  have h4 : a * sin α ≤ a * sin γ := mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

theorem dz_one (x : ℝ) : dz x ≤ |x - π / 3| := by
  have := dz_le_sub x 1; simpa using this

theorem dz_three (x : ℝ) : dz x ≤ |x - π| := by
  have h := dz_le_sub x 3
  have : ((3 : ℤ) : ℝ) * (π / 3) = π := by push_cast; ring
  rwa [this] at h

theorem Tri.sorted (h : Tri a b c α β γ X) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hR : a * b * c = 2 * X * R) (h1 : α ≤ β) (h2 : β ≤ γ) (h3 : -1 / 5 ≤ cos γ) :
    Bd a b c α β γ (13 * (X / √3 - 1 / 2)) := by
  have ha := h.ha; have hb := h.hb; have hc := h.hc
  have ea : a = 2 * R * sin α := by
    refine mul_right_cancel₀ (b := b * c) (by positivity) ?_
    have := h.sα; linear_combination hR + 2 * R * h.sα * (-1)
  have eb : b = 2 * R * sin β := by
    refine mul_right_cancel₀ (b := c * a) (by positivity) ?_
    linear_combination hR + 2 * R * h.sβ * (-1)
  have ec : c = 2 * R * sin γ := by
    refine mul_right_cancel₀ (b := a * b) (by positivity) ?_
    linear_combination hR + 2 * R * h.sγ * (-1)
  have hac := h.sin_le (h1.trans h2)
  have hbc := h.swap.sin_le h2
  intro s θ hs hθ
  have hsc : s ≤ c := by rcases hs with rfl | rfl | rfl <;> linarith
  have hE1 : dz θ ≤ max (π / 3 - α) (γ - π / 3) := by
    refine (dz_one θ).trans ?_
    rw [abs_le', le_max_iff, neg_sub, le_max_iff]
    rcases hθ with rfl | rfl | rfl
    · exact ⟨Or.inr (by linarith), Or.inl le_rfl⟩
    · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inr le_rfl, Or.inl (by linarith)⟩
  have := nonflat_bound ha h.hα h1 h2 h.sum ea eb ec (by linarith) h3 (dz_nonneg θ) (dz_le θ) hE1
  rw [h.sγ] at this
  exact (mul_le_mul_of_nonneg_right hsc (dz_nonneg θ)).trans this

theorem Tri.nonflat (h : Tri a b c α β γ X) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hR : a * b * c = 2 * X * R) (h1 : -1 / 5 ≤ cos α) (h2 : -1 / 5 ≤ cos β) (h3 : -1 / 5 ≤ cos γ) :
    Bd a b c α β γ (13 * (X / √3 - 1 / 2)) := by
  rcases le_total α β with k1 | k1 <;> rcases le_total β γ with k2 | k2 <;>
    rcases le_total α γ with k3 | k3
  · exact h.sorted hR0 hR1 hR k1 k2 h3
  · exact h.sorted hR0 hR1 hR k1 k2 h3
  · exact (h.rot.rot.swap.sorted hR0 hR1 (by linarith) k3 k2 h2).swap.rot.rot
  · exact (h.rot.rot.sorted hR0 hR1 (by linarith) k3 k1 h2).rot.rot
  · exact (h.swap.sorted hR0 hR1 (by linarith) k1 k3 h3).swap
  · exact (h.rot.sorted hR0 hR1 (by linarith) k2 k3 h1).rot
  · exact (h.rot.swap.sorted hR0 hR1 (by linarith) k2 k1 h1).swap.rot
  · exact (h.rot.swap.sorted hR0 hR1 (by linarith) k2 k1 h1).swap.rot

theorem Tri.longest (h : Tri a b c α β γ X) (h1 : cos γ ≤ 0) {s : ℝ} (hs : s = a ∨ s = b ∨ s = c) :
    s ≤ c := by
  have ha := h.ha; have hb := h.hb; have hc := h.hc
  have h2 : 0 ≤ a * b * -cos γ := mul_nonneg (by positivity) (by linarith)
  have h3 := h.lγ
  rcases hs with rfl | rfl | rfl
  · exact le_of_sq_le_sq (by nlinarith) (by linarith)
  · exact le_of_sq_le_sq (by nlinarith) (by linarith)
  · exact le_rfl

theorem Tri.obt (h : Tri a b c α β γ X) (h1 : cos γ < 0) :
    Bd a b c α β γ (13 * (X / √3 - (a + b - c) / 2)) := by
  have hsum := h.sum
  have h2 : π / 2 ≤ γ := by
    by_contra hlt; push Not at hlt
    have := cos_pos_of_mem_Ioo ⟨by linarith [h.hγ, pi_pos], hlt⟩; linarith
  have := h.hα; have := h.hβ
  have hb := obtuse_bound h.ha h.hb (by linarith [h.hc]) h2 (by linarith) h.lγ
  rw [h.sγ] at hb
  intro s θ hs hθ
  have hsc := h.longest h1.le hs
  have hE : dz θ ≤ π - γ := by
    rcases hθ with rfl | rfl | rfl
    · refine (dz_le_abs _).trans ?_; rw [abs_of_pos h.hα]; linarith
    · refine (dz_le_abs _).trans ?_; rw [abs_of_pos h.hβ]; linarith
    · refine (dz_three _).trans ?_; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have hc := h.hc
  exact (mul_le_mul hsc hE (dz_nonneg θ) (by linarith)).trans hb

theorem Tri.side_lt (h : Tri a b c α β γ X) (hR : (a * b * c) ^ 2 < 4 * X ^ 2) : c < 2 := by
  have ha := h.ha; have hb := h.hb; have hc := h.hc
  have hs := sin_sq_add_cos_sq γ
  have h1 : X ^ 2 ≤ (a * b) ^ 2 := by
    rw [← h.sγ, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (cos γ)])
  by_contra hle; push Not at hle
  have h2 : 4 * (a * b) ^ 2 ≤ (a * b * c) ^ 2 := by
    rw [mul_pow (a * b) c]
    have h4 : 4 ≤ c ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (a * b))
    linarith
  linarith

theorem Tri.flat (h : Tri a b c α β γ X) (hR : (a * b * c) ^ 2 < 4 * X ^ 2) (h1 : cos γ < -(1 / 5)) :
    Bd a b c α β γ (13 * (X / √3 - 1 / 2) + 1) := by
  have ha := h.ha; have hb := h.hb; have hc := h.hc
  have hsum := h.sum
  have hab : 0 < a * b := by positivity
  have hcs : c < 2 * sin γ := by
    have h2 : a * b * c < a * b * (2 * sin γ) := by
      have : a * b * (2 * sin γ) = 2 * X := by rw [← h.sγ]; ring
      rw [this]
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith [h.hX]) (by linarith)
    exact lt_of_mul_lt_mul_left h2 hab.le
  have hs := sin_sq_add_cos_sq γ
  have hs3 : √3 / 2 ≤ sin γ := by
    have h3 : c ^ 2 < 4 * sin γ ^ 2 := by nlinarith
    have h4 : 2 - 2 * cos γ ≤ c ^ 2 := by
      have h5 : 1 ≤ a * b := by nlinarith
      rw [h.lγ]
      nlinarith [mul_nonneg (by linarith : 0 ≤ a * b - 1) (by linarith : 0 ≤ -cos γ)]
    have h5 : -(1 / 2) < cos γ := by nlinarith
    have h6 : (√3 / 2) ^ 2 ≤ sin γ ^ 2 := by
      rw [div_pow, sq_sqrt (by norm_num)]; nlinarith
    exact le_of_sq_le_sq h6 (by linarith)
  intro s θ hs' _
  have hsc := h.longest (by linarith) hs'
  have hb := flat_bound ha hb (dz_nonneg θ) (dz_le θ) hs3 hcs
  rw [h.sγ] at hb
  exact (mul_le_mul_of_nonneg_right hsc (dz_nonneg θ)).trans hb

theorem root_bound {x : ℝ} (hX : 0 < X) (hx : 0 ≤ x) (h : x ^ 2 ≤ X ^ 2) {y : ℝ}
    (hy : y ≤ 13 * (x * 0.5773 - 1 / 2)) : y ≤ 13 * (X / √3 - 1 / 2) := by
  have h1 : x ≤ X := le_of_sq_le_sq h hX.le
  have h2 : (0.5773 : ℝ) ≤ 1 / √3 := by
    rw [le_div_iff₀ (by positivity)]
    have : √3 ≤ 1.7321 := by rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  have h3 : x * 0.5773 ≤ X * (1 / √3) := mul_le_mul h1 h2 (by norm_num) hX.le
  have h4 : X / √3 = X * (1 / √3) := by ring
  rw [h4]; linarith

theorem Tri.small (h : Tri a b c α β γ X) (hR : (a * b * c) ^ 2 < 4 * X ^ 2) :
    Bd a b c α β γ (π / 3) := by
  have h1 := h.side_lt hR
  have h2 := h.rot.side_lt (by rwa [show b * c * a = a * b * c by ring])
  have h3 := h.rot.rot.side_lt (by rwa [show c * a * b = a * b * c by ring])
  intro s θ hs _
  have hs2 : s ≤ 2 := by rcases hs with rfl | rfl | rfl <;> linarith
  have := mul_le_mul hs2 (dz_le θ) (dz_nonneg θ) (by norm_num)
  linarith

theorem Tri.sq (h : Tri a b c α β γ X) : 4 * X ^ 2 = 4 * (a * b) ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
  have hs := sin_sq_add_cos_sq γ
  rw [h.lγ, ← h.sγ]; linear_combination (4 * (a * b) ^ 2) * hs

theorem Tri.one (h : Tri a b c α β γ X) (hR : (a * b * c) ^ 2 < 4 * X ^ 2) (hc : 12 / 5 ≤ c ^ 2)
    (hd : 1 / 5 ≤ cos γ) : π / 3 ≤ 13 * (X / √3 - 1 / 2) - 1 := by
  have ha := h.ha; have hb := h.hb
  have h1 := one_charge ha hb hc (by
    have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ a * b)
    have := h.lγ; linarith) h.sq (by rw [show c * (a * b) = a * b * c by ring]; exact hR.le)
  have := root_bound (x := 1.22) (y := 1 + π / 3) h.hX (by norm_num) (by norm_num; linarith)
    (by have := pi_lt_d2; norm_num at this ⊢; linarith)
  linarith

theorem Tri.two (h : Tri a b c α β γ X) (hR : (a * b * c) ^ 2 < 4 * X ^ 2) (hc : 12 / 5 ≤ c ^ 2)
    (ha' : 12 / 5 ≤ a ^ 2) : π / 3 ≤ 13 * (X / √3 - 1 / 2) - 3 := by
  have ha := h.ha; have hb := h.hb; have hc' := h.hc
  have h1 := h.side_lt hR
  have h2 := h.rot.side_lt (by rwa [show b * c * a = a * b * c by ring])
  have h3 := h.rot.rot.side_lt (by rwa [show c * a * b = a * b * c by ring])
  have h4 := two_charge hc ha' (by nlinarith) (by nlinarith) (by nlinarith : 1 ≤ b ^ 2) (by nlinarith)
    (X := X) (by rw [h.sq]; ring)
  have := root_bound (x := 1.466) (y := 3 + π / 3) h.hX (by norm_num) (by norm_num at h4 ⊢; linarith)
    (by have := pi_lt_d2; norm_num at this ⊢; linarith)
  linarith

end

end

section

open Real MeasureTheory Set

noncomputable def gain (A : Finset Plane) (T : Finset (Finset Plane)) (t : Finset Plane) : ℝ :=
  dbl t / √3 - 1 / 2 + ∑ v ∈ t, tr A T ⟨t, v⟩

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem flat_len {T : Finset (Finset Plane)} (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    {x : Flag} (hx : x ∈ flags T) (hf : Flat x) : 12 / 5 ≤ len x ^ 2 := by
  obtain ⟨p, q, e, he, hX⟩ := hT.flag hx
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  have hs := hT.subset _ (mem_flags.1 hx).1
  have h1 := hA p (hs (by rw [e]; simp)) x.2 (hs (by rw [e]; simp)) hp
  have h2 := hA q (hs (by rw [e]; simp)) x.2 (hs (by rw [e]; simp)) hq
  rw [Flat, dot, he, Finset.sum_pair hpq, (side_vals he hpq).2.1] at hf
  nlinarith

theorem tr_low (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A) {x : Flag}
    (hx : x ∈ flags T) (hb : ¬ Big A x.1) : 0 ≤ tr A T x ∨
      (tr A T x = -(1 / 13) ∧ 12 / 5 ≤ len x ^ 2 ∧ 1 / 5 * prd x ≤ dot x) := by
  have h0 := hT.wt_nonneg hA hx
  rw [tr, if_neg hb]
  split_ifs with h1 h2 h3
  · exact Or.inl h0
  · left; norm_num
  · obtain ⟨y, ⟨hy, hyx, hs⟩, hf⟩ := h3
    refine Or.inr ⟨rfl, ?_, (hT.flat_nb hy hx hyx hs.symm hf).1⟩
    have := flat_len hT hA hy hf
    rwa [len, hs] at this
  · exact Or.inl le_rfl

theorem tr_flat (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A) {x : Flag}
    (hx : x ∈ flags T) (hb : ¬ Big A x.1) (hf : Flat x) : 1 / 13 ≤ tr A T x := by
  have h0 := flat_len hT hA hx hf
  have h1 : 1.5 ≤ len x := by
    refine le_of_sq_le_sq ?_ Metric.diam_nonneg
    norm_num; linarith
  rw [tr, if_neg hb]
  split_ifs with h2
  · rw [wt]; linarith
  · exact le_rfl

theorem ip_edge (v p q : Plane) : ip (q - p) (v - p) = dist p v ^ 2 - ip (p - v) (q - v) := by
  rw [dsq]; simp only [ip, PiLp.sub_apply]; ring

theorem ip_edge' (v p q : Plane) : ip (v - q) (p - q) = dist q v ^ 2 - ip (p - v) (q - v) := by
  rw [dsq]; simp only [ip, PiLp.sub_apply]; ring

theorem IsDelaunayTriangulation.tri (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    {t : Finset Plane} (ht : t ∈ T) {v p q : Plane} (h : t = {v, p, q})
    (hX : 0 < cr (p - v) (q - v)) :
    Tri (dist q v) (dist p v) (dist p q) (ang t p) (ang t q) (ang t v) (cr (p - v) (q - v)) := by
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  have hs := hT.subset t ht
  obtain ⟨e1, e2, e3⟩ := ang_tri h hX
  have hvt : v ∈ A := hs (by rw [h]; simp)
  have hpt : p ∈ A := hs (by rw [h]; simp)
  have hqt : q ∈ A := hs (by rw [h]; simp)
  obtain ⟨cv, sv⟩ := cos_sin_angle v p q
  obtain ⟨cp, sp⟩ := cos_sin_angle p q v
  obtain ⟨cq, sq⟩ := cos_sin_angle q v p
  rw [abs_of_pos hX, ← e1] at sv
  rw [cr_rot, abs_of_pos hX, ← e2] at sp
  rw [cr_rot', abs_of_pos hX, ← e3] at sq
  rw [← e1] at cv
  rw [← e2] at cp
  rw [← e3] at cq
  have pos : ∀ {r s a : ℝ}, 0 ≤ a → r * s * sin a = cr (p - v) (q - v) → 0 < a := by
    intro r s a ha h
    refine ha.lt_of_ne ?_
    rintro rfl
    rw [sin_zero, mul_zero] at h; linarith
  have n1 : 0 ≤ ang t v := by rw [e1]; exact EuclideanGeometry.angle_nonneg _ _ _
  have n2 : 0 ≤ ang t p := by rw [e2]; exact EuclideanGeometry.angle_nonneg _ _ _
  have n3 : 0 ≤ ang t q := by rw [e3]; exact EuclideanGeometry.angle_nonneg _ _ _
  have hsum := hT.tri_sum ht
  rw [sum_tri h hX] at hsum
  have l1 : dist p q ^ 2 = dist p v ^ 2 + dist q v ^ 2 - 2 * ip (p - v) (q - v) := by
    rw [dsq, dsq, dsq]; simp only [ip, PiLp.sub_apply]; ring
  have c1 := dist_comm v q
  have c2 := dist_comm v p
  have c3 := dist_comm q p
  refine ⟨hA q hqt v hvt hq, hA p hpt v hvt hp, hA p hpt q hqt hpq, pos n2 sp, pos n3 sq, pos n1 sv,
    by linarith, hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sp, c3, c2]; ring
  · rw [← sq, c1]; ring
  · rw [← sv]; ring
  · rw [c3, c2, ip_edge] at cp
    linear_combination 2 * cp - l1
  · rw [c1, ip_edge'] at cq
    linear_combination 2 * cq - l1
  · linear_combination l1 + 2 * cv

theorem flag_vals {t : Finset Plane} {v p q : Plane} (h : t = {v, p, q})
    (hX : 0 < cr (p - v) (q - v)) :
    len ⟨t, v⟩ = dist p q ∧ prd ⟨t, v⟩ = dist q v * dist p v ∧ dot ⟨t, v⟩ = ip (p - v) (q - v) := by
  classical
  obtain ⟨hp, hq, hpq⟩ := cr_pos_ne hX
  have hs : side ⟨t, v⟩ = {p, q} := by
    rw [side]; simp only
    rw [h, Finset.erase_insert (by simp [hp.symm, hq.symm])]
  obtain ⟨h1, h2, h3⟩ := side_vals hs hpq
  exact ⟨h1, by rw [h2, mul_comm], h3⟩

theorem finish {t : Finset Plane} {v p q : Plane} (h : t = {v, p, q}) {M : ℝ}
    (hb : Bd (dist q v) (dist p v) (dist p q) (ang t p) (ang t q) (ang t v) M) :
    ∀ u ∈ t, ∀ u1 ∈ t, ∀ u2 ∈ t, dist u1 u2 * dz (ang t u) ≤ M := by
  intro u hu u1 hu1 u2 hu2
  have hθ : ang t u = ang t p ∨ ang t u = ang t q ∨ ang t u = ang t v := by
    have := hu
    rw [h] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> tauto
  have hs : dist u1 u2 = 0 ∨ dist u1 u2 = dist q v ∨ dist u1 u2 = dist p v ∨ dist u1 u2 = dist p q := by
    rw [h] at hu1 hu2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl <;>
      simp [dist_comm]
  rcases hs with hs | hs
  · rw [hs, zero_mul]
    exact (mul_nonneg dist_nonneg (dz_nonneg _)).trans (hb (dist q v) (ang t u) (Or.inl rfl) hθ)
  · exact hb _ _ hs hθ

theorem local_bound (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    (hsat : ∀ z ∈ ch A, ∃ p ∈ A, dist p z < 1) {t : Finset Plane} (ht : t ∈ T) :
    ∀ u ∈ t, ∀ u1 ∈ t, ∀ u2 ∈ t, dist u1 u2 * dz (ang t u) ≤ 13 * gain A T t := by
  have mono : ∀ {X Y S M : ℝ}, X ≤ Y → M ≤ 13 * (X / √3 - 1 / 2 + S) → M ≤ 13 * (Y / √3 - 1 / 2 + S) := by
    intro X Y S M h1 h2
    have : X / √3 ≤ Y / √3 := div_le_div_of_nonneg_right h1 (sqrt_nonneg 3)
    linarith
  have hgain : ∀ {v p q : Plane}, t = {v, p, q} → 0 < cr (p - v) (q - v) → ∀ {M : ℝ},
      M ≤ 13 * (cr (p - v) (q - v) / √3 - 1 / 2 + (tr A T ⟨t, v⟩ + tr A T ⟨t, p⟩ + tr A T ⟨t, q⟩)) →
      M ≤ 13 * gain A T t := by
    intro v p q h hX M hM
    rw [gain, sum_tri h hX fun v => tr A T ⟨t, v⟩]
    exact mono (dbl_ge h hX) hM
  have rotp : ∀ {v p q : Plane}, t = {v, p, q} → t = {p, q, v} := by
    intro v p q h; rw [h]; ext; simp; tauto
  have fl : ∀ {v}, v ∈ t → (⟨t, v⟩ : Flag) ∈ flags T := fun hv => mem_flags.2 ⟨ht, hv⟩
  have hne : t.Nonempty := by rw [← Finset.card_pos, hT.card_eq t ht]; norm_num
  by_cases hb : Big A t
  · obtain ⟨v, hv, hd⟩ : ∃ v ∈ t, dot ⟨t, v⟩ < 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨z, R, hR, hz, hout⟩ := hb
      obtain ⟨v, hv⟩ := hne
      obtain ⟨p, q, h, hX⟩ := hT.data ht hv
      have hpt : p ∈ t := by rw [h]; simp
      have hqt : q ∈ t := by rw [h]; simp
      have d1 := hno v hv
      have d2 := hno p hpt
      have d3 := hno q hqt
      rw [(flag_vals h hX).2.2] at d1
      rw [(flag_vals (rotp h) (by rw [cr_rot]; exact hX)).2.2] at d2
      rw [(flag_vals (rotp (rotp h)) (by rw [cr_rot']; exact hX)).2.2] at d3
      have hzt := center_mem (hz v hv) (hz p hpt) (hz q hqt) hX d1 d2 d3
      rw [← ch_tri, ← h] at hzt
      obtain ⟨u, hu, hu1⟩ := hsat z (convexHull_mono (Finset.coe_subset.2 (hT.subset t ht)) hzt)
      linarith [hout u hu]
    obtain ⟨p, q, h, hX⟩ := hT.data ht hv
    have htri := hT.tri hA ht h hX
    obtain ⟨l1, m1, d1⟩ := flag_vals h hX
    obtain ⟨l2, m2, d2⟩ := flag_vals (rotp h) (by rw [cr_rot]; exact hX)
    obtain ⟨l3, m3, d3⟩ := flag_vals (rotp (rotp h)) (by rw [cr_rot']; exact hX)
    have hd1 := hd
    rw [d1] at hd1
    have hd2 : ¬ dot ⟨t, p⟩ < 0 := by
      rw [d2, ip_edge]; have := sq_nonneg (dist p v); linarith
    have hd3 : ¬ dot ⟨t, q⟩ < 0 := by
      rw [d3, ip_edge']; have := sq_nonneg (dist q v); linarith
    have hc : cos (ang t v) < 0 := by
      have h1 := (cos_sin_angle v p q).1
      rw [← (ang_tri h hX).1] at h1
      by_contra hle; push Not at hle
      have := mul_nonneg (mul_nonneg (dist_nonneg (x := p) (y := v)) (dist_nonneg (x := q) (y := v))) hle
      linarith
    refine finish h fun s θ hs hθ => hgain h hX ?_
    have hfin := htri.obt hc s θ hs hθ
    rw [tr, tr, tr, if_pos hb, if_pos hb, if_pos hb, if_pos hd, if_neg hd2, if_neg hd3, wt, wt, wt,
      l1, l2, l3, dist_comm v p]
    linarith
  · obtain ⟨z, R, hz, hout⟩ := hT.empty_disc t ht
    have hR0 : 0 ≤ R := disc_nonneg hne.choose_spec hz
    have hR1 : R < 1 := by
      by_contra hle; push Not at hle
      exact hb ⟨z, R, hle, hz, hout⟩
    have circle : ∀ {v p q : Plane}, t = {v, p, q} → 0 < cr (p - v) (q - v) →
        (dist q v * dist p v * dist p q) ^ 2 = 4 * cr (p - v) (q - v) ^ 2 * R ^ 2 ∧
        (dist q v * dist p v * dist p q) ^ 2 < 4 * cr (p - v) (q - v) ^ 2 := by
      intro v p q h hX
      have h1 := circ (hz v (by rw [h]; simp)) (hz p (by rw [h]; simp)) (hz q (by rw [h]; simp))
        (cr_pos_ne hX).2.2
      rw [mul_comm (dist p v)] at h1
      refine ⟨h1.symm, ?_⟩
      rw [← h1]
      have h2 : R ^ 2 < 1 := by nlinarith
      have h3 : 0 < 4 * cr (p - v) (q - v) ^ 2 := by positivity
      nlinarith
    have cosv : ∀ {v p q : Plane}, t = {v, p, q} → 0 < cr (p - v) (q - v) →
        dot ⟨t, v⟩ = prd ⟨t, v⟩ * cos (ang t v) ∧ 0 < prd ⟨t, v⟩ := by
      intro v p q h hX
      obtain ⟨l1, m1, d1⟩ := flag_vals h hX
      have htri := hT.tri hA ht h hX
      have := htri.ha; have := htri.hb
      rw [m1, d1, (ang_tri h hX).1, ← (cos_sin_angle v p q).1]
      exact ⟨by ring, by positivity⟩
    by_cases hf : ∃ v ∈ t, Flat ⟨t, v⟩
    · obtain ⟨v, hv, hf⟩ := hf
      obtain ⟨p, q, h, hX⟩ := hT.data ht hv
      have hpt : p ∈ t := by rw [h]; simp
      have hqt : q ∈ t := by rw [h]; simp
      have htri := hT.tri hA ht h hX
      obtain ⟨l1, m1, d1⟩ := flag_vals h hX
      obtain ⟨l2, m2, d2⟩ := flag_vals (rotp h) (by rw [cr_rot]; exact hX)
      obtain ⟨l3, m3, d3⟩ := flag_vals (rotp (rotp h)) (by rw [cr_rot']; exact hX)
      obtain ⟨k1, k2⟩ := cosv h hX
      have hcirc := (circle h hX).2
      have hc : cos (ang t v) < -(1 / 5) := by
        rw [Flat, k1] at hf
        by_contra hle; push Not at hle
        have := mul_le_mul_of_nonneg_left hle k2.le; linarith
      have hc2 := htri.side_lt hcirc
      have lc := htri.lγ
      have ha := htri.ha
      have hb' := htri.hb
      have hc0 := htri.hc
      have t1 := tr_flat hT hA (fl hv) hb hf
      have big : ∀ {r s : ℝ}, 1 ≤ r → 1 ≤ s → 12 / 5 ≤ r ^ 2 →
          dist p q ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (ang t v) → False := by
        intro r s hr hs hr2 he
        have e1 : 1.5 ≤ r := by
          refine le_of_sq_le_sq ?_ (by linarith)
          norm_num; linarith
        have e2 : 1.5 ≤ r * s := by nlinarith
        have e3 : 1.5 * (1 / 5) ≤ r * s * -cos (ang t v) :=
          mul_le_mul e2 (by linarith) (by norm_num) (by linarith)
        nlinarith
      have t2 : 0 ≤ tr A T ⟨t, p⟩ := by
        rcases tr_low hT hA (fl hpt) hb with h1 | ⟨_, h1, _⟩
        · exact h1
        · rw [l2] at h1
          exact (big ha hb' h1 lc).elim
      have t3 : 0 ≤ tr A T ⟨t, q⟩ := by
        rcases tr_low hT hA (fl hqt) hb with h1 | ⟨_, h1, _⟩
        · exact h1
        · rw [l3, dist_comm] at h1
          exact (big hb' ha h1 (by rw [lc]; ring)).elim
      refine finish h fun s θ hs hθ => hgain h hX ?_
      have hfin := htri.flat hcirc hc s θ hs hθ
      linarith
    · push Not at hf
      have low := fun {v} (hv : v ∈ t) => tr_low hT hA (fl hv) hb
      have cosl : ∀ {v p q : Plane}, t = {v, p, q} → 0 < cr (p - v) (q - v) →
          -1 / 5 ≤ cos (ang t v) := by
        intro v p q h hX
        obtain ⟨k1, k2⟩ := cosv h hX
        have h1 := hf v (by rw [h]; simp)
        rw [Flat, k1] at h1; push Not at h1
        refine le_of_mul_le_mul_left ?_ k2
        linarith
      by_cases hch : ∃ v ∈ t, tr A T ⟨t, v⟩ < 0
      · obtain ⟨v, hv, hneg⟩ := hch
        obtain ⟨p, q, h, hX⟩ := hT.data ht hv
        have hpt : p ∈ t := by rw [h]; simp
        have hqt : q ∈ t := by rw [h]; simp
        have htri := hT.tri hA ht h hX
        obtain ⟨l1, m1, d1⟩ := flag_vals h hX
        obtain ⟨l2, m2, d2⟩ := flag_vals (rotp h) (by rw [cr_rot]; exact hX)
        obtain ⟨l3, m3, d3⟩ := flag_vals (rotp (rotp h)) (by rw [cr_rot']; exact hX)
        obtain ⟨k1, k2⟩ := cosv h hX
        have hcirc := (circle h hX).2
        obtain ⟨t1, g1, g2⟩ := (low hv).resolve_left (not_le.2 hneg)
        rw [l1] at g1
        rw [k1] at g2
        have hcv : 1 / 5 ≤ cos (ang t v) := by
          refine le_of_mul_le_mul_left ?_ k2
          linarith
        have hsmall := htri.small hcirc
        have h13 : ∀ {u}, u ∈ t → -(1 / 13) ≤ tr A T ⟨t, u⟩ := by
          intro u hu
          rcases low hu with h1 | ⟨h1, _⟩
          · linarith
          · rw [h1]
        refine finish h fun s θ hs hθ => hgain h hX ((hsmall s θ hs hθ).trans ?_)
        rcases low hpt with t2 | ⟨t2, g3, _⟩
        · rcases low hqt with t3 | ⟨t3, g3, _⟩
          · have := htri.one hcirc g1 hcv
            linarith
          · rw [l3, dist_comm] at g3
            have := htri.swap.two (by rw [mul_comm (dist p v)]; exact hcirc) g1 g3
            have := h13 hpt
            linarith
        · rw [l2] at g3
          have := htri.two hcirc g1 g3
          have := h13 hqt
          linarith
      · push Not at hch
        obtain ⟨v, hv⟩ := hne
        obtain ⟨p, q, h, hX⟩ := hT.data ht hv
        have hpt : p ∈ t := by rw [h]; simp
        have hqt : q ∈ t := by rw [h]; simp
        have htri := hT.tri hA ht h hX
        have hcirc := (circle h hX).1
        have hR : dist q v * dist p v * dist p q = 2 * cr (p - v) (q - v) * R := by
          have h1 : (dist q v * dist p v * dist p q) ^ 2 = (2 * cr (p - v) (q - v) * R) ^ 2 := by
            rw [hcirc]; ring
          exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
        have c1 := cosl h hX
        have c2 := cosl (rotp h) (by rw [cr_rot]; exact hX)
        have c3 := cosl (rotp (rotp h)) (by rw [cr_rot']; exact hX)
        have t1 := hch v hv
        have t2 := hch p hpt
        have t3 := hch q hqt
        refine finish h fun s θ hs hθ => hgain h hX ?_
        have := htri.nonflat hR0 hR1.le hR c2 c3 c1 s θ hs hθ
        linarith

theorem gain_sum (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    (hi : (interior (ch A)).Nonempty)
    (hfin : Measure.hausdorffMeasure 1 (frontier (ch A)) ≠ ⊤) :
    ∑ t ∈ T, gain A T t ≤ 2 * (volume (ch A)).toReal / √3 +
      (Measure.hausdorffMeasure 1 (frontier (ch A))).toReal / 2 + 1 - A.card := by
  have h1 := hT.area_sum
  have h2 := hT.perimeter_sum hfin
  have h3 := tr_sum hT hA
  have h4 := hT.euler hi
  simp only [gain]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  have h5 : ∑ x ∈ flags T, tr A T x = ∑ t ∈ T, ∑ v ∈ t, tr A T ⟨t, v⟩ := Finset.sum_sigma _ _ _
  have h6 : ∑ x ∈ bd T, wt x = (∑ x ∈ bd T, len x - (bd T).card) / 2 := by
    simp only [wt]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← h5]
  rw [h6] at h3
  have h7 : (∑ t ∈ T, dbl t) / √3 ≤ 2 * (volume (ch A)).toReal / √3 :=
    div_le_div_of_nonneg_right h1 (sqrt_nonneg 3)
  linarith

end

end

section

open Real MeasureTheory Set

noncomputable def tau (A : Finset Plane) (r : ℝ) : ℝ := ∑ v ∈ A with r < v 0, turn A v

theorem dz_cont : Continuous dz := by
  have h1 : Continuous (fun x : ℝ => (x : AddCircle (π / 3))) := AddCircle.continuous_mk' _
  exact h1.norm

theorem step_meas (s : Finset Plane) (f : Plane → ℝ) :
    Measurable fun r : ℝ => ∑ v ∈ s with r < v 0, f v := by
  simp only [Finset.sum_filter]
  exact Finset.measurable_fun_sum _ fun v _ => Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem int_bdd {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (α β : ℝ) :
    IntervalIntegrable g volume α β := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

theorem dz_int {g : ℝ → ℝ} (hg : Measurable g) (α β : ℝ) :
    IntervalIntegrable (fun r => dz (g r)) volume α β :=
  int_bdd (dz_cont.measurable.comp hg) (C := π / 6)
    (fun x => by rw [Function.comp, abs_of_nonneg (dz_nonneg _)]; exact dz_le _) α β

section

variable {A : Finset Plane} {T : Finset (Finset Plane)}

theorem sweep (hT : IsDelaunayTriangulation A T) (hi : (interior (ch A)).Nonempty) (r : ℝ) :
    dz (tau A r) ≤ ∑ t ∈ T, dz (∑ v ∈ t with r < v 0, ang t v) := by
  classical
  set k : Plane → ℤ := fun v => if v ∈ interior (ch A) then 6 else 3 with hk
  have h1 : tau A r = ∑ v ∈ A with r < v 0, ((k v : ℝ) * (π / 3) - ∑ t ∈ T with v ∈ t, ang t v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hT.angle_sum hi (Finset.mem_filter.1 hv).1
    have e : (k v : ℝ) * (π / 3) = if v ∈ interior (ch A) then 2 * π else π := by
      rw [hk]; simp only; split_ifs <;> push_cast <;> ring
    rw [e]; linarith
  have h2 : ∑ v ∈ A with r < v 0, ∑ t ∈ T with v ∈ t, ang t v =
      ∑ t ∈ T, ∑ v ∈ t with r < v 0, ang t v := by
    refine Finset.sum_comm' ?_
    intro v t
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1⟩, fun h => ⟨⟨hT.subset t h.2 h.1.1, h.1.2⟩, h.2, h.1.1⟩⟩
  have h3 : tau A r = -(∑ t ∈ T, ∑ v ∈ t with r < v 0, ang t v) +
      ((∑ v ∈ A with r < v 0, k v : ℤ) : ℝ) * (π / 3) := by
    rw [h1, Finset.sum_sub_distrib, h2, ← Finset.sum_mul]; push_cast; ring
  rw [h3, dz_add_int, dz_neg]
  exact dz_sum_le _ _

theorem sweep_tri (hT : IsDelaunayTriangulation A T) {t : Finset Plane} (ht : t ∈ T) :
    ∃ u ∈ t, ∃ u1 ∈ t, ∃ u2 ∈ t, ∀ r : ℝ, dz (∑ v ∈ t with r < v 0, ang t v) ≤
      (Ico (u1 0) (u2 0)).indicator (fun _ => dz (ang t u)) r := by
  classical
  have hc := hT.card_eq t ht
  have hne : t.Nonempty := by rw [← Finset.card_pos, hc]; norm_num
  obtain ⟨u, hu, hmax⟩ := t.exists_max_image (fun v => dz (ang t v)) hne
  obtain ⟨u1, hu1, h1⟩ := t.exists_min_image (fun v => v 0) hne
  obtain ⟨u2, hu2, h2⟩ := t.exists_max_image (fun v => v 0) hne
  have z0 : dz 0 = 0 := by simp [dz]
  have zpi : ∀ x, dz (π - x) = dz x := by
    intro x
    have := dz_add_int (-x) 3
    rw [dz_neg] at this
    rw [← this]; congr 1; push_cast; ring
  refine ⟨u, hu, u1, hu1, u2, hu2, fun r => ?_⟩
  by_cases hr : r ∈ Ico (u1 0) (u2 0)
  · rw [indicator_of_mem hr]
    have hs := Finset.sum_filter_add_sum_filter_not t (fun v => r < v 0) (ang t)
    have hcard := Finset.card_filter_add_card_filter_not (s := t) (p := fun v => r < v 0)
    rw [hT.tri_sum ht] at hs
    rw [hc] at hcard
    have g1 : 0 < (t.filter fun v => r < v 0).card :=
      Finset.card_pos.2 ⟨u2, Finset.mem_filter.2 ⟨hu2, hr.2⟩⟩
    have g2 : 0 < (t.filter fun v => ¬ r < v 0).card :=
      Finset.card_pos.2 ⟨u1, Finset.mem_filter.2 ⟨hu1, not_lt.2 hr.1⟩⟩
    have g3 : (t.filter fun v => r < v 0).card = 1 ∨ (t.filter fun v => ¬ r < v 0).card = 1 := by omega
    rcases g3 with g3 | g3
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 g3
      have hwt : w ∈ t := (Finset.mem_filter.1 (by rw [hw]; simp : w ∈ t.filter fun v => r < v 0)).1
      rw [hw, Finset.sum_singleton]; exact hmax w hwt
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 g3
      have hwt : w ∈ t := (Finset.mem_filter.1 (by rw [hw]; simp : w ∈ t.filter fun v => ¬ r < v 0)).1
      rw [hw, Finset.sum_singleton] at hs
      rw [show ∑ v ∈ t with r < v 0, ang t v = π - ang t w by linarith, zpi]
      exact hmax w hwt
  · rw [indicator_of_notMem hr]
    rw [mem_Ico, not_and_or, not_le, not_lt] at hr
    rcases hr with hr | hr
    · rw [Finset.filter_true_of_mem fun v hv => hr.trans_le (h1 v hv), hT.tri_sum ht]
      have := zpi 0
      rw [sub_zero, z0] at this; exact this.le
    · rw [Finset.filter_false_of_mem fun v hv => not_lt.2 ((h2 v hv).trans hr), Finset.sum_empty, z0]

theorem ind_int {a b c α β : ℝ} (hc : 0 ≤ c) (hαβ : α ≤ β) :
    IntervalIntegrable ((Ico a b).indicator fun _ => c) volume α β ∧
      ∫ r in α..β, (Ico a b).indicator (fun _ => c) r ≤ |b - a| * c := by
  have hi : Integrable ((Ico a b).indicator fun _ => c) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  refine ⟨hi.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le hαβ]
  have h0 : ∀ r, 0 ≤ (Ico a b).indicator (fun _ => c) r := fun r => indicator_nonneg (fun _ _ => hc) r
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall h0)).trans ?_
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  rw [measureReal_def, Real.volume_Ico]
  rcases le_total (b - a) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h]; simp
  · rw [ENNReal.toReal_ofReal h]; exact le_abs_self _

theorem coord_dist (p q : Plane) : |p 0 - q 0| ≤ dist p q := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dsq]; nlinarith [sq_nonneg (p 1 - q 1)]

theorem sweep_int (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    (hi : (interior (ch A)).Nonempty) (hsat : ∀ z ∈ ch A, ∃ p ∈ A, dist p z < 1) {α β : ℝ}
    (hαβ : α ≤ β) : ∫ r in α..β, dz (tau A r) ≤ 13 * ∑ t ∈ T, gain A T t := by
  have h1 : ∀ t ∈ T, IntervalIntegrable (fun r => dz (∑ v ∈ t with r < v 0, ang t v)) volume α β :=
    fun t _ => dz_int (step_meas t (ang t)) α β
  have h2 : ∫ r in α..β, dz (tau A r) ≤ ∫ r in α..β, ∑ t ∈ T, dz (∑ v ∈ t with r < v 0, ang t v) := by
    refine intervalIntegral.integral_mono_on hαβ (dz_int (step_meas A (turn A)) α β) ?_
      fun r _ => sweep hT hi r
    have := IntervalIntegrable.sum _ h1
    simpa only [Finset.sum_fn] using this
  refine h2.trans ?_
  rw [intervalIntegral.integral_finsetSum h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨u, hu, u1, hu1, u2, hu2, hb⟩ := sweep_tri hT ht
  obtain ⟨i1, i2⟩ := ind_int (a := u1 0) (b := u2 0) (dz_nonneg (ang t u)) hαβ
  refine (intervalIntegral.integral_mono_on hαβ (h1 t ht) i1 fun r _ => hb r).trans (i2.trans ?_)
  refine (mul_le_mul_of_nonneg_right (coord_dist u2 u1) (dz_nonneg _)).trans ?_
  exact local_bound hT hA hsat ht u hu u2 hu2 u1 hu1

theorem gain_nonneg (hT : IsDelaunayTriangulation A T) (hA : UnitSeparated A)
    (hsat : ∀ z ∈ ch A, ∃ p ∈ A, dist p z < 1) : 0 ≤ ∑ t ∈ T, gain A T t := by
  refine Finset.sum_nonneg fun t ht => ?_
  obtain ⟨u, hu⟩ : t.Nonempty := by rw [← Finset.card_pos, hT.card_eq t ht]; norm_num
  have := local_bound hT hA hsat ht u hu u hu u hu
  rw [dist_self, zero_mul] at this; linarith

end

end

section

open Real MeasureTheory Set

theorem six_sines (φ : ℝ) :
    ∑ k ∈ Finset.range 6, sin (φ + k * (π / 6)) = (2 + √3) * cos φ + sin φ := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  have e2 : φ + 2 * (π / 6) = φ + π / 3 := by ring
  have e3 : φ + 3 * (π / 6) = φ + π / 2 := by ring
  have e4 : φ + 4 * (π / 6) = π - (π / 3 - φ) := by ring
  have e5 : φ + 5 * (π / 6) = π - (π / 6 - φ) := by ring
  rw [e2, e3, e4, e5, sin_pi_sub, sin_pi_sub, zero_mul, add_zero, one_mul, sin_add, sin_add,
    sin_add_pi_div_two, sin_sub, sin_sub, cos_pi_div_six, sin_pi_div_six, cos_pi_div_three,
    sin_pi_div_three]
  ring

theorem weight_symm (ψ : ℝ) :
    (2 + √3) * cos (π / 6 - ψ) + sin (π / 6 - ψ) = (2 + √3) * cos ψ + sin ψ := by
  have h : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  rw [cos_sub, sin_sub, cos_pi_div_six, sin_pi_div_six]
  linear_combination (cos ψ / 2) * h

theorem weight_low {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ π / 12) :
    3.73 + 0.4 * ψ ≤ (2 + √3) * cos ψ + sin ψ := by
  have hpi := pi_lt_d2
  have h2 : ψ ≤ 0.2625 := by norm_num at hpi ⊢; linarith
  have hc := one_sub_sq_div_two_le_cos (x := ψ)
  have hs : ψ - ψ ^ 3 / 6 ≤ sin ψ := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (sin_gt_sub_cube h).le
  obtain ⟨h3, h4⟩ := sqrt3_bounds
  have h5 : 3.732 * (1 - ψ ^ 2 / 2) ≤ (2 + √3) * cos ψ := by
    have h6 : 0 ≤ 1 - ψ ^ 2 / 2 := by nlinarith
    exact mul_le_mul (by linarith) hc h6 (by positivity)
  have h6 : ψ ^ 2 ≤ 0.2625 * ψ := by nlinarith
  have h7 : ψ ^ 3 ≤ 0.07 * ψ := by nlinarith
  norm_num at h5 h6 h7 ⊢
  linarith

theorem disc_int : 0.52 ≤ ∫ u in (-1)..1, dz (2 * arccos u) := by
  have hpi := pi_pos
  have hdz : Continuous fun φ : ℝ => dz (2 * φ) := dz_cont.comp (by fun_prop)
  have h1 : ∫ u in (-1)..1, dz (2 * arccos u) = ∫ φ in (0 : ℝ)..π, dz (2 * φ) * sin φ := by
    have hg : Continuous fun u : ℝ => dz (2 * arccos u) :=
      dz_cont.comp (continuous_const.mul continuous_arccos)
    have h2 := intervalIntegral.integral_comp_mul_deriv (a := π) (b := 0) (f := cos)
      (f' := fun x => -sin x) (g := fun u => dz (2 * arccos u)) (fun x _ => hasDerivAt_cos x)
      (by fun_prop) hg
    rw [cos_pi, cos_zero] at h2
    rw [← h2, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le hpi.le] at hφ
    simp only [Function.comp, arccos_cos hφ.1 hφ.2]; ring
  have hf : Continuous fun φ : ℝ => dz (2 * φ) * sin φ := hdz.mul continuous_sin
  have h2 : ∫ φ in (0 : ℝ)..π, dz (2 * φ) * sin φ =
      ∫ φ in (0 : ℝ)..(π / 6), dz (2 * φ) * ((2 + √3) * cos φ + sin φ) := by
    have h3 := intervalIntegral.sum_integral_adjacent_intervals (f := fun φ : ℝ => dz (2 * φ) * sin φ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * (π / 6)) (n := 6)
      (fun k _ => hf.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at h3
    rw [show ((6 : ℕ) : ℝ) * (π / 6) = π by push_cast; ring] at h3
    rw [← h3]
    have h4 : ∀ k ∈ Finset.range 6, ∫ φ in ((k : ℕ) : ℝ) * (π / 6)..((k + 1 : ℕ) : ℝ) * (π / 6),
        dz (2 * φ) * sin φ = ∫ φ in (0 : ℝ)..(π / 6), dz (2 * φ) * sin (φ + k * (π / 6)) := by
      intro k _
      have h5 := intervalIntegral.integral_comp_add_right (a := 0) (b := π / 6)
        (fun φ : ℝ => dz (2 * φ) * sin φ) ((k : ℝ) * (π / 6))
      rw [show (0 : ℝ) + k * (π / 6) = k * (π / 6) by ring,
        show π / 6 + k * (π / 6) = ((k + 1 : ℕ) : ℝ) * (π / 6) by push_cast; ring] at h5
      rw [← h5]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have := dz_add_int (2 * φ) k
      rw [← this]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl h4, ← intervalIntegral.integral_finsetSum
      (f := fun (k : ℕ) (φ : ℝ) => dz (2 * φ) * sin (φ + k * (π / 6)))
      fun k _ => (hdz.mul (by fun_prop)).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [← Finset.mul_sum, six_sines]
  set g : ℝ → ℝ := fun φ => dz (2 * φ) * ((2 + √3) * cos φ + sin φ) with hgd
  have hg : Continuous g := hdz.mul (by fun_prop)
  have h3 : ∫ φ in (π / 12)..(π / 6), g φ = ∫ φ in (0 : ℝ)..(π / 12), g φ := by
    have h4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 12) g (π / 6)
    rw [show π / 6 - π / 12 = π / 12 by ring, sub_zero] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [hgd]
    rw [weight_symm]
    have := dz_add_int (-(2 * φ)) 1
    rw [dz_neg] at this
    rw [← this]; congr 2; push_cast; ring
  have h4 : ∫ φ in (0 : ℝ)..(π / 6), g φ = 2 * ∫ φ in (0 : ℝ)..(π / 12), g φ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (π / 12))
      (hg.intervalIntegrable (π / 12) (π / 6)), h3]; ring
  have h5 : ∫ φ in (0 : ℝ)..(π / 12), 2 * φ * (3.73 + 0.4 * φ) ≤ ∫ φ in (0 : ℝ)..(π / 12), g φ := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((by fun_prop : Continuous fun φ : ℝ => 2 * φ * (3.73 + 0.4 * φ)).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun φ hφ => ?_
    have h6 : dz (2 * φ) = 2 * φ := by
      have h7 : (0 : ℝ) < π / 3 := by positivity
      have h8 : 0 ≤ 2 * φ := by linarith [hφ.1]
      rw [dz, (AddCircle.norm_coe_eq_abs_iff (π / 3) h7.ne').2, abs_of_nonneg h8]
      rw [abs_of_nonneg h8, abs_of_pos h7]; linarith [hφ.2]
    rw [hgd]; simp only
    rw [h6]
    exact mul_le_mul_of_nonneg_left (weight_low hφ.1 hφ.2) (by linarith [hφ.1])
  have h6 : ∫ φ in (0 : ℝ)..(π / 12), 2 * φ * (3.73 + 0.4 * φ) =
      3.73 * (π / 12) ^ 2 + 0.8 / 3 * (π / 12) ^ 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ : ℝ => 3.73 * φ ^ 2 + 0.8 / 3 * φ ^ 3)]
    · simp
    · intro φ _
      have := ((hasDerivAt_pow 2 φ).const_mul 3.73).add ((hasDerivAt_pow 3 φ).const_mul (0.8 / 3))
      convert this using 1
      push_cast; ring
    · exact (by fun_prop : Continuous fun φ : ℝ => 2 * φ * (3.73 + 0.4 * φ)).intervalIntegrable _ _
  rw [h1, h2, h4]
  have h7 : 0.2617 ≤ π / 12 := by have := pi_gt_d4; norm_num at this ⊢; linarith
  have h8 : (0.2617 : ℝ) ^ 2 ≤ (π / 12) ^ 2 := pow_le_pow_left₀ (by norm_num) h7 2
  have h9 : (0.2617 : ℝ) ^ 3 ≤ (π / 12) ^ 3 := pow_le_pow_left₀ (by norm_num) h7 3
  norm_num at h5 h6 h8 h9 ⊢
  linarith

theorem disc_cap {u : ℝ} (h0 : -1 ≤ u) (h1 : u ≤ 1) : meas {φ | u < cos φ} = 2 * arccos u := by
  have hpi := pi_pos
  have a0 := arccos_nonneg u
  have a1 := arccos_le_pi u
  have hS : ∀ φ ∈ Ioc (-π) π, φ ∈ {φ | u < cos φ} ↔ φ ∈ Ioo (-arccos u) (arccos u) := by
    intro φ hφ
    have hφ' : |φ| ≤ π := abs_le.2 ⟨hφ.1.le, hφ.2⟩
    rw [mem_setOf_eq, mem_Ioo, ← abs_lt, ← cos_abs]
    constructor
    · intro h
      by_contra hle; push Not at hle
      have := cos_le_cos_of_nonneg_of_le_pi a0 hφ' hle
      rw [cos_arccos h0 h1] at this; linarith
    · intro h
      have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg φ) a1 h
      rwa [cos_arccos h0 h1] at this
  have e : ∫ φ in (-π)..π, {φ | u < cos φ}.indicator (fun _ => (1 : ℝ)) φ =
      ∫ φ in (-π)..π, (Ioo (-arccos u) (arccos u)).indicator (fun _ => (1 : ℝ)) φ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun φ hφ => ?_)
    rw [uIoc_of_le (by linarith)] at hφ
    by_cases h : φ ∈ {φ | u < cos φ}
    · rw [indicator_of_mem h, indicator_of_mem ((hS φ hφ).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hS φ hφ).2 h'))]
  rw [meas, e, intervalIntegral.integral_of_le (by linarith),
    setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
  have : Ioc (-π) π ∩ Ioo (-arccos u) (arccos u) = Ioo (-arccos u) (arccos u) := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
  rw [this, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring

end

section

open Real MeasureTheory Set

noncomputable def gap (s t r : ℝ) : ℝ := (Ico (min s t) (max s t)).indicator (fun _ => (1 : ℝ)) r

theorem gap_nonneg (s t r : ℝ) : 0 ≤ gap s t r := indicator_nonneg (fun _ _ => zero_le_one) r

theorem gap_le (s t r : ℝ) : gap s t r ≤ 1 := by
  rw [gap]; by_cases h : r ∈ Ico (min s t) (max s t)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact zero_le_one

theorem gap_diff (s t r : ℝ) :
    |(if r < s then (1 : ℝ) else 0) - (if r < t then 1 else 0)| ≤ gap s t r := by
  have h0 := gap_nonneg s t r
  by_cases h1 : r < s <;> by_cases h2 : r < t
  · simpa [h1, h2] using h0
  · have h : r ∈ Ico (min s t) (max s t) :=
      ⟨(min_le_right _ _).trans (not_lt.1 h2), h1.trans_le (le_max_left _ _)⟩
    rw [gap, indicator_of_mem h]; simp [h1, h2]
  · have h : r ∈ Ico (min s t) (max s t) :=
      ⟨(min_le_left _ _).trans (not_lt.1 h1), h2.trans_le (le_max_right _ _)⟩
    rw [gap, indicator_of_mem h]; simp [h1, h2]
  · simpa [h1, h2] using h0

theorem gap_int (s t : ℝ) {α β : ℝ} (h : α ≤ β) :
    IntervalIntegrable (gap s t) volume α β ∧ ∫ r in α..β, gap s t r ≤ |s - t| := by
  obtain ⟨h1, h2⟩ := ind_int (a := min s t) (b := max s t) zero_le_one h
  refine ⟨h1, h2.trans ?_⟩
  rw [mul_one, max_sub_min_eq_abs, abs_abs, abs_sub_comm]

theorem chi_nonneg (S : Set ℝ) (φ : ℝ) : 0 ≤ chi S φ := indicator_nonneg (fun _ _ => zero_le_one) φ

theorem chi_le (S : Set ℝ) (φ : ℝ) : chi S φ ≤ 1 := by
  by_cases h : φ ∈ S
  · rw [chi_mem h]
  · rw [chi_not h]; exact zero_le_one

theorem chi_meas {S : Set ℝ} (hS : MeasurableSet S) : Measurable (chi S) :=
  measurable_const.indicator hS

theorem support_point {A : Finset Plane} {x v : Plane} {r₀ ρ B φ : ℝ} (hr : 0 < r₀) (hB : 0 ≤ B)
    (h1 : Metric.closedBall x r₀ ⊆ ch A) (h2 : ch A ⊆ Metric.closedBall x ρ)
    (h3 : ρ ^ 2 - r₀ ^ 2 ≤ B ^ 2) (hv : v ∈ A) (hφ : φ ∈ nrm A v) :
    |v 0 - (x 0 + r₀ * cos φ)| ≤ (ρ - r₀) * |cos φ| + B * |sin φ| := by
  have hd := sin_sq_add_cos_sq φ
  have k1 : x + r₀ • dir φ ∈ ch A := by
    apply h1
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_dir hr]
  have k2 := ch_le (n := dir φ) (v := v) (fun w hw => by
    have := hφ w hw; simp only [ip] at this ⊢; linarith) k1
  have k3 := h2 (subset_convexHull ℝ _ hv)
  rw [Metric.mem_closedBall] at k3
  have k4 : dist v x ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg k3 2
  have hρ : 0 ≤ ρ := dist_nonneg.trans k3
  rw [dsq] at k4
  simp only [ip, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir_zero, dir_one] at k2
  set a := (v 0 - x 0) * cos φ + (v 1 - x 1) * sin φ with ha
  set b := (v 1 - x 1) * cos φ - (v 0 - x 0) * sin φ with hb
  have e1 : r₀ ≤ a := by nlinarith
  have e2 : a ^ 2 + b ^ 2 ≤ ρ ^ 2 := by
    have : a ^ 2 + b ^ 2 = (v 0 - x 0) ^ 2 + (v 1 - x 1) ^ 2 := by
      rw [ha, hb]
      linear_combination ((v 0 - x 0) ^ 2 + (v 1 - x 1) ^ 2) * hd
    linarith
  have e3 : a ≤ ρ := le_of_sq_le_sq (by nlinarith) hρ
  have e4 : |b| ≤ B := abs_le_of_sq_le_sq (by nlinarith) hB
  have e5 : v 0 - (x 0 + r₀ * cos φ) = (a - r₀) * cos φ + -b * sin φ := by
    rw [ha, hb]; linear_combination (-(v 0 - x 0)) * hd
  rw [e5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ a - r₀)]
  have := mul_le_mul_of_nonneg_right (by linarith : a - r₀ ≤ ρ - r₀) (abs_nonneg (cos φ))
  have := mul_le_mul_of_nonneg_right e4 (abs_nonneg (sin φ))
  linarith

theorem int_abs_sin : ∫ φ in (-π)..π, |sin φ| = 4 := by
  have hpi := pi_pos
  have hc : Continuous fun φ : ℝ => |sin φ| := by fun_prop
  have h1 : ∫ φ in (0 : ℝ)..π, |sin φ| = 2 := by
    have : ∫ φ in (0 : ℝ)..π, |sin φ| = ∫ φ in (0 : ℝ)..π, sin φ := by
      refine intervalIntegral.integral_congr fun φ hφ => ?_
      rw [uIcc_of_le hpi.le] at hφ
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)
    rw [this, integral_sin, cos_zero, cos_pi]; norm_num
  have h2 : ∫ φ in (-π)..0, |sin φ| = 2 := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) fun φ : ℝ => |sin φ|
    simp only [sin_neg, abs_neg, neg_zero] at this
    rw [← this, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π), h1, h2]; norm_num

theorem diff_int (A : Finset Plane) (x r₀ α β : ℝ) :
    IntervalIntegrable (fun r => |tau A r - 2 * arccos ((r - x) / r₀)|) volume α β := by
  have h4 : Measurable (tau A) := step_meas A (turn A)
  have h5 : Continuous fun r => 2 * arccos ((r - x) / r₀) :=
    continuous_const.mul (continuous_arccos.comp (by fun_prop))
  have h6 : Measurable fun r => |tau A r - 2 * arccos ((r - x) / r₀)| :=
    continuous_abs.measurable.comp (h4.sub h5.measurable)
  refine int_bdd h6 (C := ∑ v ∈ A, |turn A v| + 2 * π) (fun r => ?_) _ _
  rw [abs_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
  · rw [abs_of_nonneg (mul_nonneg zero_le_two (arccos_nonneg _))]
    linarith [arccos_le_pi ((r - x) / r₀)]

theorem compare {A : Finset Plane} (hA : A.Nonempty) {x : Plane} {r₀ ρ B : ℝ} (hr : 0 < r₀)
    (hB : 0 ≤ B) (hρ : r₀ ≤ ρ) (h1 : Metric.closedBall x r₀ ⊆ ch A)
    (h2 : ch A ⊆ Metric.closedBall x ρ) (h3 : ρ ^ 2 - r₀ ^ 2 ≤ B ^ 2) :
    ∫ r in (x 0 - r₀)..(x 0 + r₀), |tau A r - 2 * arccos ((r - x 0) / r₀)| ≤
      2 * π * (ρ - r₀) + 4 * B := by
  have hpi := pi_pos
  have hle : -π ≤ π := by linarith
  have hJ : x 0 - r₀ ≤ x 0 + r₀ := by linarith
  set f : ℝ → ℝ := fun φ => x 0 + r₀ * cos φ with hf
  have hfc : Continuous f := by fun_prop
  set F : ℝ → ℝ → ℝ := fun φ r => ∑ v ∈ A, chi (nrm A v) φ * gap (v 0) (f φ) r with hF
  have hcm : ∀ v, Measurable (chi (nrm A v)) := fun v => chi_meas (nrm_closed A v).measurableSet
  have hFm : Measurable (Function.uncurry F) := by
    refine Finset.measurable_fun_sum _ fun v _ => ((hcm v).comp measurable_fst).mul ?_
    have hS : MeasurableSet {p : ℝ × ℝ | min (v 0) (f p.1) ≤ p.2 ∧ p.2 < max (v 0) (f p.1)} := by
      refine (measurableSet_le ?_ measurable_snd).inter (measurableSet_lt measurable_snd ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ => min (v 0) (f p.1)).measurable
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ => max (v 0) (f p.1)).measurable
    exact measurable_const.indicator hS
  have hFb : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ ≤ A.card := by
    intro p
    have h0 : 0 ≤ Function.uncurry F p :=
      Finset.sum_nonneg fun v _ => mul_nonneg (chi_nonneg _ _) (gap_nonneg _ _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine (Finset.sum_le_card_nsmul A _ 1 fun v _ => ?_).trans (by simp)
    exact mul_le_one₀ (chi_le _ _) (gap_nonneg _ _ _) (gap_le _ _ _)
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (x 0 - r₀) (x 0 + r₀)))) :=
    Integrable.of_bound hFm.aestronglyMeasurable A.card (Filter.Eventually.of_forall hFb)
  have step1 : ∀ r ∈ Icc (x 0 - r₀) (x 0 + r₀),
      |tau A r - 2 * arccos ((r - x 0) / r₀)| ≤ ∫ φ in (-π)..π, F φ r := by
    intro r hr'
    have c1 : ∀ v ∈ A, IntervalIntegrable (fun φ => chi (nrm A v) φ * if r < v 0 then (1 : ℝ) else 0)
        volume (-π) π := by
      intro v _
      have := int_chi (nrm_closed A v).measurableSet 0 (-π) π
      simp only [add_zero] at this
      exact this.mul_const _
    have e1 : tau A r = ∫ φ in (-π)..π, ∑ v ∈ A, chi (nrm A v) φ * if r < v 0 then (1 : ℝ) else 0 := by
      rw [intervalIntegral.integral_finsetSum c1, tau, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [intervalIntegral.integral_mul_const, int_zero, turn]
      split_ifs <;> simp
    have hS : MeasurableSet {φ : ℝ | (r - x 0) / r₀ < cos φ} :=
      measurableSet_lt measurable_const continuous_cos.measurable
    have e2 : 2 * arccos ((r - x 0) / r₀) = ∫ φ in (-π)..π, chi {φ | (r - x 0) / r₀ < cos φ} φ := by
      rw [int_zero, disc_cap]
      · rw [le_div_iff₀ hr]; linarith [hr'.1]
      · rw [div_le_iff₀ hr]; linarith [hr'.2]
    have i1 : IntervalIntegrable (fun φ => ∑ v ∈ A, chi (nrm A v) φ * if r < v 0 then (1 : ℝ) else 0)
        volume (-π) π := by
      have := IntervalIntegrable.sum _ c1
      simpa only [Finset.sum_fn] using this
    have i2 : IntervalIntegrable (chi {φ | (r - x 0) / r₀ < cos φ}) volume (-π) π := by
      have := int_chi hS 0 (-π) π
      simpa only [add_zero] using this
    have i3 : IntervalIntegrable (fun φ => F φ r) volume (-π) π :=
      int_bdd (hFm.comp (measurable_id.prodMk measurable_const)) (C := A.card)
        (fun φ => hFb (φ, r)) _ _
    rw [e1, e2, ← intervalIntegral.integral_sub i1 i2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ i3
    filter_upwards [chi_total hA] with φ hφ _
    have e3 : chi {φ | (r - x 0) / r₀ < cos φ} φ = ∑ v ∈ A, chi (nrm A v) φ * if r < f φ then (1 : ℝ) else 0 := by
      rw [← Finset.sum_mul, hφ, one_mul]
      have : φ ∈ {φ | (r - x 0) / r₀ < cos φ} ↔ r < f φ := by
        rw [mem_setOf_eq, div_lt_iff₀ hr, hf]; constructor <;> intro h <;> simp only at * <;> linarith
      by_cases h : r < f φ
      · rw [if_pos h, chi_mem (this.2 h)]
      · rw [if_neg h, chi_not (mt this.1 h)]
    rw [e3, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (chi_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (gap_diff _ _ _) (chi_nonneg _ _)
  have j1 : IntervalIntegrable (fun r => ∫ φ in (-π)..π, F φ r) volume (x 0 - r₀) (x 0 + r₀) := by
    rw [intervalIntegrable_iff, uIoc_of_le hJ]
    have := hFi.integral_prod_right
    simp only [intervalIntegral.integral_of_le hle]
    exact this
  have step2 : ∫ r in (x 0 - r₀)..(x 0 + r₀), |tau A r - 2 * arccos ((r - x 0) / r₀)| ≤
      ∫ r in (x 0 - r₀)..(x 0 + r₀), ∫ φ in (-π)..π, F φ r :=
    intervalIntegral.integral_mono_on hJ (diff_int _ _ _ _ _) j1 step1
  have step3 : ∫ r in (x 0 - r₀)..(x 0 + r₀), ∫ φ in (-π)..π, F φ r =
      ∫ φ in (-π)..π, ∫ r in (x 0 - r₀)..(x 0 + r₀), F φ r := by
    simp only [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hJ]
    exact (integral_integral_swap hFi).symm
  have j2 : IntervalIntegrable (fun φ => ∫ r in (x 0 - r₀)..(x 0 + r₀), F φ r) volume (-π) π := by
    rw [intervalIntegrable_iff, uIoc_of_le hle]
    have := hFi.integral_prod_left
    simp only [intervalIntegral.integral_of_le hJ]
    exact this
  have hsc : Continuous fun φ : ℝ => (ρ - r₀) * 1 + B * |sin φ| := by fun_prop
  have step4 : ∫ φ in (-π)..π, ∫ r in (x 0 - r₀)..(x 0 + r₀), F φ r ≤
      ∫ φ in (-π)..π, ((ρ - r₀) * 1 + B * |sin φ|) := by
    refine intervalIntegral.integral_mono_ae hle j2 (hsc.intervalIntegrable _ _) ?_
    filter_upwards [chi_total hA] with φ hφ
    rw [hF]; simp only
    rw [intervalIntegral.integral_finsetSum fun v _ => (gap_int (v 0) (f φ) hJ).1.const_mul _]
    have e4 : (ρ - r₀) * 1 + B * |sin φ| =
        ∑ v ∈ A, chi (nrm A v) φ * ((ρ - r₀) * 1 + B * |sin φ|) := by
      rw [← Finset.sum_mul, hφ, one_mul]
    rw [e4]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [intervalIntegral.integral_const_mul]
    by_cases h : φ ∈ nrm A v
    · refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg _ _)
      refine (gap_int (v 0) (f φ) hJ).2.trans ((support_point hr hB h1 h2 h3 hv h).trans ?_)
      have := mul_le_mul_of_nonneg_left (abs_cos_le_one φ) (by linarith : 0 ≤ ρ - r₀)
      linarith
    · rw [chi_not h, zero_mul, zero_mul]
  refine step2.trans (step3.le.trans (step4.trans (le_of_eq ?_)))
  rw [intervalIntegral.integral_add (by simp)
    ((by fun_prop : Continuous fun φ : ℝ => B * |sin φ|).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, int_abs_sin, smul_eq_mul]
  ring

theorem round_main {A : Finset Plane} (hA : A.Nonempty) {x : Plane} {r₀ ρ B S : ℝ} (hr : 0 < r₀)
    (hB : 0 ≤ B) (hρ : r₀ ≤ ρ) (h1 : Metric.closedBall x r₀ ⊆ ch A)
    (h2 : ch A ⊆ Metric.closedBall x ρ) (h3 : ρ ^ 2 - r₀ ^ 2 ≤ B ^ 2)
    (hS : ∀ α β : ℝ, α ≤ β → ∫ r in α..β, dz (tau A r) ≤ S) :
    0.52 * r₀ ≤ S + (2 * π * (ρ - r₀) + 4 * B) := by
  have hJ : x 0 - r₀ ≤ x 0 + r₀ := by linarith
  have hc : Continuous fun r => 2 * arccos ((r - x 0) / r₀) :=
    continuous_const.mul (continuous_arccos.comp (by fun_prop))
  have ht : Measurable (tau A) := step_meas A (turn A)
  have e1 : ∫ r in (x 0 - r₀)..(x 0 + r₀), dz (2 * arccos ((r - x 0) / r₀)) =
      r₀ * ∫ u in (-1)..1, dz (2 * arccos u) := by
    have h4 := intervalIntegral.integral_comp_div_sub (a := x 0 - r₀) (b := x 0 + r₀)
      (fun u => dz (2 * arccos u)) hr.ne' (x 0 / r₀)
    rw [show (x 0 - r₀) / r₀ - x 0 / r₀ = -1 by field_simp; ring,
      show (x 0 + r₀) / r₀ - x 0 / r₀ = 1 by field_simp; ring, smul_eq_mul] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [sub_div]
  have hGi := diff_int A (x 0) r₀ (x 0 - r₀) (x 0 + r₀)
  have h4 : ∫ r in (x 0 - r₀)..(x 0 + r₀), dz (2 * arccos ((r - x 0) / r₀)) ≤
      ∫ r in (x 0 - r₀)..(x 0 + r₀), (dz (tau A r) + |tau A r - 2 * arccos ((r - x 0) / r₀)|) := by
    refine intervalIntegral.integral_mono_on hJ ((dz_cont.comp hc).intervalIntegrable _ _)
      ((dz_int ht _ _).add hGi) fun r _ => ?_
    have h5 := dz_add_le (tau A r) (-(tau A r - 2 * arccos ((r - x 0) / r₀)))
    have h6 := dz_le_abs (tau A r - 2 * arccos ((r - x 0) / r₀))
    rw [dz_neg] at h5
    rw [show tau A r + -(tau A r - 2 * arccos ((r - x 0) / r₀)) = 2 * arccos ((r - x 0) / r₀) by ring] at h5
    linarith
  rw [e1, intervalIntegral.integral_add (dz_int ht _ _) hGi] at h4
  have h5 := hS _ _ hJ
  have h6 := compare hA hr hB hρ h1 h2 h3
  have h7 := mul_le_mul_of_nonneg_left disc_int hr.le
  linarith

end

section

open Real MeasureTheory Set

theorem first_numbers {n D G ar per η : ℝ} (hn : 10 ^ 16 ≤ n) (hD : 0 ≤ D) (hper : 0 ≤ per)
    (hC : per ≤ π * D) (hBo : π ^ 2 * η ^ 2 ≤ per ^ 2 - 4 * π * ar)
    (hG : 0 ≤ G) (hG' : G ≤ 2 * ar / √3 + per / 2 + 1 - n)
    (hlt : D < √(2 * √3 * n / π) - √3 / 2 + 1 / 100) :
    10 ^ 8 ≤ D ∧ G ≤ 0.018139 * D + 1 ∧ η ^ 2 ≤ D / 50 + 1 := by
  have hpi := pi_pos
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  norm_num at hp1 hp2
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  norm_num at hs1 hs2
  have hs3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  set s := √3 with hs
  have hs0 : 0 < s := by linarith
  set X := √(2 * s * n / π) with hX
  have hX0 : 0 ≤ X := sqrt_nonneg _
  have hX2 : X ^ 2 = 2 * s * n / π := sq_sqrt (by positivity)
  have hnX : n = π * X ^ 2 / (2 * s) := by rw [hX2]; field_simp
  set κ := s / 2 - 1 / 100 with hκ
  have hκ0 : 0.856 ≤ κ := by rw [hκ]; norm_num; linarith
  have hXD : (D + κ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by rw [hκ]; linarith) 2
  have hper2 : per ^ 2 ≤ π ^ 2 * D ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hper hC 2
  have har : ar ≤ π / 4 * (D ^ 2 - η ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * π)
    have : 4 * π * (π / 4 * (D ^ 2 - η ^ 2)) = π ^ 2 * D ^ 2 - π ^ 2 * η ^ 2 := by ring
    rw [this]; linarith
  have hG1 : 2 * s * G ≤ π * (D ^ 2 - η ^ 2) + s * π * D + 2 * s - π * X ^ 2 := by
    have h1 : 2 * s * (2 * ar / s + per / 2 + 1 - n) = 4 * ar + s * per + 2 * s - π * X ^ 2 := by
      rw [hnX]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left hG' (by positivity : 0 ≤ 2 * s)
    have h3 := mul_le_mul_of_nonneg_left hC hs0.le
    rw [h1] at h2; linarith
  have hD8 : 10 ^ 8 ≤ D := by
    by_contra h; push Not at h
    have h1 : D ^ 2 ≤ 10 ^ 16 := by
      have := pow_le_pow_left₀ hD h.le 2; norm_num at this ⊢; linarith
    have h2 : π * X ^ 2 = 2 * s * n := by rw [hX2]; field_simp
    have h3 : 0 ≤ 2 * s * G := by positivity
    have h4 : 0 ≤ π * η ^ 2 := by positivity
    have h5 : π * D ^ 2 ≤ 3.1416 * 10 ^ 16 := mul_le_mul (by norm_num; linarith) h1 (sq_nonneg _) (by norm_num)
    have h6 : s * π * D ≤ 6 * 10 ^ 8 := by
      have : s * π ≤ 6 := (mul_le_mul hs2.le hp2.le hpi.le (by norm_num)).trans (by norm_num)
      exact mul_le_mul this h.le hD (by norm_num)
    have h7 : 3.4641 * 10 ^ 16 ≤ 2 * s * n := mul_le_mul (by norm_num; linarith) hn (by norm_num) (by positivity)
    norm_num at h5 h6 h7
    linarith
  have hG2 : 2 * s * G + π * η ^ 2 ≤ π / 50 * D + 2 * s - π * κ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hXD hpi.le
    have h2 : 2 * κ = s - 1 / 50 := by rw [hκ]; ring
    have h3 : π * (D + κ) ^ 2 = π * D ^ 2 + π * D * (s - 1 / 50) + π * κ ^ 2 := by rw [← h2]; ring
    linarith
  have hκ2 : 2 ≤ π * κ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num) hκ0 2
    have h2 := mul_le_mul hp1.le h1 (by norm_num) hpi.le
    norm_num at h2; linarith
  have hπη : 0 ≤ π * η ^ 2 := by positivity
  have hG3 : G ≤ 0.018139 * D + 1 := by
    have h1 : 3.4641 * G ≤ 2 * s * G := mul_le_mul_of_nonneg_right (by norm_num; linarith) hG
    have h2 : π / 50 * D ≤ 0.062832 * D := mul_le_mul_of_nonneg_right (by norm_num; linarith) hD
    norm_num at h1 h2 ⊢
    linarith
  refine ⟨hD8, hG3, ?_⟩
  have h1 : 0 ≤ 2 * s * G := by positivity
  refine le_of_mul_le_mul_left ?_ hpi
  linarith

theorem final_numbers {n D G ar per r η B : ℝ} (hn : 10 ^ 16 ≤ n) (hD : 0 ≤ D) (hper : 0 ≤ per)
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hC : per ≤ π * D) (hBo : π ^ 2 * η ^ 2 ≤ per ^ 2 - 4 * π * ar)
    (hG : 0 ≤ G) (hG' : G ≤ 2 * ar / √3 + per / 2 + 1 - n) (hR : D ≤ 2 * (r + η)) (hr : 2 * r ≤ D)
    (hB2 : B ^ 2 = 4 * η * r + 4 * η ^ 2)
    (hM : 0.52 * r ≤ 13 * G + (2 * π * (2 * η) + 4 * B)) :
    √(2 * √3 * n / π) - √3 / 2 + 1 / 100 ≤ D := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hD8, hG3, hη2⟩ := first_numbers hn hD hper hC hBo hG hG' hlt
  have hp2 := pi_lt_d4
  norm_num at hp2
  have hη3 : η ≤ 0.00001415 * D := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : 10 ^ 8 * D ≤ D * D := mul_le_mul_of_nonneg_right hD8 hD
    norm_num at hD8 h1 ⊢
    linarith
  have hB3 : B ≤ 0.00533 * D := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hB2]
    have h1 : 4 * η * r ≤ 2 * η * D := by
      have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2 * η)
      linarith
    have h2 : 2 * η * D ≤ 2 * (0.00001415 * D) * D := by
      exact mul_le_mul_of_nonneg_right (by linarith) hD
    have h3 : η ^ 2 ≤ (0.00001415 * D) ^ 2 := pow_le_pow_left₀ hη hη3 2
    have h4 := sq_nonneg D
    norm_num at h2 h3 ⊢
    linarith
  have hη4 : 2 * π * (2 * η) ≤ 12.57 * η := by
    have : 2 * π * (2 * η) = (4 * π) * η := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num; linarith) hη
  norm_num at hη3 hB3 hη4 hG3 hM hD8
  linarith

theorem core (hDelaunay : ∀ A : Finset Plane, (interior (ch A)).Nonempty →
      ∃ T : Finset (Finset Plane), IsDelaunayTriangulation A T)
    (hCauchy : ∀ K : Set Plane, Convex ℝ K → IsCompact K → (interior K).Nonempty →
      (Measure.hausdorffMeasure 1 (frontier K)).toReal ≤ π * Metric.diam K)
    (hBonnesen : ∀ K : Set Plane, Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∃ x y : Plane, ∃ r R : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ K ∧ K ⊆ Metric.closedBall y R ∧
        π ^ 2 * (R - r) ^ 2 ≤ (Measure.hausdorffMeasure 1 (frontier K)).toReal ^ 2
          - 4 * π * (volume K).toReal)
    {A : Finset Plane} (hA : UnitSeparated A) (hi : (interior (ch A)).Nonempty)
    (hsat : ∀ z ∈ ch A, ∃ p ∈ A, dist p z < 1) (hn : 10 ^ 16 ≤ A.card) :
    √(2 * √3 * A.card / π) - √3 / 2 + 1 / 100 ≤ Metric.diam (A : Set Plane) := by
  obtain ⟨T, hT⟩ := hDelaunay A hi
  have hC := hCauchy _ (ch_convex A) (ch_compact A) hi
  obtain ⟨x, y, r, R, hr, h1, h2, h3⟩ := hBonnesen _ (ch_convex A) (ch_compact A) hi
  have hdiam : Metric.diam (ch A) = Metric.diam (A : Set Plane) := convexHull_diam _
  have hbd := (ch_compact A).isBounded
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]; exact lt_of_lt_of_le (by norm_num) hn
  have har : 0 < (volume (ch A)).toReal := by
    refine ENNReal.toReal_pos ?_ (compact_vol (ch_compact A))
    exact ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
  have hfin : Measure.hausdorffMeasure 1 (frontier (ch A)) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at h3
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) pi_pos) har
    have := mul_nonneg (sq_nonneg π) (sq_nonneg (R - r))
    linarith
  have hxy : dist x y + r ≤ R := by
    have dn : ∀ c φ : ℝ, 0 < c → ‖c • dir φ‖ = c := fun c φ hc => norm_smul_dir hc φ
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, x - y = dist x y • dir φ := by
      by_cases hne : x - y = 0
      · exact ⟨0, by rw [dist_eq_norm, hne]; simp⟩
      · obtain ⟨a, φ, ha, he⟩ := exists_dir hne
        exact ⟨φ, by rw [dist_eq_norm, he, dn a φ ha]⟩
    have k1 : x + r • dir φ ∈ Metric.closedBall y R := by
      apply h2; apply h1
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, dn r φ hr]
    rw [Metric.mem_closedBall, dist_eq_norm,
      show x + r • dir φ - y = (dist x y + r) • dir φ by rw [add_smul, ← hφ]; abel,
      dn _ φ (add_pos_of_nonneg_of_pos dist_nonneg hr)] at k1
    exact k1
  have hη : 0 ≤ R - r := by have := dist_nonneg (x := x) (y := y); linarith
  have hsub : ch A ⊆ Metric.closedBall x (r + 2 * (R - r)) := by
    intro w hw
    have k1 := h2 hw
    rw [Metric.mem_closedBall] at k1 ⊢
    have := dist_triangle w y x
    rw [dist_comm y x] at this; linarith
  have hD1 : Metric.diam (A : Set Plane) ≤ 2 * (r + (R - r)) := by
    rw [← hdiam]
    refine (Metric.diam_mono h2 Metric.isBounded_closedBall).trans ?_
    have := Metric.diam_closedBall (x := y) (r := R) (by linarith)
    linarith
  have hD2 : 2 * r ≤ Metric.diam (A : Set Plane) := by
    have m1 : x + r • dir 0 ∈ ch A := by
      apply h1
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_dir hr]
    have m2 : x + r • dir (0 + π) ∈ ch A := by
      apply h1
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_dir hr]
    have m3 := Metric.dist_le_diam_of_mem hbd m1 m2
    rw [dist_eq_norm, dir_add_pi, show x + r • dir 0 - (x + r • -dir 0) = (2 * r) • dir 0 by
      rw [two_mul, add_smul, smul_neg]; abel, norm_smul_dir (by linarith), hdiam] at m3
    exact m3
  have hB0 : 0 ≤ 4 * (R - r) * r + 4 * (R - r) ^ 2 := by positivity
  have hmain := round_main hAne (S := 13 * ∑ t ∈ T, gain A T t)
    (B := √(4 * (R - r) * r + 4 * (R - r) ^ 2)) hr (sqrt_nonneg _) (by linarith) h1 hsub
    (by rw [sq_sqrt hB0]; exact le_of_eq (by ring)) (fun α β h => sweep_int hT hA hi hsat h)
  refine final_numbers (by exact_mod_cast hn) Metric.diam_nonneg ENNReal.toReal_nonneg hη
    (sqrt_nonneg _) (by rw [← hdiam]; exact hC) h3 (gain_nonneg hT hA hsat) (gain_sum hT hA hi hfin)
    hD1 hD2 (sq_sqrt hB0) ?_
  rwa [show r + 2 * (R - r) - r = 2 * (R - r) by ring] at hmain

theorem saturate {A : Finset Plane} (hA : UnitSeparated A) :
    ∃ A' : Finset Plane, UnitSeparated A' ∧ A ⊆ A' ∧ ch A' = ch A ∧
      ∀ z ∈ ch A', ∃ p ∈ A', dist p z < 1 := by
  classical
  obtain ⟨C, -, hCf, hC⟩ := (ch_compact A).finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 2)
  set P : ℕ → Prop := fun k => ∃ S : Finset Plane, UnitSeparated S ∧ A ⊆ S ∧
    (S : Set Plane) ⊆ ch A ∧ S.card = k with hP
  have hbound : ∀ k, P k → k ≤ hCf.toFinset.card := by
    rintro k ⟨S, hS, -, hSK, rfl⟩
    have h1 : ∀ s ∈ S, ∃ c ∈ C, dist s c < 1 / 2 := by
      intro s hs
      have := hC (hSK hs)
      simpa using this
    choose! c hc1 hc2 using h1
    refine Finset.card_le_card_of_injOn c (fun s hs => hCf.mem_toFinset.2 (hc1 s hs)) ?_
    intro s hs s' hs' he
    by_contra hne
    have k1 := hS s hs s' hs' hne
    have k2 := hc2 s hs
    have k3 := hc2 s' hs'
    have k4 := dist_triangle_right s s' (c s)
    rw [← he] at k3; linarith
  have hPA : P A.card := ⟨A, hA, Finset.Subset.refl _, subset_convexHull ℝ _, rfl⟩
  obtain ⟨S, hS, hAS, hSK, hcard⟩ := Nat.findGreatest_spec (hbound _ hPA) hPA
  have hch : ch S = ch A :=
    Subset.antisymm (convexHull_min hSK (ch_convex A)) (convexHull_mono (Finset.coe_subset.2 hAS))
  refine ⟨S, hS, hAS, hch, fun z hz => ?_⟩
  by_contra hno
  push Not at hno
  have hzS : z ∉ S := fun h => by have := hno z h; rw [dist_self] at this; linarith
  have hPz : P (S.card + 1) := by
    refine ⟨insert z S, ?_, hAS.trans (Finset.subset_insert _ _), ?_, Finset.card_insert_of_notMem hzS⟩
    · intro p hp q hq hne
      rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hne
      · rw [dist_comm]; exact hno q hq
      · exact hno p hp
      · exact hS p hp q hq hne
    · rw [Finset.coe_insert, insert_subset_iff]; exact ⟨hch ▸ hz, hSK⟩
  have := Nat.le_findGreatest (hbound _ hPz) hPz
  omega

theorem collinear {A : Finset Plane} (hA : UnitSeparated A) (hi : ¬ (interior (ch A)).Nonempty) :
    (A.card : ℝ) ≤ Metric.diam (A : Set Plane) + 1 := by
  classical
  have hD : 0 ≤ Metric.diam (A : Set Plane) := Metric.diam_nonneg
  rcases Nat.lt_or_ge 1 A.card with hc | hc
  swap
  · have : (A.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
  have hvol := flat_null hi
  have pos : ∀ c ∈ A, ∀ p ∈ A, ∀ q ∈ A, ¬ 0 < cr (p - c) (q - c) := by
    intro c hc p hp q hq hX
    have h1 := dbl_ge (t := {c, p, q}) rfl hX
    have h2 : volume (ch ({c, p, q} : Finset Plane)) = 0 := by
      refine measure_mono_null (convexHull_mono (Finset.coe_subset.2 ?_)) hvol
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    rw [dbl, h2] at h1; simp at h1; linarith
  have hzero : ∀ c ∈ A, cr (b - a) (c - a) = 0 := by
    intro c hc
    have h1 := pos a ha b hb c hc
    have h2 := pos a ha c hc b hb
    have : cr (c - a) (b - a) = -cr (b - a) (c - a) := by simp only [cr]; ring
    rw [this] at h2; linarith
  set L := dist b a with hL
  have hL0 : 0 < L := dist_pos.2 hab.symm
  set s : Plane → ℝ := fun c => ip (b - a) (c - a) / L with hs
  have hiso : ∀ c ∈ A, ∀ d ∈ A, |s c - s d| = dist c d := by
    intro c hc d hd
    have h1 : (s c - s d) ^ 2 = dist c d ^ 2 := by
      have e1 : s c - s d = ip (b - a) (c - d) / L := by
        rw [hs]; simp only [ip, PiLp.sub_apply]; ring
      have e2 : ip (b - a) (c - d) ^ 2 + cr (b - a) (c - d) ^ 2 = L ^ 2 * dist c d ^ 2 := by
        rw [hL, dsq, dsq]; simp only [ip, cr, PiLp.sub_apply]; ring
      have e3 : cr (b - a) (c - d) = 0 := by
        have : cr (b - a) (c - d) = cr (b - a) (c - a) - cr (b - a) (d - a) := by
          simp only [cr, PiLp.sub_apply]; ring
        rw [this, hzero c hc, hzero d hd, sub_zero]
      rw [e3] at e2
      rw [e1, div_pow, div_eq_iff (by positivity)]; linarith
    rw [← abs_of_nonneg (dist_nonneg (x := c) (y := d))]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h1
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image s ⟨a, ha⟩
  have hcard : A.card ≤ (Finset.range (⌊Metric.diam (A : Set Plane)⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun c => ⌊s c - s m⌋₊) ?_ ?_
    · intro c hc
      have h1 := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hc (Finset.mem_coe.2 hm)
      rw [← hiso c hc m hm] at h1
      exact Finset.mem_coe.2 (Finset.mem_range.2
        (Nat.lt_succ_of_le (Nat.floor_le_floor ((le_abs_self _).trans h1))))
    · intro c hc d hd he
      by_contra hne
      have h1 := hA c hc d hd hne
      rw [← hiso c hc d hd] at h1
      simp only at he
      have c0 : 0 ≤ s c - s m := by have := hmin c hc; linarith
      have d0 : 0 ≤ s d - s m := by have := hmin d hd; linarith
      have c1 := Nat.floor_le c0
      have c2 := Nat.lt_floor_add_one (s c - s m)
      have d1 := Nat.floor_le d0
      have d2 := Nat.lt_floor_add_one (s d - s m)
      rw [he] at c1 c2
      have : |s c - s d| < 1 := by rw [abs_lt]; constructor <;> linarith
      linarith
  rw [Finset.card_range] at hcard
  have h1 := Nat.floor_le hD
  have h2 : (A.card : ℝ) ≤ (⌊Metric.diam (A : Set Plane)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

theorem line_numbers {n D : ℝ} (hn : 10 ^ 16 ≤ n) (h : n ≤ D + 1) :
    √(2 * √3 * n / π) - √3 / 2 + 1 / 100 ≤ D := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  norm_num at hs1 hs2 hn
  have hp := pi_gt_three
  have h1 : 2 * √3 * n / π ≤ (n / 2) ^ 2 := by
    rw [div_le_iff₀ pi_pos]
    have h2 : 2 * √3 * n ≤ 4 * n := by nlinarith
    have h3 : 4 * n ≤ (n / 2) ^ 2 * 3 := by nlinarith
    have h4 : (n / 2) ^ 2 * 3 ≤ (n / 2) ^ 2 * π := mul_le_mul_of_nonneg_left hp.le (sq_nonneg _)
    linarith
  have h2 : √(2 * √3 * n / π) ≤ n / 2 := by
    rw [sqrt_le_left (by linarith)]; exact h1
  linarith

theorem assembled (hDelaunay : ∀ A : Finset Plane, (interior (ch A)).Nonempty →
      ∃ T : Finset (Finset Plane), IsDelaunayTriangulation A T)
    (hCauchy : ∀ K : Set Plane, Convex ℝ K → IsCompact K → (interior K).Nonempty →
      (Measure.hausdorffMeasure 1 (frontier K)).toReal ≤ π * Metric.diam K)
    (hBonnesen : ∀ K : Set Plane, Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∃ x y : Plane, ∃ r R : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ K ∧ K ⊆ Metric.closedBall y R ∧
        π ^ 2 * (R - r) ^ 2 ≤ (Measure.hausdorffMeasure 1 (frontier K)).toReal ^ 2
          - 4 * π * (volume K).toReal)
    (A : Finset Plane) (hA : UnitSeparated A) (hn : 10 ^ 16 ≤ A.card) :
    √(2 * √3 * A.card / π) - √3 / 2 + 1 / 100 ≤ Metric.diam (A : Set Plane) := by
  obtain ⟨S, hS, hAS, hch, hsat⟩ := saturate hA
  have hle := Finset.card_le_card hAS
  have hdiam : Metric.diam (S : Set Plane) = Metric.diam (A : Set Plane) := by
    rw [← convexHull_diam (S : Set Plane), ← convexHull_diam (A : Set Plane)]; exact congrArg _ hch
  by_cases hi : (interior (ch S)).Nonempty
  · have h1 := core hDelaunay hCauchy hBonnesen hS hi hsat (hn.trans hle)
    rw [hdiam] at h1
    have h2 : √(2 * √3 * A.card / π) ≤ √(2 * √3 * S.card / π) := by
      refine sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ pi_pos.le)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
    linarith
  · rw [hch] at hi
    exact line_numbers (by exact_mod_cast hn) (collinear hA hi)

end

theorem diameter_lower_bound
    (hDelaunay : DelaunayExistence)
    (hCauchy : CauchyPerimeterBound)
    (hBonnesen : BonnesenInequality)
    (A : Finset Plane) (hA : UnitSeparated A) (hn : 10 ^ 16 ≤ A.card) :
    √(2 * √3 * A.card / π) - √3 / 2 + 1 / 100 ≤ diam (A : Set Plane) := by
  exact assembled hDelaunay hCauchy hBonnesen A hA hn

end Erdos103.DiameterLowerBound
