import Mathlib

open Finset Real

namespace Erdos1045.RadialInterpolations

noncomputable def pt (g : ℝ → ℝ) (t : ℝ) (n : ℕ) (j : Fin n) : ℂ :=
  ((1 + t * g (2 * π * (j : ℕ) / n) / n : ℝ) : ℂ) *
    Complex.exp (((2 * π * (j : ℕ) / n : ℝ) : ℂ) * Complex.I)

noncomputable def Delta {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j with j ≠ i, ‖z i - z j‖

def Fits (g : ℝ → ℝ) (t : ℝ) (n : ℕ) : Prop :=
  ∀ i j : Fin n, ‖pt g t n i - pt g t n j‖ ≤ 2

def Works (g : ℝ → ℝ) : Prop :=
  ∃ t : ℕ → ℝ, (∀ n : ℕ, 0 < n → Even n → 0 < t n ∧ Fits g (t n) n) ∧
    ∃ c : ℝ, 1 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      c * (n : ℝ) ^ n ≤ Delta (pt g (t n) n)

section grid

variable {n : ℕ} [NeZero n]

noncomputable def chi (a : ZMod n) : ℂ := ZMod.stdAddChar a

noncomputable def nu (a : ZMod n) : ℝ := ‖1 - chi a‖ ^ 2

def nz (n : ℕ) [NeZero n] : Finset (ZMod n) := univ.erase 0

lemma chi_add (a b : ZMod n) : chi (a + b) = chi a * chi b := AddChar.map_add_eq_mul _ a b

lemma chi_zero : chi (0 : ZMod n) = 1 := AddChar.map_zero_eq_one _

lemma chi_norm (a : ZMod n) : ‖chi a‖ = 1 := by
  rw [chi, ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma chi_int (j : ℤ) : chi (j : ZMod n) = Complex.exp (((2 * π * j / n : ℝ) : ℂ) * Complex.I) := by
  rw [chi, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

lemma chi_neg (a : ZMod n) : chi (-a) = starRingEnd ℂ (chi a) := by
  have h : chi (-a) * chi a = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h2 : starRingEnd ℂ (chi a) * chi a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]; simp
  have h3 : chi a ≠ 0 := by
    intro h0; have := chi_norm a; rw [h0] at this; simp at this
  exact mul_right_cancel₀ h3 (h.trans h2.symm)

lemma chi_pow (a : ZMod n) (k : ℕ) : chi ((k : ZMod n) * a) = chi a ^ k := by
  rw [← nsmul_eq_mul]; exact AddChar.map_nsmul_eq_pow _ k a

lemma sum_chi (b : ZMod n) : ∑ x : ZMod n, chi (x * b) = if b = 0 then (n : ℂ) else 0 := by
  have := AddChar.sum_mulShift (R := ZMod n) b (ZMod.isPrimitive_stdAddChar n)
  simp only [ZMod.card] at this
  simpa [chi] using this

lemma norm_sq_unit (p q : ℝ) (x : ℂ) (hx : ‖x‖ = 1) :
    ‖(p : ℂ) - q * x‖ ^ 2 = (p - q) ^ 2 + p * q * ‖1 - x‖ ^ 2 := by
  have h : x.re * x.re + x.im * x.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  linear_combination (q ^ 2 - p * q) * h

lemma dist_sq (p q : ℝ) (i a : ZMod n) :
    ‖(p : ℂ) * chi i - q * chi (i + a)‖ ^ 2 = (p - q) ^ 2 + p * q * nu a := by
  rw [show (p : ℂ) * chi i - q * chi (i + a) = chi i * (p - q * chi a) by
    rw [chi_add]; ring, norm_mul, chi_norm, one_mul, norm_sq_unit p q _ (chi_norm a), nu]

lemma nu_neg (a : ZMod n) : nu (-a) = nu a := by
  rw [nu, nu, chi_neg, ← Complex.norm_conj (1 - chi a), map_sub, map_one]

lemma nu_eq (a : ZMod n) : nu a = 4 * Real.sin (π * a.val / n) ^ 2 := by
  have h : chi a = Complex.exp (((2 * (π * a.val / n) : ℝ) : ℂ) * Complex.I) := by
    have := chi_int (n := n) (a.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at this
    rw [this]; congr 3; ring
  rw [nu, h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (π * a.val / n)
  linear_combination (4 * Real.cos (π * a.val / n) ^ 2 - 4) * this

noncomputable def dd (a : ZMod n) : ℝ := min (a.val : ℝ) (n - a.val)

lemma n_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

lemma dd_ge_one {a : ZMod n} (ha : a ≠ 0) : 1 ≤ dd a := by
  have h1 : a.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have h2 := a.val_lt
  refine le_min ?_ ?_
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  · have : a.val + 1 ≤ n := h2
    have : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith

lemma nu_ge (a : ZMod n) : 16 * dd a ^ 2 / n ^ 2 ≤ nu a := by
  have hn := n_pos (n := n)
  have hv : (a.val : ℝ) ≤ n := by exact_mod_cast a.val_lt.le
  have hv0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hd : 0 ≤ dd a := le_min hv0 (by linarith)
  have key : 2 * dd a / n ≤ Real.sin (π * a.val / n) := by
    rcases le_total ((a.val : ℝ)) (n / 2) with h | h
    · have h1 := Real.mul_le_sin (x := π * a.val / n) (by positivity) (by
        rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos])
      refine le_trans ?_ h1
      rw [show 2 / π * (π * a.val / n) = 2 * a.val / n by field_simp]
      gcongr; exact min_le_left _ _
    · have h1 := Real.mul_le_sin (x := π * (n - a.val) / n) (by
        apply div_nonneg _ hn.le; exact mul_nonneg Real.pi_pos.le (by linarith)) (by
        rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos])
      rw [show π * (n - a.val) / n = π - π * a.val / n by field_simp, Real.sin_pi_sub] at h1
      refine le_trans ?_ h1
      rw [show 2 / π * (π - π * a.val / n) = 2 * (n - a.val) / n by field_simp]
      gcongr; exact min_le_right _ _
  rw [nu_eq, show 16 * dd a ^ 2 / n ^ 2 = 4 * (2 * dd a / n) ^ 2 by ring]
  gcongr

lemma nu_pos {a : ZMod n} (ha : a ≠ 0) : 0 < nu a := by
  have hn := n_pos (n := n)
  have := dd_ge_one ha
  exact lt_of_lt_of_le (by positivity) (nu_ge a)

lemma prod_nu : ∏ a ∈ nz n, nu a = (n : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have hz := Complex.isPrimitiveRoot_exp (k + 1) (Nat.succ_ne_zero k)
  have h := hz.prod_one_sub_pow_eq_order
  have h1 : ∏ a ∈ nz (k + 1), (1 - chi a) = ∏ s ∈ range k,
      (1 - Complex.exp (2 * π * Complex.I / ((k + 1 : ℕ) : ℂ)) ^ (s + 1)) := by
    symm
    refine Finset.prod_bij (fun s _ => ((s + 1 : ℕ) : ZMod (k + 1))) ?_ ?_ ?_ ?_
    · intro s hs
      have hs := mem_range.1 hs
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd (Nat.succ_pos s) h0) (by omega)
    · intro s hs r hr hsr
      have hs := mem_range.1 hs
      have hr := mem_range.1 hr
      have := congrArg ZMod.val hsr
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      omega
    · intro b hb
      have hb0 : b.val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero]; exact (mem_erase.1 hb).1
      have hb1 := b.val_lt
      refine ⟨b.val - 1, mem_range.2 (by omega), ?_⟩
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hb0)]
      simp
    · intro s _
      congr 1
      have := chi_int (n := k + 1) ((s + 1 : ℕ) : ℤ)
      rw [Int.cast_natCast] at this
      rw [this, ← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
  have h2 : ∏ a ∈ nz (k + 1), ‖1 - chi a‖ = ((k + 1 : ℕ) : ℝ) := by
    rw [← norm_prod, h1, h]
    have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [nu]
  rw [Finset.prod_pow, h2]

end grid

lemma step_nat {n : ℕ} (e : ZMod n → ℝ) (c : ℝ) (hs : ∀ i, |e (i + 1) - e i| ≤ c) (k : ℕ) (i : ZMod n) :
    |e (i + k) - e i| ≤ c * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hs (i + k)
    have h2 := abs_add_le (e (i + k + 1) - e (i + k)) (e (i + k) - e i)
    rw [sub_add_sub_cancel] at h2
    push_cast
    rw [← add_assoc]
    linarith

section energy

variable {n : ℕ} [NeZero n]

noncomputable def DD (e : ZMod n → ℝ) (i a : ZMod n) : ℝ := (e i - e (i + a)) ^ 2 / nu a

noncomputable def TT (e : ZMod n → ℝ) : ℝ := ∑ i, ∑ a ∈ nz n, DD e i a

noncomputable def SS (e : ZMod n → ℝ) : ℝ := TT e / 2 - (n - 1) / 2 * ∑ i, e i ^ 2

noncomputable def PP (e : ZMod n → ℝ) : ℝ :=
  ∏ i, ∏ a ∈ nz n, ‖((1 + e i : ℝ) : ℂ) * chi i - ((1 + e (i + a) : ℝ) : ℂ) * chi (i + a)‖

lemma ne_of_nz {a : ZMod n} (ha : a ∈ nz n) : a ≠ 0 := (mem_erase.1 ha).1

lemma card_nz : ((nz n).card : ℝ) = n - 1 := by
  rw [nz, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub NeZero.one_le]
  simp

lemma DD_nonneg (e : ZMod n → ℝ) (i a : ZMod n) : 0 ≤ DD e i a :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma TT_nonneg (e : ZMod n → ℝ) : 0 ≤ TT e :=
  sum_nonneg fun i _ => sum_nonneg fun a _ => DD_nonneg e i a

lemma sum_shift (f : ZMod n → ℝ) (a : ZMod n) : ∑ i, f (i + a) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

lemma log_factor (e : ZMod n → ℝ) (he : ∀ i, |e i| < 1) (i : ZMod n) {a : ZMod n} (ha : a ≠ 0) :
    0 < ‖((1 + e i : ℝ) : ℂ) * chi i - ((1 + e (i + a) : ℝ) : ℂ) * chi (i + a)‖ ∧
    Real.log ‖((1 + e i : ℝ) : ℂ) * chi i - ((1 + e (i + a) : ℝ) : ℂ) * chi (i + a)‖ =
      1 / 2 * (Real.log (1 + e i) + Real.log (1 + e (i + a)) + Real.log (nu a) +
        Real.log (1 + DD e i a / ((1 + e i) * (1 + e (i + a))))) := by
  have h1 : 0 < 1 + e i := by have := (abs_lt.1 (he i)).1; linarith
  have h2 : 0 < 1 + e (i + a) := by have := (abs_lt.1 (he (i + a))).1; linarith
  have h3 := nu_pos ha
  have h4 := DD_nonneg e i a
  have h5 : 0 < 1 + DD e i a / ((1 + e i) * (1 + e (i + a))) := by positivity
  have key : ‖((1 + e i : ℝ) : ℂ) * chi i - ((1 + e (i + a) : ℝ) : ℂ) * chi (i + a)‖ ^ 2 =
      (1 + e i) * (1 + e (i + a)) * nu a * (1 + DD e i a / ((1 + e i) * (1 + e (i + a)))) := by
    rw [dist_sq, DD]; field_simp; ring
  have hpos : 0 < ‖((1 + e i : ℝ) : ℂ) * chi i - ((1 + e (i + a) : ℝ) : ℂ) * chi (i + a)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at key
    have : 0 < (1 + e i) * (1 + e (i + a)) * nu a *
      (1 + DD e i a / ((1 + e i) * (1 + e (i + a)))) := by positivity
    rw [← key] at this
    norm_num at this
  refine ⟨hpos, ?_⟩
  have h6 := congrArg Real.log key
  rw [Real.log_pow, Real.log_mul (by positivity) h5.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul h1.ne' h2.ne'] at h6
  rw [Nat.cast_ofNat] at h6
  linarith

lemma sum_log_antisymm (e : ZMod n → ℝ) (he : ∀ i, |e i| < 1) (h : ZMod n)
    (hm : ∀ i, e (i + h) = -e i) :
    2 * ∑ i, Real.log (1 + e i) = ∑ i, Real.log (1 - e i ^ 2) := by
  have h1 : ∑ i, Real.log (1 + e i) = ∑ i, Real.log (1 - e i) := by
    rw [← sum_shift (fun i => Real.log (1 + e i)) h]
    exact sum_congr rfl fun i _ => by simp only [hm]; rfl
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := abs_lt.1 (he i)
  rw [← Real.log_mul (by linarith) (by linarith)]
  congr 1; ring

lemma log_PP (e : ZMod n → ℝ) (he : ∀ i, |e i| < 1) (h : ZMod n) (hm : ∀ i, e (i + h) = -e i) :
    0 < PP e ∧ Real.log (PP e) = n * Real.log n + (n - 1) / 2 * ∑ i, Real.log (1 - e i ^ 2) +
      1 / 2 * ∑ i, ∑ a ∈ nz n, Real.log (1 + DD e i a / ((1 + e i) * (1 + e (i + a)))) := by
  have hpos : 0 < PP e := prod_pos fun i _ => prod_pos fun a ha =>
    (log_factor e he i (ne_of_nz ha)).1
  refine ⟨hpos, ?_⟩
  have h0 : Real.log (PP e) = ∑ i, ∑ a ∈ nz n,
      1 / 2 * (Real.log (1 + e i) + Real.log (1 + e (i + a)) + Real.log (nu a) +
        Real.log (1 + DD e i a / ((1 + e i) * (1 + e (i + a))))) := by
    rw [PP, Real.log_prod fun i _ => (prod_pos fun a ha =>
      (log_factor e he i (ne_of_nz ha)).1).ne']
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_prod fun a ha => (log_factor e he i (ne_of_nz ha)).1.ne']
    exact sum_congr rfl fun a ha => (log_factor e he i (ne_of_nz ha)).2
  have h1 : ∑ i, ∑ _a ∈ nz n, Real.log (1 + e i) = (n - 1) * ∑ i, Real.log (1 + e i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [sum_const, nsmul_eq_mul, card_nz]
  have h2 : ∑ i, ∑ a ∈ nz n, Real.log (1 + e (i + a)) = (n - 1) * ∑ i, Real.log (1 + e i) := by
    rw [sum_comm, sum_congr rfl fun a _ => sum_shift (fun i => Real.log (1 + e i)) a, sum_const,
      nsmul_eq_mul, card_nz]
  have h3 : ∑ _i : ZMod n, ∑ a ∈ nz n, Real.log (nu a) = 2 * (n * Real.log n) := by
    rw [← Real.log_prod fun a ha => (nu_pos (ne_of_nz ha)).ne', prod_nu, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, Real.log_pow]
    push_cast; ring
  rw [h0]
  simp only [← mul_sum, sum_add_distrib]
  rw [h1, h2, h3, ← sum_log_antisymm e he h hm]
  ring

lemma log_upper (e : ZMod n → ℝ) (h : ZMod n) (hm : ∀ i, e (i + h) = -e i) (ρ : ℝ)
    (hρ1 : ρ ≤ 1 / 4) (he : ∀ i, |e i| ≤ ρ) :
    Real.log (PP e) ≤ n * Real.log n + SS e + 2 * ρ * TT e := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (he 0)
  rw [(log_PP e (fun i => (he i).trans_lt (by linarith)) h hm).2, SS]
  have h1 : ∑ i, Real.log (1 - e i ^ 2) ≤ -∑ i, e i ^ 2 := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    have h2 : e i ^ 2 ≤ ρ ^ 2 := sq_le_sq' (abs_le.1 (he i)).1 (abs_le.1 (he i)).2
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - e i ^ 2 by nlinarith)
    linarith
  have h2 : ∑ i, ∑ a ∈ nz n, Real.log (1 + DD e i a / ((1 + e i) * (1 + e (i + a)))) ≤
      (1 + 4 * ρ) * TT e := by
    rw [TT, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have hD := DD_nonneg e i a
    have a1 := (abs_le.1 (he i)).1
    have a2 := (abs_le.1 (he (i + a))).1
    have a3 : (1 - ρ) ^ 2 ≤ (1 + e i) * (1 + e (i + a)) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have a4 : 0 < (1 + e i) * (1 + e (i + a)) := lt_of_lt_of_le (by nlinarith) a3
    have a5 : 1 ≤ (1 + 4 * ρ) * (1 - ρ) ^ 2 := by nlinarith [mul_nonneg hρ (sq_nonneg ρ)]
    have a6 : DD e i a / ((1 + e i) * (1 + e (i + a))) ≤ (1 + 4 * ρ) * DD e i a := by
      rw [div_le_iff₀ a4]
      have : 1 ≤ (1 + 4 * ρ) * ((1 + e i) * (1 + e (i + a))) :=
        a5.trans (mul_le_mul_of_nonneg_left a3 (by linarith))
      nlinarith
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + DD e i a / ((1 + e i) * (1 + e (i + a))) by
      positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith)
  linarith

lemma log_lower (e : ZMod n → ℝ) (h : ZMod n) (hm : ∀ i, e (i + h) = -e i) (ρ β : ℝ)
    (hρ1 : ρ ≤ 1 / 4) (he : ∀ i, |e i| ≤ ρ) (hβ : ∀ i, ∀ a ∈ nz n, DD e i a ≤ β) :
    n * Real.log n + SS e - n ^ 2 * ρ ^ 4 - (ρ + β) * TT e ≤ Real.log (PP e) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (he 0)
  rw [(log_PP e (fun i => (he i).trans_lt (by linarith)) h hm).2, SS]
  have h1 : -∑ i, e i ^ 2 - n * (2 * ρ ^ 4) ≤ ∑ i, Real.log (1 - e i ^ 2) := by
    have : (n : ℝ) * (2 * ρ ^ 4) = ∑ _i : ZMod n, 2 * ρ ^ 4 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [this, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h2 : e i ^ 2 ≤ ρ ^ 2 := sq_le_sq' (abs_le.1 (he i)).1 (abs_le.1 (he i)).2
    have h3 : 0 < 1 - e i ^ 2 := by nlinarith
    have h4 := Real.one_sub_inv_le_log_of_pos h3
    have h5 : e i ^ 2 * e i ^ 2 ≤ ρ ^ 2 * ρ ^ 2 := mul_self_le_mul_self (sq_nonneg _) h2
    have h6 : (1 - e i ^ 2)⁻¹ ≤ 1 + e i ^ 2 + 2 * (e i ^ 2 * e i ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ h3]
      nlinarith [mul_nonneg (sq_nonneg (e i)) (sq_nonneg (e i)), sq_nonneg (e i),
        mul_nonneg (mul_nonneg (sq_nonneg (e i)) (sq_nonneg (e i)))
          (show 0 ≤ 1 / 2 - e i ^ 2 by nlinarith)]
    nlinarith
  have h2 : (1 - 2 * ρ - 2 * β) * TT e ≤
      ∑ i, ∑ a ∈ nz n, Real.log (1 + DD e i a / ((1 + e i) * (1 + e (i + a)))) := by
    rw [TT, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hD := DD_nonneg e i a
    have hb := hβ i a ha
    have a1 := abs_le.1 (he i)
    have a2 := abs_le.1 (he (i + a))
    have a3 : (1 - ρ) ^ 2 ≤ (1 + e i) * (1 + e (i + a)) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have a3' : (1 + e i) * (1 + e (i + a)) ≤ (1 + ρ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have a4 : 0 < (1 + e i) * (1 + e (i + a)) := lt_of_lt_of_le (by nlinarith) a3
    set y := DD e i a / ((1 + e i) * (1 + e (i + a))) with hy
    have y0 : 0 ≤ y := by positivity
    have y1 : (1 - 2 * ρ) * DD e i a ≤ y := by
      rw [hy, le_div_iff₀ a4]
      have : (1 - 2 * ρ) * ((1 + e i) * (1 + e (i + a))) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left a3' (by linarith)).trans ?_
        nlinarith [mul_nonneg hρ (sq_nonneg ρ)]
      nlinarith
    have y2 : y ≤ 2 * DD e i a := by
      rw [hy, div_le_iff₀ a4]
      have : 1 ≤ 2 * ((1 + e i) * (1 + e (i + a))) := by nlinarith
      nlinarith
    have y3 := Real.le_log_one_add_of_nonneg y0
    have y4 : y - y ^ 2 / 2 ≤ 2 * y / (y + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg y0 (sq_nonneg y)]
    have y5 : y ^ 2 ≤ 4 * β * DD e i a := by nlinarith
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith)
  have h4 : 0 ≤ (n : ℝ) * ρ ^ 4 := by positivity
  nlinarith

lemma step_dd (e : ZMod n → ℝ) (c : ℝ) (hs : ∀ i, |e (i + 1) - e i| ≤ c) (a i : ZMod n) :
    |e i - e (i + a)| ≤ c * dd a := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hs 0)
  have h1 := step_nat e c hs a.val i
  rw [ZMod.natCast_zmod_val, abs_sub_comm] at h1
  have h2 := step_nat e c hs (n - a.val) (i + a)
  rw [Nat.cast_sub a.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub,
    add_neg_cancel_right, Nat.cast_sub a.val_lt.le] at h2
  rw [dd]
  rcases min_choice (a.val : ℝ) (n - a.val) with h | h <;> rw [h] <;> assumption

lemma DD_le (e : ZMod n → ℝ) (c : ℝ) (hs : ∀ i, |e (i + 1) - e i| ≤ c) (i : ZMod n) :
    ∀ a ∈ nz n, DD e i a ≤ c ^ 2 * n ^ 2 / 16 := by
  intro a ha
  have hn := n_pos (n := n)
  have h1 := step_dd e c hs a i
  have h2 := nu_ge a
  have h3 := dd_ge_one (ne_of_nz ha)
  rw [DD, div_le_iff₀ (nu_pos (ne_of_nz ha))]
  have h4 : (e i - e (i + a)) ^ 2 ≤ (c * dd a) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  refine h4.trans ?_
  calc (c * dd a) ^ 2 = c ^ 2 * n ^ 2 / 16 * (16 * dd a ^ 2 / n ^ 2) := by field_simp
    _ ≤ _ := by gcongr

lemma e_le (e : ZMod n → ℝ) (c : ℝ) (hs : ∀ i, |e (i + 1) - e i| ≤ c) (m : ℕ) (hnm : n = 2 * m)
    (hm : ∀ i, e (i + (m : ZMod n)) = -e i) (i : ZMod n) : |e i| ≤ c * n / 4 := by
  have h := step_nat e c hs m i
  rw [hm, show -e i - e i = -(2 * e i) by ring, abs_neg, abs_mul, abs_two] at h
  have : (n : ℝ) = 2 * m := by exact_mod_cast hnm
  rw [this]; linarith

lemma TT_le (e : ZMod n → ℝ) (c : ℝ) (hs : ∀ i, |e (i + 1) - e i| ≤ c) :
    TT e ≤ n ^ 2 * (c ^ 2 * n ^ 2 / 16) := by
  have hn := n_pos (n := n)
  have h1 : ∀ i, ∑ a ∈ nz n, DD e i a ≤ n * (c ^ 2 * n ^ 2 / 16) := by
    intro i
    refine (sum_le_card_nsmul _ _ _ (DD_le e c hs i)).trans ?_
    rw [nsmul_eq_mul, card_nz]
    have : 0 ≤ c ^ 2 * (n : ℝ) ^ 2 / 16 := by positivity
    nlinarith
  refine (sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans (le_of_eq ?_)
  rw [card_univ, ZMod.card, nsmul_eq_mul]; ring

end energy

section spectral

variable {n : ℕ} [NeZero n]

lemma sum_chi_one (hn : 2 ≤ n) : ∑ x : ZMod n, chi x = 0 := by
  have h := sum_chi (n := n) 1
  have : Fact (1 < n) := ⟨hn⟩
  simpa using h

lemma sum_chi_sq (hn : 3 ≤ n) : ∑ x : ZMod n, chi x ^ 2 = 0 := by
  have h := sum_chi (n := n) 2
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  rw [ite_eq_right h2] at h
  rw [← h]
  exact sum_congr rfl fun x _ => by rw [mul_two, chi_add, sq]

lemma pure_algebra (v x : ℂ) (hx : ‖x‖ = 1) :
    (v.re - (v * x).re) ^ 2 = (‖v‖ ^ 2 - (v ^ 2 * x).re) / 2 * ‖1 - x‖ ^ 2 := by
  have h : x.re * x.re + x.im * x.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, sq v]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linear_combination (v.im ^ 2 - (v.re ^ 2 + v.im ^ 2 -
    ((v.re ^ 2 - v.im ^ 2) * x.re - 2 * v.re * v.im * x.im)) / 2) * h

lemma SS_pure (w : ℂ) (e : ZMod n → ℝ) (hw : ∀ i, e i = (w * chi i).re) (hn : 3 ≤ n) :
    SS e = 0 := by
  have hD : ∀ i, ∀ a ∈ nz n, DD e i a = (‖w‖ ^ 2 - (w ^ 2 * (chi i * chi (i + a))).re) / 2 := by
    intro i a ha
    rw [DD, div_eq_iff (nu_pos (ne_of_nz ha)).ne', hw, hw, chi_add, nu]
    have := pure_algebra (w * chi i) (chi a) (chi_norm a)
    rw [norm_mul, chi_norm, mul_one] at this
    rw [← mul_assoc w, this]
    congr 4; ring
  have hsq : ∀ i, e i ^ 2 = (‖w‖ ^ 2 + (w ^ 2 * chi i ^ 2).re) / 2 := by
    intro i
    have h1 : ‖w‖ ^ 2 = ‖w * chi i‖ ^ 2 := by rw [norm_mul, chi_norm, mul_one]
    rw [hw, h1, ← mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq (w * chi i),
      Complex.mul_re (w * chi i) (w * chi i)]
    ring
  have hE : ∑ i, e i ^ 2 = n * ‖w‖ ^ 2 / 2 := by
    simp only [hsq]
    rw [← sum_div, sum_add_distrib, ← Complex.re_sum, ← mul_sum, sum_chi_sq hn, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul]
    simp
  have hT : TT e = n * (n - 1) * ‖w‖ ^ 2 / 2 := by
    have h1 : ∀ i, ∑ a ∈ nz n, DD e i a = n * ‖w‖ ^ 2 / 2 - e i ^ 2 +
        (w ^ 2 * chi i ^ 2).re - (w ^ 2 * (chi i * ∑ a, chi (i + a))).re / 2 := by
      intro i
      rw [sum_congr rfl (hD i)]
      have h2 := Finset.add_sum_erase univ
        (fun a => (‖w‖ ^ 2 - (w ^ 2 * (chi i * chi (i + a))).re) / 2) (mem_univ (0 : ZMod n))
      have h3 : ∑ a, (‖w‖ ^ 2 - (w ^ 2 * (chi i * chi (i + a))).re) / 2 =
          (n * ‖w‖ ^ 2 - (w ^ 2 * (chi i * ∑ a, chi (i + a))).re) / 2 := by
        rw [← sum_div, sum_sub_distrib, ← Complex.re_sum, ← mul_sum, ← mul_sum, sum_const,
          card_univ, ZMod.card, nsmul_eq_mul]
      rw [h3] at h2
      simp only [add_zero, ← sq (chi i)] at h2
      rw [nz, hsq]
      linarith
    have h4 : ∀ i : ZMod n, ∑ a, chi (i + a) = 0 := by
      intro i
      rw [← sum_chi_one (n := n) (by omega)]
      exact Equiv.sum_comp (Equiv.addLeft i) (fun x => chi x)
    rw [TT]
    simp only [h1, h4, mul_zero, Complex.zero_re, zero_div, sub_zero]
    rw [sum_add_distrib, sum_sub_distrib, hE, ← Complex.re_sum, ← mul_sum,
      sum_chi_sq hn, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    simp only [mul_zero, Complex.zero_re]
    ring
  rw [SS, hT, hE]; ring

noncomputable def hat (f : ZMod n → ℂ) (k : ZMod n) : ℂ := ∑ j, f j * chi (j * k)

lemma pars (f : ZMod n → ℂ) : ∑ k, ‖hat f k‖ ^ 2 = n * ∑ j, ‖f j‖ ^ 2 := by
  have h : ((∑ k, ‖hat f k‖ ^ 2 : ℝ) : ℂ) = ((n * ∑ j, ‖f j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ k, ((‖hat f k‖ : ℂ)) ^ 2 =
        ∑ j, ∑ l, f j * starRingEnd ℂ (f l) * chi (k * (j - l)) := by
      intro k
      rw [← Complex.mul_conj', hat, map_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      rw [map_mul, ← chi_neg, show k * (j - l) = j * k + -(l * k) by ring, chi_add]
      ring
    simp only [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, sum_chi, sub_eq_zero]
    rw [sum_eq_single j]
    · rw [ite_eq_left rfl, Complex.mul_conj']; ring
    · intro l _ hl; rw [ite_eq_right (Ne.symm hl), mul_zero]
    · intro h; exact absurd (mem_univ j) h
  exact_mod_cast h

lemma hat_shift (f : ZMod n → ℂ) (a k : ZMod n) :
    hat (fun j => f (j + a)) k = chi (-(a * k)) * hat f k := by
  rw [hat, hat, mul_sum, ← Equiv.sum_comp (Equiv.addRight a) (fun j => chi (-(a * k)) *
    (f j * chi (j * k)))]
  refine sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addRight]
  rw [show (j + a) * k = j * k + a * k by ring, chi_add (j * k), chi_neg]
  have : starRingEnd ℂ (chi (a * k)) * chi (a * k) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]; simp
  linear_combination -(f (j + a) * chi (j * k)) * this

lemma fejer (k : ZMod n) :
    ∑ a ∈ nz n, nu (a * k) / nu a = k.val * (n - k.val) := by
  have h1 : ∀ a : ZMod n, hat (fun j => if j.val < k.val then 1 else 0) a =
      ∑ s ∈ range k.val, chi a ^ s := by
    intro a
    rw [hat]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    symm
    refine sum_bij (fun s _ => ((s : ℕ) : ZMod n)) ?_ ?_ ?_ ?_
    · intro s hs
      have h2 := (mem_range.1 hs).trans k.val_lt
      simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt h2]
      exact mem_range.1 hs
    · intro s hs r hr hsr
      have := congrArg ZMod.val hsr
      rwa [ZMod.val_natCast_of_lt ((mem_range.1 hs).trans k.val_lt),
        ZMod.val_natCast_of_lt ((mem_range.1 hr).trans k.val_lt)] at this
    · intro b hb
      exact ⟨b.val, mem_range.2 (mem_filter.1 hb).2, ZMod.natCast_zmod_val b⟩
    · intro s _
      rw [chi_pow]
  have h2 := pars (fun j : ZMod n => if j.val < k.val then (1 : ℂ) else 0)
  have h3 : ∑ j : ZMod n, ‖(if j.val < k.val then (1 : ℂ) else 0)‖ ^ 2 = k.val := by
    have h4 : ∀ j : ZMod n, ‖(if j.val < k.val then (1 : ℂ) else 0)‖ ^ 2 =
        if j.val < k.val then (1 : ℝ) else 0 := by
      intro j; split_ifs <;> simp
    simp only [h4]
    have h5 := h1 0
    simp only [hat, mul_zero, chi_zero, mul_one, one_pow, sum_const, card_range,
      nsmul_eq_mul] at h5
    exact_mod_cast h5
  have h6 : ∀ a ∈ nz n, nu (a * k) / nu a =
      ‖hat (fun j => if j.val < k.val then 1 else 0) a‖ ^ 2 := by
    intro a ha
    rw [h1, div_eq_iff (nu_pos (ne_of_nz ha)).ne', nu, nu, ← mul_pow, ← norm_mul,
      geom_sum_mul_neg, ← chi_pow, ZMod.natCast_zmod_val, mul_comm]
  rw [sum_congr rfl h6]
  have h7 := Finset.add_sum_erase univ (fun a : ZMod n =>
    ‖hat (fun j => if j.val < k.val then 1 else 0) a‖ ^ 2) (mem_univ (0 : ZMod n))
  rw [h2, h3] at h7
  simp only [h1 0, chi_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast] at h7
  rw [nz]
  linarith

lemma TT_spectral (e : ZMod n → ℝ) :
    n * TT e = ∑ k, ‖hat (fun j => (e j : ℂ)) k‖ ^ 2 * (k.val * (n - k.val)) := by
  have h1 : ∀ a, n * ∑ i, (e i - e (i + a)) ^ 2 =
      ∑ k, ‖hat (fun j => (e j : ℂ)) k‖ ^ 2 * nu (a * k) := by
    intro a
    have h2 := pars (fun j => (e j : ℂ) - (e (j + a) : ℂ))
    have h3 : ∀ j, ‖(e j : ℂ) - (e (j + a) : ℂ)‖ ^ 2 = (e j - e (j + a)) ^ 2 := by
      intro j; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [h3] at h2
    rw [← h2]
    refine sum_congr rfl fun k _ => ?_
    have h4 : hat (fun j => (e j : ℂ) - (e (j + a) : ℂ)) k =
        hat (fun j => (e j : ℂ)) k * (1 - chi (-(a * k))) := by
      have h5 := hat_shift (fun j => (e j : ℂ)) a k
      rw [mul_sub, mul_one, mul_comm _ (chi _), ← h5]
      simp only [hat, sub_mul, sum_sub_distrib]
    rw [h4, norm_mul, mul_pow, ← nu_neg (a * k), nu]
  have h6 : TT e = ∑ a ∈ nz n, (∑ i, (e i - e (i + a)) ^ 2) / nu a := by
    rw [TT, sum_comm]
    exact sum_congr rfl fun a _ => by simp only [DD, sum_div]
  have h7 : ∀ a, n * ((∑ i, (e i - e (i + a)) ^ 2) / nu a) =
      ∑ k, ‖hat (fun j => (e j : ℂ)) k‖ ^ 2 * nu (a * k) / nu a := by
    intro a; rw [← mul_div_assoc, h1, sum_div]
  rw [h6, mul_sum]
  simp only [h7]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← fejer, mul_sum]
  exact sum_congr rfl fun a _ => by rw [mul_div_assoc]

noncomputable def FF (e : ZMod n → ℝ) (a i : ZMod n) : ℝ :=
  e (i + a) + e (i + -a) - 2 * (chi a).re * e i

lemma FF_spectral (e : ZMod n → ℝ) (a : ZMod n) :
    n * ∑ i, FF e a i ^ 2 = ∑ k, ‖hat (fun j => (e j : ℂ)) k‖ ^ 2 *
      ‖chi (a * k) + chi (-(a * k)) - (chi a + chi (-a))‖ ^ 2 := by
  have h2 := pars (fun j => ((FF e a j : ℝ) : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  rw [← h2]
  refine sum_congr rfl fun k _ => ?_
  have h3 : ((2 * (chi a).re : ℝ) : ℂ) = chi a + chi (-a) := by
    rw [chi_neg, Complex.add_conj]
  have h4 : hat (fun j => ((FF e a j : ℝ) : ℂ)) k = hat (fun j => (e j : ℂ)) k *
      (chi (a * k) + chi (-(a * k)) - (chi a + chi (-a))) := by
    have h5 := hat_shift (fun j => (e j : ℂ)) a k
    have h6 := hat_shift (fun j => (e j : ℂ)) (-a) k
    rw [neg_mul, neg_neg] at h6
    rw [mul_sub, mul_add, mul_comm _ (chi (a * k)), mul_comm _ (chi (-(a * k))), ← h5, ← h6, ← h3]
    simp only [hat, FF, sum_mul]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h4, norm_mul, mul_pow]

lemma SS_ge (e : ZMod n → ℝ) (h : ZMod n) (hm : ∀ i, e (i + h) = -e i) (hn : 4 ≤ n)
    (a : ZMod n) : (n - 3) / 32 * ∑ i, FF e a i ^ 2 ≤ SS e := by
  have hn0 := n_pos (n := n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : hat (fun j => (e j : ℂ)) 0 = 0 := by
    simp only [hat, mul_zero, chi_zero, mul_one]
    have h1 := sum_shift e h
    simp only [hm, sum_neg_distrib] at h1
    rw [← Complex.ofReal_sum, show ∑ i, e i = 0 by linarith, Complex.ofReal_zero]
  have hE : n * ∑ i, e i ^ 2 = ∑ k, ‖hat (fun j => (e j : ℂ)) k‖ ^ 2 := by
    rw [pars]; simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  suffices hs : n * ((n - 3) / 32 * ∑ i, FF e a i ^ 2) ≤ n * SS e from le_of_mul_le_mul_left hs hn0
  have e1 : n * SS e = ∑ k, ‖hat (fun j => (e j : ℂ)) k‖ ^ 2 *
      ((k.val * (n - k.val) - (n - 1)) / 2) := by
    rw [SS, mul_sub, ← mul_div_assoc, TT_spectral, mul_left_comm, hE, mul_sum, sum_div,
      ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e1, mul_left_comm, FF_spectral, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  by_cases k0 : k = 0
  · rw [k0, h0]; simp
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases k1 : k = 1
  · have : Fact (1 < n) := ⟨by omega⟩
    rw [k1, ZMod.val_one]; simp
  by_cases k2 : k = -1
  · have h3 : (k.val : ℝ) = n - 1 := by
      have : Fact (1 < n) := ⟨by omega⟩
      rw [k2, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one, Nat.cast_sub (by omega)]
      simp
    rw [h3, k2, mul_neg, mul_one, neg_neg, add_comm (chi (-a))]; simp
  have v0 : k.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have v1 : k.val ≠ 1 := by
    intro h3; apply k1; rw [← ZMod.natCast_zmod_val k, h3, Nat.cast_one]
  have v2 : k.val + 1 ≠ n := by
    intro h3
    apply k2
    have : ((k.val + 1 : ℕ) : ZMod n) = 0 := by rw [h3, ZMod.natCast_self]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
    exact eq_neg_of_add_eq_zero_left this
  have v3 := k.val_lt
  have r1 : (2 : ℝ) ≤ k.val := by exact_mod_cast (show 2 ≤ k.val by omega)
  have r2 : (k.val : ℝ) + 2 ≤ n := by exact_mod_cast (show k.val + 2 ≤ n by omega)
  have hb : ‖chi (a * k) + chi (-(a * k)) - (chi a + chi (-a))‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (chi (a * k)) (chi (-(a * k)))
    have := norm_add_le (chi a) (chi (-a))
    simp only [chi_norm] at *
    linarith
  have hb2 : ‖chi (a * k) + chi (-(a * k)) - (chi a + chi (-a))‖ ^ 2 ≤ 4 ^ 2 := by gcongr
  nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 r2)]

end spectral

section transfer

variable {n : ℕ} [NeZero n]

noncomputable def EE (g : ℝ → ℝ) (t : ℝ) (n : ℕ) (j : ZMod n) : ℝ :=
  t * g (2 * π * (j.val : ℝ) / n) / n

noncomputable def ptz (e : ZMod n → ℝ) (x : ZMod n) : ℂ := ((1 + e x : ℝ) : ℂ) * chi x

def idx (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := ((j : ℕ) : ZMod n)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv a := ZMod.natCast_zmod_val a

lemma pt_idx (g : ℝ → ℝ) (t : ℝ) (j : Fin n) : pt g t n j = ptz (EE g t n) (idx n j) := by
  have h1 : (idx n j).val = (j : ℕ) := ZMod.val_natCast_of_lt j.isLt
  have h2 : chi (idx n j) = Complex.exp (((2 * π * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
    have := chi_int (n := n) ((j : ℕ) : ℤ)
    rwa [Int.cast_natCast, Int.cast_natCast] at this
  rw [pt, ptz, EE, h1, h2]

lemma Delta_eq (g : ℝ → ℝ) (t : ℝ) : Delta (pt g t n) = PP (EE g t n) := by
  rw [Delta, PP]
  refine Fintype.prod_equiv (idx n) _ _ fun i => ?_
  refine Finset.prod_bij' (fun j _ => idx n j - idx n i) (fun a _ => (idx n).symm (idx n i + a))
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    rw [Ne, sub_eq_zero]
    exact fun h => (mem_filter.1 hj).2 ((idx n).injective h)
  · intro a ha
    refine mem_filter.2 ⟨mem_univ _, fun h => ne_of_nz ha ?_⟩
    rw [Equiv.symm_apply_eq] at h
    exact left_eq_add.1 h.symm
  · intro j _
    simp
  · intro a _
    simp
  · intro j _
    rw [pt_idx, pt_idx, add_sub_cancel]
    rfl

lemma diam_iff (g : ℝ → ℝ) (t : ℝ) : Fits g t n ↔
    ∀ x a, ‖ptz (EE g t n) x - ptz (EE g t n) (x + a)‖ ≤ 2 := by
  constructor
  · intro h x a
    have := h ((idx n).symm x) ((idx n).symm (x + a))
    rwa [pt_idx, pt_idx, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · intro h i j
    have := h (idx n i) (idx n j - idx n i)
    rwa [add_sub_cancel, ← pt_idx, ← pt_idx] at this

lemma EE_int (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (t : ℝ) (j : ℤ) :
    EE g t n (j : ZMod n) = t * g (2 * π * j / n) / n := by
  have hn := n_pos (n := n)
  have h1 : (((j : ZMod n).val : ℤ) : ℝ) = j - n * (j / (n : ℤ) : ℤ) := by
    rw [ZMod.val_intCast, Int.emod_def]; push_cast; ring
  have h2 : 2 * π * (j : ℝ) / n =
      2 * π * ((j : ZMod n).val : ℝ) / n + ((j / (n : ℤ) : ℤ) : ℝ) * (2 * π) := by
    rw [Int.cast_natCast] at h1
    rw [h1]; field_simp; ring
  rw [EE, h2, hg.int_mul _ _]

lemma EE_anti (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (ha : ∀ x, g (x + π) = -g x)
    (t : ℝ) (m : ℕ) (hnm : n = 2 * m) (i : ZMod n) :
    EE g t n (i + (m : ZMod n)) = -EE g t n i := by
  have hn := n_pos (n := n)
  have h1 : i + (m : ZMod n) = (((i.val : ℤ) + (m : ℤ) : ℤ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have h2 : (n : ℝ) = 2 * m := by exact_mod_cast hnm
  rw [h1, EE_int g hg, EE]
  have h3 : 2 * π * (((i.val : ℤ) + (m : ℤ) : ℤ) : ℝ) / n = 2 * π * (i.val : ℝ) / n + π := by
    have hm0 : (0 : ℝ) < m := by linarith
    push_cast; rw [h2]; field_simp
  rw [h3, ha]; ring

lemma EE_step (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (t : ℝ) (j : ℤ) :
    EE g t n ((j : ZMod n) + 1) - EE g t n (j : ZMod n) =
      t / n * (g (2 * π * (j + 1) / n) - g (2 * π * j / n)) := by
  have h1 : (j : ZMod n) + 1 = ((j + 1 : ℤ) : ZMod n) := by push_cast; rfl
  rw [h1, EE_int g hg, EE_int g hg]
  push_cast; ring

lemma FF_int (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (t : ℝ) (A I : ℤ) :
    FF (EE g t n) (A : ZMod n) (I : ZMod n) = t / n * (g (2 * π * I / n + 2 * π * A / n) +
      g (2 * π * I / n - 2 * π * A / n) - 2 * Real.cos (2 * π * A / n) * g (2 * π * I / n)) := by
  have h1 : (I : ZMod n) + (A : ZMod n) = ((I + A : ℤ) : ZMod n) := by push_cast; rfl
  have h2 : (I : ZMod n) + -(A : ZMod n) = ((I - A : ℤ) : ZMod n) := by push_cast; ring
  rw [FF, h1, h2, EE_int g hg, EE_int g hg, EE_int g hg, chi_int, Complex.exp_ofReal_mul_I_re]
  rw [show 2 * π * ((I + A : ℤ) : ℝ) / n = 2 * π * I / n + 2 * π * A / n by push_cast; ring,
    show 2 * π * ((I - A : ℤ) : ℝ) / n = 2 * π * I / n - 2 * π * A / n by push_cast; ring]
  ring

lemma chi_half (m : ℕ) (hnm : n = 2 * m) : chi (m : ZMod n) = -1 := by
  have hn := n_pos (n := n)
  have h := chi_int (n := n) (m : ℤ)
  have h2 : (n : ℝ) = 2 * m := by exact_mod_cast hnm
  rw [Int.cast_natCast, Int.cast_natCast] at h
  have hm0 : (0 : ℝ) < m := by linarith
  rw [h, show 2 * π * (m : ℝ) / n = π by rw [h2]; field_simp, Complex.exp_pi_mul_I]

lemma nu_half (m : ℕ) (hnm : n = 2 * m) (b : ZMod n) : nu ((m : ZMod n) + b) = 4 - nu b := by
  rw [nu, nu, chi_add, chi_half m hnm]
  have h : (chi b).re * (chi b).re + (chi b).im * (chi b).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, chi_norm]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  linarith

lemma dist_half (e : ZMod n → ℝ) (m : ℕ) (hnm : n = 2 * m) (hm : ∀ i, e (i + (m : ZMod n)) = -e i)
    (x b : ZMod n) : ‖ptz e x - ptz e (x + ((m : ZMod n) + b))‖ ^ 2 =
      (2 + (e x - e (x + b))) ^ 2 - (1 + e x) * (1 - e (x + b)) * nu b := by
  have h1 : e (x + ((m : ZMod n) + b)) = -e (x + b) := by
    rw [← hm]; congr 1; ring
  rw [ptz, ptz, dist_sq, nu_half m hnm, h1]; ring

lemma nu_one_le (hn : 2 ≤ n) : nu (1 : ZMod n) ≤ 40 / n ^ 2 := by
  have hn0 := n_pos (n := n)
  have : Fact (1 < n) := ⟨hn⟩
  rw [nu_eq, ZMod.val_one, Nat.cast_one, mul_one]
  have h1 : 0 ≤ Real.sin (π / n) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n)))
  have h2 : Real.sin (π / n) ≤ π / n := Real.sin_le (by positivity)
  have h3 : Real.sin (π / n) ^ 2 ≤ (π / n) ^ 2 := by gcongr
  have h4 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc 4 * Real.sin (π / n) ^ 2 ≤ 4 * (π / n) ^ 2 := by linarith
    _ = 4 * π ^ 2 / n ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

lemma real_step (N p q v : ℝ) (hN : 36 ≤ N) (hv0 : 0 ≤ v) (hv : v ≤ 40 / N)
    (h : (2 + (p - q)) ^ 2 - (1 + p) * (1 - q) * v ≤ 4) : p - q ≤ 20 / N := by
  by_contra hc
  rw [not_le] at hc
  have hN0 : 0 < N := by linarith
  have h1 : (0 : ℝ) < 20 / N := by positivity
  have h2 : 20 / N ≤ 5 / 9 := by rw [div_le_iff₀ hN0]; linarith
  have h3 : 40 / N = 2 * (20 / N) := by ring
  rw [h3] at hv
  set s := 20 / N with hs
  have h4 : (1 + p) * (1 - q) ≤ (2 + (p - q)) ^ 2 / 4 := by nlinarith [sq_nonneg (p + q)]
  have h5 : (2 + (p - q)) ^ 2 * (1 - v / 4) ≤ 4 := by nlinarith
  have h6 : (2 + s) ^ 2 ≤ (2 + (p - q)) ^ 2 := by nlinarith
  have h7 : (2 + s) ^ 2 * (1 - 2 * s / 4) ≤ 4 := by
    refine le_trans ?_ h5
    refine mul_le_mul h6 (by linarith) (by linarith) (sq_nonneg _)
  have h8 : 0 < s * (2 - s - s ^ 2 / 2) := mul_pos h1 (by nlinarith)
  nlinarith

lemma diam_step (e : ZMod n → ℝ) (m : ℕ) (hnm : n = 2 * m) (hn : 6 ≤ n)
    (hm : ∀ i, e (i + (m : ZMod n)) = -e i)
    (hd : ∀ x a, ‖ptz e x - ptz e (x + a)‖ ≤ 2) (i : ZMod n) :
    |e (i + 1) - e i| ≤ 20 / n ^ 2 := by
  have hN : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hv := nu_one_le (n := n) (by omega)
  have hsq : ∀ x b, (2 + (e x - e (x + b))) ^ 2 - (1 + e x) * (1 - e (x + b)) * nu b ≤ 4 := by
    intro x b
    rw [← dist_half e m hnm hm]
    have := hd x ((m : ZMod n) + b)
    nlinarith [norm_nonneg (ptz e x - ptz e (x + ((m : ZMod n) + b)))]
  have h1 := hsq (i + 1) (-1)
  rw [add_neg_cancel_right, nu_neg] at h1
  have h2 := hsq i 1
  have k1 := real_step _ _ _ _ hN (sq_nonneg _) hv h1
  have k2 := real_step _ _ _ _ hN (sq_nonneg _) hv h2
  rw [abs_le]; constructor <;> linarith

lemma diam_ok (e : ZMod n → ℝ) (m : ℕ) (hnm : n = 2 * m)
    (hm : ∀ i, e (i + (m : ZMod n)) = -e i) (hs : ∀ i, |e (i + 1) - e i| ≤ 1 / n ^ 2)
    (x a : ZMod n) : ‖ptz e x - ptz e (x + a)‖ ≤ 2 := by
  have hn0 := n_pos (n := n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  obtain ⟨b, rfl⟩ : ∃ b, a = (m : ZMod n) + b := ⟨a - m, by ring⟩
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [dist_half e m hnm hm]
  by_cases hb : b = 0
  · subst hb
    rw [add_zero, sub_self, nu, chi_zero]; norm_num
  have hd := step_dd e _ hs b x
  have h1 := dd_ge_one hb
  have h2 := nu_ge b
  have he : ∀ i, |e i| ≤ 1 / 4 := by
    intro i
    refine (e_le e _ hs m hnm hm i).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have a1 := abs_le.1 (he x)
  have a2 := abs_le.1 (he (x + b))
  have h3 : dd b ^ 2 / n ^ 2 ≤ nu b / 16 := by
    rw [le_div_iff₀ (by norm_num)]; refine le_trans (le_of_eq ?_) h2; ring
  have h4 : 1 / (n : ℝ) ^ 2 * dd b ≤ dd b ^ 2 / n ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul]; gcongr; nlinarith
  have h5 : 0 ≤ dd b ^ 2 / (n : ℝ) ^ 2 := by positivity
  have h6 : dd b ≤ n := (min_le_right _ _).trans (by
    have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
    linarith)
  have h7 : (e x - e (x + b)) ^ 2 ≤ dd b ^ 2 / n ^ 2 := by
    have h8 : (e x - e (x + b)) ^ 2 ≤ (1 / (n : ℝ) ^ 2 * dd b) ^ 2 :=
      sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
    refine h8.trans ?_
    rw [mul_pow, div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    gcongr
    nlinarith
  have h9 : (3 / 4) * (3 / 4) ≤ (1 + e x) * (1 - e (x + b)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h10 := (abs_le.1 hd).2
  have h11 := nu_pos hb
  nlinarith

lemma count_small (B : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ a : ZMod n, (if a.val < B then M else 0) ≤ B * M := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : (univ.filter fun a : ZMod n => a.val < B).card ≤ (range B).card :=
    card_le_card_of_injOn ZMod.val (fun a ha => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
      exact mem_coe.2 (mem_range.2 ha)) (fun a _ b _ h => ZMod.val_injective n h)
  rw [card_range] at h
  gcongr

lemma TT_small (e : ZMod n → ℝ) (c q : ℝ) (hs : ∀ i, |e (i + 1) - e i| ≤ c)
    (hq : ∀ i, |e i| ≤ q) (B : ℕ) (hB : 1 ≤ B) :
    TT e ≤ n * (2 * B * (c ^ 2 * n ^ 2 / 16)) + n ^ 2 * (q ^ 2 * n ^ 2 / (4 * B ^ 2)) := by
  have hn := n_pos (n := n)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  set M := c ^ 2 * (n : ℝ) ^ 2 / 16 with hMdef
  set R := q ^ 2 * (n : ℝ) ^ 2 / (4 * B ^ 2) with hRdef
  have hM : 0 ≤ M := by positivity
  have hR : 0 ≤ R := by positivity
  have h1 : ∀ i, ∑ a ∈ nz n, DD e i a ≤ 2 * B * M + n * R := by
    intro i
    have h2 : ∀ a ∈ nz n, DD e i a ≤
        (if a.val < B then M else 0) + (if (-a).val < B then M else 0) + R := by
      intro a ha
      have hD := DD_le e c hs i a ha
      have p1 : 0 ≤ if a.val < B then M else 0 := by split_ifs <;> simp [hM]
      have p2 : 0 ≤ if (-a).val < B then M else 0 := by split_ifs <;> simp [hM]
      by_cases c1 : a.val < B
      · rw [ite_eq_left c1]; linarith
      by_cases c2 : (-a).val < B
      · rw [ite_eq_left c2]; linarith
      have a0 := ne_of_nz ha
      have h3 : (B : ℝ) ≤ dd a := by
        refine le_min (by exact_mod_cast not_lt.1 c1) ?_
        have h4 := not_lt.1 c2
        have : NeZero a := ⟨a0⟩
        rw [ZMod.val_neg_of_ne_zero] at h4
        rw [← Nat.cast_sub a.val_lt.le]; exact_mod_cast h4
      have h5 := nu_ge a
      have h6 : DD e i a ≤ R := by
        rw [DD, div_le_iff₀ (nu_pos a0)]
        have u1 := abs_le.1 (hq i)
        have u2 := abs_le.1 (hq (i + a))
        have u3 : (e i - e (i + a)) ^ 2 ≤ (2 * q) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        refine u3.trans ?_
        calc (2 * q) ^ 2 = R * (16 * (B : ℝ) ^ 2 / n ^ 2) := by rw [hRdef]; field_simp; ring
          _ ≤ R * (16 * dd a ^ 2 / n ^ 2) := by gcongr
          _ ≤ _ := by gcongr
      linarith
    refine (sum_le_sum h2).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans ?_)
    · intro a _ _
      split_ifs <;> linarith
    have h7 : ∑ a : ZMod n, (if (-a).val < B then M else 0) =
        ∑ a : ZMod n, (if a.val < B then M else 0) :=
      Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a : ZMod n => if a.val < B then M else 0)
    rw [sum_add_distrib, sum_add_distrib, h7, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have := count_small (n := n) B M hM
    linarith
  refine (sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans (le_of_eq ?_)
  rw [card_univ, ZMod.card, nsmul_eq_mul]; ring

end transfer

lemma periodic_of_anti (g : ℝ → ℝ) (ha : ∀ x, g (x + π) = -g x) :
    Function.Periodic g (2 * π) := by
  intro x
  rw [show x + 2 * π = x + π + π by ring, ha, ha, neg_neg]

lemma pure_char (g : ℝ → ℝ) (ha : ∀ x, g (x + π) = -g x)
    (h : ∀ x y, g (x + y) + g (x - y) - 2 * Real.cos y * g x = 0) :
    ∃ A B : ℝ, ∀ x, g x = A * Real.cos x + B * Real.sin x := by
  refine ⟨g 0, g (π / 2), fun x => ?_⟩
  have h1 := h 0 x
  have h2 := h (π / 2) (x - π / 2)
  rw [zero_add, zero_sub] at h1
  rw [Real.cos_sub_pi_div_two, show π / 2 + (x - π / 2) = x by ring,
    show π / 2 - (x - π / 2) = -x + π by ring, ha] at h2
  linarith

lemma big_sum (g : ℝ → ℝ) (hc : Continuous g) (hg : Function.Periodic g (2 * π)) (x0 y0 : ℝ)
    (h : g (x0 + y0) + g (x0 - y0) - 2 * Real.cos y0 * g x0 ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → ∃ a : ZMod n, ∀ t : ℝ,
      t ^ 2 * γ / n ≤ ∑ i, FF (EE g t n) a i ^ 2 := by
  let G : ℝ × ℝ → ℝ := fun p => (g (p.1 + p.2) + g (p.1 - p.2) - 2 * Real.cos p.2 * g p.1) ^ 2
  have hG : Continuous G := by fun_prop
  have hG0 : 0 < G (x0, y0) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hG.continuousAt.eventually (lt_mem_nhds (half_lt_self hG0)))
  set γ0 := G (x0, y0) / 2 with hγ0
  have hγ0p : 0 < γ0 := by positivity
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  set b := min (δ / 16) 1 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_right _ _
  have hb2 : b ≤ δ / 16 := min_le_left _ _
  refine ⟨γ0 * b / 2, by positivity, ⌈16 / δ + 2 / b⌉₊ + 1, fun n _ hn => ?_⟩
  have hn0 := n_pos (n := n)
  have hn1 : 16 / δ + 2 / b < n := by
    refine lt_of_le_of_lt (Nat.le_ceil _) ?_
    exact_mod_cast hn
  have hn2 : 8 / n < δ / 2 := by
    have h1 : 16 / δ < n := lt_of_le_of_lt (by linarith [show 0 < 2 / b by positivity]) hn1
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hn0]; linarith
  have hn3 : 2 < n * b := by
    have h1 : 2 / b < n := lt_of_le_of_lt (by linarith [show 0 < 16 / δ by positivity]) hn1
    rwa [div_lt_iff₀ hb0] at h1
  have hfl : ∀ u : ℝ, |2 * π * (⌊u * n / (2 * π)⌋ : ℝ) / n - u| ≤ 8 / n := by
    intro u
    have h1 := Int.floor_le (u * n / (2 * π))
    have h2 := Int.lt_floor_add_one (u * n / (2 * π))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [div_sub' hn0.ne', abs_div, abs_of_pos hn0]
    gcongr
    rw [abs_le]; constructor <;> nlinarith
  set A := ⌊y0 * n / (2 * π)⌋ with hA
  set I := ⌊x0 * n / (2 * π)⌋ with hI
  set M := ⌊(n : ℝ) * b⌋₊ with hM
  have hM1 : (M : ℝ) ≤ n * b := Nat.floor_le (by positivity)
  have hM2 : (n : ℝ) * b < M + 1 := Nat.lt_floor_add_one _
  have hM3 : M ≤ n := by
    have : (M : ℝ) ≤ n := hM1.trans (by nlinarith)
    exact_mod_cast this
  refine ⟨(A : ZMod n), fun t => ?_⟩
  have hterm : ∀ s ∈ range M, t ^ 2 / n ^ 2 * γ0 ≤
      FF (EE g t n) (A : ZMod n) ((I : ZMod n) + (s : ZMod n)) ^ 2 := by
    intro s hs
    have hs1 : (s : ℝ) ≤ n * b := by
      have : (s : ℝ) ≤ M := by exact_mod_cast (mem_range.1 hs).le
      linarith
    have h1 : (I : ZMod n) + (s : ZMod n) = ((I + (s : ℤ) : ℤ) : ZMod n) := by push_cast; rfl
    rw [h1, FF_int g hg]
    have h2 : dist ((2 * π * ((I + (s : ℤ) : ℤ) : ℝ) / n, 2 * π * (A : ℝ) / n) : ℝ × ℝ)
        (x0, y0) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · have h3 : 2 * π * ((I + (s : ℤ) : ℤ) : ℝ) / n - x0 =
            (2 * π * (I : ℝ) / n - x0) + 2 * π * s / n := by push_cast; ring
        have h4 : 2 * π * s / n ≤ δ / 2 := by
          rw [div_le_iff₀ hn0]; nlinarith
        have h5 : 0 ≤ 2 * π * s / n := by positivity
        rw [h3]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_of_nonneg h5]
        have := hfl x0
        linarith
      · have := hfl y0
        linarith
    have h3 := (hball h2).le
    rw [mul_pow, div_pow]
    gcongr
  have hinj : Set.InjOn (fun s : ℕ => (I : ZMod n) + (s : ZMod n)) (range M) := by
    intro s hs r hr hsr
    have h1 := congrArg ZMod.val (add_left_cancel hsr)
    rwa [ZMod.val_natCast_of_lt ((mem_range.1 (mem_coe.1 hs)).trans_le hM3),
      ZMod.val_natCast_of_lt ((mem_range.1 (mem_coe.1 hr)).trans_le hM3)] at h1
  have h1 := sum_le_sum_of_subset_of_nonneg
    (subset_univ ((range M).image fun s : ℕ => (I : ZMod n) + (s : ZMod n)))
    (fun i _ _ => sq_nonneg (FF (EE g t n) (A : ZMod n) i))
  rw [sum_image hinj] at h1
  refine le_trans ?_ ((card_nsmul_le_sum _ _ _ hterm).trans h1)
  rw [card_range, nsmul_eq_mul]
  have h2 : (n : ℝ) * b / 2 ≤ M := by linarith
  calc t ^ 2 * (γ0 * b / 2) / n = (n * b / 2) * (t ^ 2 / n ^ 2 * γ0) := by field_simp
    _ ≤ _ := by gcongr

lemma exp_mul_pow (n : ℕ) (hn : 0 < n) (y : ℝ) :
    Real.exp y * (n : ℝ) ^ n = Real.exp (n * Real.log n + y) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [add_comm, Real.exp_add, Real.exp_nat_mul, Real.exp_log h]

lemma uniform_gain (g : ℝ → ℝ) (ha : ∀ x, g (x + π) = -g x) (K : NNReal)
    (hK : LipschitzWith K g)
    (hp : ¬ ∃ A B : ℝ, ∀ x, g x = A * Real.cos x + B * Real.sin x) :
    ∃ τ : ℝ, 0 < τ ∧ (∀ n : ℕ, 0 < n → Even n → Fits g τ n) ∧
      ∃ c : ℝ, 1 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ s : ℝ, τ ≤ s → Fits g s n →
        c * (n : ℝ) ^ n ≤ Delta (pt g s n) := by
  have hg := periodic_of_anti g ha
  have hpi := Real.pi_pos
  obtain ⟨x0, y0, h0⟩ : ∃ x y, g (x + y) + g (x - y) - 2 * Real.cos y * g x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp (pure_char g ha hcon)
  obtain ⟨γ, hγ, N, hN⟩ := big_sum g hK.continuous hg x0 y0 h0
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  set t : ℝ := 1 / (2 * π * (K + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htK : t * (K * (2 * π)) ≤ 1 := by
    rw [ht, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
  have hstep : ∀ (n : ℕ) [NeZero n] (i : ZMod n),
      |EE g t n (i + 1) - EE g t n i| ≤ 1 / n ^ 2 := by
    intro n _ i
    have hn0 := n_pos (n := n)
    have h1 := EE_step (n := n) g hg t (i.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    have h2 := hK.dist_le_mul (2 * π * (((i.val : ℤ) : ℝ) + 1) / n) (2 * π * ((i.val : ℤ) : ℝ) / n)
    rw [Real.dist_eq, Real.dist_eq, show 2 * π * (((i.val : ℤ) : ℝ) + 1) / n -
      2 * π * ((i.val : ℤ) : ℝ) / n = 2 * π / n by ring,
      abs_of_pos (show 0 < 2 * π / (n : ℝ) by positivity)] at h2
    calc _ ≤ t / n * (K * (2 * π / n)) := by gcongr
      _ = t * (K * (2 * π)) / n ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨t, ht0, ?_, ?_⟩
  · intro n hn he
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨m, hm⟩ := he
    refine (diam_iff g t).2 ?_
    exact diam_ok (EE g t n) m (by omega) (EE_anti g hg ha t m (by omega)) (hstep n)
  set η := t ^ 2 * γ / 128 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨Real.exp (η / 2), Real.one_lt_exp_iff.2 (by positivity), N + ⌈400 / η⌉₊ + 20, ?_⟩
  intro n hn he s hts hfit
  have : NeZero n := ⟨by omega⟩
  have hn0 := n_pos (n := n)
  obtain ⟨m, hm⟩ := he
  have hanti := EE_anti g hg ha s m (show n = 2 * m by omega)
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast (show 20 ≤ n by omega)
  have hnη : 200 / (n : ℝ) ≤ η / 2 := by
    have h1 : 400 / η ≤ n := (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈400 / η⌉₊ ≤ n by omega))
    rw [div_le_iff₀ hη0] at h1
    rw [div_le_iff₀ hn0]; linarith
  obtain ⟨a, haS⟩ := hN n (by omega)
  have h1 := SS_ge (EE g s n) _ hanti (by omega) a
  have hts2 : t ^ 2 ≤ s ^ 2 := by gcongr
  have h2 : η ≤ SS (EE g s n) := by
    refine le_trans ?_ h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (haS s) (by linarith))
    have h7 : η ≤ s ^ 2 * γ / 128 := by rw [hη]; gcongr
    refine h7.trans ?_
    rw [← sub_nonneg]
    have : ((n : ℝ) - 3) / 32 * (s ^ 2 * γ / n) - s ^ 2 * γ / 128 =
      s ^ 2 * γ * (3 * (n - 4)) / (128 * n) := by field_simp; ring
    rw [this]
    have : (0 : ℝ) ≤ n - 4 := by linarith
    positivity
  have hs := diam_step (EE g s n) m (by omega) (by omega) hanti ((diam_iff g s).1 hfit)
  have he := e_le _ _ hs m (by omega) hanti
  rw [show 20 / (n : ℝ) ^ 2 * n / 4 = 5 / n by field_simp; norm_num] at he
  have hρ : 5 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn0]; linarith
  have h3 := log_lower (EE g s n) _ hanti _ _ hρ he (DD_le _ _ hs)
  have h4 := TT_le _ _ hs
  have h6 : (n : ℝ) ^ 2 * (5 / n) ^ 4 +
      (5 / n + (20 / n ^ 2) ^ 2 * n ^ 2 / 16) * TT (EE g s n) ≤ 200 / n := by
    have e1 : (n : ℝ) ^ 2 * ((20 / n ^ 2) ^ 2 * n ^ 2 / 16) = 25 := by field_simp; norm_num
    rw [e1] at h4
    have e2 : (n : ℝ) ^ 2 * (5 / n) ^ 4 = 625 * (1 / n) ^ 2 := by field_simp; norm_num
    have e3 : 5 / (n : ℝ) + (20 / n ^ 2) ^ 2 * n ^ 2 / 16 =
      5 * (1 / n) + 25 * (1 / n) ^ 2 := by field_simp; ring
    rw [e2, e3, show 200 / (n : ℝ) = 200 * (1 / n) by ring]
    have e4 : 0 < 1 / (n : ℝ) := by positivity
    have e5 : 1 / (n : ℝ) ≤ 1 / 20 := by gcongr
    generalize 1 / (n : ℝ) = z at e4 e5
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 5 * z + 25 * z ^ 2 by positivity)]
  have hpos := (log_PP (EE g s n) (fun i => (he i).trans_lt (by linarith)) _ hanti).1
  rw [exp_mul_pow n (by omega), Delta_eq, ← Real.le_log_iff_exp_le hpos]
  linarith

lemma works_of (g : ℝ → ℝ) (ha : ∀ x, g (x + π) = -g x) (K : NNReal) (hK : LipschitzWith K g)
    (hp : ¬ ∃ A B : ℝ, ∀ x, g x = A * Real.cos x + B * Real.sin x) : Works g := by
  obtain ⟨τ, h1, h2, c, h3, N, h4⟩ := uniform_gain g ha K hK hp
  exact ⟨fun _ => τ, fun n hn he => ⟨h1, h2 n hn he⟩, c, h3, max N 1, fun n hn he =>
    h4 n (le_of_max_le_left hn) he τ le_rfl (h2 n (le_of_max_le_right hn) he)⟩

lemma works_core (g : ℝ → ℝ) (ha : ∀ x, g (x + π) = -g x) (h : Works g) :
    ∃ t : ℕ → ℝ, ∃ l : ℝ, 0 < l ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → Even n →
      0 < t n ∧ (∀ i, |EE g (t n) n (i + 1) - EE g (t n) n i| ≤ 20 / n ^ 2) ∧
      l ≤ SS (EE g (t n) n) + 250 / n := by
  obtain ⟨t, hd, c, hc, N, hN⟩ := h
  have hg := periodic_of_anti g ha
  refine ⟨t, Real.log c, Real.log_pos hc, N + 20, fun n _ hn he => ?_⟩
  have hn0 := n_pos (n := n)
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast (show 20 ≤ n by omega)
  obtain ⟨m, hm⟩ := id he
  have hanti := EE_anti g hg ha (t n) m (show n = 2 * m by omega)
  obtain ⟨ht, hd⟩ := hd n (by omega) he
  have hs := diam_step (EE g (t n) n) m (by omega) (by omega) hanti ((diam_iff g (t n)).1 hd)
  refine ⟨ht, hs, ?_⟩
  have e0 : 20 / (n : ℝ) ^ 2 * n / 4 = 5 / n := by field_simp; norm_num
  have he := e_le _ _ hs m (by omega) hanti
  rw [e0] at he
  have hρ : 5 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn0]; linarith
  have h1 := log_upper _ _ hanti _ hρ he
  have h2 := TT_le _ _ hs
  have e1 : (n : ℝ) ^ 2 * ((20 / n ^ 2) ^ 2 * n ^ 2 / 16) = 25 := by field_simp; norm_num
  rw [e1] at h2
  have h3 := hN n (by omega) (id ‹Even n›)
  rw [Delta_eq] at h3
  have hpos := (log_PP _ (fun i => (he i).trans_lt (by linarith)) _ hanti).1
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h4
  have h5 : 2 * (5 / (n : ℝ)) * TT (EE g (t n) n) ≤ 2 * (5 / n) * 25 := by gcongr
  have h6 : 2 * (5 / (n : ℝ)) * 25 = 250 / n := by ring
  linarith

lemma not_pure_of_works (g : ℝ → ℝ) (ha : ∀ x, g (x + π) = -g x) (h : Works g) :
    ¬ ∃ A B : ℝ, ∀ x, g x = A * Real.cos x + B * Real.sin x := by
  rintro ⟨A, B, hAB⟩
  obtain ⟨t, l, hl, N, hN⟩ := works_core g ha h
  set n := 2 * (N + ⌈250 / l⌉₊ + 2) with hn
  have : NeZero n := ⟨by omega⟩
  have hn0 := n_pos (n := n)
  obtain ⟨-, -, h1⟩ := hN n (by omega) ⟨N + ⌈250 / l⌉₊ + 2, by omega⟩
  have h2 : SS (EE g (t n) n) = 0 := by
    refine SS_pure (((t n / n : ℝ) : ℂ) * (A - B * Complex.I)) _ (fun i => ?_) (by omega)
    have h3 := chi_int (n := n) (i.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h3
    rw [EE, hAB, h3]
    generalize 2 * π * (i.val : ℝ) / n = θ
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp
    ring
  rw [h2, zero_add] at h1
  have h3 : 250 / l < n := by
    refine lt_of_le_of_lt (Nat.le_ceil _) ?_
    exact_mod_cast (show ⌈250 / l⌉₊ < n by omega)
  rw [div_lt_iff₀ hl] at h3
  rw [le_div_iff₀ hn0] at h1
  linarith

lemma floor_lim (u : ℝ) : Filter.Tendsto
    (fun k : ℕ => (⌊u * ((2 * (k + 1) : ℕ) : ℝ)⌋ : ℝ) / ((2 * (k + 1) : ℕ) : ℝ))
    Filter.atTop (nhds u) := by
  have hN : Filter.Tendsto (fun k : ℕ => ((2 * (k + 1) : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun k => by
      show k ≤ 2 * (k + 1); omega) Filter.tendsto_id)
  have h1 : Filter.Tendsto (fun k : ℕ => u - ((2 * (k + 1) : ℕ) : ℝ)⁻¹) Filter.atTop (nhds u) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hN)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
  · intro k
    have hk : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (k + 1))
    have := Int.lt_floor_add_one (u * ((2 * (k + 1) : ℕ) : ℝ))
    show u - ((2 * (k + 1) : ℕ) : ℝ)⁻¹ ≤ _
    rw [le_div_iff₀ hk, sub_mul, inv_mul_cancel₀ hk.ne']
    linarith
  · intro k
    have hk : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (k + 1))
    show _ ≤ u
    rw [div_le_iff₀ hk]
    exact Int.floor_le _

lemma lip_of_grid (g : ℝ → ℝ) (hc : Continuous g) (M : ℝ) (hM : 0 ≤ M) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → 0 < n → Even n → ∀ j : ℤ,
      |g (2 * π * (j + 1) / n) - g (2 * π * j / n)| ≤ M / n) : ∃ K, LipschitzWith K g := by
  have hpi := Real.pi_pos
  have hnat : ∀ n : ℕ, N ≤ n → 0 < n → Even n → ∀ (k : ℕ) (j : ℤ),
      |g (2 * π * (j + k) / n) - g (2 * π * j / n)| ≤ M / n * k := by
    intro n h1 h2 h3 k j
    induction k with
    | zero => simp
    | succ k ih =>
      have h4 := h n h1 h2 h3 (j + k)
      have h5 := abs_add_le (g (2 * π * ((j + k : ℤ) + 1) / n) - g (2 * π * (j + k : ℤ) / n))
        (g (2 * π * (j + k : ℤ) / n) - g (2 * π * j / n))
      rw [sub_add_sub_cancel] at h5
      push_cast at h4 h5 ⊢
      rw [← add_assoc]
      linarith
  have key : ∀ x y : ℝ, x ≤ y → |g (2 * π * y) - g (2 * π * x)| ≤ M * (y - x) := by
    intro x y hxy
    have h1 := ((hc.tendsto _).comp ((floor_lim y).const_mul (2 * π))).sub
      ((hc.tendsto _).comp ((floor_lim x).const_mul (2 * π)))
    have h2 := ((floor_lim y).sub (floor_lim x)).const_mul M
    refine le_of_tendsto_of_tendsto h1.abs h2 ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    simp only [Function.comp]
    have hk0 : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (k + 1))
    have hle : ⌊x * ((2 * (k + 1) : ℕ) : ℝ)⌋ ≤ ⌊y * ((2 * (k + 1) : ℕ) : ℝ)⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_right hxy hk0.le)
    have h3 := hnat (2 * (k + 1)) (by omega) (by omega) (even_two_mul _)
      (⌊y * ((2 * (k + 1) : ℕ) : ℝ)⌋ - ⌊x * ((2 * (k + 1) : ℕ) : ℝ)⌋).toNat
      ⌊x * ((2 * (k + 1) : ℕ) : ℝ)⌋
    have h4 : (((⌊y * ((2 * (k + 1) : ℕ) : ℝ)⌋ - ⌊x * ((2 * (k + 1) : ℕ) : ℝ)⌋).toNat : ℕ) : ℝ) =
        (⌊y * ((2 * (k + 1) : ℕ) : ℝ)⌋ : ℝ) - ⌊x * ((2 * (k + 1) : ℕ) : ℝ)⌋ := by
      have := Int.toNat_of_nonneg (sub_nonneg.2 hle)
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    rw [h4, add_sub_cancel] at h3
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine h3.trans (le_of_eq ?_)
    ring
  have hK : 0 ≤ M / (2 * π) := by positivity
  refine ⟨Real.toNNReal (M / (2 * π)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
  have hx : ∀ z : ℝ, 2 * π * (z / (2 * π)) = z := fun z => by field_simp
  rcases le_total x y with hxy | hxy
  · have h1 := key (x / (2 * π)) (y / (2 * π)) (by gcongr)
    rw [hx, hx] at h1
    rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)]
    refine h1.trans (le_of_eq ?_); ring
  · have h1 := key (y / (2 * π)) (x / (2 * π)) (by gcongr)
    rw [hx, hx] at h1
    rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    refine h1.trans (le_of_eq ?_); ring

lemma bounded_of (g : ℝ → ℝ) (hc : Continuous g) (hg : Function.Periodic g (2 * π)) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ x, |g x| ≤ S := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hg.exists_mem_Ico₀ (by positivity) x
  rw [hxy]
  exact (hC y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

lemma lip_of_works (g : ℝ → ℝ) (hc : Continuous g) (ha : ∀ x, g (x + π) = -g x) (h : Works g) :
    ∃ K, LipschitzWith K g := by
  have hg := periodic_of_anti g ha
  obtain ⟨S, hS1, hS⟩ := bounded_of g hc hg
  obtain ⟨t, l, hl, N, hN⟩ := works_core g ha h
  have hS0 : 0 < S := by linarith
  set b := l / 100 with hb
  have hb0 : 0 < b := by positivity
  set τ := Real.sqrt l * b / S with hτ
  have hτ0 : 0 < τ := by positivity
  refine lip_of_grid g hc (20 / τ) (by positivity) (N + ⌈1100 / l⌉₊) fun n hn hn1 he j => ?_
  have : NeZero n := ⟨hn1.ne'⟩
  have hn0 := n_pos (n := n)
  obtain ⟨ht, hs, hl2⟩ := hN n (by omega) he
  have hnl : 1100 / l ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈1100 / l⌉₊ ≤ n by omega))
  rw [div_le_iff₀ hl] at hnl
  have hq : ∀ i, |EE g (t n) n i| ≤ t n * S / n := by
    intro i
    rw [EE, abs_div, abs_mul, abs_of_pos ht, abs_of_pos hn0]
    gcongr
    exact hS _
  have hB1 : 1 ≤ ⌈n * b⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hB2 : n * b ≤ (⌈n * b⌉₊ : ℝ) := Nat.le_ceil _
  have hB3 : (⌈n * b⌉₊ : ℝ) < n * b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT := TT_small _ _ _ hs hq _ hB1
  set B : ℝ := (⌈n * b⌉₊ : ℝ) with hB
  have hsum : 0 ≤ ∑ i, EE g (t n) n i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hn2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hSS : SS (EE g (t n) n) ≤ TT (EE g (t n) n) / 2 := by
    rw [SS]
    have : 0 ≤ ((n : ℝ) - 1) / 2 * ∑ i, EE g (t n) n i ^ 2 := mul_nonneg (by linarith) hsum
    linarith
  have e1 : n * (2 * B * ((20 / (n : ℝ) ^ 2) ^ 2 * n ^ 2 / 16)) = 50 * B / n := by
    field_simp; ring
  have e2 : 50 * B / n ≤ 50 * b + 50 / n := by
    rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']; linarith
  have e3 : (n : ℝ) ^ 2 * ((t n * S / n) ^ 2 * n ^ 2 / (4 * B ^ 2)) ≤
      (t n * S) ^ 2 / (4 * b ^ 2) := by
    calc _ ≤ (n : ℝ) ^ 2 * ((t n * S / n) ^ 2 * n ^ 2 / (4 * (n * b) ^ 2)) := by gcongr
      _ = _ := by field_simp
  rw [e1] at hT
  have e4 : 275 / (n : ℝ) ≤ l / 4 := by rw [div_le_iff₀ hn0]; linarith
  have e5 : 250 / (n : ℝ) + 50 / n / 2 = 275 / n := by ring
  have e6 : l / 2 ≤ (t n * S) ^ 2 / (4 * b ^ 2) / 2 := by linarith
  have e7 : τ ≤ t n := by
    rw [hτ, div_le_iff₀ hS0]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hl.le]
    rw [div_div, le_div_iff₀ (by positivity)] at e6
    nlinarith [mul_pos hl (pow_pos hb0 2)]
  have h1 := hs (j : ZMod n)
  rw [EE_step g hg, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hn0] at h1
  rw [div_div, le_div_iff₀ (by positivity)]
  have h2 : 20 / (n : ℝ) ^ 2 * n = 20 / n := by field_simp
  rw [h2, le_div_iff₀ hn0] at h1
  refine le_trans ?_ h1
  rw [mul_comm τ, ← mul_assoc, mul_comm (t n * _), mul_comm |_|]
  have h3 := mul_le_mul_of_nonneg_left e7
    (mul_nonneg hn0.le (abs_nonneg (g (2 * π * (j + 1) / n) - g (2 * π * j / n))))
  linarith

lemma example_works : Works (fun x => Real.cos x + Real.cos (5 * x) / 10) := by
  refine works_of _ (fun x => ?_) (1 + 1) ?_ ?_
  · show Real.cos (x + π) + Real.cos (5 * (x + π)) / 10 = _
    rw [show 5 * (x + π) = 5 * x + π + (2 : ℕ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_add_pi]
    ring
  · refine LipschitzWith.add Real.lipschitzWith_cos (LipschitzWith.of_dist_le_mul fun x y => ?_)
    have h := Real.lipschitzWith_cos.dist_le_mul (5 * x) (5 * y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    simp only [NNReal.coe_one, one_mul] at h ⊢
    have := abs_nonneg (x - y)
    linarith
  · rintro ⟨A, B, h⟩
    have h1 := h 0
    have h2 := h (π / 2)
    have h3 := h (π / 4)
    rw [show 5 * (π / 2) = π / 2 + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at h2
    rw [show 5 * (π / 4) = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h3
    simp only [mul_zero, Real.cos_zero, Real.sin_zero] at h1
    have h4 : 0 < Real.sqrt 2 := by positivity
    have h5 : A = 11 / 10 := by linarith
    have h6 : B = 0 := by linarith
    rw [h5, h6] at h3
    linarith

theorem radial_interpolations :
    (∀ g : ℝ → ℝ, Continuous g → (∀ x, g (x + π) = -g x) →
      (Works g ↔ (∃ K, LipschitzWith K g) ∧
        ¬ ∃ A B : ℝ, ∀ x, g x = A * Real.cos x + B * Real.sin x) ∧
      (Works g → ∃ τ : ℝ, 0 < τ ∧ (∀ n : ℕ, 0 < n → Even n → Fits g τ n) ∧
        ∃ c : ℝ, 1 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ s : ℝ, τ ≤ s → Fits g s n →
          c * (n : ℝ) ^ n ≤ Delta (pt g s n))) ∧
    Works (fun x => Real.cos x + Real.cos (5 * x) / 10) ∧ ¬ Works Real.cos := by
  refine ⟨fun g hc ha => ⟨⟨fun h => ⟨lip_of_works g hc ha h, not_pure_of_works g ha h⟩, ?_⟩, ?_⟩,
    example_works, fun h => not_pure_of_works _ Real.cos_add_pi h ⟨1, 0, fun x => by ring⟩⟩
  · rintro ⟨⟨K, hK⟩, hp⟩
    exact works_of g ha K hK hp
  · intro h
    obtain ⟨K, hK⟩ := lip_of_works g hc ha h
    exact uniform_gain g ha K hK (not_pure_of_works g ha h)

end Erdos1045.RadialInterpolations
