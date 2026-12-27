import Mathlib

open Finset Polynomial

namespace Erdos119.MostIndices

noncomputable def p (z : ℕ → ℂ) (n : ℕ) : ℂ → ℂ :=
  fun w => ∏ i ∈ range n, (w - z i)

noncomputable def M (z : ℕ → ℂ) (n : ℕ) : ℝ :=
  sSup {(‖p z n w‖) | (w : ℂ) (_ : ‖w‖ = 1)}

noncomputable def pol (z : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ range n, (X - C (z i))

noncomputable def sq (f : ℂ[X]) : ℝ :=
  ∑ i ∈ f.support, ‖f.coeff i‖ ^ 2

theorem eval_pol (z : ℕ → ℂ) (n : ℕ) (w : ℂ) : (pol z n).eval w = p z n w := by
  simp [pol, p, eval_prod]

theorem norm_p_le {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖p z n w‖ ≤ M z n := by
  refine le_csSup ⟨2 ^ n, ?_⟩ ⟨w, hw, rfl⟩
  rintro x ⟨v, hv, rfl⟩
  unfold p
  rw [norm_prod]
  calc ∏ i ∈ range n, ‖v - z i‖ ≤ ∏ _i ∈ range n, (2 : ℝ) := by
        refine prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
        refine (norm_sub_le _ _).trans ?_
        rw [hv, hz i]
        norm_num
    _ = 2 ^ n := by simp

theorem M_zero (z : ℕ → ℂ) : M z 0 = 1 := by
  have h : {(‖p z 0 w‖) | (w : ℂ) (_ : ‖w‖ = 1)} = {(1 : ℝ)} := by
    ext x
    constructor
    · rintro ⟨w, _, rfl⟩
      simp [p]
    · rintro rfl
      exact ⟨1, by simp, by simp [p]⟩
  unfold M
  rw [h, csSup_singleton]

theorem pol_monic (z : ℕ → ℂ) (n : ℕ) : (pol z n).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i)

theorem pol_natDegree (z : ℕ → ℂ) (n : ℕ) : (pol z n).natDegree = n := by
  unfold pol
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i)]
  simp

theorem pol_dvd (z : ℕ → ℂ) {m n : ℕ} (h : m ≤ n) : pol z m ∣ pol z n :=
  prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 h)

theorem hadamard {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2 := by
  set f : Fin m → EuclideanSpace ℂ (Fin m) := fun j => WithLp.toLp 2 (fun i => A i j) with hf
  set e := EuclideanSpace.basisFun (Fin m) ℂ with he
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ)
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m)) f with hb
  have h1 : b.toBasis.toMatrix e * e.toBasis.toMatrix f = b.toBasis.toMatrix f := by
    have := Module.Basis.toMatrix_mul_toMatrix b.toBasis e.toBasis f
    simpa using this
  have h2 : e.toBasis.toMatrix f = A := by
    ext i j
    simp [Module.Basis.toMatrix_apply, he, hf]
  have h3 : ‖(b.toBasis.toMatrix e).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary
      (Matrix.det_of_mem_unitary (b.toMatrix_orthonormalBasis_mem_unitary e))
  have h4 : ‖A.det‖ = ‖b.toBasis.det f‖ := by
    rw [Module.Basis.det_apply, ← h1, Matrix.det_mul, norm_mul, h3, one_mul, h2]
  rw [h4, hb, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod, ← prod_pow]
  refine prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
  have h5 := norm_inner_le_norm (𝕜 := ℂ)
    (InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ)
      (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m)) f j) (f j)
  rw [OrthonormalBasis.norm_eq_one, one_mul] at h5
  calc _ ≤ ‖f j‖ ^ 2 := by gcongr
    _ = ∑ i, ‖A i j‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, hf]

theorem sq_mul_le (f g : ℂ[X]) {T : ℝ} (hf : ∀ w : ℂ, ‖w‖ = 1 → ‖f.eval w‖ ≤ T) :
    sq (f * g) ≤ T ^ 2 * sq g := by
  have hc : ∀ q : ℂ[X], CircleIntegrable (fun w => ‖q.eval w‖ ^ 2) 0 1 := fun q =>
    ((q.continuous.norm).pow 2).continuousOn.circleIntegrable zero_le_one
  have hc' : CircleIntegrable (fun w => T ^ 2 * ‖g.eval w‖ ^ 2) 0 1 :=
    (((g.continuous.norm).pow 2).const_mul _).continuousOn.circleIntegrable zero_le_one
  unfold sq
  rw [sum_sq_norm_coeff_eq_circleAverage, sum_sq_norm_coeff_eq_circleAverage]
  calc Real.circleAverage (fun w => ‖(f * g).eval w‖ ^ 2) 0 1
      ≤ Real.circleAverage (fun w => T ^ 2 * ‖g.eval w‖ ^ 2) 0 1 := by
        refine Real.circleAverage_mono (hc _) hc' fun w hw => ?_
        have hw' : ‖w‖ = 1 := by simpa using hw
        have h := hf w hw'
        rw [eval_mul, norm_mul, mul_pow]
        gcongr
    _ = T ^ 2 * Real.circleAverage (fun w => ‖g.eval w‖ ^ 2) 0 1 := by
        simpa [smul_eq_mul] using
          Real.circleAverage_fun_smul (a := T ^ 2) (f := fun w : ℂ => ‖g.eval w‖ ^ 2)
            (c := (0 : ℂ)) (R := 1)

theorem sq_eq (f : ℂ[X]) {m : ℕ} (h : f.natDegree < m) :
    sq f = ∑ i ∈ range m, ‖f.coeff i‖ ^ 2 := by
  refine sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · exact mem_range.2 ((le_natDegree_of_mem_supp i hi).trans_lt h)
  · simp [notMem_support_iff.1 hi]

theorem column_le (f : ℂ[X]) (a m : ℕ) :
    ∑ i : Fin m, ‖f.coeff (a + i)‖ ^ 2 ≤ sq f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖f.coeff (a + i)‖ ^ 2) m,
    sq_eq f (m := a + m + (f.natDegree + 1)) (by omega), add_assoc, sum_range_add, sum_range_add]
  have h1 : 0 ≤ ∑ i ∈ range a, ‖f.coeff i‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ i ∈ range (f.natDegree + 1), ‖f.coeff (a + (m + i))‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  linarith

theorem good_column {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) {T : ℝ} {n K : ℕ} (hn : n ≤ K)
    (hT : M z n ≤ T) :
    ∃ b : ℂ[X], pol z (n + 1) ∣ b - pol z n ∧ b.natDegree ≤ K ∧
      sq b ≤ T ^ 2 / ((K - n + 1 : ℕ) : ℝ) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hL : n + L - n + 1 = L + 1 := by omega
  rw [hL]
  have hzn : z n ≠ 0 := by
    intro h
    have := hz n
    simp [h] at this
  have hL0 : ((L : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero L
  set q : ℂ[X] := ∑ j ∈ range (L + 1), monomial j (((L : ℂ) + 1)⁻¹ * (z n)⁻¹ ^ j) with hq
  have hco : ∀ i, q.coeff i = if i < L + 1 then ((L : ℂ) + 1)⁻¹ * (z n)⁻¹ ^ i else 0 := by
    intro i
    simp [hq, finsetSum_coeff, coeff_monomial]
  have hdeg : q.natDegree ≤ L := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [hco, ite_eq_right (by omega)]
  have hev : q.eval (z n) = 1 := by
    have : ∀ j ∈ range (L + 1),
        (monomial j (((L : ℂ) + 1)⁻¹ * (z n)⁻¹ ^ j)).eval (z n) = ((L : ℂ) + 1)⁻¹ := by
      intro j _
      rw [eval_monomial, mul_assoc, ← mul_pow, inv_mul_cancel₀ hzn, one_pow, mul_one]
    rw [hq, eval_finsetSum, sum_congr rfl this]
    simp [hL0]
  have hsq : sq q = 1 / ((L + 1 : ℕ) : ℝ) := by
    rw [sq_eq q (m := L + 1) (by omega)]
    have : ∀ i ∈ range (L + 1), ‖q.coeff i‖ ^ 2 = (((L : ℝ) + 1)⁻¹) ^ 2 := by
      intro i hi
      rw [hco, ite_eq_left (mem_range.1 hi), norm_mul, norm_pow, norm_inv, norm_inv, hz n]
      have : ‖(L : ℂ) + 1‖ = (L : ℝ) + 1 := by
        rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
      rw [this]
      simp
    rw [sum_congr rfl this]
    have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  refine ⟨pol z n * q, ?_, ?_, ?_⟩
  · have h1 : X - C (z n) ∣ q - 1 := by
      rw [dvd_iff_isRoot]
      simp [hev]
    have h2 : pol z (n + 1) = pol z n * (X - C (z n)) := by
      simp [pol, prod_range_succ]
    rw [h2, show pol z n * q - pol z n = pol z n * (q - 1) by ring]
    exact mul_dvd_mul_left _ h1
  · refine natDegree_mul_le.trans ?_
    rw [pol_natDegree]
    omega
  · refine (sq_mul_le (pol z n) q (T := T) fun w hw => ?_).trans (le_of_eq ?_)
    · rw [eval_pol]
      exact (norm_p_le hz n hw).trans hT
    · rw [hsq]
      ring

theorem bad_column {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    ∃ c : ℂ[X], c.Monic ∧ c.natDegree = n ∧ (∀ m < n, M z m ≤ T → pol z (m + 1) ∣ c) ∧
      sq c ≤ 4 * T ^ 2 := by
  classical
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, monic_one, natDegree_one, fun m hm => absurd hm (by omega), ?_⟩
    rw [sq_eq 1 (m := 1) (by simp)]
    simp
    linarith
  · set g := Nat.findGreatest (fun m => M z m ≤ T) (n - 1) with hg
    have hg1 : M z g ≤ T :=
      Nat.findGreatest_spec (P := fun m => M z m ≤ T) (Nat.zero_le (n - 1)) (by rw [M_zero]; exact hT)
    have hg2 : g ≤ n - 1 := Nat.findGreatest_le _
    obtain ⟨d, hd⟩ : ∃ d, n = g + (d + 1) := ⟨n - g - 1, by omega⟩
    have hm : (X ^ (d + 1) - C (z g ^ (d + 1)) : ℂ[X]).Monic :=
      monic_X_pow_sub_C _ (Nat.succ_ne_zero d)
    have hdg : (X ^ (d + 1) - C (z g ^ (d + 1)) : ℂ[X]).natDegree = d + 1 :=
      natDegree_X_pow_sub_C
    refine ⟨pol z g * (X ^ (d + 1) - C (z g ^ (d + 1))), (pol_monic z g).mul hm, ?_, ?_, ?_⟩
    · rw [(pol_monic z g).natDegree_mul hm, pol_natDegree, hdg, hd]
    · intro m hmn hmT
      have hmg : m ≤ g := Nat.le_findGreatest (by omega) hmT
      refine (pol_dvd z (Nat.succ_le_succ hmg)).trans ?_
      have h2 : pol z (g + 1) = pol z g * (X - C (z g)) := by
        simp [pol, prod_range_succ]
      rw [Nat.succ_eq_add_one, h2, C_pow]
      exact mul_dvd_mul_left _ (sub_dvd_pow_sub_pow _ _ _)
    · refine (sq_mul_le (pol z g) _ (T := T) fun w hw => ?_).trans ?_
      · rw [eval_pol]
        exact (norm_p_le hz g hw).trans hg1
      · have h3 : sq (X ^ (d + 1) - C (z g ^ (d + 1)) : ℂ[X]) = 2 := by
          rw [sq_eq _ (m := d + 2) (by rw [hdg]; omega), sum_range_succ, sum_range_succ']
          have h4 : ∀ i ∈ range d,
              ‖(X ^ (d + 1) - C (z g ^ (d + 1)) : ℂ[X]).coeff (i + 1)‖ ^ 2 = 0 := by
            intro i hi
            have : i ≠ d := (mem_range.1 hi).ne
            rw [coeff_sub, coeff_X_pow, coeff_C]
            simp [this]
          rw [sum_congr rfl h4]
          rw [coeff_sub, coeff_X_pow, coeff_C, coeff_sub, coeff_X_pow, coeff_C]
          simp [hz g]
          norm_num
        rw [h3]
        nlinarith

theorem span_later (c : ℕ → ℂ[X]) (D : ℂ[X]) (n : ℕ) (hD : D.natDegree = n + 1)
    (h1 : ∀ m, (c m).Monic) (h2 : ∀ m, (c m).natDegree = m) (h3 : ∀ m, n < m → D ∣ c m) :
    ∀ (k : ℕ) (q : ℂ[X]), D ∣ q → q.natDegree ≤ n + k →
      ∃ u : ℕ → ℂ, q = ∑ m ∈ Ico (n + 1) (n + k + 1), C (u m) * c m := by
  intro k
  induction k with
  | zero =>
    intro q hq hk
    have : q = 0 := by
      by_contra h
      have := natDegree_le_of_dvd hq h
      omega
    exact ⟨0, by simp [this]⟩
  | succ k ih =>
    intro q hq hk
    set t := n + (k + 1) with ht
    have hdvd : D ∣ q - C (q.coeff t) * c t :=
      dvd_sub hq ((h3 t (by omega)).mul_left _)
    have hle : (q - C (q.coeff t) * c t).natDegree ≤ n + k := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
      rcases Nat.lt_or_ge t i with h | h
      · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (p := c t) (by rw [h2]; exact h)]
        simp
      · have hit : i = t := by omega
        have hl : (c t).coeff t = 1 := by
          have := (h1 t).coeff_natDegree
          rwa [h2 t] at this
        rw [hit, coeff_sub, coeff_C_mul, hl]
        ring
    obtain ⟨u, hu⟩ := ih _ hdvd hle
    refine ⟨fun m => if m = t then q.coeff t else u m, ?_⟩
    rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by ring, sum_Ico_succ_top (by omega)]
    have h5 : ∀ m ∈ Ico (n + 1) (n + k + 1),
        C (if m = t then q.coeff t else u m) * c m = C (u m) * c m := by
      intro m hm
      rw [ite_eq_right (by have := mem_Ico.1 hm; omega)]
    rw [sum_congr rfl h5, ← hu, show n + k + 1 = t by omega]
    simp

theorem det_eq_one (c b : ℕ → ℂ[X]) (a h : ℕ) (h1 : ∀ m, (c m).Monic)
    (h2 : ∀ m, (c m).natDegree = m)
    (h3 : ∀ n ∈ Ico a (a + h + 1), ∃ u : ℕ → ℂ,
      b n = c n + ∑ m ∈ Ico (n + 1) (a + h + 1), C (u m) * c m) :
    (Matrix.of fun i j : Fin (h + 1) => (b (a + j)).coeff (a + i)).det = 1 := by
  choose! u hu using h3
  set A : Matrix (Fin (h + 1)) (Fin (h + 1)) ℂ := Matrix.of fun i j => (c (a + j)).coeff (a + i)
    with hA
  set U : Matrix (Fin (h + 1)) (Fin (h + 1)) ℂ := Matrix.of fun i j =>
    if (i : ℕ) < j then 0 else if (i : ℕ) = j then 1 else u (a + j) (a + i) with hU
  have hAU : (Matrix.of fun i j : Fin (h + 1) => (b (a + j)).coeff (a + i)) = A * U := by
    ext i j
    have hj := j.2
    have hsplit : ∑ k : Fin (h + 1), A i k * U k j
        = ∑ k ∈ range (h + 1), (c (a + k)).coeff (a + i) *
          (if k < j then 0 else if k = j then 1 else u (a + j) (a + k)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (c (a + k)).coeff (a + i) *
          (if k < j then 0 else if k = j then 1 else u (a + j) (a + k)))]
      exact sum_congr rfl fun k _ => rfl
    rw [Matrix.mul_apply, hsplit, Matrix.of_apply, hu (a + j) (mem_Ico.2 ⟨by omega, by omega⟩),
      range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (j : ℕ)) (by omega : (j : ℕ) ≤ h + 1),
      sum_eq_sum_Ico_succ_bot hj, coeff_add, finsetSum_coeff]
    have hz1 : ∑ k ∈ Ico 0 (j : ℕ), (c (a + k)).coeff (a + i) *
          (if k < j then 0 else if k = j then 1 else u (a + j) (a + k)) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_left (mem_Ico.1 hk).2, mul_zero]
    have hz2 : ∑ k ∈ Ico ((j : ℕ) + 1) (h + 1), (c (a + k)).coeff (a + i) *
          (if k < j then 0 else if k = j then 1 else u (a + j) (a + k))
        = ∑ m ∈ Ico (a + j + 1) (a + h + 1), (C (u (a + j) m) * c m).coeff (a + i) := by
      rw [show a + (j : ℕ) + 1 = (j + 1) + a by ring, show a + h + 1 = (h + 1) + a by ring,
        ← sum_Ico_add' (fun m => (C (u (a + j) m) * c m).coeff (a + i)) _ _ a]
      refine sum_congr rfl fun k hk => ?_
      have hk1 := (mem_Ico.1 hk).1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), coeff_C_mul, add_comm k a, mul_comm]
    rw [hz1, hz2]
    simp
  have hdA : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine prod_eq_one fun i _ => ?_
      have := (h1 (a + i)).coeff_natDegree
      rw [h2] at this
      simpa [hA] using this
    · intro i j hij
      have hij' : (j : ℕ) < i := hij
      simp only [hA, Matrix.of_apply]
      exact coeff_eq_zero_of_natDegree_lt (by rw [h2]; omega)
  have hdU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine prod_eq_one fun i _ => ?_
      simp [hU]
    · intro i j hij
      have hij' : i < j := hij
      simp [hU, hij']
  rw [hAU, Matrix.det_mul, hdA, hdU, one_mul]

theorem factorial_le_prod (S : Finset ℕ) (h : ∀ s ∈ S, 2 ≤ s) : (#S + 1).factorial ≤ ∏ s ∈ S, s := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hm ih =>
    have hmS : m ∉ S := fun hh => lt_irrefl m (hm m hh)
    have hsub : S ⊆ Ico 2 m := fun s hs =>
      mem_Ico.2 ⟨h s (mem_insert_of_mem hs), hm s hs⟩
    have hc := card_le_card hsub
    have h2 := h m (mem_insert_self m S)
    rw [Nat.card_Ico] at hc
    rw [card_insert_of_notMem hmS, prod_insert hmS, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih fun s hs => h s (mem_insert_of_mem hs))

theorem few_small {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a h : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (((#{n ∈ Ico a (a + h) | M z n ≤ T} + 1).factorial : ℕ) : ℝ) ≤
      T ^ (2 * (h + 1)) * 4 ^ (h + 1 - #{n ∈ Ico a (a + h) | M z n ≤ T}) := by
  classical
  set S := {n ∈ Ico a (a + h) | M z n ≤ T} with hS
  have hmem : ∀ n, n ∈ S ↔ (a ≤ n ∧ n < a + h) ∧ M z n ≤ T := fun n => by
    rw [hS, mem_filter, mem_Ico]
  have hTpos : 0 < T := by linarith
  have hbad := fun n => bad_column hz hT n
  choose c0 hc1 hc2 hc3 hc4 using hbad
  have hgood : ∀ n ∈ S, ∃ b : ℂ[X], pol z (n + 1) ∣ b - pol z n ∧ b.natDegree ≤ a + h ∧
      sq b ≤ T ^ 2 / ((a + h - n + 1 : ℕ) : ℝ) := fun n hn =>
    good_column hz ((hmem n).1 hn).1.2.le ((hmem n).1 hn).2
  choose! b0 hb1 hb2 hb3 using hgood
  set c : ℕ → ℂ[X] := fun n => if n ∈ S then pol z n else c0 n with hc
  set b : ℕ → ℂ[X] := fun n => if n ∈ S then b0 n else c0 n with hb
  have h1 : ∀ m, (c m).Monic := fun m => by
    by_cases hm : m ∈ S
    · simpa [hc, hm] using pol_monic z m
    · simpa [hc, hm] using hc1 m
  have h2 : ∀ m, (c m).natDegree = m := fun m => by
    by_cases hm : m ∈ S
    · simpa [hc, hm] using pol_natDegree z m
    · simpa [hc, hm] using hc2 m
  have h3 : ∀ n ∈ S, ∀ m, n < m → pol z (n + 1) ∣ c m := fun n hn m hnm => by
    by_cases hm : m ∈ S
    · simpa [hc, hm] using pol_dvd z hnm
    · simpa [hc, hm] using hc3 m n hnm ((hmem n).1 hn).2
  have h4 : ∀ n ∈ Ico a (a + h + 1), ∃ u : ℕ → ℂ,
      b n = c n + ∑ m ∈ Ico (n + 1) (a + h + 1), C (u m) * c m := by
    intro n hn
    by_cases hnS : n ∈ S
    · have hn2 := ((hmem n).1 hnS).1.2
      have hdeg : (b0 n - pol z n).natDegree ≤ n + (a + h - n) := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · have := hb2 n hnS
          omega
        · rw [pol_natDegree]
          omega
      obtain ⟨u, hu⟩ := span_later c (pol z (n + 1)) n (pol_natDegree z _) h1 h2 (h3 n hnS)
        (a + h - n) _ (hb1 n hnS) hdeg
      refine ⟨u, ?_⟩
      rw [show n + (a + h - n) + 1 = a + h + 1 by omega] at hu
      rw [← hu]
      simp [hb, hc, hnS]
    · exact ⟨0, by simp [hb, hc, hnS]⟩
  have hdet := det_eq_one c b a h h1 h2 h4
  have hH := hadamard (Matrix.of fun i j : Fin (h + 1) => (b (a + j)).coeff (a + i))
  rw [hdet, norm_one, one_pow] at hH
  set β : ℕ → ℝ := fun n =>
    if n ∈ S then T ^ 2 / ((a + h - n + 1 : ℕ) : ℝ) else 4 * T ^ 2 with hβ
  have hbβ : ∀ n, sq (b n) ≤ β n := fun n => by
    by_cases hn : n ∈ S
    · simpa only [hb, hβ, hn, ite_true] using hb3 n hn
    · simpa only [hb, hβ, hn, ite_false] using hc4 n
  have h5 : 1 ≤ ∏ n ∈ Ico a (a + h + 1), β n := by
    refine hH.trans ?_
    rw [prod_Ico_eq_prod_range, show a + h + 1 - a = h + 1 by omega,
      ← Fin.prod_univ_eq_prod_range (fun k => β (a + k))]
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => by positivity) fun j _ => ?_
    exact (column_le (b (a + j)) a (h + 1)).trans (hbβ _)
  have hSsub : S ⊆ Ico a (a + h + 1) := fun n hn => by
    have := (hmem n).1 hn
    exact mem_Ico.2 ⟨this.1.1, by omega⟩
  have hcard : #(Ico a (a + h + 1) \ S) = h + 1 - #S := by
    rw [card_sdiff_of_subset hSsub, Nat.card_Ico]
    congr 1
    omega
  have hle : #S ≤ h + 1 := by
    have := card_le_card hSsub
    rw [Nat.card_Ico] at this
    omega
  set Q : ℝ := ∏ n ∈ S, ((a + h - n + 1 : ℕ) : ℝ) with hQ
  have hQpos : 0 < Q := prod_pos fun n _ => by positivity
  have h6 : ∏ n ∈ Ico a (a + h + 1), β n = (4 * T ^ 2) ^ (h + 1 - #S) * ((T ^ 2) ^ #S / Q) := by
    rw [← prod_sdiff hSsub]
    congr 1
    · rw [← hcard, ← prod_const]
      exact prod_congr rfl fun n hn => by simp [hβ, (mem_sdiff.1 hn).2]
    · rw [hQ, ← prod_const, ← prod_div_distrib]
      exact prod_congr rfl fun n hn => by simp only [hβ, hn, ite_true]
  have h7 : Q ≤ T ^ (2 * (h + 1)) * 4 ^ (h + 1 - #S) := by
    rw [h6, ← mul_div_assoc, le_div_iff₀ hQpos, one_mul] at h5
    refine h5.trans (le_of_eq ?_)
    rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hle, ← pow_mul, mul_comm]
  refine le_trans ?_ h7
  have hinj : Set.InjOn (fun n => a + h - n + 1) (S : Set ℕ) := fun x hx y hy hxy => by
    have h8 := ((hmem x).1 (mem_coe.1 hx)).1.2
    have h9 := ((hmem y).1 (mem_coe.1 hy)).1.2
    simp only at hxy
    omega
  have h10 := factorial_le_prod (S.image fun n => a + h - n + 1) (by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hs
    have := ((hmem n).1 hn).1.2
    omega)
  rw [card_image_of_injOn hinj, prod_image hinj] at h10
  rw [hQ]
  exact_mod_cast h10

theorem window {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) {c ε : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2)
    (hε : 0 < ε) (a h : ℕ) (hh : Real.exp (5 / ε) ≤ h) :
    (1 - 2 * c - ε) * h ≤ #{n ∈ Ico a (a + h) | (h : ℝ) ^ c < M z n} := by
  have hhpos : (0 : ℝ) < h := (Real.exp_pos _).trans_le hh
  have hL : 5 / ε ≤ Real.log h := (Real.le_log_iff_exp_le hhpos).2 hh
  have hεL : 5 ≤ ε * Real.log h := by
    rw [div_le_iff₀ hε] at hL
    linarith
  have hLpos : 0 < Real.log h := lt_of_lt_of_le (by positivity) hL
  have hh1 : (1 : ℝ) ≤ h := by
    have : (1 : ℝ) ≤ Real.exp (5 / ε) := Real.one_le_exp (by positivity)
    linarith
  have hT : 1 ≤ (h : ℝ) ^ c := Real.one_le_rpow hh1 hc.le
  have key := few_small hz a h hT
  have hsum := card_filter_add_card_filter_not (s := Ico a (a + h)) (fun n => M z n ≤ (h : ℝ) ^ c)
  rw [Nat.card_Ico, show a + h - a = h by omega] at hsum
  simp only [not_le] at hsum
  set G := #{n ∈ Ico a (a + h) | M z n ≤ (h : ℝ) ^ c} with hG
  set B := #{n ∈ Ico a (a + h) | (h : ℝ) ^ c < M z n} with hB
  have hsum' : (G : ℝ) + B = h := by exact_mod_cast hsum
  have hGh : G ≤ h := by omega
  suffices hmain : (G : ℝ) ≤ (2 * c + ε) * h by linarith
  have h1 := Real.pow_div_factorial_le_exp (h : ℝ) hhpos.le (G + 1)
  have hf : (0 : ℝ) < ((G + 1).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h1
  have h2 : (h : ℝ) ^ (G + 1) ≤
      Real.exp h * (((h : ℝ) ^ c) ^ (2 * (h + 1)) * 4 ^ (h + 1 - G)) :=
    h1.trans (by gcongr)
  have h3 := Real.log_le_log (by positivity) h2
  have hTpos : 0 < (h : ℝ) ^ c := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_rpow hhpos, Nat.cast_sub (by omega)] at h3
  push_cast at h3
  have h4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h5]
    nlinarith
  have h4' : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h6 : ((h : ℝ) + 1 - G) * Real.log 4 ≤ (h + 1) * 2 := by nlinarith
  have h7 : 0 ≤ (1 - 2 * c) * Real.log h := by
    have : 0 ≤ 1 - 2 * c := by linarith
    positivity
  have h8 : (G : ℝ) * Real.log h ≤ 2 * c * h * Real.log h + 5 * h := by nlinarith
  have h9 : (5 : ℝ) * h ≤ ε * Real.log h * h := by gcongr
  have h10 : (G : ℝ) * Real.log h ≤ ((2 * c + ε) * h) * Real.log h := by linarith
  exact le_of_mul_le_mul_right h10 hLpos

theorem density {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    1 - 2 * c ≤ Filter.liminf
      (fun N : ℕ => ((#{n ∈ range N | ((n : ℕ) : ℝ) ^ c < M z n} : ℕ) : ℝ) / N) Filter.atTop := by
  refine le_of_forall_sub_le fun ε hε => ?_
  refine Filter.le_liminf_of_le ?_ ?_
  · refine Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, ?_⟩
    refine Filter.eventually_map.2 (Filter.Eventually.of_forall fun N => ?_)
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg N)
    have := card_filter_le (range N) (fun n => (n : ℝ) ^ c < M z n)
    rw [card_range] at this
    exact_mod_cast this
  · filter_upwards [Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop (Real.exp (5 / ε))]
      with N hN
    have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    rw [le_div_iff₀ hNpos]
    refine (window hz hc hc2 hε 0 N hN).trans ?_
    have hsub : {n ∈ Ico 0 (0 + N) | (N : ℝ) ^ c < M z n} ⊆
        {n ∈ range N | ((n : ℕ) : ℝ) ^ c < M z n} := by
      intro n hn
      rw [mem_filter, mem_Ico] at hn
      rw [mem_filter, mem_range]
      have hnN : n < N := by omega
      refine ⟨hnN, lt_of_le_of_lt ?_ hn.2⟩
      exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN.le) hc.le
    exact_mod_cast card_le_card hsub

theorem most_indices (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∀ (a h : ℕ) (T : ℝ), 1 ≤ T →
      (((#{n ∈ Ico a (a + h) | M z n ≤ T} + 1).factorial : ℕ) : ℝ) ≤
        T ^ (2 * (h + 1)) * 4 ^ (h + 1 - #{n ∈ Ico a (a + h) | M z n ≤ T})) ∧
    (∀ c ε : ℝ, 0 < c → c < 1 / 2 → 0 < ε → ∀ a h : ℕ, Real.exp (5 / ε) ≤ h →
      (1 - 2 * c - ε) * h ≤ #{n ∈ Ico a (a + h) | (h : ℝ) ^ c < M z n}) ∧
    (∀ c : ℝ, 0 < c → c < 1 / 2 →
      1 - 2 * c ≤ Filter.liminf
        (fun N : ℕ => ((#{n ∈ range N | ((n : ℕ) : ℝ) ^ c < M z n} : ℕ) : ℝ) / N) Filter.atTop) :=
  ⟨fun a h _ hT => few_small hz a h hT,
    fun _ _ hc hc2 hε a h hh => window hz hc hc2 hε a h hh,
    fun _ hc hc2 => density hz hc hc2⟩

end Erdos119.MostIndices
