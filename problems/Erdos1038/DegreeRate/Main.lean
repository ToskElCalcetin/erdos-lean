import Mathlib

open MeasureTheory Polynomial Finset

namespace Erdos1038.DegreeRate

def Admissible (n : ℕ) (f : ℝ[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ Multiset.card f.roots = n ∧
    ∀ x ∈ f.roots, x ∈ Set.Icc (-1 : ℝ) 1

def smallSet (f : ℝ[X]) : Set ℝ := {x | |f.eval x| < 1}

noncomputable def leastMeasure : ENNReal :=
  ⨅ f : {f : ℝ[X] // ∃ n : ℕ, 1 ≤ n ∧ Admissible n f}, volume (smallSet f.1)

theorem mem_small {f : ℝ[X]} {x : ℝ} (h : x ∈ smallSet f) : |f.eval x| < 1 := h

noncomputable def pv (s : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range n, |x - s i|

def Good (s : ℕ → ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ Monotone s ∧ (∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i ∈ range N, s i ≤ 0

noncomputable def node (s : ℕ → ℝ) (N q j : ℕ) : ℝ := s (j * N / q)

noncomputable def mean (s : ℕ → ℝ) (N q j : ℕ) : ℝ :=
  (∑ l ∈ range N, s ((j * N + l) / q)) / N

theorem adm (M : Multiset ℝ) (h : ∀ x ∈ M, x ∈ Set.Icc (-1 : ℝ) 1) :
    Admissible (Multiset.card M) (M.map fun a => X - C a).prod :=
  ⟨monic_multisetProd_X_sub_C M, natDegree_multiset_prod_X_sub_C_eq_card M,
    by rw [roots_multiset_prod_X_sub_C], by rw [roots_multiset_prod_X_sub_C]; exact h⟩

theorem eval_prod (M : Multiset ℝ) (x : ℝ) :
    |((M.map fun a => X - C a).prod).eval x| = (M.map fun a => |x - a|).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, abs_mul, ih,
      eval_sub, eval_X, eval_C]

theorem toSeq {N : ℕ} {f : ℝ[X]} (hN : 1 ≤ N) (hf : Admissible N f) (h0 : f.roots.sum ≤ 0) :
    ∃ s, Good s N ∧ ∀ x, pv s N x = |f.eval x| := by
  obtain ⟨hm, hd, hc, hr⟩ := hf
  obtain ⟨L, hL, hp⟩ : ∃ L : List ℝ, (L : Multiset ℝ) = f.roots ∧ L.Pairwise (· ≤ ·) :=
    ⟨f.roots.sort (· ≤ ·), Multiset.sort_eq _ _, Multiset.pairwise_sort _ _⟩
  have he : ∀ x, |f.eval x| = (L.map fun a => |x - a|).prod := by
    intro x
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hc.trans hd.symm), eval_prod, ← hL]
    simp
  have hlen : L.length = N := by rw [← hc, ← hL]; rfl
  rw [← hL] at hr h0
  subst hlen
  have hs : ∀ i, L.getD i 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    by_cases hi : i < L.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hr _ (by simp)
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
      norm_num
  refine ⟨fun i => L.getD i 1, ⟨hN, ?_, hs, ?_⟩, ?_⟩
  · intro i j hij
    by_cases hj : j < L.length
    · have hi := lt_of_le_of_lt hij hj
      simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      rcases hij.eq_or_lt with rfl | hl
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hp i j hi hj hl
    · simp only [List.getD_eq_default _ _ (not_lt.mp hj)]
      exact (hs i).2
  · rw [Multiset.sum_coe, ← Fin.sum_univ_getElem] at h0
    rw [Finset.sum_range]
    exact (Fintype.sum_congr _ _ fun i => List.getD_eq_getElem _ _ i.2).trans_le h0
  · intro x
    rw [he, pv, Finset.prod_range, ← Fin.prod_univ_fun_getElem]
    exact Fintype.prod_congr _ _ fun i => by rw [List.getD_eq_getElem _ _ i.2]

theorem normalize {N : ℕ} {f : ℝ[X]} (hN : 1 ≤ N) (hf : Admissible N f) :
    ∃ s, Good s N ∧ volume {x | pv s N x < 1} = volume (smallSet f) := by
  rcases le_total f.roots.sum 0 with h0 | h0
  · obtain ⟨s, h1, h2⟩ := toSeq hN hf h0
    exact ⟨s, h1, by simp only [h2]; rfl⟩
  · obtain ⟨hm, hd, hc, hr⟩ := hf
    have ha := adm (f.roots.map Neg.neg) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := hr y hy
      exact ⟨by linarith [this.2], by linarith [this.1]⟩)
    rw [Multiset.card_map, hc] at ha
    obtain ⟨s, h1, h2⟩ := toSeq hN ha (by
      rw [roots_multiset_prod_X_sub_C, Multiset.sum_map_neg']; simpa using h0)
    refine ⟨s, h1, ?_⟩
    have h3 : {x | pv s N x < 1} = Neg.neg ⁻¹' smallSet f := by
      ext x
      have h4 : |f.eval (-x)| = (f.roots.map fun a => |-x - a|).prod := by
        rw [← eval_prod, prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hc.trans hd.symm)]
      have h5 : ∀ a : ℝ, |x - -a| = |-x - a| := fun a => by rw [← abs_neg]; ring_nf
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, smallSet, h2, h4]
      rw [eval_prod, Multiset.map_map]
      simp only [Function.comp_def, h5]
    rw [h3, Measure.measure_preimage_neg]

theorem vol_closed {s : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    volume {x | pv s N x ≤ 1} ≤ volume {x | pv s N x < 1} := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ[X], F = (((range N).val.map s).map fun a => X - C a).prod := ⟨_, rfl⟩
  have hdeg : F.natDegree = N := by
    rw [hF, natDegree_multiset_prod_X_sub_C_eq_card]; simp
  have he : ∀ x, pv s N x = |F.eval x| := by
    intro x
    rw [hF, eval_prod, Multiset.map_map]; rfl
  have hne : ∀ c : ℝ, F - C c ≠ 0 := by
    intro c h
    have := congrArg natDegree (sub_eq_zero.mp h)
    rw [hdeg, natDegree_C] at this
    omega
  have h0 : volume ({x | (F - C 1).IsRoot x} ∪ {x | (F - C (-1)).IsRoot x}) = 0 :=
    measure_union_null ((finite_setOfPred_isRoot (hne 1)).measure_zero _)
      ((finite_setOfPred_isRoot (hne (-1))).measure_zero _)
  calc volume {x | pv s N x ≤ 1}
      ≤ volume ({x | pv s N x < 1} ∪
          ({x | (F - C 1).IsRoot x} ∪ {x | (F - C (-1)).IsRoot x})) := by
        refine measure_mono fun x hx => ?_
        rcases (show pv s N x ≤ 1 from hx).lt_or_eq with h | h
        · exact Or.inl h
        · right
          rw [he] at h
          rcases (abs_eq zero_le_one).mp h with h | h
          · left; simp [IsRoot, h]
          · right; simp [IsRoot, h]
    _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero])

theorem left_half {s : ℕ → ℝ} {N : ℕ} (h : Good s N) {x : ℝ} (h1 : -1 ≤ x) (h0 : x ≤ 0) :
    pv s N x ≤ 1 := by
  calc pv s N x ≤ ∏ i ∈ range N, Real.exp (-x * s i) := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        have h3 := h.2.2.1 i
        have h2 := Real.add_one_le_exp (-x * s i)
        rw [abs_le]
        constructor <;> nlinarith [h3.1, h3.2]
    _ = Real.exp (-x * ∑ i ∈ range N, s i) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [h.2.2.2]

theorem one_le_pv {s : ℕ → ℝ} {n : ℕ} {x : ℝ} (h : ∀ i, 1 ≤ |x - s i|) : 1 ≤ pv s n x := by
  simpa [pv] using prod_le_prod₀ (s := range n) (f := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) fun i _ => h i

theorem exp_gap {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 17 / 16) :
    1 + t ≤ Real.exp (t - t ^ 2 / 6) := by
  have h := Real.add_one_le_exp ((t - t ^ 2 / 6) / 2)
  have h3 : Real.exp (t - t ^ 2 / 6) = Real.exp ((t - t ^ 2 / 6) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : 0 ≤ (t - t ^ 2 / 6) / 2 + 1 := by nlinarith
  have h5 : 0 ≤ (1 - t / 6) ^ 2 - 2 / 3 := by nlinarith
  rw [h3]
  calc 1 + t ≤ ((t - t ^ 2 / 6) / 2 + 1) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg t) h5]
    _ ≤ _ := pow_le_pow_left₀ h4 h 2

theorem left_edge {s : ℕ → ℝ} {N : ℕ} (hs : Good s N) {h x : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (hv : volume {y | pv s N y < 1} ≤ ENNReal.ofReal (2 - h)) (hx : x ≤ -1)
    (hp : 1 ≤ pv s N x) : h ^ 2 / 16 ≤ -1 - x := by
  by_contra hc
  push Not at hc
  obtain ⟨v, hvx⟩ : ∃ v, v = -1 - x := ⟨_, rfl⟩
  rw [← hvx] at hc
  have hv0 : 0 ≤ v := by linarith
  have hvh : v ≤ h / 16 := by nlinarith
  have hN : (0 : ℝ) < N := by exact_mod_cast hs.1
  have hA : ∑ i ∈ range N, (v + s i) ^ 2 ≤ 6 * (N * v) := by
    have h2 : (1 : ℝ) ≤ Real.exp (∑ i ∈ range N, ((v + s i) - (v + s i) ^ 2 / 6)) := by
      rw [Real.exp_sum]
      refine hp.trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
      have h3 := hs.2.2.1 i
      rw [abs_of_nonpos (by linarith [h3.1])]
      have := exp_gap (t := v + s i) (by linarith [h3.1]) (by linarith [h3.2])
      linarith
    have h3 := Real.one_le_exp_iff.mp h2
    rw [sum_sub_distrib, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h3
    linarith [hs.2.2.2]
  have hB : ∀ z, 0 ≤ z → z ≤ 1 - 7 * h / 10 → pv s N z ≤ 1 := by
    intro z z0 z1
    calc pv s N z
        ≤ ∏ i ∈ range N, Real.exp ((z - 1 + v + 3 * h / 10) + 5 / (6 * h) * (v + s i) ^ 2) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
          have h2 : |v + s i| ≤ 3 * h / 10 + 5 / (6 * h) * (v + s i) ^ 2 := by
            have h3 : 3 * h / 10 + 5 / (6 * h) * |v + s i| ^ 2 - |v + s i| =
                5 / (6 * h) * (|v + s i| - 3 * h / 5) ^ 2 := by
              field_simp
              ring
            have h4 : 0 ≤ 5 / (6 * h) * (|v + s i| - 3 * h / 5) ^ 2 := by positivity
            rw [sq_abs] at h3
            linarith
          have h3 : |z - s i| ≤ z + v + |v + s i| := by
            rw [abs_le]
            constructor <;> linarith [neg_abs_le (v + s i), le_abs_self (v + s i)]
          have h4 := Real.add_one_le_exp
            ((z - 1 + v + 3 * h / 10) + 5 / (6 * h) * (v + s i) ^ 2)
          linarith
      _ = Real.exp (N * (z - 1 + v + 3 * h / 10) +
            5 / (6 * h) * ∑ i ∈ range N, (v + s i) ^ 2) := by
          rw [← Real.exp_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h2 : 5 / (6 * h) * ∑ i ∈ range N, (v + s i) ^ 2 ≤ N * (5 * h / 16) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left hc.le hN.le]
          have h3 : (N : ℝ) * (z - 1 + v + 3 * h / 10 + 5 * h / 16) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hN.le (by linarith)
          linarith
  have hC : volume (Set.Ioo (-1 : ℝ) (1 - 7 * h / 10)) ≤ ENNReal.ofReal (2 - h) := by
    refine (measure_mono fun z hz => ?_).trans ((vol_closed hs.1).trans hv)
    rcases le_total z 0 with h2 | h2
    · exact left_half hs hz.1.le h2
    · exact hB z h2 hz.2.le
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hC
  linarith

theorem growth {s : ℕ → ℝ} (N : ℕ) (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {x y : ℝ}
    (h1 : -2 ≤ x) (hxy : x ≤ y) (hy : y ≤ -1) :
    pv s N y * Real.exp (N * ((y - x) / 3)) ≤ pv s N x := by
  have h2 : Real.exp (N * ((y - x) / 3)) = ∏ _i ∈ range N, Real.exp ((y - x) / 3) := by
    rw [prod_const, card_range, ← Real.exp_nat_mul]
  rw [h2, pv, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have h3 := hs i
  rw [abs_of_nonpos (by linarith [h3.1]), abs_of_nonpos (by linarith [h3.1])]
  have h4 := Real.add_one_le_exp (-((y - x) / 3))
  have h5 : Real.exp (-((y - x) / 3)) * Real.exp ((y - x) / 3) = 1 := by
    rw [← Real.exp_add]; simp
  have h6 : -(y - s i) ≤ -(x - s i) * Real.exp (-((y - x) / 3)) := by
    have : -(x - s i) * (-((y - x) / 3) + 1) ≤ -(x - s i) * Real.exp (-((y - x) / 3)) :=
      mul_le_mul_of_nonneg_left h4 (by linarith [h3.1])
    nlinarith [h3.2]
  calc _ ≤ -(x - s i) * Real.exp (-((y - x) / 3)) * Real.exp ((y - x) / 3) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, h5, mul_one]

theorem prod_blocks (g : ℕ → ℝ) (m r : ℕ) :
    ∏ i ∈ range (r * m), g i = ∏ j ∈ range r, ∏ l ∈ range m, g (j * m + l) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul, prod_range_add, ih, prod_range_succ]

theorem amgm (y : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (hy : ∀ l ∈ range N, 0 ≤ y l) :
    ∏ l ∈ range N, y l ≤ ((∑ l ∈ range N, y l) / N) ^ N := by
  have h := Real.geom_mean_le_arith_mean (range N) (fun _ => (1 : ℝ)) y (by simp)
    (by simp; omega) hy
  simp only [Real.rpow_one, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  have h0 := prod_nonneg hy
  calc _ = ((∏ l ∈ range N, y l) ^ ((N : ℝ)⁻¹)) ^ N :=
        (Real.rpow_inv_natCast_pow h0 (by omega)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h N

theorem node_le {s : ℕ → ℝ} (hs : Monotone s) (N q j l : ℕ) :
    node s N q j ≤ s ((j * N + l) / q) :=
  hs (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem le_node {s : ℕ → ℝ} (hs : Monotone s) {N : ℕ} (q j : ℕ) {l : ℕ} (hl : l ∈ range N) :
    s ((j * N + l) / q) ≤ node s N q (j + 1) := by
  refine hs (Nat.div_le_div_right ?_)
  rw [add_mul, one_mul]
  exact Nat.add_le_add_left (mem_range.mp hl).le _

theorem mean_mem {s : ℕ → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    (q j : ℕ) : mean s N q j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rw [mean, le_div_iff₀ h0]
    simpa using card_nsmul_le_sum (range N) (fun l => s ((j * N + l) / q)) (-1) fun l _ => (hs _).1
  · rw [mean, div_le_iff₀ h0]
    simpa using sum_le_card_nsmul (range N) (fun l => s ((j * N + l) / q)) 1 fun l _ => (hs _).2

theorem block_out {s : ℕ → ℝ} (hs : Monotone s) {N : ℕ} (hN : 1 ≤ N) (q j : ℕ) {x : ℝ}
    (h : x ≤ node s N q j ∨ node s N q (j + 1) ≤ x) :
    ∏ l ∈ range N, |x - s ((j * N + l) / q)| ≤ |x - mean s N q j| ^ N := by
  have h0 : (N : ℝ) ≠ 0 := by positivity
  rcases h with h | h
  · have h1 : ∀ l ∈ range N, 0 ≤ s ((j * N + l) / q) - x :=
      fun l _ => sub_nonneg.mpr (h.trans (node_le hs N q j l))
    have h2 := amgm _ hN h1
    rw [prod_congr rfl fun l hl => by rw [abs_sub_comm, abs_of_nonneg (h1 l hl)]]
    refine h2.trans (pow_le_pow_left₀ (div_nonneg (sum_nonneg h1) (Nat.cast_nonneg _)) ?_ _)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h0,
      abs_sub_comm]
    exact le_abs_self _
  · have h1 : ∀ l ∈ range N, 0 ≤ x - s ((j * N + l) / q) :=
      fun l hl => sub_nonneg.mpr ((le_node hs q j hl).trans h)
    have h2 := amgm _ hN h1
    rw [prod_congr rfl fun l hl => by rw [abs_of_nonneg (h1 l hl)]]
    refine h2.trans (pow_le_pow_left₀ (div_nonneg (sum_nonneg h1) (Nat.cast_nonneg _)) ?_ _)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h0]
    exact le_abs_self _

theorem pv_pow (s : ℕ → ℝ) (N : ℕ) {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    pv s N x ^ q = ∏ j ∈ range q, ∏ l ∈ range N, |x - s ((j * N + l) / q)| := by
  rw [← prod_blocks (fun i => |x - s (i / q)|) N q, mul_comm q N,
    prod_blocks (fun i => |x - s (i / q)|) q N, pv, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_congr rfl fun l hl => by
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (mem_range.mp hl), add_zero]]
  simp

theorem out_all {s : ℕ → ℝ} (hs : Monotone s) {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) {x : ℝ}
    (h : ∀ j ∈ range q, x ≤ node s N q j ∨ node s N q (j + 1) ≤ x) :
    pv s N x ^ q ≤ pv (mean s N q) q x ^ N := by
  rw [pv_pow s N hq, pv, ← prod_pow]
  exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
    fun j hj => block_out hs hN q j (h j hj)

theorem in_one {s : ℕ → ℝ} (hs : Monotone s) {N q j : ℕ} (hN : 1 ≤ N) (hj : j ∈ range q) {x : ℝ}
    (h1 : node s N q j < x) (h2 : x < node s N q (j + 1)) (hp : 1 ≤ pv s N x) :
    |x - mean s N q j| ≤ (node s N q (j + 1) - node s N q j) * pv (mean s N q) q x := by
  have hq : 1 ≤ q := by have := mem_range.mp hj; omega
  have hl : 0 ≤ node s N q (j + 1) - node s N q j := by linarith
  have hmono : Monotone (node s N q) := fun a b hab =>
    hs (Nat.div_le_div_right (Nat.mul_le_mul_right _ hab))
  have h3 : ∏ l ∈ range N, |x - s ((j * N + l) / q)| ≤
      (node s N q (j + 1) - node s N q j) ^ N := by
    calc _ ≤ ∏ _l ∈ range N, (node s N q (j + 1) - node s N q j) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l hl => ?_
          have h4 := node_le hs N q j l
          have h5 := le_node hs q j hl
          rw [abs_le]
          constructor <;> linarith
      _ = _ := by simp
  have h4 : ∏ i ∈ (range q).erase j, ∏ l ∈ range N, |x - s ((i * N + l) / q)| ≤
      ∏ i ∈ (range q).erase j, |x - mean s N q i| ^ N := by
    refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _) fun i hi => ?_
    refine block_out hs hN q i ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with h | h
    · exact Or.inr ((hmono h).trans h1.le)
    · exact Or.inl (h2.le.trans (hmono h))
  have h5 : 1 ≤ (node s N q (j + 1) - node s N q j) ^ N *
      ∏ i ∈ (range q).erase j, |x - mean s N q i| ^ N := by
    refine (one_le_pow₀ hp (n := q)).trans ?_
    rw [pv_pow s N hq, ← mul_prod_erase _ _ hj]
    exact mul_le_mul h3 h4 (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
      (pow_nonneg hl _)
  have h6 : |x - mean s N q j| ^ N ≤
      ((node s N q (j + 1) - node s N q j) * pv (mean s N q) q x) ^ N := by
    rw [mul_pow, pv, ← prod_pow, ← mul_prod_erase _ _ hj]
    nlinarith [mul_le_mul_of_nonneg_left h5 (pow_nonneg (abs_nonneg (x - mean s N q j)) N)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _)
    (mul_nonneg hl (prod_nonneg fun _ _ => abs_nonneg _)) (by omega)).mp h6

theorem pv_nonneg (s : ℕ → ℝ) (n : ℕ) (x : ℝ) : 0 ≤ pv s n x :=
  prod_nonneg fun _ _ => abs_nonneg _

theorem left_gap {s : ℕ → ℝ} {N : ℕ} (hs : Good s N) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (hv : volume {y | pv s N y < 1} ≤ ENNReal.ofReal (2 - h)) {n k q : ℕ} (hq : 1 ≤ q)
    (hnq : (n : ℝ) ≤ 2 * q) (hn : (0 : ℝ) < n) {x y : ℝ} (hxy : x ≤ y) (hy : y < -1)
    (hpx : 1 ≤ pv s N x) (hpy : 1 ≤ pv s N y) (hP : |x + 1| ^ k * pv (mean s N q) q x < 1) :
    y - x ≤ 6 * k / n * Real.log (16 / h ^ 2) := by
  have hc := mean_mem hs.2.2.1 hs.1 q
  have hx2 : -2 ≤ x := by
    by_contra hx
    push Not at hx
    have h2 : 1 ≤ pv (mean s N q) q x := one_le_pv fun i => by
      rw [abs_of_nonpos (by linarith [(hc i).1])]
      linarith [(hc i).1]
    have h3 : 1 ≤ |x + 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    nlinarith [one_le_pow₀ h3 (n := k)]
  have h2 := growth N hs.2.2.1 hx2 hxy hy.le
  have h3 : Real.exp (q * ((y - x) / 3)) ≤ pv (mean s N q) q x := by
    have h4 : Real.exp (N * ((y - x) / 3)) ≤ pv s N x := by
      nlinarith [Real.exp_pos (N * ((y - x) / 3))]
    have h5 := (pow_le_pow_left₀ (Real.exp_nonneg _) h4 q).trans
      (out_all hs.2.1 hs.1 hq fun j _ => Or.inl (by
        have := (hs.2.2.1 (j * N / q)).1
        rw [node]
        linarith))
    rw [← Real.exp_nat_mul, show (q : ℝ) * (N * ((y - x) / 3)) = N * (q * ((y - x) / 3)) by ring,
      Real.exp_nat_mul] at h5
    have := hs.1
    exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (pv_nonneg _ _ _) (by omega)).mp h5
  have h4 := left_edge hs h0 h1 hv (by linarith) hpx
  have h5 : (h ^ 2 / 16) ^ k * Real.exp (q * ((y - x) / 3)) < 1 := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ k) h3 (Real.exp_nonneg _)
      (by positivity)).trans_lt hP
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h6 := Real.log_neg (by positivity) h5
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h6
  have h7 : Real.log (16 / h ^ 2) = -Real.log (h ^ 2 / 16) := by rw [← Real.log_inv, inv_div]
  rw [h7, div_mul_eq_mul_div, le_div_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left hnq (sub_nonneg.mpr hxy)]

theorem transfer_seq {s : ℕ → ℝ} {N : ℕ} (hs : Good s N) {d h : ℝ} (hd : 0 < d) (h0 : 0 < h)
    (h1 : h ≤ 1) (hsm : ∀ x ∈ Set.Icc 0 d, pv s N x ≤ 1)
    (hv : volume {y | pv s N y < 1} ≤ ENNReal.ofReal (2 - h)) {n k : ℕ} (hn1 : 1 ≤ n)
    (hkn : 2 * k ≤ n) (hn : (n : ℝ) ≤ (1 + d) ^ k) :
    ∃ P, Admissible n P ∧ volume (smallSet P) ≤ volume {y | pv s N y < 1} +
      ENNReal.ofReal (4 / n + 6 * k / n * Real.log (16 / h ^ 2)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = n - k := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnq : (n : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : n ≤ 2 * q)
  have hc := mean_mem hs.2.2.1 hs.1 q
  have hw : ∀ j, node s N q j ≤ node s N q (j + 1) := fun j =>
    hs.2.1 (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j)))
  obtain ⟨M, hM⟩ : ∃ M : Multiset ℝ,
    M = Multiset.replicate k (-1) + (range q).val.map (mean s N q) := ⟨_, rfl⟩
  have hcard : Multiset.card M = n := by
    rw [hM, Multiset.card_add, Multiset.card_replicate, Multiset.card_map, card_val, card_range]
    omega
  have hP : ∀ x, |((M.map fun a => X - C a).prod).eval x| =
      |x + 1| ^ k * pv (mean s N q) q x := by
    intro x
    rw [eval_prod, hM, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, Multiset.map_map, sub_neg_eq_add]
    rfl
  have ha := adm M (by
    intro x hx
    rw [hM, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]
      norm_num
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hc j)
  rw [hcard] at ha
  refine ⟨_, ha, ?_⟩
  have hS : volume {x | x < -1 ∧ 1 ≤ pv s N x ∧ |x + 1| ^ k * pv (mean s N q) q x < 1} ≤
      ENNReal.ofReal (6 * k / n * Real.log (16 / h ^ 2)) := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact left_gap hs h0 h1 hv hq1 hnq hn0 hxy hy.1 hx.2.1 hy.2.1 hx.2.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact left_gap hs h0 h1 hv hq1 hnq hn0 hxy hx.1 hy.2.1 hx.2.1 hy.2.2
  have hB : volume (⋃ j ∈ range q, Metric.ball (mean s N q j)
      ((node s N q (j + 1) - node s N q j) / n)) ≤ ENNReal.ofReal (4 / n) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [Real.volume_ball]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg zero_le_two
      (div_nonneg (sub_nonneg.mpr (hw j)) hn0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_sum, ← sum_div, sum_range_sub (node s N q), mul_div_assoc',
      div_le_div_iff_of_pos_right hn0]
    have h2 := (hs.2.2.1 (q * N / q)).2
    have h3 := (hs.2.2.1 (0 * N / q)).1
    rw [node, node]
    linarith
  have hsub : smallSet (M.map fun a => X - C a).prod ⊆ {x | pv s N x ≤ 1} ∪
      ((⋃ j ∈ range q, Metric.ball (mean s N q j) ((node s N q (j + 1) - node s N q j) / n)) ∪
        {x | x < -1 ∧ 1 ≤ pv s N x ∧ |x + 1| ^ k * pv (mean s N q) q x < 1}) := by
    intro x hx
    have hx : |x + 1| ^ k * pv (mean s N q) q x < 1 := by rw [← hP]; exact hx
    by_cases h2 : pv s N x ≤ 1
    · exact Or.inl h2
    push Not at h2
    right
    rcases lt_or_ge x (-1) with h3 | h3
    · exact Or.inr ⟨h3, h2.le, hx⟩
    left
    have h4 : d < x := by
      by_contra h5
      push Not at h5
      rcases le_total x 0 with h6 | h6
      · exact absurd (left_half hs h3 h6) (not_le.mpr h2)
      · exact absurd (hsm x ⟨h6, h5⟩) (not_le.mpr h2)
    have h5 : (n : ℝ) ≤ |x + 1| ^ k := by
      refine hn.trans (pow_le_pow_left₀ (by linarith) ?_ k)
      linarith [le_abs_self (x + 1)]
    have h6 := pv_nonneg (mean s N q) q x
    by_cases h7 : ∃ j ∈ range q, node s N q j < x ∧ x < node s N q (j + 1)
    · obtain ⟨j, hj, h8, h9⟩ := h7
      refine Set.mem_biUnion hj ?_
      rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hn0]
      have h10 := in_one hs.2.1 hs.1 hj h8 h9 h2.le
      have h11 : pv (mean s N q) q x * n < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left h11 (sub_pos.mpr (h8.trans h9)),
        mul_le_mul_of_nonneg_right h10 hn0.le]
    · exfalso
      push Not at h7
      have h8 := out_all hs.2.1 hs.1 hq1 fun j hj => (le_or_gt x (node s N q j)).imp_right (h7 j hj)
      have h9 : 1 ≤ pv (mean s N q) q x := by
        by_contra h10
        push Not at h10
        have := hs.1
        exact absurd ((one_le_pow₀ h2.le).trans h8)
          (not_le.mpr (pow_lt_one₀ h6 h10 (by omega)))
      have h10 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
  have hL : 0 ≤ Real.log (16 / h ^ 2) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (vol_closed hs.1)
    ((measure_union_le _ _).trans (add_le_add hB hS))))

theorem degree_transfer {N : ℕ} {f : ℝ[X]} (hN : 1 ≤ N) (hf : Admissible N f)
    (hr : f.roots.sum ≤ 0) {d h : ℝ} (hd : 0 < d) (h0 : 0 < h) (h1 : h ≤ 1)
    (hsm : ∀ x ∈ Set.Icc 0 d, |f.eval x| ≤ 1)
    (hv : volume (smallSet f) ≤ ENNReal.ofReal (2 - h)) {n k : ℕ} (hn1 : 1 ≤ n)
    (hkn : 2 * k ≤ n) (hn : (n : ℝ) ≤ (1 + d) ^ k) :
    ∃ P, Admissible n P ∧ volume (smallSet P) ≤ volume (smallSet f) +
      ENNReal.ofReal (4 / n + 6 * k / n * Real.log (16 / h ^ 2)) := by
  obtain ⟨s, h2, h3⟩ := toSeq hN hf hr
  have h4 : smallSet f = {y | pv s N y < 1} := by simp only [h3]; rfl
  rw [h4] at hv ⊢
  exact transfer_seq h2 hd h0 h1 (fun x hx => (h3 x).trans_le (hsm x hx)) hv hn1 hkn hn

theorem five : leastMeasure ≤ ENNReal.ofReal (48 / 25) := by
  have ha := adm {-1, 1, 1, 1, 1} (by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
  refine (iInf_le _ ⟨_, 5, by norm_num, ha⟩).trans ?_
  calc volume (smallSet _)
      ≤ volume (Set.Icc (-53 / 50 : ℝ) (-23 / 25) ∪ Set.Icc 0 (89 / 50)) := by
        refine measure_mono fun x hx => ?_
        have hx : |x + 1| * |x - 1| ^ 4 < 1 := by
          have h2 := mem_small hx
          rw [eval_prod] at h2
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.prod_cons, Multiset.prod_singleton, sub_neg_eq_add] at h2
          linarith
        by_contra hu
        simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hu
        obtain ⟨h2 | h2, h3 | h3⟩ := hu
        · have h4 : (3 / 50 : ℝ) ≤ |x + 1| := by rw [abs_of_nonpos (by linarith)]; linarith
          have h5 : (103 / 50 : ℝ) ≤ |x - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
          have h6 := mul_le_mul h4 (pow_le_pow_left₀ (by norm_num) h5 4) (by norm_num)
            (abs_nonneg _)
          norm_num at h6
          linarith
        · linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at hx
          obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
          have hy0 : 0 < y := by linarith
          have hy1 : y < 23 / 25 := by linarith
          have h4 : y ^ 2 ≤ (23 / 25) ^ 2 := pow_le_pow_left₀ hy0.le hy1.le 2
          have h5 : y ^ 3 ≤ (23 / 25) ^ 3 := pow_le_pow_left₀ hy0.le hy1.le 3
          have h6 : -(79 / 25) ≤ 2 - 2 * y - 3 * y ^ 2 - y ^ 3 := by
            norm_num at h4 h5
            linarith
          have h7 : 0 ≤ 3 + y * (2 - 2 * y - 3 * y ^ 2 - y ^ 3) := by
            nlinarith [mul_le_mul_of_nonneg_left h6 hy0.le]
          nlinarith [mul_nonneg hy0.le h7]
        · have h4 : (139 / 50 : ℝ) ≤ |x + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
          have h5 : (39 / 50 : ℝ) ≤ |x - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
          have h6 := mul_le_mul h4 (pow_le_pow_left₀ (by norm_num) h5 4) (by norm_num)
            (abs_nonneg _)
          norm_num at h6
          linarith
    _ ≤ _ := (measure_union_le _ _).trans (by
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num))

theorem near {e : ℝ} (he : 0 < e) :
    ∃ s N, Good s N ∧ volume {y | pv s N y < 1} < leastMeasure + ENNReal.ofReal e := by
  have h : leastMeasure < leastMeasure + ENNReal.ofReal e :=
    ENNReal.lt_add_right (five.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨⟨f, N, hN, hf⟩, h2⟩ := iInf_lt_iff.mp h
  obtain ⟨s, hs, h3⟩ := normalize hN hf
  exact ⟨s, N, hs, h3.trans_lt h2⟩

theorem caseA {d : ℝ} (hd : 0 < d)
    (H : ∀ e : ℝ, 0 < e → ∃ s N, Good s N ∧
      volume {y | pv s N y < 1} < leastMeasure + ENNReal.ofReal e ∧
        ∀ x ∈ Set.Icc 0 d, pv s N x ≤ 1) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, 2 ≤ n → n₀ ≤ n → ∃ f, Admissible n f ∧
      volume (smallSet f) ≤ leastMeasure + ENNReal.ofReal (C * Real.log n / n) := by
  have hl : 0 < Real.log (1 + d) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ Real.log (16 / (1 / 20) ^ 2) := Real.log_nonneg (by norm_num)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ Real.log (1 + d) / 4 * n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < Real.log (1 + d) / 4))] with n hn
    exact (le_abs_self _).trans (by simpa using hn)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨5 * (1 / Real.log 2) + 6 * Real.log (16 / (1 / 20) ^ 2) *
    (1 / Real.log (1 + d) + 1 / Real.log 2), max n₁ 34, fun n hn2 hn => ?_⟩
  have hn34 : (34 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog := hn₁ n ((le_max_left _ _).trans hn)
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈Real.log n / Real.log (1 + d)⌉₊ := ⟨_, rfl⟩
  have hk1 : Real.log n / Real.log (1 + d) ≤ k := hk ▸ Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.log n / Real.log (1 + d) + 1 :=
    hk ▸ Nat.ceil_lt_add_one (div_nonneg (hl2.le.trans hlog2) hl.le)
  have hkn : 2 * k ≤ n := by
    have h2 : Real.log n / Real.log (1 + d) ≤ n / 4 := by
      rw [div_le_iff₀ hl]
      linarith
    have h3 : (2 * k : ℝ) ≤ n := by linarith
    exact_mod_cast h3
  have hnk : (n : ℝ) ≤ (1 + d) ^ k := by
    rw [← Real.log_le_log_iff hn0 (by positivity), Real.log_pow]
    exact (div_le_iff₀ hl).mp hk1
  obtain ⟨s, N, hs, hv, hsm⟩ := H (1 / n) (by positivity)
  have hv2 : volume {y | pv s N y < 1} ≤ ENNReal.ofReal (2 - 1 / 20) := by
    refine hv.le.trans ((add_le_add_left five _).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 / (n : ℝ) ≤ 1 / 34 := one_div_le_one_div_of_le (by norm_num) hn34
    linarith
  obtain ⟨P, hP, hP2⟩ := transfer_seq hs hd (h := 1 / 20) (by norm_num) (by norm_num) hsm hv2
    (by omega : 1 ≤ n) hkn hnk
  refine ⟨P, hP, (hP2.trans (add_le_add_left hv.le _)).trans ?_⟩
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
  have h2 : 1 ≤ 1 / Real.log 2 * Real.log n := by
    rw [one_div_mul_eq_div, one_le_div hl2]
    exact hlog2
  have h3 : (k : ℝ) ≤ (1 / Real.log (1 + d) + 1 / Real.log 2) * Real.log n := by
    rw [add_mul, one_div_mul_eq_div (Real.log (1 + d))]
    linarith
  rw [show 1 / (n : ℝ) + (4 / n + 6 * k / n * Real.log (16 / (1 / 20) ^ 2)) =
    (5 + 6 * Real.log (16 / (1 / 20) ^ 2) * k) / n by ring, div_le_div_iff_of_pos_right hn0]
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hL)]

theorem finish {C₀ : ℝ} {n₀ : ℕ} (H : ∀ n : ℕ, 2 ≤ n → n₀ ≤ n → ∃ f, Admissible n f ∧
      volume (smallSet f) ≤ leastMeasure + ENNReal.ofReal (C₀ * Real.log n / n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ f, Admissible n f ∧
      volume (smallSet f) ≤ leastMeasure + ENNReal.ofReal (C * Real.log n / n) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 := le_max_right C₀ 0
  have hq : 0 ≤ 2 * (n₀ : ℝ) / Real.log 2 := by positivity
  refine ⟨max C₀ 0 + 2 * n₀ / Real.log 2 + 1, by linarith, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog0 := hl2.le.trans hlog2
  by_cases h : n₀ ≤ n
  · obtain ⟨f, hf, hv⟩ := H n hn h
    refine ⟨f, hf, hv.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)⟩
    rw [div_le_div_iff_of_pos_right hn0]
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left C₀ 0]) hlog0
  · have ha := adm (Multiset.replicate n 0) (by
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      norm_num)
    rw [Multiset.card_replicate] at ha
    refine ⟨_, ha, le_add_left ?_⟩
    calc volume (smallSet _) ≤ volume (Set.Icc (-1 : ℝ) 1) := by
          refine measure_mono fun x hx => ?_
          have h2 := mem_small hx
          rw [eval_prod, Multiset.map_replicate, Multiset.prod_replicate, sub_zero] at h2
          rw [Set.mem_Icc, ← abs_le]
          by_contra h3
          exact absurd (one_le_pow₀ (not_le.mp h3).le) (not_le.mpr h2)
      _ ≤ _ := by
          rw [Real.volume_Icc]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hn0]
          have h2 : (n : ℝ) ≤ n₀ := by exact_mod_cast (not_le.mp h).le
          have h3 := mul_le_mul_of_nonneg_left hlog2 hq
          rw [div_mul_cancel₀ _ hl2.ne'] at h3
          nlinarith [mul_nonneg h0 hlog0]

theorem defect {s : ℕ → ℝ} (N : ℕ) {d x : ℝ} (hx : x ∈ Set.Icc 0 d) (hp : 1 < pv s N x) :
    ∑ i ∈ range N, (1 - |s i|) ≤ N * d := by
  have h1 : 1 < Real.exp (∑ i ∈ range N, (x - (1 - |s i|))) := by
    rw [Real.exp_sum]
    refine hp.trans_le (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
    have h2 := Real.add_one_le_exp (x - (1 - |s i|))
    have h3 : |x - s i| ≤ x + |s i| := by
      rw [abs_le]
      constructor <;> linarith [hx.1, neg_abs_le (s i), le_abs_self (s i)]
    linarith
  have h2 := Real.one_lt_exp_iff.mp h1
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h2
  linarith [mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α := ℝ) N)]

theorem pointwise {z : ℝ} (h1 : z ≠ 1) (h2 : z ≠ -1) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, |z - t| ≤ Real.exp ((1 - t) / 2 * Real.log |z + 1| +
      (1 + t) / 2 * Real.log |z - 1| + A * (1 - |t|)) := by
  have a0 : 0 < |z + 1| := abs_pos.mpr fun h => h2 (by linarith)
  have b0 : 0 < |z - 1| := abs_pos.mpr fun h => h1 (by linarith)
  have key : ∀ t u σ : ℝ, 0 < u → |z - t| ≤ u + σ → |z - t| ≤ Real.exp (Real.log u + 1 / u * σ) := by
    intro t u σ hu h
    rw [Real.exp_add, Real.exp_log hu]
    calc _ ≤ u + σ := h
      _ = u * (1 / u * σ + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hu.le
  have a1 : 0 ≤ 1 / |z + 1| := by positivity
  have b1 : 0 ≤ 1 / |z - 1| := by positivity
  refine ⟨1 / |z + 1| + 1 / |z - 1| + |(Real.log |z - 1| - Real.log |z + 1|)| / 2, by positivity,
    fun t ht => ?_⟩
  rcases le_total t 0 with h | h
  · have h3 : 0 ≤ 1 + t := by linarith [ht.1]
    refine (key t |z + 1| (1 + t) a0 ?_).trans (Real.exp_le_exp.mpr ?_)
    · rw [abs_le]
      constructor <;> linarith [neg_abs_le (z + 1), le_abs_self (z + 1)]
    · rw [abs_of_nonpos h]
      have h4 := neg_abs_le (Real.log |z - 1| - Real.log |z + 1|)
      nlinarith [mul_nonneg h3 b1, mul_le_mul_of_nonneg_left h4 h3]
  · have h3 : 0 ≤ 1 - t := by linarith [ht.2]
    refine (key t |z - 1| (1 - t) b0 ?_).trans (Real.exp_le_exp.mpr ?_)
    · rw [abs_le]
      constructor <;> linarith [neg_abs_le (z - 1), le_abs_self (z - 1)]
    · rw [abs_of_nonneg h]
      have h4 := le_abs_self (Real.log |z - 1| - Real.log |z + 1|)
      nlinarith [mul_nonneg h3 a1, mul_le_mul_of_nonneg_left h4 h3]

theorem pv_le {s : ℕ → ℝ} {N : ℕ} (hs : Good s N) {z A a b d : ℝ} (hA : 0 ≤ A)
    (hp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |z - t| ≤
      Real.exp ((1 - t) / 2 * a + (1 + t) / 2 * b + A * (1 - |t|)))
    (hD : ∑ i ∈ range N, (1 - |s i|) ≤ N * d) :
    pv s N z ≤ Real.exp (N * ((1 - (∑ i ∈ range N, s i) / N) / 2 * a +
      (1 + (∑ i ∈ range N, s i) / N) / 2 * b + A * d)) := by
  have hN : (N : ℝ) ≠ 0 := by have := hs.1; positivity
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hp _ (hs.2.2.1 i)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, sum_add_distrib, ← mul_sum]
  have h1 : ∑ i ∈ range N, ((1 - s i) / 2 * a + (1 + s i) / 2 * b) =
      N * ((1 - (∑ i ∈ range N, s i) / N) / 2 * a + (1 + (∑ i ∈ range N, s i) / N) / 2 * b) := by
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_div, ← sum_div, sum_sub_distrib,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [h1]
  linarith [mul_le_mul_of_nonneg_left hD hA]

theorem vol_liminf {E : ℕ → Set ℝ} {W : Set ℝ} (h : ∀ z ∈ W, ∃ I, ∀ i ≥ I, z ∈ E i)
    (hE : ∀ i : ℕ, volume (E i) ≤ leastMeasure + ENNReal.ofReal (1 / ((i : ℝ) + 1))) :
    volume W ≤ leastMeasure := by
  have hm : Monotone fun I => {z | ∀ i ≥ I, z ∈ E i} := by
    intro a b hab z hz
    have hz : ∀ i ≥ a, z ∈ E i := hz
    exact fun i hi => hz i (hab.trans hi)
  have h2 : Filter.Tendsto (fun i : ℕ => leastMeasure + ENNReal.ofReal (1 / ((i : ℝ) + 1)))
      Filter.atTop (nhds (leastMeasure + ENNReal.ofReal 0)) :=
    (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).const_add _
  rw [ENNReal.ofReal_zero, add_zero] at h2
  calc volume W ≤ volume (⋃ I, {z | ∀ i ≥ I, z ∈ E i}) :=
        measure_mono fun z hz => Set.mem_iUnion.mpr (h z hz)
    _ = ⨆ I, volume {z | ∀ i ≥ I, z ∈ E i} := hm.measure_iUnion
    _ ≤ _ := iSup_le fun I => ge_of_tendsto h2 (Filter.eventually_atTop.mpr
        ⟨I, fun i hi => (measure_mono (show {z | ∀ i ≥ I, z ∈ E i} ⊆ E i from
          fun z hz => (show ∀ i ≥ I, z ∈ E i from hz) i hi)).trans (hE i)⟩)

theorem two_point_gap {α x y : ℝ} {n r : ℕ} (h1 : 1 / 2 ≤ α) (h2 : α ≤ 1) (hn : (0 : ℝ) < n)
    (r2 : (r : ℝ) < n * α + 1) (hxy : x ≤ y) (hy : y < -1)
    (hV : 0 ≤ α * Real.log |y + 1| + (1 - α) * Real.log |y - 1|)
    (hG : r * Real.log |x + 1| + (n - r) * Real.log |x - 1| < 0) : y - x ≤ 4 / n := by
  obtain ⟨u, rfl⟩ : ∃ u, x = -1 - u := ⟨-1 - x, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, y = -1 - w := ⟨-1 - y, by ring⟩
  have hw : 0 < w := by linarith
  have hu : 0 < u := by linarith
  rw [show |-1 - w + 1| = w by rw [abs_of_nonpos (by linarith)]; ring,
    show |-1 - w - 1| = 2 + w by rw [abs_of_nonpos (by linarith)]; ring] at hV
  rw [show |-1 - u + 1| = u by rw [abs_of_nonpos (by linarith)]; ring,
    show |-1 - u - 1| = 2 + u by rw [abs_of_nonpos (by linarith)]; ring] at hG
  have e1 := Real.one_sub_inv_le_log_of_pos (div_pos hu hw)
  rw [Real.log_div hu.ne' hw.ne', inv_div] at e1
  have e2 : Real.log (2 + w) ≤ Real.log (2 + u) := Real.log_le_log (by linarith) (by linarith)
  have e3 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 + u) hu)
  rw [Real.log_div (by linarith) hu.ne', add_div, div_self hu.ne'] at e3
  have e4 : Real.log u ≤ Real.log (2 + u) := Real.log_le_log hu (by linarith)
  have e5 : 0 ≤ 1 - w / u := by rw [sub_nonneg, div_le_one hu]; linarith
  have e6 : n * (α * Real.log u + (1 - α) * Real.log (2 + u)) < 2 / u := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - (r - n * α)) (sub_nonneg.mpr e4)]
  have e7 : (1 - w / u) / 2 ≤ α * Real.log u + (1 - α) * Real.log (2 + u) := by
    nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ α),
      mul_nonneg (sub_nonneg.mpr h1) e5, mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr h2)]
  have e8 : n * ((1 - w / u) / 2) < 2 / u := (mul_le_mul_of_nonneg_left e7 hn.le).trans_lt e6
  rw [lt_div_iff₀ hu, show n * ((1 - w / u) / 2) * u = n * (u - w) / 2 by field_simp] at e8
  rw [le_div_iff₀ hn]
  linarith

theorem two_point {α : ℝ} (h1 : 1 / 2 ≤ α) (h2 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ f, Admissible n f ∧ volume (smallSet f) ≤
      volume {z : ℝ | α * Real.log |z + 1| + (1 - α) * Real.log |z - 1| < 0} +
        ENNReal.ofReal (4 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈(n : ℝ) * α⌉₊ := ⟨_, rfl⟩
  have r1 : n * α ≤ r := hr ▸ Nat.le_ceil _
  have r2 : (r : ℝ) < n * α + 1 := hr ▸ Nat.ceil_lt_add_one (by positivity)
  have r3 : r ≤ n := by rw [hr]; exact Nat.ceil_le.mpr (by nlinarith)
  have ha := adm (Multiset.replicate r (-1) + Multiset.replicate (n - r) 1) (by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx <;>
      rw [Multiset.eq_of_mem_replicate hx] <;> norm_num)
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
    Nat.add_sub_cancel' r3] at ha
  refine ⟨_, ha, ?_⟩
  have hS : volume {z : ℝ | z < -1 ∧ 0 ≤ α * Real.log |z + 1| + (1 - α) * Real.log |z - 1| ∧
      r * Real.log |z + 1| + (n - r) * Real.log |z - 1| < 0} ≤ ENNReal.ofReal (4 / n) := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact two_point_gap h1 h2 hn0 r2 hxy hy.1 hy.2.1 hx.2.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact two_point_gap h1 h2 hn0 r2 hxy hx.1 hx.2.1 hy.2.2
  have h0 : volume ({1, -1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  refine (measure_mono (t := {z : ℝ | α * Real.log |z + 1| + (1 - α) * Real.log |z - 1| < 0} ∪
    ({1, -1} ∪ _)) fun z hz => ?_).trans ((measure_union_le _ _).trans (add_le_add_right
      ((measure_union_le _ _).trans ((add_le_add h0.le hS).trans (zero_add _).le)) _))
  have hz : |z + 1| ^ r * |z - 1| ^ (n - r) < 1 := by
    have h3 := mem_small hz
    rwa [eval_prod, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.map_replicate, Multiset.prod_replicate, Multiset.prod_replicate,
      sub_neg_eq_add] at h3
  by_cases hz1 : z = 1
  · exact Or.inr (Or.inl (Or.inl hz1))
  by_cases hz2 : z = -1
  · exact Or.inr (Or.inl (Or.inr hz2))
  have a0 : 0 < |z + 1| := abs_pos.mpr fun h => hz2 (by linarith)
  have b0 : 0 < |z - 1| := abs_pos.mpr fun h => hz1 (by linarith)
  have hG := Real.log_neg (by positivity) hz
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub r3] at hG
  by_cases hV : α * Real.log |z + 1| + (1 - α) * Real.log |z - 1| < 0
  · exact Or.inl hV
  push Not at hV
  refine Or.inr (Or.inr ⟨?_, hV, hG⟩)
  by_contra hz3
  push Not at hz3
  rcases le_total 0 z with h3 | h3
  · have h4 : Real.log |z - 1| ≤ Real.log |z + 1| := by
      refine Real.log_le_log b0 ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ z + 1), abs_le]
      constructor <;> linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr h4), mul_nonneg hn0.le hV]
  · have h4 : Real.log |z + 1| ≤ Real.log |z - 1| := by
      refine Real.log_le_log a0 ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ z + 1), abs_of_nonpos (by linarith)]
      linarith
    have h5 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
    have h6 : Real.log |z + 1| + Real.log |z - 1| < 0 := by
      rw [← Real.log_mul a0.ne' b0.ne']
      refine Real.log_neg (mul_pos a0 b0) ?_
      rw [← abs_mul, abs_lt]
      constructor <;> nlinarith [pow_pos (neg_pos.mpr (lt_of_le_of_ne h3 h5)) 2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h4)]

theorem caseB (H : ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ e : ℝ, 0 < e ∧ ∀ s N, Good s N →
      volume {y | pv s N y < 1} < leastMeasure + ENNReal.ofReal e →
        ∃ x ∈ Set.Icc 0 d, 1 < pv s N x) {n : ℕ} (hn : 1 ≤ n) :
    ∃ f, Admissible n f ∧ volume (smallSet f) ≤ leastMeasure + ENNReal.ofReal (4 / n) := by
  have h1 : ∀ i : ℕ, ∃ s N, Good s N ∧
      volume {y | pv s N y < 1} ≤ leastMeasure + ENNReal.ofReal (1 / ((i : ℝ) + 1)) ∧
        ∑ j ∈ range N, (1 - |s j|) ≤ N * (1 / ((i : ℝ) + 1)) := by
    intro i
    have hi : 0 < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨e, he, h⟩ := H (1 / ((i : ℝ) + 1)) hi (by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i])
    obtain ⟨s, N, hs, hv⟩ := near (lt_min he hi)
    obtain ⟨x, hx, hp⟩ := h s N hs (hv.trans_le
      (add_le_add_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _))
    exact ⟨s, N, hs, hv.le.trans
      (add_le_add_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _), defect N hx hp⟩
  choose S N hS hV hD using h1
  have hm : ∀ i, (∑ j ∈ range (N i), S i j) / N i ∈ Set.Icc (-1 : ℝ) 0 := by
    intro i
    have h0 : (0 : ℝ) < N i := by exact_mod_cast (hS i).1
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (hS i).2.2.2 h0.le⟩
    rw [le_div_iff₀ h0]
    simpa using card_nsmul_le_sum (range (N i)) (S i) (-1) fun j _ => ((hS i).2.2.1 j).1
  obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
  obtain ⟨f, hf, hf2⟩ := two_point (α := (1 - a) / 2) (by linarith [ha.2]) (by linarith [ha.1]) hn
  refine ⟨f, hf, hf2.trans (add_le_add_left ?_ _)⟩
  refine vol_liminf (E := fun i => {y | pv (S (φ i)) (N (φ i)) y < 1}) (fun z hz => ?_)
    fun i => (hV _).trans (add_le_add_right (ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity) (by
        have : (i : ℝ) ≤ φ i := by exact_mod_cast hφ.id_le i
        linarith))) _)
  have hz : (1 - a) / 2 * Real.log |z + 1| + (1 - (1 - a) / 2) * Real.log |z - 1| < 0 := hz
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have z1 : z ≠ 1 := by
    rintro rfl
    norm_num at hz
    nlinarith [ha.2]
  have z2 : z ≠ -1 := by
    rintro rfl
    norm_num at hz
    nlinarith [ha.1]
  obtain ⟨A, hA, hp⟩ := pointwise z1 z2
  have h3 : Filter.Tendsto (fun i => (1 - (∑ j ∈ range (N (φ i)), S (φ i) j) / N (φ i)) / 2 *
      Real.log |z + 1| + (1 + (∑ j ∈ range (N (φ i)), S (φ i) j) / N (φ i)) / 2 *
        Real.log |z - 1| + A * (1 / ((φ i : ℝ) + 1))) Filter.atTop
      (nhds ((1 - a) / 2 * Real.log |z + 1| + (1 + a) / 2 * Real.log |z - 1| + A * 0)) :=
    ((((hlim.const_sub 1).div_const 2).mul_const _).add
      (((hlim.const_add 1).div_const 2).mul_const _)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul A)
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp (h3.eventually_lt_const (u := 0) (by linarith))
  refine ⟨I, fun i hi => (pv_le (hS (φ i)) hA hp (hD (φ i))).trans_lt ?_⟩
  rw [Real.exp_lt_one_iff]
  have h0 : (0 : ℝ) < N (φ i) := by exact_mod_cast (hS (φ i)).1
  exact mul_neg_of_pos_of_neg h0 (hI i hi)

theorem degree_rate : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ f : ℝ[X], Admissible n f ∧
    leastMeasure ≤ volume (smallSet f) ∧
      volume (smallSet f) ≤ leastMeasure + ENNReal.ofReal (C * Real.log n / n) := by
  have key : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, 2 ≤ n → n₀ ≤ n → ∃ f, Admissible n f ∧
      volume (smallSet f) ≤ leastMeasure + ENNReal.ofReal (C * Real.log n / n) := by
    by_cases h : ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 < e → ∃ s N, Good s N ∧
        volume {y | pv s N y < 1} < leastMeasure + ENNReal.ofReal e ∧
          ∀ x ∈ Set.Icc 0 d, pv s N x ≤ 1
    · obtain ⟨d, hd, h⟩ := h
      exact caseA hd h
    · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨4 / Real.log 2, 0, fun n hn _ => ?_⟩
      obtain ⟨f, hf, hv⟩ := caseB (n := n) (fun d hd _ => by
        by_contra h2
        push Not at h2
        exact h ⟨d, hd, h2⟩) (by omega)
      refine ⟨f, hf, hv.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      rw [div_le_div_iff_of_pos_right hn0, div_mul_eq_mul_div, le_div_iff₀ hl2]
      linarith
  obtain ⟨C₀, n₀, H⟩ := key
  obtain ⟨C, hC, h⟩ := finish H
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨f, hf, hv⟩ := h n hn
  exact ⟨f, hf, iInf_le _ (⟨f, n, by omega, hf⟩ : {f : ℝ[X] // ∃ n : ℕ, 1 ≤ n ∧ Admissible n f}),
    hv⟩

end Erdos1038.DegreeRate
