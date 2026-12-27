import Mathlib

open Set Filter Topology Polynomial

namespace Erdos671.CommonPoint

abbrev Seg : Type := Set.Icc (-1 : ℝ) 1

noncomputable def ell (X : Finset Seg) (c t : Seg) : ℝ :=
  ∏ d ∈ X.erase c, ((t : ℝ) - d) / ((c : ℝ) - d)

noncomputable def lam (X : Finset Seg) (t : Seg) : ℝ :=
  ∑ c ∈ X, |ell X c t|

noncomputable def interp (X : Finset Seg) (f : C(Seg, ℝ)) (t : Seg) : ℝ :=
  ∑ c ∈ X, f c * ell X c t

noncomputable def row (x : ℕ → Seg) (n : ℕ) : Finset Seg :=
  (Finset.range n).image x

lemma ell_continuous (X : Finset Seg) (c : Seg) : Continuous (ell X c) := by
  unfold ell
  fun_prop

lemma lam_continuous (X : Finset Seg) : Continuous (lam X) := by
  have := ell_continuous X
  unfold lam
  fun_prop

lemma interp_continuous (X : Finset Seg) (f : C(Seg, ℝ)) : Continuous (interp X f) := by
  have := ell_continuous X
  unfold interp
  fun_prop

lemma ell_self (X : Finset Seg) (c : Seg) : ell X c c = 1 := by
  refine Finset.prod_eq_one fun d hd => div_self ?_
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hd) (Subtype.ext h.symm)

lemma ell_of_ne (X : Finset Seg) {c s : Seg} (hs : s ∈ X) (hne : s ≠ c) : ell X c s = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hs⟩) (by simp)

lemma lam_node (X : Finset Seg) (p : Seg) (hp : p ∈ X) : lam X p = 1 := by
  unfold lam
  rw [Finset.sum_eq_single p]
  · rw [ell_self, abs_one]
  · intro c _ hc
    rw [ell_of_ne X hp hc.symm, abs_zero]
  · exact fun h => absurd hp h

lemma lam_nonneg (X : Finset Seg) (t : Seg) : 0 ≤ lam X t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma ell_eval (X : Finset Seg) (c t : Seg) :
    ell X c t = (Lagrange.basis X (fun s : Seg => (s : ℝ)) c).eval (t : ℝ) := by
  simp [ell, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, div_eq_inv_mul]

lemma sum_poly (X : Finset Seg) (q : ℝ[X]) (hq : q.degree < X.card) (t : Seg) :
    ∑ c ∈ X, q.eval (c : ℝ) * ell X c t = q.eval (t : ℝ) := by
  have h := Lagrange.eq_interpolate (s := X) (v := fun s : Seg => (s : ℝ))
    Subtype.val_injective.injOn hq
  conv_rhs => rw [h]
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, ell_eval]

lemma interp_err (X : Finset Seg) (f : C(Seg, ℝ)) (q : ℝ[X]) (hq : q.degree < X.card) (δ : ℝ)
    (hδ : ∀ s : Seg, |f s - q.eval (s : ℝ)| ≤ δ) (t : Seg) :
    |interp X f t - f t| ≤ (1 + lam X t) * δ := by
  have h1 : interp X f t - f t =
      ∑ c ∈ X, (f c - q.eval (c : ℝ)) * ell X c t - (f t - q.eval (t : ℝ)) := by
    have := sum_poly X q hq t
    simp only [sub_mul, Finset.sum_sub_distrib, this, interp]
    ring
  have h2 : |∑ c ∈ X, (f c - q.eval (c : ℝ)) * ell X c t| ≤ lam X t * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold lam
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hδ c) (abs_nonneg _)
  rw [h1]
  refine (abs_sub _ _).trans ?_
  linarith [hδ t]

lemma ell_new (X : Finset Seg) (a t : Seg) (ha : a ∉ X) :
    ell (insert a X) a t = (∏ d ∈ X, ((t : ℝ) - d)) / ∏ d ∈ X, ((a : ℝ) - d) := by
  unfold ell
  rw [Finset.erase_insert ha, Finset.prod_div_distrib]

lemma punctured (p : Seg) : (𝓝[≠] p).NeBot := by
  have : ConnectedSpace Seg := Subtype.connectedSpace (isConnected_Icc (by norm_num))
  have : Nontrivial Seg :=
    ⟨⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, fun h => by
      have := congrArg Subtype.val h
      norm_num at this⟩⟩
  exact ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space p

lemma exists_off (X : Finset Seg) (p : Seg) (V : Set Seg) (hV : V ∈ 𝓝 p) :
    ∃ z ∈ V, z ∉ X := by
  have := punctured p
  exact (infinite_of_mem_nhds p hV).exists_notMem_finset X

lemma ball_conn (p : Seg) (r : ℝ) : IsPreconnected (Metric.ball p r) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have : (Subtype.val '' (Metric.ball p r) : Set ℝ) = Metric.ball (p : ℝ) r ∩ Set.Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z, h2⟩, h1, rfl⟩
  rw [this]
  exact ((convex_ball _ _).inter (convex_Icc _ _)).isPreconnected

lemma step (X : Finset Seg) (p : Seg) (hp : p ∈ X) (V : Set Seg) (hV : V ∈ 𝓝 p) (K : ℝ)
    (hK : 1 < K) :
    ∃ a y : Seg, a ∉ X ∧ y ∈ V ∧ y ∉ insert a X ∧ lam (insert a X) y = K := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨z, hz, hzX⟩ := exists_off X p _ (Metric.ball_mem_nhds p hr)
  obtain ⟨w, hw⟩ : ∃ w : Seg → ℝ, w = fun t : Seg => ∏ d ∈ X, ((t : ℝ) - d) := ⟨_, rfl⟩
  have wc : Continuous w := by
    rw [hw]
    fun_prop
  have wne : ∀ t, t ∉ X → w t ≠ 0 := by
    intro t ht
    rw [hw]
    refine Finset.prod_ne_zero_iff.mpr fun d hd => sub_ne_zero.mpr fun h => ht ?_
    rw [Subtype.ext h]
    exact hd
  have wp : w p = 0 := by
    rw [hw]
    exact Finset.prod_eq_zero hp (sub_self _)
  have hK0 : 0 < K := by linarith
  have hpos : 0 < |w z| / K := div_pos (abs_pos.mpr (wne z hzX)) hK0
  have hev : ∀ᶠ t in 𝓝 p, |w t| < |w z| / K :=
    wc.abs.continuousAt.eventually_lt continuousAt_const (by simpa [wp] using hpos)
  obtain ⟨a, ha, haX⟩ := exists_off X p _ hev
  have hwa := abs_pos.mpr (wne a haX)
  have hz' : K < lam (insert a X) z := by
    have h1 : |ell (insert a X) a z| ≤ lam (insert a X) z :=
      Finset.single_le_sum (f := fun c => |ell (insert a X) c z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_insert_self a X)
    have h2 : |ell (insert a X) a z| = |w z| / |w a| := by
      rw [ell_new X a z haX, abs_div, hw]
    have h3 : K < |w z| / |w a| := by
      rw [lt_div_iff₀ hwa, mul_comm]
      exact (lt_div_iff₀ hK0).mp ha
    linarith
  have hp' : lam (insert a X) p = 1 := lam_node _ _ (Finset.mem_insert_of_mem hp)
  obtain ⟨y, hy, hyK⟩ := (ball_conn p r).intermediate_value (Metric.mem_ball_self hr) hz
    (lam_continuous (insert a X)).continuousOn ⟨by rw [hp']; exact hK.le, hz'.le⟩
  refine ⟨a, y, haX, hrV hy, fun hyX => ?_, hyK⟩
  rw [lam_node _ _ hyX] at hyK
  linarith

lemma row_congr {x g : ℕ → Seg} {n : ℕ} (h : ∀ k < n, x k = g k) : row x n = row g n :=
  Finset.image_congr fun k hk => h k (Finset.mem_range.mp hk)

lemma mem_row (x : ℕ → Seg) {i n : ℕ} (h : i < n) : x i ∈ row x n :=
  Finset.mem_image_of_mem x (Finset.mem_range.mpr h)

lemma row_succ (x : ℕ → Seg) (n : ℕ) : row x (n + 1) = insert (x n) (row x n) := by
  simp [row, Finset.range_add_one, Finset.image_insert]

lemma row_card {x : ℕ → Seg} (hx : Function.Injective x) (n : ℕ) : (row x n).card = n := by
  rw [row, Finset.card_image_of_injective _ hx, Finset.card_range]

lemma inj_succ {g : ℕ → Seg} {n : ℕ} (h : Set.InjOn g (Set.Iio n)) (hn : g n ∉ row g n) :
    Set.InjOn g (Set.Iio (n + 1)) := by
  intro a ha b hb hab
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
  · exact h ha hb hab
  · subst hb
    exact absurd (hab ▸ mem_row g ha) hn
  · subst ha
    exact absurd (hab.symm ▸ mem_row g hb) hn
  · rw [ha, hb]

lemma extend (s i κ : ℕ) (hi : i ≤ s) (g : ℕ → Seg) (hg : Set.InjOn g (Set.Iio (2 * s + 1))) :
    ∃ g' : ℕ → Seg, Set.InjOn g' (Set.Iio (2 * (s + 1) + 1)) ∧ (∀ k < 2 * s + 1, g' k = g k) ∧
      dist (g' (2 * s + 2)) (g' i) < 1 / ((s : ℝ) + 1) ∧
      (∀ m, i < m → m ≤ 2 * s + 1 → lam (row g' m) (g' (2 * s + 2)) < 2) ∧
      lam (row g' (2 * s + 2)) (g' (2 * s + 2)) = κ + 2 := by
  have hV : ∀ᶠ t in 𝓝 (g i), dist t (g i) < 1 / ((s : ℝ) + 1) ∧
      ∀ m ∈ Set.Ioc i (2 * s + 1), lam (row g m) t < 2 := by
    refine Filter.Eventually.and (Metric.ball_mem_nhds _ (by positivity))
      ((Set.finite_Ioc i (2 * s + 1)).eventually_all.mpr fun m hm => ?_)
    refine (lam_continuous _).continuousAt.eventually_lt continuousAt_const ?_
    rw [lam_node _ _ (mem_row g hm.1)]
    norm_num
  obtain ⟨a, y, haX, hyV, hyX, hyK⟩ := step (row g (2 * s + 1)) (g i) (mem_row g (by omega)) _ hV
    ((κ : ℝ) + 2) (by have : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
                      linarith)
  obtain ⟨g', h1, h2, h3⟩ : ∃ g' : ℕ → Seg, (∀ k < 2 * s + 1, g' k = g k) ∧
      g' (2 * s + 1) = a ∧ g' (2 * s + 2) = y :=
    ⟨fun k => if k = 2 * s + 1 then a else if k = 2 * s + 2 then y else g k, by
      intro k hk
      simp [show k ≠ 2 * s + 1 by omega, show k ≠ 2 * s + 2 by omega], by simp, by simp⟩
  have r1 : ∀ m ≤ 2 * s + 1, row g' m = row g m := fun m hm =>
    row_congr fun k hk => h1 k (by omega)
  have r2 : row g' (2 * s + 2) = insert a (row g (2 * s + 1)) := by
    rw [row_succ g' (2 * s + 1), h2, r1 _ le_rfl]
  have i1 : Set.InjOn g' (Set.Iio (2 * s + 1)) := by
    intro b hb c hc hbc
    rw [h1 b hb, h1 c hc] at hbc
    exact hg hb hc hbc
  have i2 : Set.InjOn g' (Set.Iio (2 * s + 2)) :=
    inj_succ i1 (by rw [h2, r1 _ le_rfl]; exact haX)
  refine ⟨g', inj_succ (n := 2 * s + 2) i2 (by rw [h3, r2]; exact hyX), h1, ?_, ?_, ?_⟩
  · rw [h3, h1 i (by omega)]
    exact hyV.1
  · intro m hm hm'
    rw [h3, r1 m hm']
    exact hyV.2 m ⟨hm, hm'⟩
  · rw [h3, r2]
    exact hyK

lemma exists_seq : ∃ x : ℕ → Seg, Function.Injective x ∧
    ∀ (j κ T : ℕ) (U : Set Seg), U ∈ 𝓝 (x j) → ∃ j' : ℕ, j < j' ∧ T < j' ∧ x j' ∈ U ∧
      (∀ m, j < m → m < j' → lam (row x m) (x j') < 2) ∧
      lam (row x j') (x j') = κ + 2 := by
  have : Nonempty Seg := ⟨⟨0, by norm_num⟩⟩
  have H := fun s : ℕ => extend s (Nat.unpair s).1 (Nat.unpair (Nat.unpair s).2).1
    (Nat.unpair_left_le s)
  choose! nx h1 h2 h3 h4 h5 using H
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Seg, ∀ s, G (s + 1) = nx s (G s) :=
    ⟨fun s => Nat.rec (fun _ => ⟨0, by norm_num⟩) (fun s g => nx s g) s, fun _ => rfl⟩
  have hinj : ∀ s, Set.InjOn (G s) (Set.Iio (2 * s + 1)) := by
    intro s
    induction s with
    | zero =>
      intro a ha b hb _
      simp only [Set.mem_Iio] at ha hb
      omega
    | succ s ih =>
      rw [hG]
      exact h1 s _ ih
  have hag : ∀ s d k, k < 2 * s + 1 → G (s + d) k = G s k := by
    intro s d
    induction d with
    | zero => exact fun _ _ => rfl
    | succ d ih =>
      intro k hk
      rw [← Nat.add_assoc, hG, h2 _ _ (hinj _) k (by omega)]
      exact ih k hk
  obtain ⟨x, hxG⟩ : ∃ x : ℕ → Seg, ∀ k, x k = G k k := ⟨fun k => G k k, fun _ => rfl⟩
  have hx : ∀ s k, k < 2 * s + 1 → x k = G s k := by
    intro s k hk
    have e1 := hag k s k (by omega)
    have e2 := hag s k k hk
    rw [Nat.add_comm s k] at e2
    rw [hxG, ← e1, e2]
  refine ⟨x, ?_, ?_⟩
  · intro a b hab
    refine hinj (a + b) (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) ?_
    rw [← hx (a + b) a (by omega), ← hx (a + b) b (by omega), hab]
  · intro j κ T U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    obtain ⟨s, hs⟩ : ∃ s, s = Nat.pair j (Nat.pair κ (T + n)) := ⟨_, rfl⟩
    have hs1 : (Nat.unpair s).1 = j := by simp [hs]
    have hs2 : (Nat.unpair (Nat.unpair s).2).1 = κ := by simp [hs]
    have hsT : T + n ≤ s := by
      rw [hs]
      exact (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
    have hsj : j ≤ s := by
      rw [hs]
      exact Nat.left_le_pair _ _
    have e : ∀ k, k < 2 * (s + 1) + 1 → x k = nx s (G s) k := fun k hk => by
      rw [hx (s + 1) k hk, hG]
    have e' : ∀ m, m ≤ 2 * s + 3 → row x m = row (nx s (G s)) m := fun m hm =>
      row_congr fun k hk => e k (by omega)
    have q3 := h3 s _ (hinj s)
    have q4 := h4 s _ (hinj s)
    have q5 := h5 s _ (hinj s)
    rw [hs1] at q3 q4
    rw [hs2] at q5
    refine ⟨2 * s + 2, by omega, by omega, hrU ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, e _ (by omega), e j (by omega)]
      refine q3.trans (lt_of_le_of_lt ?_ hn)
      have : (n : ℝ) ≤ s := by exact_mod_cast (show n ≤ s by omega)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · intro m hm hm'
      rw [e' m (by omega), e _ (by omega)]
      exact q4 m hm (by omega)
    · rw [e' _ (by omega), e _ (by omega)]
      exact q5

lemma threshold (F : Set C(Seg, ℝ)) (hF : IsCompact F) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ n, T ≤ n → ∀ f ∈ F, ∃ q : ℝ[X], q.degree < n ∧
      ∀ t : Seg, |f t - q.eval (t : ℝ)| ≤ δ := by
  refine hF.induction_on (p := fun F => ∃ T : ℕ, ∀ n, T ≤ n → ∀ f ∈ F, ∃ q : ℝ[X],
    q.degree < n ∧ ∀ t : Seg, |f t - q.eval (t : ℝ)| ≤ δ) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨T, hT⟩
    exact ⟨T, fun n hn f hf => hT n hn f (hst hf)⟩
  · rintro s t ⟨T, hT⟩ ⟨T', hT'⟩
    refine ⟨max T T', fun n hn f hf => ?_⟩
    rcases hf with hf | hf
    · exact hT n ((le_max_left _ _).trans hn) f hf
    · exact hT' n ((le_max_right _ _).trans hn) f hf
  · intro f _
    obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap (-1) 1 f (δ / 2) (by positivity)
    refine ⟨Metric.ball f (δ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds f
      (by positivity)), q.natDegree + 1, fun n hn g hg => ⟨q, ?_, fun t => ?_⟩⟩
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast (show q.natDegree < n by omega))
    · have a1 : |q.eval (t : ℝ) - f t| ≤ δ / 2 := by
        have := (ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn _ - f) t).trans hq.le
        simpa using this
      have a2 : |g t - f t| ≤ δ / 2 := by
        have := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) t).trans
          (Metric.mem_ball.mp hg).le
        rwa [Real.dist_eq] at this
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma between (J : ℕ → ℕ) (hJ : StrictMono J) (k₀ n : ℕ) (h : J k₀ < n) :
    ∃ k, k₀ ≤ k ∧ J k < n ∧ n ≤ J (k + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ k, k₀ ≤ k → J k < n := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih => exact hc k hk ih
  exact absurd (this (k₀ + n) (by omega)) (not_lt.mpr ((Nat.le_add_left n k₀).trans hJ.le_apply))

lemma next_ball (x : ℕ → Seg) (hx : ∀ (j κ T : ℕ) (U : Set Seg), U ∈ 𝓝 (x j) →
    ∃ j' : ℕ, j < j' ∧ T < j' ∧ x j' ∈ U ∧ (∀ m, j < m → m < j' → lam (row x m) (x j') < 2) ∧
      lam (row x j') (x j') = κ + 2) (T k j : ℕ) (B : Set Seg) (hB : B ∈ 𝓝 (x j)) :
    ∃ (j' : ℕ) (B' : Set Seg), B' ∈ 𝓝 (x j') ∧ IsClosed B' ∧ B' ⊆ B ∧ j < j' ∧ T < j' ∧
      ∀ t ∈ B', (∀ m, j < m → m < j' → lam (row x m) t < 2) ∧
        (k : ℝ) + 1 < lam (row x j') t ∧ lam (row x j') t < k + 3 := by
  obtain ⟨j', h1, h2, h3, h4, h5⟩ := hx j k T (interior B) (interior_mem_nhds.mpr hB)
  have ev : ∀ᶠ t in 𝓝 (x j'), t ∈ B ∧ (∀ m ∈ Set.Ioo j j', lam (row x m) t < 2) ∧
      (k : ℝ) + 1 < lam (row x j') t ∧ lam (row x j') t < k + 3 := by
    refine Filter.Eventually.and (mem_interior_iff_mem_nhds.mp h3) (Filter.Eventually.and
      ((Set.finite_Ioo j j').eventually_all.mpr fun m hm => ?_) (Filter.Eventually.and ?_ ?_))
    · exact (lam_continuous _).continuousAt.eventually_lt continuousAt_const (h4 m hm.1 hm.2)
    · exact continuousAt_const.eventually_lt (lam_continuous _).continuousAt
        (by rw [h5]; linarith)
    · exact (lam_continuous _).continuousAt.eventually_lt continuousAt_const
        (by rw [h5]; linarith)
  obtain ⟨B', hB', hc, hs⟩ := exists_mem_nhds_isClosed_subset ev
  exact ⟨j', B', hB', hc, fun t ht => (hs ht).1, h1, h2, fun t ht =>
    ⟨fun m hm hm' => (hs ht).2.1 m ⟨hm, hm'⟩, (hs ht).2.2⟩⟩

lemma part_a : ∃ x : ℕ → Seg, Function.Injective x ∧
    ∀ F : ℕ → Set C(Seg, ℝ), (∀ j, IsCompact (F j)) →
      ∃ t : Seg, (∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (row x n) t) ∧
        ∀ j, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ F j, |interp (row x n) f t - f t| < ε := by
  obtain ⟨x, hinj, hx⟩ := exists_seq
  refine ⟨x, hinj, fun F hF => ?_⟩
  have hT := fun k : ℕ => threshold (Set.accumulate F k) (isCompact_accumulate hF k)
    (1 / ((k : ℝ) + 4) ^ 2) (by positivity)
  choose T hT using hT
  have hN := fun k : ℕ => next_ball x hx (T k) k
  choose! nj nB c1 c2 c3 c4 c5 c6 using hN
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℕ → ℕ × Set Seg, S 0 = (0, Set.univ) ∧
      ∀ k, S (k + 1) = (nj k (S k).1 (S k).2, nB k (S k).1 (S k).2) :=
    ⟨fun k => Nat.rec (0, Set.univ) (fun k p => (nj k p.1 p.2, nB k p.1 p.2)) k, rfl, fun _ => rfl⟩
  have hn : ∀ k, (S k).2 ∈ 𝓝 (x (S k).1) := by
    intro k
    induction k with
    | zero => simp [hS0]
    | succ k ih =>
      rw [hS]
      exact c1 k _ _ ih
  have hcl : ∀ k, IsClosed (S k).2 := by
    intro k
    cases k with
    | zero => simp [hS0]
    | succ k =>
      rw [hS]
      exact c2 k _ _ (hn k)
  have hsub : ∀ k, (S (k + 1)).2 ⊆ (S k).2 := by
    intro k
    rw [hS]
    exact c3 k _ _ (hn k)
  have hJ : StrictMono fun k => (S k).1 := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [hS k]
    exact c4 k _ _ (hn k)
  have hJT : ∀ k, T k < (S (k + 1)).1 := by
    intro k
    rw [hS]
    exact c5 k _ _ (hn k)
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => (S k).2) hsub (fun k => ⟨_, mem_of_mem_nhds (hn k)⟩) (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at ht
  have key : ∀ k, (∀ m, (S k).1 < m → m < (S (k + 1)).1 → lam (row x m) t < 2) ∧
      (k : ℝ) + 1 < lam (row x (S (k + 1)).1) t ∧ lam (row x (S (k + 1)).1) t < k + 3 := by
    intro k
    have := ht (k + 1)
    simp only [hS k] at this ⊢
    exact c6 k _ _ (hn k) t this
  refine ⟨t, fun K N => ?_, fun j ε hε => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_ge K
    refine ⟨(S (m + N + 1)).1, ?_, ?_⟩
    · have := hJ.le_apply (x := m + N + 1)
      omega
    · have := (key (m + N)).2.1
      push_cast at this
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    refine ⟨(S (m + j + 1)).1 + 1, fun n hn' f hf => ?_⟩
    obtain ⟨k, hk, hk1, hk2⟩ := between _ hJ (m + j + 1) n (by omega)
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hlam : lam (row x n) t < (i : ℝ) + 4 := by
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      rcases hk2.lt_or_eq with h | h
      · linarith [(key (i + 1)).1 n hk1 h]
      · have := (key (i + 1)).2.2
        rw [← h] at this
        push_cast at this
        linarith
    obtain ⟨q, hq, hqf⟩ := hT i n (by have := hJT i; omega) f
      (Set.mem_accumulate.mpr ⟨j, by omega, hf⟩)
    have herr := interp_err (row x n) f q (by rw [row_card hinj]; exact hq) _ hqf t
    have hi : (m : ℝ) ≤ i := by exact_mod_cast (show m ≤ i by omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h4 : (0 : ℝ) < (i : ℝ) + 4 := by linarith
    calc |interp (row x n) f t - f t| ≤ (1 + lam (row x n) t) * (1 / ((i : ℝ) + 4) ^ 2) := herr
      _ ≤ (2 * ((i : ℝ) + 4)) * (1 / ((i : ℝ) + 4) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / ((i : ℝ) + 4) := by field_simp
      _ < ε := by
        rw [div_lt_iff₀ h4]
        rw [div_lt_iff₀ hε] at hm
        nlinarith

lemma interp_add (X : Finset Seg) (f g : C(Seg, ℝ)) (t : Seg) :
    interp X (f + g) t = interp X f t + interp X g t := by
  simp [interp, add_mul, Finset.sum_add_distrib]

lemma interp_smul (X : Finset Seg) (c : ℝ) (f : C(Seg, ℝ)) (t : Seg) :
    interp X (c • f) t = c * interp X f t := by
  simp [interp, Finset.mul_sum, mul_assoc]

lemma interp_le (X : Finset Seg) (f : C(Seg, ℝ)) (t : Seg) :
    |interp X f t| ≤ lam X t * ‖f‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold lam
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm c) (abs_nonneg _)

lemma sign_fun (X : Finset Seg) (t : Seg) :
    ∃ h : C(Seg, ℝ), ‖h‖ ≤ 1 ∧ interp X h t = lam X t := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Seg → ℝ, σ = fun c => if 0 ≤ ell X c t then 1 else -1 := ⟨_, rfl⟩
  have hb : ∀ c, -1 ≤ σ c ∧ σ c ≤ 1 := by
    intro c
    rw [hσ]
    dsimp only
    split_ifs <;> norm_num
  have hc : Continuous fun s => max (-1 : ℝ) (min 1 (∑ c ∈ X, σ c * ell X c s)) := by
    have := ell_continuous X
    fun_prop
  refine ⟨⟨_, hc⟩, ?_, ?_⟩
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro s
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · refine Finset.sum_congr rfl fun c hcX => ?_
    have h1 : ∑ d ∈ X, σ d * ell X d c = σ c := by
      rw [Finset.sum_eq_single c]
      · rw [ell_self, mul_one]
      · intro d _ hdc
        rw [ell_of_ne X hcX hdc.symm, mul_zero]
      · exact fun h => absurd hcX h
    rw [ContinuousMap.coe_mk, h1, min_eq_right (hb c).2, max_eq_right (hb c).1, hσ]
    dsimp only
    split_ifs with hh
    · rw [one_mul, abs_of_nonneg hh]
    · rw [abs_of_neg (not_le.mp hh)]
      ring

lemma cover (X : ℕ → Finset Seg)
    (hX : ∀ (t : Seg) (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (X n) t) (R : ℝ) (N : ℕ) :
    ∃ (H : Set C(Seg, ℝ)) (Λ : ℝ), H.Finite ∧ 1 ≤ Λ ∧ (∀ h ∈ H, ‖h‖ ≤ 1) ∧
      ∀ t : Seg, ∃ h ∈ H, ∃ n ≥ N, lam (X n) t ≤ Λ ∧ R < |interp (X n) h t| := by
  suffices h : ∃ (H : Set C(Seg, ℝ)) (Λ : ℝ), H.Finite ∧ 1 ≤ Λ ∧ (∀ h ∈ H, ‖h‖ ≤ 1) ∧
      ∀ t ∈ (Set.univ : Set Seg), ∃ h ∈ H, ∃ n ≥ N, lam (X n) t ≤ Λ ∧
        R < |interp (X n) h t| by simpa using h
  refine isCompact_univ.induction_on (p := fun U : Set Seg => ∃ (H : Set C(Seg, ℝ)) (Λ : ℝ),
    H.Finite ∧ 1 ≤ Λ ∧ (∀ h ∈ H, ‖h‖ ≤ 1) ∧ ∀ t ∈ U, ∃ h ∈ H, ∃ n ≥ N, lam (X n) t ≤ Λ ∧
      R < |interp (X n) h t|) ⟨∅, 1, by simp⟩ ?_ ?_ ?_
  · rintro U V hUV ⟨H, Λ, a, b, c, d⟩
    exact ⟨H, Λ, a, b, c, fun t ht => d t (hUV ht)⟩
  · rintro U V ⟨H, Λ, a, b, c, d⟩ ⟨H', Λ', a', b', c', d'⟩
    refine ⟨H ∪ H', max Λ Λ', a.union a', b.trans (le_max_left _ _), ?_, ?_⟩
    · rintro h (hh | hh)
      · exact c h hh
      · exact c' h hh
    · rintro t (ht | ht)
      · obtain ⟨h, hh, n, hn, h1, h2⟩ := d t ht
        exact ⟨h, Or.inl hh, n, hn, h1.trans (le_max_left _ _), h2⟩
      · obtain ⟨h, hh, n, hn, h1, h2⟩ := d' t ht
        exact ⟨h, Or.inr hh, n, hn, h1.trans (le_max_right _ _), h2⟩
  · intro p _
    obtain ⟨n, hn, hlam⟩ := hX p R N
    obtain ⟨h, hh1, hh2⟩ := sign_fun (X n) p
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (lam_continuous (X n)).continuousOn
    refine ⟨{t | R < |interp (X n) h t|}, mem_nhdsWithin_of_mem_nhds ?_, {h}, max 1 C,
      Set.finite_singleton h, le_max_left _ _, by simpa using hh1, fun t ht =>
        ⟨h, rfl, n, hn, ?_, ht⟩⟩
    · refine (isOpen_lt continuous_const (interp_continuous (X n) h).abs).mem_nhds ?_
      change R < |interp (X n) h p|
      rw [hh2, abs_of_nonneg (lam_nonneg _ _)]
      exact hlam
    · exact ((le_abs_self _).trans (hC t (Set.mem_univ t))).trans (le_max_right _ _)

lemma pick (X : ℕ → Finset Seg) (H : Set C(Seg, ℝ)) (c Λ : ℝ) (hc : 0 < c) (k : ℕ) (t : Seg)
    (hH : ∃ h ∈ H, ∃ n ≥ k, lam (X n) t ≤ Λ ∧ 2 * ((k : ℝ) + 1) / c < |interp (X n) h t|)
    (s : C(Seg, ℝ)) :
    ∃ g ∈ insert 0 H, ∃ n ≥ k, lam (X n) t ≤ Λ ∧ (k : ℝ) + 1 ≤ |interp (X n) (s + c • g) t| := by
  obtain ⟨h, hh, n, hn, h1, h2⟩ := hH
  by_cases hs : (k : ℝ) + 1 ≤ |interp (X n) s t|
  · exact ⟨0, Set.mem_insert _ _, n, hn, h1, by simpa using hs⟩
  · refine ⟨h, Set.mem_insert_of_mem _ hh, n, hn, h1, ?_⟩
    rw [div_lt_iff₀ hc] at h2
    rw [interp_add, interp_smul]
    have h3 : |c * interp (X n) h t| = |interp (X n) h t| * c := by
      rw [abs_mul, abs_of_pos hc, mul_comm]
    have h4 := abs_sub_abs_le_abs_add (c * interp (X n) h t) (interp (X n) s t)
    rw [add_comm (interp (X n) s t)]
    push Not at hs
    linarith

lemma part_b (X : ℕ → Finset Seg)
    (hX : ∀ (t : Seg) (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (X n) t) :
    ∃ F : Set C(Seg, ℝ), IsCompact F ∧
      ∀ t : Seg, ∃ f ∈ F, ∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < |interp (X n) f t| := by
  have hc := fun (k : ℕ) (c : ℝ) => cover X hX (2 * ((k : ℝ) + 1) / c) k
  choose H Λ d1 d2 d3 d4 using hc
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℕ → ℝ, c 0 = 1 ∧
      ∀ k, c (k + 1) = min (c k / 2) (1 / (2 * Λ k (c k))) :=
    ⟨fun k => Nat.rec 1 (fun k r => min (r / 2) (1 / (2 * Λ k r))) k, rfl, fun _ => rfl⟩
  have hpos : ∀ k, 0 < c k := by
    intro k
    induction k with
    | zero =>
      rw [hc0]
      exact one_pos
    | succ k ih =>
      rw [hc]
      have := d2 k (c k)
      exact lt_min (by positivity) (by positivity)
  have hhalf : ∀ k, c (k + 1) ≤ c k / 2 := fun k => by
    rw [hc]
    exact min_le_left _ _
  have hΛ : ∀ k, Λ k (c k) * (2 * c (k + 1)) ≤ 1 := by
    intro k
    have h1 : (0 : ℝ) < 2 * Λ k (c k) := by linarith [d2 k (c k)]
    have h2 : c (k + 1) ≤ 1 / (2 * Λ k (c k)) := by
      rw [hc]
      exact min_le_right _ _
    rw [le_div_iff₀ h1] at h2
    linarith
  have hgeo : ∀ k, c k ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [hc0]
    | succ k ih =>
      rw [pow_succ]
      linarith [hhalf k]
  obtain ⟨P, hP⟩ : ∃ P : Set (ℕ → C(Seg, ℝ)),
      P = Set.univ.pi fun k => insert 0 (H k (c k)) := ⟨_, rfl⟩
  have hnorm : ∀ g ∈ P, ∀ k, ‖c k • g k‖ ≤ c k := by
    intro g hg k
    rw [hP] at hg
    have h1 : ‖g k‖ ≤ 1 := by
      rcases hg k (Set.mem_univ k) with h | h
      · rw [h, norm_zero]
        exact zero_le_one
      · exact d3 _ _ _ h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos k)]
    nlinarith [hpos k]
  have hsum : Summable c :=
    Summable.of_nonneg_of_le (fun k => (hpos k).le) hgeo summable_geometric_two
  have hPc : IsCompact P := by
    rw [hP]
    exact isCompact_univ_pi fun k => ((d1 k (c k)).insert 0).isCompact
  refine ⟨(fun g : ℕ → C(Seg, ℝ) => ∑' k, c k • g k) '' P, hPc.image_of_continuousOn
    (continuousOn_tsum (fun k => ((continuous_apply k).const_smul (c k)).continuousOn) hsum
      fun k g hg => hnorm g hg k), fun t => ?_⟩
  have hp := fun k : ℕ => pick X (H k (c k)) (c k) (Λ k (c k)) (hpos k) k t (d4 k (c k) t)
  choose sel e1 n e2 e3 e4 using hp
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℕ → C(Seg, ℝ), S 0 = 0 ∧
      ∀ k, S (k + 1) = S k + c k • sel k (S k) :=
    ⟨fun k => Nat.rec 0 (fun k s => s + c k • sel k s) k, rfl, fun _ => rfl⟩
  have hgP : (fun k => sel k (S k)) ∈ P := by
    rw [hP]
    exact fun k _ => e1 k (S k)
  refine ⟨_, ⟨_, hgP, rfl⟩, fun K N => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ∑' k, c k • sel k (S k) := ⟨_, rfl⟩
  have hSsum : ∀ k, S k = ∑ i ∈ Finset.range k, c i • sel i (S i) := by
    intro k
    induction k with
    | zero => simp [hS0]
    | succ k ih => rw [hS, Finset.sum_range_succ, ← ih]
  have hlim : Tendsto S atTop (𝓝 f) := by
    have h1 : Summable fun k => c k • sel k (S k) :=
      Summable.of_norm_bounded hsum fun k => hnorm _ hgP k
    have h2 := h1.hasSum.tendsto_sum_nat
    rw [hf]
    exact h2.congr fun k => (hSsum k).symm
  have htail : ∀ k d, ‖S (k + d) - S k‖ ≤ 2 * c k - 2 * c (k + d) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : S (k + (d + 1)) - S k = (S (k + d) - S k) + c (k + d) • sel (k + d) (S (k + d)) := by
        rw [← Nat.add_assoc, hS]
        abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have h2 := hnorm _ hgP (k + d)
      have h3 := hhalf (k + d)
      rw [Nat.add_assoc] at h3
      linarith
  have hfS : ∀ k, ‖f - S k‖ ≤ 2 * c k := by
    intro k
    refine le_of_tendsto (((hlim.sub_const (S k)).norm)) (eventually_atTop.mpr ⟨k, fun m hm => ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    linarith [htail k d, hpos (k + d)]
  obtain ⟨m, hm⟩ := exists_nat_gt K
  obtain ⟨k, hk⟩ : ∃ k, k = m + N := ⟨_, rfl⟩
  have hkm : (m : ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  refine ⟨n k (S k), le_trans (by omega) (e2 k (S k)), ?_⟩
  change K < |interp (X (n k (S k))) (∑' k, c k • sel k (S k)) t|
  rw [← hf]
  have h1 := e4 k (S k)
  rw [← hS] at h1
  have h2 : interp (X (n k (S k))) f t =
      interp (X (n k (S k))) (S (k + 1)) t + interp (X (n k (S k))) (f - S (k + 1)) t := by
    rw [← interp_add]
    congr 1
    abel
  have h3 : |interp (X (n k (S k))) (f - S (k + 1)) t| ≤ 1 := by
    refine (interp_le _ _ _).trans (le_trans ?_ (hΛ k))
    exact mul_le_mul (e3 k (S k)) (hfS (k + 1)) (norm_nonneg _) (by linarith [d2 k (c k)])
  have h4 := abs_sub_abs_le_abs_add (interp (X (n k (S k))) (S (k + 1)) t)
    (interp (X (n k (S k))) (f - S (k + 1)) t)
  rw [h2]
  linarith

theorem common_point :
    (∃ x : ℕ → Seg, Function.Injective x ∧
      ∀ F : ℕ → Set C(Seg, ℝ), (∀ j, IsCompact (F j)) →
        ∃ t : Seg, (∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (row x n) t) ∧
          ∀ j, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ F j, |interp (row x n) f t - f t| < ε) ∧
    (∀ X : ℕ → Finset Seg, (∀ n, (X n).card = n) →
      (∀ (t : Seg) (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (X n) t) →
        ∃ F : Set C(Seg, ℝ), IsCompact F ∧
          ∀ t : Seg, ∃ f ∈ F, ∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < |interp (X n) f t|) :=
  ⟨part_a, fun X _ hX => part_b X hX⟩

theorem node_bounded (x : ℕ → Seg) (i n : ℕ) (h : i < n) : lam (row x n) (x i) = 1 :=
  lam_node _ _ (mem_row x h)

theorem single_function :
    ∃ x : ℕ → Seg, Function.Injective x ∧ ∀ f : C(Seg, ℝ), ∃ t : Seg,
      (∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (row x n) t) ∧
        Tendsto (fun n => interp (row x n) f t) atTop (𝓝 (f t)) := by
  obtain ⟨x, hx, h⟩ := part_a
  refine ⟨x, hx, fun f => ?_⟩
  obtain ⟨t, h1, h2⟩ := h (fun _ => {f}) fun _ => isCompact_singleton
  refine ⟨t, h1, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h2 0 ε hε
  exact ⟨N, fun n hn => hN n hn f rfl⟩

lemma holder_compact (C β : ℝ) (hβ : 0 < β) :
    IsCompact {f : C(Seg, ℝ) | (∀ s, |f s| ≤ C) ∧
      ∀ s u : Seg, |f s - f u| ≤ C * |(s : ℝ) - u| ^ β} := by
  have hb : Tendsto (fun r : ℝ => C * r ^ β) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const hβ.le).const_mul C).tendsto 0
    simpa [Real.zero_rpow hβ.ne'] using this
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_
    (Metric.equicontinuous_of_continuity_modulus _ hb _ fun s u f => f.2.2 s u)
  have h1 : IsCompact ((Set.univ.pi fun _ : Seg => Set.Icc (-C) C) ∩
      {g : Seg → ℝ | ∀ s u : Seg, |g s - g u| ≤ C * |(s : ℝ) - u| ^ β}) := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun u =>
      isClosed_le ((continuous_apply s).sub (continuous_apply u)).abs continuous_const
  convert h1 using 1
  ext g
  constructor
  · rintro ⟨f, ⟨hf1, hf2⟩, rfl⟩
    exact ⟨fun s _ => abs_le.mp (hf1 s), hf2⟩
  · rintro ⟨hg1, hg2⟩
    have hc : Continuous g := (Metric.equicontinuous_of_continuity_modulus _ hb
      (fun _ : Unit => g) fun s u _ => hg2 s u).continuous ()
    exact ⟨⟨g, hc⟩, ⟨fun s => abs_le.mpr (hg1 s (Set.mem_univ s)), hg2⟩, rfl⟩

theorem holder_functions :
    ∃ x : ℕ → Seg, Function.Injective x ∧ ∃ t : Seg,
      (∀ (K : ℝ) (N : ℕ), ∃ n ≥ N, K < lam (row x n) t) ∧
        ∀ f : C(Seg, ℝ), (∃ C α : ℝ, 0 < α ∧ ∀ s u : Seg, |f s - f u| ≤ C * |(s : ℝ) - u| ^ α) →
          Tendsto (fun n => interp (row x n) f t) atTop (𝓝 (f t)) := by
  obtain ⟨x, hx, h⟩ := part_a
  obtain ⟨t, h1, h2⟩ := h _ fun j : ℕ => holder_compact j (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, hx, t, h1, ?_⟩
  rintro f ⟨C, α, hα, hf⟩
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hα
  obtain ⟨b, hb⟩ := exists_nat_ge (|C| * 2 ^ α)
  obtain ⟨c, hc⟩ := exists_nat_ge ‖f‖
  have hj : ∀ m ≤ a + b + c, (m : ℝ) ≤ (a + b + c : ℕ) := fun m hm => by exact_mod_cast hm
  have hβ : 1 / (((a + b + c : ℕ) : ℝ) + 1) ≤ α :=
    (one_div_le_one_div_of_le (by positivity) (by linarith [hj a (by omega)])).trans ha.le
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := h2 (a + b + c) ε hε
  refine ⟨N, fun n hn => hN n hn f ⟨fun s => ?_, fun s u => ?_⟩⟩
  · exact (f.norm_coe_le_norm s).trans (hc.trans (hj c (by omega)))
  · obtain ⟨β, hβ'⟩ : ∃ β, β = 1 / (((a + b + c : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
    have hβ0 : 0 < β := by
      rw [hβ']
      positivity
    rw [← hβ'] at hβ ⊢
    refine (hf s u).trans ?_
    rcases (abs_nonneg ((s : ℝ) - u)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hα.ne', Real.zero_rpow hβ0.ne', mul_zero, mul_zero]
    · have h3 : |(s : ℝ) - u| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [s.2.1, s.2.2, u.2.1, u.2.2]
      have h4 : |(s : ℝ) - u| ^ α = |(s : ℝ) - u| ^ (α - β) * |(s : ℝ) - u| ^ β := by
        rw [← Real.rpow_add h0, sub_add_cancel]
      have h5 : |(s : ℝ) - u| ^ (α - β) ≤ 2 ^ α :=
        (Real.rpow_le_rpow h0.le h3 (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
      have h6 : C * |(s : ℝ) - u| ^ (α - β) ≤ (a + b + c : ℕ) := by
        refine le_trans ?_ (hb.trans (hj b (by omega)))
        exact mul_le_mul (le_abs_self C) h5 (Real.rpow_nonneg h0.le _) (abs_nonneg C)
      rw [h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg h0.le _)

end Erdos671.CommonPoint
