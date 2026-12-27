import Mathlib

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Pointwise

namespace Erdos120.CommonScales

universe u v

def HasScalesAt {X : Type u} [PseudoMetricSpace X] (d : ℕ → ℝ) (Z : Set X) (a : X) : Prop :=
  a ∈ Z ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ j₀ : ℕ,
    ∀ z ∈ Z, dist z a < ρ → ∀ j ≥ j₀, ∃ z' ∈ Z, d j / C ≤ dist z z' ∧ dist z z' ≤ C * d j

def BiLipschitzNear {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (a : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ K L : ℝ≥0, LipschitzOnWith K f (ball a r) ∧
    AntilipschitzWith L ((ball a r).domRestrict f)

noncomputable def subsetSums {V : Type u} [NormedAddCommGroup V] (b : ℕ → V) : Set V :=
  range fun e : ℕ → Bool => ∑' j, if e j then b j else 0

noncomputable def treeSums {V : Type u} [NormedAddCommGroup V] (c : List Bool → V) : Set V :=
  range fun e : ℕ → Bool => ∑' j, if e j then c (List.ofFn fun i : Fin j => e i) else 0

noncomputable def leftEnds (l : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | n + 1 => leftEnds l n ∪ (fun x => x + (l n - l (n + 1))) '' leftEnds l n

noncomputable def symmetricCantor (l : ℕ → ℝ) : Set ℝ :=
  ⋂ n, ⋃ x ∈ leftEnds l n, Icc x (x + l n)

lemma exists_net {X : Type u} [PseudoMetricSpace X] {r : ℝ} (hr : 0 < r) :
    ∃ N : Set X, (∀ g ∈ N, ∀ g' ∈ N, g ≠ g' → r ≤ dist g g') ∧ ∀ x, ∃ g ∈ N, dist x g ≤ r := by
  obtain ⟨N, hN⟩ := zorn_subset {N : Set X | N.Pairwise fun g g' => r ≤ dist g g'} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    exact (pairwise_sUnion hchain.directedOn).2 fun a ha => hc ha)
  refine ⟨N, fun g hg g' hg' h => hN.prop hg hg' h, fun x => ?_⟩
  by_contra! h
  have h1 : insert x N ∈ {N : Set X | N.Pairwise fun g g' => r ≤ dist g g'} := by
    refine pairwise_insert.2 ⟨hN.prop, fun g hg _ => ⟨(h g hg).le, ?_⟩⟩
    simpa [dist_comm] using (h g hg).le
  have h2 : x ∈ N := hN.le_of_ge h1 (subset_insert x N) (mem_insert x N)
  have := h x h2
  simp at this
  linarith

lemma exists_fast_subsequence {d : ℕ → ℝ} (hpos : ∀ j, 0 < d j) (hd : Tendsto d atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, 8 * ((j : ℝ) + 1) ^ 2 * d (φ (j + 1)) ≤ d (φ j) := by
  have h : ∀ n k : ℕ, ∃ l, k < l ∧ 8 * ((n : ℝ) + 1) ^ 2 * d l ≤ d k := by
    intro n k
    have h1 : Tendsto (fun l => 8 * ((n : ℝ) + 1) ^ 2 * d l) atTop (𝓝 0) := by
      simpa using hd.const_mul (8 * ((n : ℝ) + 1) ^ 2)
    obtain ⟨l, hl, hl'⟩ := ((h1.eventually (gt_mem_nhds (hpos k))).and (eventually_gt_atTop k)).exists
    exact ⟨l, hl', hl.le⟩
  choose g hg1 hg2 using h
  let φ : ℕ → ℕ := fun n => Nat.rec 0 (fun n k => g n k) n
  exact ⟨φ, strictMono_nat_of_lt_succ fun n => hg1 n (φ n), fun n => hg2 n (φ n)⟩

lemma exists_step {X : Type u} [PseudoMetricSpace X] {t K : ℝ} (ht : 0 < t) (hK : 1 ≤ K)
    {N Z : Set X} (hN : ∀ g ∈ N, ∀ g' ∈ N, g ≠ g' → 4 * K * t ≤ dist g g') {z : X} (hz : z ∈ Z)
    (hZ : ∃ z' ∈ Z, t / K ≤ dist z z' ∧ dist z z' ≤ K * t) :
    ∃ y ∈ Z, dist z y ≤ K * t ∧ ∀ g ∈ N, t / (2 * K) ≤ dist y g := by
  have hK0 : 0 < K := by linarith
  have hh : t / K = t / (2 * K) + t / (2 * K) := by field_simp; ring
  by_cases h : ∀ g ∈ N, t / (2 * K) ≤ dist z g
  · exact ⟨z, hz, by simpa using by positivity, h⟩
  · push Not at h
    obtain ⟨g, hg, hzg⟩ := h
    obtain ⟨z', hz', h1, h2⟩ := hZ
    refine ⟨z', hz', h2, fun g' hg' => ?_⟩
    by_cases hgg : g = g'
    · subst hgg
      have := dist_triangle_right z z' g
      linarith
    · have h3 := hN g hg g' hg' hgg
      have h4 := dist_triangle4 g z z' g'
      rw [dist_comm g z] at h4
      have h5 : t / (2 * K) ≤ K * t := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_pos ht hK0, mul_le_mul hK hK zero_le_one hK0.le]
      have h6 : 0 < K * t := by positivity
      linarith

lemma exists_chain {X : Type u} [PseudoMetricSpace X] {e : ℕ → ℝ} (he : ∀ j, 0 < e j) {m : ℕ}
    {K : ℝ} (hK : 1 ≤ K) (hdec : ∀ j ≥ m, 8 * K ^ 2 * e (j + 1) ≤ e j) {N : ℕ → Set X}
    (hN : ∀ j, ∀ g ∈ N j, ∀ g' ∈ N j, g ≠ g' → 4 * K * e j ≤ dist g g') {Z : Set X} {a : X}
    (ha : a ∈ Z) {ρ : ℝ} (hρ : 2 * K * e m < ρ)
    (hZ : ∀ z ∈ Z, dist z a < ρ → ∀ j ≥ m, ∃ z' ∈ Z, e j / K ≤ dist z z' ∧ dist z z' ≤ K * e j) :
    ∃ y : ℕ → X, (∀ k, y k ∈ Z) ∧ (∀ k l, k ≤ l → dist (y k) (y l) ≤ 2 * K * e (m + k)) ∧
      ∀ k, ∀ g ∈ N (m + k), e (m + k) / (2 * K) ≤ dist (y (k + 1)) g := by
  have hK0 : 0 < K := by linarith
  have hhalf : ∀ k, 2 * K * e (m + (k + 1)) ≤ K * e (m + k) := by
    intro k
    have h1 := hdec (m + k) (by omega)
    have h2 : 2 * e (m + k + 1) ≤ e (m + k) := by
      nlinarith [he (m + k + 1), mul_le_mul hK hK zero_le_one hK0.le]
    rw [← add_assoc]
    nlinarith
  have hs : ∀ (k : ℕ) (z : X), (z ∈ Z ∧ dist z a + 2 * K * e (m + k) ≤ 2 * K * e m) →
      ∃ y ∈ Z, dist z y ≤ K * e (m + k) ∧ ∀ g ∈ N (m + k), e (m + k) / (2 * K) ≤ dist y g := by
    rintro k z ⟨hz, hza⟩
    have h0 : 0 < 2 * K * e (m + k) := by have := he (m + k); positivity
    exact exists_step (he _) hK (hN _) hz (hZ z hz (by linarith) _ (by omega))
  choose! s hs1 hs2 hs3 using hs
  let y : ℕ → X := fun n => Nat.rec a (fun k z => s k z) n
  have hy : ∀ k, y (k + 1) = s k (y k) := fun k => rfl
  have inv : ∀ k, y k ∈ Z ∧ dist (y k) a + 2 * K * e (m + k) ≤ 2 * K * e m := by
    intro k
    induction k with
    | zero => exact ⟨ha, by simp [y]⟩
    | succ k ih =>
      refine ⟨hy k ▸ hs1 k _ ih, ?_⟩
      have h1 := hs2 k _ ih
      rw [← hy k] at h1
      have h2 := dist_triangle_left (y (k + 1)) a (y k)
      have h3 := hhalf k
      linarith [ih.2]
  have tel : ∀ k l, k ≤ l → dist (y k) (y l) + 2 * K * e (m + l) ≤ 2 * K * e (m + k) := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l _ ih =>
      have h1 := hs2 l _ (inv l)
      rw [← hy l] at h1
      have h2 := dist_triangle (y k) (y l) (y (l + 1))
      have h3 := hhalf l
      linarith
  refine ⟨y, fun k => (inv k).1, fun k l hkl => ?_, fun k => hy k ▸ hs3 k _ (inv k)⟩
  have h0 : 0 < 2 * K * e (m + l) := by have := he (m + l); positivity
  linarith [tel k l hkl]

lemma exists_limit {X : Type u} [PseudoMetricSpace X] [CompleteSpace X] {e : ℕ → ℝ}
    (he : ∀ j, 0 < e j) (he0 : Tendsto e atTop (𝓝 0)) {m : ℕ}
    {K : ℝ} (hK : 1 ≤ K) (hdec : ∀ j ≥ m, 8 * K ^ 2 * e (j + 1) ≤ e j) {N : ℕ → Set X}
    (hN : ∀ j, ∀ g ∈ N j, ∀ g' ∈ N j, g ≠ g' → 4 * K * e j ≤ dist g g') {Z : Set X}
    (hZc : IsClosed Z) {a : X} (ha : a ∈ Z) {ρ : ℝ} (hρ : 2 * K * e m < ρ)
    (hZ : ∀ z ∈ Z, dist z a < ρ → ∀ j ≥ m, ∃ z' ∈ Z, e j / K ≤ dist z z' ∧ dist z z' ≤ K * e j) :
    ∃ x ∈ Z, ∀ j ≥ m, ∀ g ∈ N j, e j / (4 * K) ≤ dist x g := by
  have hK0 : 0 < K := by linarith
  obtain ⟨y, hyZ, hyd, hyN⟩ := exists_chain he hK hdec hN ha hρ hZ
  have hb : Tendsto (fun k => 2 * K * e (m + k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => e (m + k)) atTop (𝓝 0) :=
      he0.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k m) tendsto_id)
    simpa using h1.const_mul (2 * K)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hyd hb)
  refine ⟨x, hZc.mem_of_tendsto hx (Eventually.of_forall hyZ), fun j hj g hg => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : dist (y (k + 1)) x ≤ 2 * K * e (m + (k + 1)) :=
    le_of_tendsto (tendsto_const_nhds.dist hx)
      ((eventually_ge_atTop (k + 1)).mono fun l hl => hyd _ _ hl)
  have h2 : 2 * K * e (m + (k + 1)) ≤ e (m + k) / (4 * K) := by
    rw [le_div_iff₀ (by positivity), ← add_assoc]
    nlinarith [hdec (m + k) (by omega)]
  have h3 : e (m + k) / (2 * K) = e (m + k) / (4 * K) + e (m + k) / (4 * K) := by
    field_simp; ring
  have h4 := dist_triangle (y (k + 1)) x g
  linarith [hyN k g hg]

lemma isClosed_avoiding {X : Type u} [PseudoMetricSpace X] (e : ℕ → ℝ) (m : ℕ) (K : ℝ)
    (N : ℕ → Set X) : IsClosed {x | ∀ j ≥ m, ∀ g ∈ N j, e j / (4 * K) ≤ dist x g} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

section measure

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

lemma measure_avoiding {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (he0 : Tendsto e atTop (𝓝 0)) (m : ℕ)
    {K : ℝ} (hK : 1 ≤ K) {N : ℕ → Set V} (hN : ∀ j x, ∃ g ∈ N j, dist x g ≤ 4 * K * e j) :
    μ {x | ∀ j ≥ m, ∀ g ∈ N j, e j / (4 * K) ≤ dist x g} = 0 := by
  have hK0 : 0 < K := by linarith
  set S := {x | ∀ j ≥ m, ∀ g ∈ N j, e j / (4 * K) ≤ dist x g} with hS
  have hSm : MeasurableSet S := (isClosed_avoiding e m K N).measurableSet
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have key := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S (32 * K ^ 2)
  rw [ae_restrict_iff' hSm] at key
  have h0 : ∀ᵐ x ∂μ, x ∉ S := by
    filter_upwards [key] with x hx hxS
    choose w hw1 hw2 using fun j => hN j x
    have hδ : Tendsto (fun j => e j / (8 * K)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using he0.div_const (8 * K), ?_⟩
      exact Eventually.of_forall fun j => by have := he j; simp only [mem_Ioi]; positivity
    have h1 := hx hxS w (fun j => e j / (8 * K)) hδ (Eventually.of_forall fun j => by
      rw [mem_closedBall]
      refine (hw2 j).trans (le_of_eq ?_)
      field_simp; ring)
    have h2 : (fun j => μ (S ∩ closedBall (w j) (e j / (8 * K))) /
        μ (closedBall (w j) (e j / (8 * K)))) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop m] with j hj
      have h3 : S ∩ closedBall (w j) (e j / (8 * K)) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hy
        refine lt_of_lt_of_le ?_ (hy j hj (w j) (hw1 j))
        have := he j
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos this hK0]
      simp [h3]
    have h4 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    exact one_ne_zero h4
  simpa [ae_iff] using h0

theorem exists_null_set {d : ℕ → ℝ} (hpos : ∀ j, 0 < d j) (hd : Tendsto d atTop (𝓝 0)) :
    ∃ F : ℕ → Set V, (∀ i, IsClosed (F i)) ∧ μ (⋃ i, F i) = 0 ∧
      ∀ Z : Set V, IsClosed Z → ∀ a, HasScalesAt d Z a → (Z ∩ ⋃ i, F i).Nonempty := by
  obtain ⟨φ, hφ, hdec⟩ := exists_fast_subsequence hpos hd
  set e := fun j => d (φ j) with he_def
  have he : ∀ j, 0 < e j := fun j => hpos _
  have he0 : Tendsto e atTop (𝓝 0) := hd.comp hφ.tendsto_atTop
  have hK : ∀ m : ℕ, (1 : ℝ) ≤ m + 1 := fun m => by simp
  have hnet : ∀ m j : ℕ, ∃ N : Set V,
      (∀ g ∈ N, ∀ g' ∈ N, g ≠ g' → 4 * ((m : ℝ) + 1) * e j ≤ dist g g') ∧
        ∀ x, ∃ g ∈ N, dist x g ≤ 4 * ((m : ℝ) + 1) * e j := fun m j =>
    exists_net (by have := he j; positivity)
  choose N hN1 hN2 using hnet
  refine ⟨fun m => {x | ∀ j ≥ m, ∀ g ∈ N m j, e j / (4 * ((m : ℝ) + 1)) ≤ dist x g},
    fun m => isClosed_avoiding e m _ (N m),
    measure_iUnion_null fun m => measure_avoiding μ he he0 m (hK m) (hN2 m), ?_⟩
  rintro Z hZ a ⟨ha, ρ, hρ, C, hC, j₀, H⟩
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * ((m : ℝ) + 1) * e m < ρ := by
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds hρ))
    filter_upwards [eventually_ge_atTop (J + 1)] with m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    refine lt_of_le_of_lt ?_ (hJ j (by omega))
    refine le_trans ?_ (hdec j)
    have h1 := he (j + 1)
    have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ h1.le
    nlinarith
  obtain ⟨m, hm1, hm2, hm3⟩ := (hsmall.and ((eventually_ge_atTop j₀).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)))).exists
  obtain ⟨x, hxZ, hx⟩ := exists_limit he he0 (hK m) (fun j hj => by
      refine le_trans ?_ (hdec j)
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 := he (j + 1)
      gcongr) (hN1 m) hZ ha hm1 (fun z hz hza j hj => by
      obtain ⟨z', hz', h1, h2⟩ := H z hz hza (φ j) (le_trans hm2 (hj.trans (hφ.id_le j)))
      have h3 := he j
      have h4 : C ≤ (m : ℝ) + 1 := by linarith
      refine ⟨z', hz', le_trans ?_ h1, h2.trans ?_⟩
      · exact div_le_div_of_nonneg_left h3.le (by linarith) h4
      · exact mul_le_mul_of_nonneg_right h4 h3.le)
  exact ⟨x, hxZ, mem_iUnion.2 ⟨m, hx⟩⟩

end measure

lemma HasScalesAt.closure {X : Type u} [PseudoMetricSpace X] {d : ℕ → ℝ} (hpos : ∀ j, 0 < d j)
    {Z : Set X} {a : X} (h : HasScalesAt d Z a) : HasScalesAt d (closure Z) a := by
  obtain ⟨ha, ρ, hρ, C, hC, j₀, H⟩ := h
  have hC0 : 0 < C := by linarith
  refine ⟨subset_closure ha, ρ, hρ, 2 * C, by linarith, j₀, fun z hz hza j hj => ?_⟩
  have hd := hpos j
  have hη : 0 < min (ρ - dist z a) (d j / (2 * C)) :=
    lt_min (by linarith) (by positivity)
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz _ hη
  have h1 := lt_of_lt_of_le hzw (min_le_left _ _)
  have h2 := lt_of_lt_of_le hzw (min_le_right _ _)
  obtain ⟨w', hw', h3, h4⟩ := H w hw (by linarith [dist_triangle_left w a z]) j hj
  have h5 : d j / C = d j / (2 * C) + d j / (2 * C) := by field_simp; ring
  have h6 : d j / (2 * C) ≤ C * d j := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hC hC zero_le_one hC0.le]
  exact ⟨w', subset_closure hw', by linarith [dist_triangle_left w w' z],
    by linarith [dist_triangle z w w']⟩

lemma HasScalesAt.subtype {X : Type u} [PseudoMetricSpace X] {d : ℕ → ℝ} {Z : Set X} {a : X}
    (h : HasScalesAt d Z a) : HasScalesAt d (univ : Set Z) ⟨a, h.1⟩ := by
  obtain ⟨ha, ρ, hρ, C, hC, j₀, H⟩ := h
  refine ⟨mem_univ _, ρ, hρ, C, hC, j₀, fun z _ hz j hj => ?_⟩
  obtain ⟨z', hz', h1, h2⟩ := H z z.2 hz j hj
  exact ⟨⟨z', hz'⟩, mem_univ _, h1, h2⟩

lemma HasScalesAt.image {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) {Z : Set X} {a : X}
    (h : HasScalesAt d Z a) {f : X → Y} {r : ℝ} (hr : 0 < r) {B : ℝ} (hB : 1 ≤ B)
    (h1 : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist (f x) (f y) ≤ B * dist x y)
    (h2 : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist x y ≤ B * dist (f x) (f y)) :
    HasScalesAt d (f '' (Z ∩ closedBall a r)) (f a) := by
  obtain ⟨ha, ρ, hρ, C, hC, j₀, H⟩ := h
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  have hsmall : ∀ᶠ j in atTop, C * d j < r / 2 := by
    have h3 : Tendsto (fun j => C * d j) atTop (𝓝 0) := by simpa using hd.const_mul C
    exact h3.eventually (gt_mem_nhds (by linarith))
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 hsmall
  have har : a ∈ closedBall a r := mem_closedBall_self hr.le
  refine ⟨mem_image_of_mem f ⟨ha, har⟩, min ρ (r / 2) / B, by positivity, C * B,
    by nlinarith, max j₀ j₁, ?_⟩
  rintro _ ⟨x, ⟨hxZ, hxr⟩, rfl⟩ hx j hj
  have h3 : dist x a < min ρ (r / 2) := by
    refine lt_of_le_of_lt (h2 x hxr a har) ?_
    rwa [lt_div_iff₀ hB0, mul_comm] at hx
  obtain ⟨x', hx'Z, h4, h5⟩ := H x hxZ (lt_of_lt_of_le h3 (min_le_left _ _)) j
    (le_trans (le_max_left _ _) hj)
  have h6 := hj₁ j (le_trans (le_max_right _ _) hj)
  have hx'r : x' ∈ closedBall a r := by
    rw [mem_closedBall]
    linarith [dist_triangle_left x' a x, lt_of_lt_of_le h3 (min_le_right _ _)]
  refine ⟨f x', mem_image_of_mem f ⟨hx'Z, hx'r⟩, ?_, ?_⟩
  · rw [← div_div, div_le_iff₀ hB0, mul_comm]
    exact h4.trans (h2 x hxr x' hx'r)
  · calc dist (f x) (f x') ≤ B * dist x x' := h1 x hxr x' hx'r
      _ ≤ B * (C * d j) := by gcongr
      _ = C * B * d j := by ring

lemma BiLipschitzNear.exists_bounds {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {a : X} (h : BiLipschitzNear f a) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 1 ≤ B ∧
      (∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist (f x) (f y) ≤ B * dist x y) ∧
      ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist x y ≤ B * dist (f x) (f y) := by
  obtain ⟨r, hr, K, L, hK, hL⟩ := h
  have hsub : closedBall a (r / 2) ⊆ ball a r := closedBall_subset_ball (by linarith)
  refine ⟨r / 2, by linarith, max 1 (max K L), le_max_left _ _, fun x hx y hy => ?_,
    fun x hx y hy => ?_⟩
  · refine (hK.dist_le_mul x (hsub hx) y (hsub hy)).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (hL.le_mul_dist ⟨x, hsub hx⟩ ⟨y, hsub hy⟩).trans ?_
    simp only [domRestrict_apply]
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

lemma exists_image {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) {Z : Set X} {a : X}
    (h : HasScalesAt d Z a) {f : X → Y} (hf : BiLipschitzNear f a) :
    ∃ W ⊆ f '' Z, HasScalesAt d W (f a) ∧ (CompleteSpace X → IsClosed Z → IsClosed W) := by
  obtain ⟨r, hr, B, hB, h1, h2⟩ := hf.exists_bounds
  refine ⟨f '' (Z ∩ closedBall a r), image_mono inter_subset_left,
    h.image hd hr hB h1 h2, fun hX hZ => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  have hc : IsClosed (Z ∩ closedBall a r) := hZ.inter isClosed_closedBall
  have : CompleteSpace ↥(Z ∩ closedBall a r) := hc.completeSpace_coe
  have h3 : LipschitzWith ⟨B, hB0⟩ fun x : ↥(Z ∩ closedBall a r) => f x :=
    LipschitzWith.of_dist_le_mul fun x y => h1 x x.2.2 y y.2.2
  have h4 : AntilipschitzWith ⟨B, hB0⟩ fun x : ↥(Z ∩ closedBall a r) => f x :=
    AntilipschitzWith.of_le_mul_dist fun x y => h2 x x.2.2 y y.2.2
  have h5 := h4.isClosed_range h3.uniformContinuous
  rwa [image_eq_range]

lemma biLipschitzNear_affine {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ}
    (hc : c ≠ 0) (b a : V) : BiLipschitzNear (fun x => c • x + b) a := by
  have h : ∀ x y : V, dist (c • x + b) (c • y + b) = ‖c‖ * dist x y := fun x y => by
    rw [dist_add_right, dist_smul₀]
  refine ⟨1, one_pos, ‖c‖₊, ‖c‖₊⁻¹, ?_, ?_⟩
  · exact (LipschitzWith.of_dist_le_mul fun x y => (h x y).le).lipschitzOnWith
  · refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    simp only [domRestrict_apply, h, NNReal.coe_inv, coe_nnnorm, Subtype.dist_eq]
    rw [inv_mul_cancel_left₀ h0]

lemma isCompact_subsetSums {V : Type u} [NormedAddCommGroup V] [CompleteSpace V] {b : ℕ → V}
    (hs : Summable fun j => ‖b j‖) : IsCompact (subsetSums b) := by
  refine isCompact_range (continuous_tsum (fun j => ?_) hs fun j e => ?_)
  · exact (continuous_of_discreteTopology (f := fun t : Bool => if t then b j else 0)).comp
      (continuous_apply j)
  · split_ifs <;> simp

lemma hasScalesAt_subsetSums {V : Type u} [NormedAddCommGroup V] [CompleteSpace V] {b : ℕ → V}
    (hs : Summable fun j => ‖b j‖) {x : V} (hx : x ∈ subsetSums b) :
    HasScalesAt (fun j => ‖b j‖) (subsetSums b) x := by
  have hsum : ∀ e : ℕ → Bool, Summable fun j => if e j then b j else 0 := fun e =>
    Summable.of_norm_bounded hs fun j => by split_ifs <;> simp
  refine ⟨hx, 1, one_pos, 1, le_rfl, 0, ?_⟩
  rintro _ ⟨e, rfl⟩ - j -
  refine ⟨_, ⟨Function.update e j (!e j), rfl⟩, ?_⟩
  have h : dist (∑' i, if e i then b i else 0)
      (∑' i, if Function.update e j (!e j) i then b i else 0) = ‖b j‖ := by
    rw [dist_eq_norm, ← (hsum e).tsum_sub (hsum _), tsum_eq_single j]
    · cases h : e j <;> simp
    · intro i hi
      simp [Function.update_of_ne hi]
  simp [h]

lemma decay {b : ℕ → ℝ} (h8 : ∀ j, 8 * b (j + 1) ≤ b j) (j i : ℕ) :
    b (i + j) ≤ b j * (1 / 8) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i + 1 + j = i + j + 1 by ring, pow_succ]
    linarith [h8 (i + j)]

section tree

variable {V : Type u} [NormedAddCommGroup V] {b : ℕ → ℝ} {c : List Bool → V}

lemma norm_tree_term_le (hb : ∀ j, 0 < b j) (hc : ∀ s, ‖c s‖ ≤ 2 * b s.length) (e : ℕ → Bool)
    (j : ℕ) : ‖if e j then c (List.ofFn fun i : Fin j => e i) else 0‖ ≤ 2 * b j := by
  split_ifs
  · simpa using hc (List.ofFn fun i : Fin j => e i)
  · simpa using (hb j).le

lemma summable_scales (hb : ∀ j, 0 < b j) (h8 : ∀ j, 8 * b (j + 1) ≤ b j) :
    Summable fun j => 2 * b j := by
  refine Summable.mul_left 2 (Summable.of_nonneg_of_le (fun j => (hb j).le)
    (fun j => decay h8 0 j) ?_)
  exact (summable_geometric_of_lt_one (r := 1 / 8) (by norm_num) (by norm_num)).mul_left (b 0)

lemma isCompact_treeSums [CompleteSpace V] (hb : ∀ j, 0 < b j) (h8 : ∀ j, 8 * b (j + 1) ≤ b j)
    (hc : ∀ s, ‖c s‖ ≤ 2 * b s.length) : IsCompact (treeSums c) := by
  refine isCompact_range (continuous_tsum (fun j => ?_) (summable_scales hb h8)
    fun j e => norm_tree_term_le hb hc e j)
  have h1 : Continuous fun t : Fin (j + 1) → Bool =>
      if t (Fin.last j) then c (List.ofFn fun i : Fin j => t i.castSucc) else 0 :=
    continuous_of_discreteTopology
  exact h1.comp (continuous_pi (f := fun (e : ℕ → Bool) (i : Fin (j + 1)) => e i)
    fun i => continuous_apply (i : ℕ))

lemma hasScalesAt_treeSums [CompleteSpace V] (hb : ∀ j, 0 < b j) (h8 : ∀ j, 8 * b (j + 1) ≤ b j)
    (hc : ∀ s, b s.length ≤ ‖c s‖ ∧ ‖c s‖ ≤ 2 * b s.length) {x : V} (hx : x ∈ treeSums c) :
    HasScalesAt b (treeSums c) x := by
  let T : (ℕ → Bool) → ℕ → V := fun e j =>
    if e j then c (List.ofFn fun i : Fin j => e i) else 0
  have hT : ∀ e j, ‖T e j‖ ≤ 2 * b j := norm_tree_term_le hb fun s => (hc s).2
  have hsum : ∀ e, Summable (T e) := fun e =>
    Summable.of_norm_bounded (summable_scales hb h8) (hT e)
  refine ⟨hx, 1, one_pos, 3, by norm_num, 0, ?_⟩
  rintro _ ⟨e, rfl⟩ - j -
  let e' : ℕ → Bool := fun i => if i < j then e i else if i = j then !e j else false
  have hlist : ∀ i ≤ j, (List.ofFn fun k : Fin i => e' k) = List.ofFn fun k : Fin i => e k := by
    intro i hi
    congr 1
    funext k
    simp [e', lt_of_lt_of_le k.2 hi]
  have hlow : ∀ i ∈ Finset.range j, T e i - T e' i = 0 := by
    intro i hi
    have hij := Finset.mem_range.1 hi
    simp only [T, hlist i hij.le]
    simp [e', hij]
  have hmid : ‖T e j - T e' j‖ = ‖c (List.ofFn fun k : Fin j => e k)‖ := by
    simp only [T, hlist j le_rfl]
    cases h : e j <;> simp [e', h]
  have hhigh : ∀ i, T e' (i + (j + 1)) = 0 := by
    intro i
    simp [T, e', show ¬ i + (j + 1) < j by omega, show i + (j + 1) ≠ j by omega]
  have hsplit := ((hsum e).sub (hsum e')).sum_add_tsum_nat_add (j + 1)
  rw [Finset.sum_range_succ, Finset.sum_eq_zero hlow, zero_add,
    (hsum e).tsum_sub (hsum e')] at hsplit
  have hgeo : HasSum (fun i : ℕ => b j / 4 * (1 / 8) ^ i) (b j / 4 * (1 - 1 / 8)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail : ‖∑' i, (T e (i + (j + 1)) - T e' (i + (j + 1)))‖ ≤ b j / 4 * (1 - 1 / 8)⁻¹ := by
    refine tsum_of_norm_bounded hgeo fun i => ?_
    rw [hhigh, sub_zero]
    refine (hT e _).trans ?_
    have h1 := decay h8 j (i + 1)
    rw [show i + 1 + j = i + (j + 1) by ring, pow_succ] at h1
    linarith
  have hlen := hc (List.ofFn fun k : Fin j => e k)
  rw [List.length_ofFn, ← hmid] at hlen
  refine ⟨_, ⟨e', rfl⟩, ?_⟩
  change b j / 3 ≤ dist (∑' i, T e i) (∑' i, T e' i) ∧
    dist (∑' i, T e i) (∑' i, T e' i) ≤ 3 * b j
  rw [dist_eq_norm, ← hsplit]
  have h2 := norm_add_le (T e j - T e' j) (∑' i, (T e (i + (j + 1)) - T e' (i + (j + 1))))
  have h3 := norm_sub_le_norm_add (T e j - T e' j)
    (∑' i, (T e (i + (j + 1)) - T e' (i + (j + 1))))
  have h4 : b j / 4 * (1 - 1 / 8 : ℝ)⁻¹ = 2 / 7 * b j := by norm_num; ring
  rw [h4] at htail
  have h5 := hb j
  exact ⟨by linarith [hlen.1], by linarith [hlen.2]⟩

end tree

lemma exists_of_mem_leftEnds {l : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ leftEnds l n) :
    ∃ e : ℕ → Bool, x = ∑ j ∈ Finset.range n, if e j then l j - l (j + 1) else 0 := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => false, by simpa [leftEnds] using hx⟩
  | succ n ih =>
    have key : ∀ (e : ℕ → Bool) (t : Bool),
        (∑ j ∈ Finset.range n, if Function.update e n t j then l j - l (j + 1) else 0) =
          ∑ j ∈ Finset.range n, if e j then l j - l (j + 1) else 0 := fun e t =>
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · obtain ⟨e, he⟩ := ih hx
      exact ⟨Function.update e n false, by rw [Finset.sum_range_succ, key]; simp [he]⟩
    · obtain ⟨e, he⟩ := ih hy
      exact ⟨Function.update e n true, by rw [Finset.sum_range_succ, key]; simp [he]⟩

lemma sum_mem_leftEnds (l : ℕ → ℝ) (e : ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range n, if e j then l j - l (j + 1) else 0) ∈ leftEnds l n := by
  induction n with
  | zero => simp [leftEnds]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    cases h : e n
    · exact Or.inl (by simpa using ih)
    · exact Or.inr ⟨_, ih, by simp⟩

lemma tendsto_lengths {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h2 : ∀ n, 2 * l (n + 1) < l n) :
    Tendsto l atTop (𝓝 0) := by
  have hle : ∀ n, l n ≤ l 0 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [h2 n]
  refine squeeze_zero (fun n => (hl n).le) hle ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (l 0)

lemma hasSum_gaps {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h2 : ∀ n, 2 * l (n + 1) < l n) (n : ℕ) :
    HasSum (fun j => l (j + n) - l (j + n + 1)) (l n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j => by linarith [h2 (j + n), hl (j + n + 1)]]
  have h3 : ∀ k, ∑ j ∈ Finset.range k, (l (j + n) - l (j + n + 1)) = l n - l (k + n) := by
    intro k
    have h4 := Finset.sum_range_sub' (fun j => l (j + n)) k
    simpa [add_right_comm] using h4
  simp only [h3]
  simpa using tendsto_const_nhds.sub ((tendsto_lengths hl h2).comp (tendsto_add_atTop_nat n))

lemma summable_gaps {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h2 : ∀ n, 2 * l (n + 1) < l n) :
    Summable fun n => ‖l n - l (n + 1)‖ := by
  have hb : ∀ n, 0 < l n - l (n + 1) := fun n => by linarith [h2 n, hl (n + 1)]
  simpa [Real.norm_eq_abs, abs_of_pos (hb _)] using (hasSum_gaps hl h2 0).summable

lemma symmetricCantor_eq {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h2 : ∀ n, 2 * l (n + 1) < l n) :
    symmetricCantor l = subsetSums fun n => l n - l (n + 1) := by
  have hl0 := tendsto_lengths hl h2
  have hb : ∀ n, 0 < l n - l (n + 1) := fun n => by linarith [h2 n, hl (n + 1)]
  have hsum := hasSum_gaps hl h2
  have hs := summable_gaps hl h2
  have hse : ∀ e : ℕ → Bool, Summable fun n => if e n then l n - l (n + 1) else 0 := fun e =>
    Summable.of_norm_bounded hs fun n => by split_ifs <;> simp
  apply Subset.antisymm
  · intro x hx
    rw [← (isCompact_subsetSums hs).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (hl0.eventually (gt_mem_nhds hε)).exists
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (mem_iInter.1 hx n)
    obtain ⟨e, he⟩ := exists_of_mem_leftEnds hu
    refine ⟨u, ⟨fun j => if j < n then e j else false, ?_⟩, ?_⟩
    · change (∑' j, if (if j < n then e j else false) = true then l j - l (j + 1) else 0) = u
      rw [he, tsum_eq_sum (s := Finset.range n)]
      · exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.1 hj]
      · intro j hj
        simp [Finset.mem_range.not.1 hj]
    · rw [Real.dist_eq, abs_of_nonneg (by linarith [hxu.1])]
      linarith [hxu.2]
  · rintro _ ⟨e, rfl⟩
    refine mem_iInter.2 fun n => mem_iUnion₂.2 ⟨_, sum_mem_leftEnds l e n, ?_⟩
    have h5 := (hse e).sum_add_tsum_nat_add n
    have h6 : 0 ≤ ∑' j, if e (j + n) then l (j + n) - l (j + n + 1) else 0 :=
      tsum_nonneg fun j => by
        split_ifs
        · exact (hb _).le
        · exact le_rfl
    have h7 : (∑' j, if e (j + n) then l (j + n) - l (j + n + 1) else 0) ≤ l n := by
      rw [← (hsum n).tsum_eq]
      refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff n).2 (hse e))
        (hsum n).summable
      split_ifs
      · exact le_rfl
      · exact (hb _).le
    simp only [mem_Icc]
    constructor <;> linarith

theorem common_scales {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    (∀ d : ℕ → ℝ, (∀ j, 0 < d j) → Tendsto d atTop (𝓝 0) →
      (∃ M : Set V, μ M = 0 ∧ (∃ F : ℕ → Set V, (∀ i, IsClosed (F i)) ∧ M = ⋃ i, F i) ∧
        (∀ Z : Set V, IsClosed Z → (∃ a, HasScalesAt d Z a) → (Z ∩ M).Nonempty) ∧
        (∀ (X : Type v) [MetricSpace X] [CompleteSpace X] (a : X),
          HasScalesAt d (univ : Set X) a →
            ∀ f : X → V, BiLipschitzNear f a → (range f ∩ M).Nonempty) ∧
        (∀ X : Set V, IsClosed X → (∃ a, HasScalesAt d X a) →
          ∀ c : ℝ, c ≠ 0 → X + c • M = univ)) ∧
      (∀ Q : Set V, IsCompact Q → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ E ⊆ Q, IsCompact E ∧ μ Q < μ E + ε ∧
          (∀ Z ⊆ E, ∀ a, ¬ HasScalesAt d Z a) ∧
          (∀ A : Set V, (∃ a, HasScalesAt d A a) →
            ∀ c : ℝ, c ≠ 0 → ∀ b : V, ¬ (fun x => c • x + b) '' A ⊆ E) ∧
          (∀ (X : Type v) [MetricSpace X] (a : X), HasScalesAt d (univ : Set X) a →
            ∀ f : X → V, BiLipschitzNear f a → ¬ range f ⊆ E))) ∧
    (∀ b : ℕ → V, (∀ j, b j ≠ 0) → Summable (fun j => ‖b j‖) →
      IsCompact (subsetSums b) ∧
        ∀ a ∈ subsetSums b, HasScalesAt (fun j => ‖b j‖) (subsetSums b) a) ∧
    (∀ l : ℕ → ℝ, (∀ n, 0 < l n) → (∀ n, 2 * l (n + 1) < l n) →
      symmetricCantor l = subsetSums fun n => l n - l (n + 1)) ∧
    (∀ (b : ℕ → ℝ) (c : List Bool → V), (∀ j, 0 < b j) → (∀ j, 8 * b (j + 1) ≤ b j) →
      (∀ s, b s.length ≤ ‖c s‖ ∧ ‖c s‖ ≤ 2 * b s.length) →
        IsCompact (treeSums c) ∧ ∀ a ∈ treeSums c, HasScalesAt b (treeSums c) a) := by
  have hV : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hV' : ProperSpace V := FiniteDimensional.proper ℝ V
  refine ⟨fun d hpos hd => ?_, fun b _ hs =>
    ⟨isCompact_subsetSums hs, fun a ha => hasScalesAt_subsetSums hs ha⟩,
    fun _ hl h2 => symmetricCantor_eq hl h2, fun b c hb h8 hc =>
    ⟨isCompact_treeSums hb h8 fun s => (hc s).2, fun a ha => hasScalesAt_treeSums hb h8 hc ha⟩⟩
  obtain ⟨F, hF, hμ, hM⟩ := exists_null_set μ hpos hd
  refine ⟨⟨⋃ i, F i, hμ, ⟨F, hF, rfl⟩, fun Z hZ ⟨a, ha⟩ => hM Z hZ a ha, ?_, ?_⟩, ?_⟩
  · intro X _ _ a ha f hf
    obtain ⟨W, hW, hWa, hWc⟩ := exists_image hd ha hf
    rw [image_univ] at hW
    exact (hM W (hWc inferInstance isClosed_univ) _ hWa).mono (inter_subset_inter_left _ hW)
  · rintro X hX ⟨a, ha⟩ c hc
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨W, hW, hWa, hWc⟩ := exists_image hd ha
      (biLipschitzNear_affine (neg_ne_zero.2 (inv_ne_zero hc)) (c⁻¹ • t) a)
    obtain ⟨y, hyW, hyM⟩ := hM W (hWc hV hX) _ hWa
    obtain ⟨x, hx, rfl⟩ := hW hyW
    refine mem_add.2 ⟨x, hx, _, smul_mem_smul_set hyM, ?_⟩
    simp only [smul_add, neg_smul, smul_neg, smul_inv_smul₀ hc]
    abel
  · intro Q hQ ε hε
    have hmeas : MeasurableSet (Q \ ⋃ i, F i) :=
      hQ.measurableSet.diff (MeasurableSet.iUnion fun i => (hF i).measurableSet)
    have hμQ : μ (Q \ ⋃ i, F i) = μ Q := measure_sdiff_null hμ
    obtain ⟨E, hEQ, hE, hEμ⟩ := hmeas.exists_isCompact_lt_add
      (hμQ ▸ hQ.measure_lt_top.ne) hε.ne'
    have key : ∀ Z ⊆ E, ∀ a, ¬ HasScalesAt d Z a := by
      intro Z hZ a ha
      obtain ⟨x, hx, hxM⟩ := hM _ isClosed_closure a (ha.closure hpos)
      exact (hEQ (closure_minimal hZ hE.isClosed hx)).2 hxM
    refine ⟨E, hEQ.trans sdiff_subset, hE, hμQ ▸ hEμ, key, ?_, ?_⟩
    · rintro A ⟨a, ha⟩ c hc b hA
      obtain ⟨W, hW, hWa, -⟩ := exists_image hd ha (biLipschitzNear_affine hc b a)
      exact key W (hW.trans hA) _ hWa
    · intro X _ a ha f hf hfE
      obtain ⟨W, hW, hWa, -⟩ := exists_image hd ha hf
      rw [image_univ] at hW
      exact key W (hW.trans hfE) _ hWa

theorem similarity_of_scales {d : ℕ → ℝ} (hpos : ∀ j, 0 < d j) (hd : Tendsto d atTop (𝓝 0))
    {A : Set ℝ} (hA : ∃ a, HasScalesAt d A a) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ E := by
  obtain ⟨E, -, hE, hμ, -, h, -⟩ := ((common_scales.{0, 0} (volume : Measure ℝ)).1 d hpos hd).2
    (Icc 0 1) isCompact_Icc 1 one_pos
  refine ⟨E, hE.measurableSet, ?_, fun a b ha => h A hA a ha b⟩
  rw [pos_iff_ne_zero]
  intro h0
  simp [h0] at hμ

theorem symmetricCantor_not_universal {l : ℕ → ℝ} (hl : ∀ n, 0 < l n)
    (h2 : ∀ n, 2 * l (n + 1) < l n) :
    (∃ M : Set ℝ, volume M = 0 ∧ ∀ (f : symmetricCantor l → ℝ) (a : symmetricCantor l),
      BiLipschitzNear f a → (range f ∩ M).Nonempty) ∧
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧
      ∀ (f : symmetricCantor l → ℝ) (a : symmetricCantor l),
        BiLipschitzNear f a → ¬ range f ⊆ E := by
  have hs := summable_gaps hl h2
  have hb : ∀ n, 0 < ‖l n - l (n + 1)‖ := fun n =>
    norm_pos_iff.2 (by linarith [h2 n, hl (n + 1)] : 0 < l n - l (n + 1)).ne'
  have hC : IsClosed (symmetricCantor l) := by
    rw [symmetricCantor_eq hl h2]
    exact (isCompact_subsetSums hs).isClosed
  have hscales : ∀ a : symmetricCantor l,
      HasScalesAt (fun n => ‖l n - l (n + 1)‖) (univ : Set (symmetricCantor l)) a := by
    rintro ⟨a, ha⟩
    have h : HasScalesAt (fun n => ‖l n - l (n + 1)‖) (symmetricCantor l) a := by
      rw [symmetricCantor_eq hl h2] at ha ⊢
      exact hasScalesAt_subsetSums hs ha
    exact h.subtype
  have : CompleteSpace (symmetricCantor l) := hC.completeSpace_coe
  obtain ⟨⟨M, hM, -, -, hMX, -⟩, hE⟩ :=
    (common_scales.{0, 0} (volume : Measure ℝ)).1 _ hb hs.tendsto_atTop_zero
  obtain ⟨E, -, hEc, hμ, -, -, hEX⟩ := hE (Icc 0 1) isCompact_Icc 1 one_pos
  refine ⟨⟨M, hM, fun f a hf => hMX _ a (hscales a) f hf⟩, E, hEc.measurableSet, ?_,
    fun f a hf => hEX _ a (hscales a) f hf⟩
  rw [pos_iff_ne_zero]
  intro h0
  simp [h0] at hμ

end Erdos120.CommonScales
