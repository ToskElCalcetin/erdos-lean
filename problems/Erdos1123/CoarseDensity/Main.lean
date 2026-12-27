import Mathlib

open Filter Topology

namespace Erdos1123.CoarseDensity

def DensityZero (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((A ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)

def LogDensityZero (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), A.indicator (fun i : ℕ => (i : ℝ)⁻¹) k) /
    Real.log n) atTop (𝓝 0)

def WeightZero (f : ℕ → ℝ) (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, A.indicator f k) / ∑ k ∈ Finset.range n, f k)
    atTop (𝓝 0)

def ImageDensityZero (h : ℕ → ℕ) (A : Set ℕ) : Prop :=
  DensityZero (h '' A)

def dualFilter (Small : Set ℕ → Prop) : Filter ℕ :=
  generate {s | Small sᶜ}

abbrev SetsMod (Small : Set ℕ → Prop) : Type :=
  Germ (dualFilter Small) Prop

def RudinBlassLE (I J : Set ℕ → Prop) : Prop :=
  ∃ g : ℕ → ℕ, (∀ y, (g ⁻¹' {y}).Finite) ∧ ∀ A : Set ℕ, I A ↔ J (g ⁻¹' A)

def Null (d : ℕ → Set ℕ → ℝ) (A : Set ℕ) : Prop :=
  Tendsto (fun n => d n A) atTop (𝓝 0)

structure Sys (d : ℕ → Set ℕ → ℝ) : Prop where
  nonneg : ∀ n A, 0 ≤ d n A
  mono : ∀ n (A B : Set ℕ), A ⊆ B → d n A ≤ d n B
  union : ∀ n (A B : Set ℕ), d n (A ∪ B) ≤ d n A + d n B
  loc : ∀ n, ∃ g : ℕ, ∀ A : Set ℕ, d n (A \ Set.Iio g) = 0
  fin : ∀ A : Set ℕ, A.Finite → Null d A

def cls (I : Set ℕ → Prop) (A : Set ℕ) : SetsMod I :=
  ((fun x => x ∈ A : ℕ → Prop) : Germ (dualFilter I) Prop)

theorem cls_surj (I : Set ℕ → Prop) (a : SetsMod I) : ∃ A, cls I A = a := by
  induction a using Germ.inductionOn with
  | _ A => exact ⟨{x | A x}, rfl⟩

theorem mem_dualFilter {I : Set ℕ → Prop} (h0 : I ∅) (hm : ∀ A B, A ⊆ B → I B → I A)
    (hu : ∀ A B, I A → I B → I (A ∪ B)) (s : Set ℕ) : s ∈ dualFilter I ↔ I sᶜ := by
  refine ⟨fun hs => ?_, fun hs => mem_generate_of_mem hs⟩
  induction hs with
  | basic h => exact h
  | univ => simpa using h0
  | superset _ hst ih => exact hm _ _ (Set.compl_subset_compl.2 hst) ih
  | inter _ _ h1 h2 => rw [Set.compl_inter]; exact hu _ _ h1 h2

namespace Sys

variable {d d' : ℕ → Set ℕ → ℝ}

theorem null_iff (S : Sys d) (A : Set ℕ) :
    Null d A ↔ ∀ ε > 0, ∀ᶠ n in atTop, d n A ≤ ε := by
  refine ⟨fun h ε hε => (h.eventually (gt_mem_nhds hε)).mono fun n hn => hn.le, fun h => ?_⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (S.nonneg n A),
    fun a ha => (h (a / 2) (half_pos ha)).mono fun n hn => by linarith⟩

theorem null_mono (S : Sys d) {A B : Set ℕ} (h : A ⊆ B) (hB : Null d B) : Null d A :=
  squeeze_zero (fun n => S.nonneg n A) (fun n => S.mono n A B h) hB

theorem null_union (S : Sys d) {A B : Set ℕ} (hA : Null d A) (hB : Null d B) :
    Null d (A ∪ B) := by
  refine squeeze_zero (fun n => S.nonneg n _) (fun n => S.union n A B) ?_
  simpa using Tendsto.add hA hB

theorem null_empty (S : Sys d) : Null d ∅ := S.fin ∅ Set.finite_empty

theorem biUnion_le (S : Sys d) {ι : Type} (s : Finset ι) (A : ι → Set ℕ) (n : ℕ) :
    d n (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, d n (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg⟩ := S.loc n
    simpa using (hg ∅).le
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (S.union n _ _).trans (by linarith)

theorem null_biUnion (S : Sys d) {ι : Type} (s : Finset ι) (A : ι → Set ℕ)
    (h : ∀ i ∈ s, Null d (A i)) : Null d (⋃ i ∈ s, A i) := by
  refine squeeze_zero (fun n => S.nonneg n _) (fun n => S.biUnion_le s A n) ?_
  simpa using tendsto_finsetSum s h

theorem cls_le (S : Sys d) {A B : Set ℕ} :
    cls (Null d) A ≤ cls (Null d) B ↔ Null d (A \ B) := by
  have h : {x | x ∈ A → x ∈ B}ᶜ = A \ B := by
    ext x
    simp
  rw [cls, cls, Germ.coe_le, ← h,
    ← mem_dualFilter S.null_empty (fun _ _ => S.null_mono) (fun _ _ => S.null_union)]
  rfl

theorem null_iff_cls (S : Sys d) {A : Set ℕ} : Null d A ↔ cls (Null d) A ≤ cls (Null d) ∅ := by
  rw [S.cls_le, Set.sdiff_empty]

theorem null_map (S : Sys d) (T : Sys d') (e : SetsMod (Null d) ≃o SetsMod (Null d'))
    {A B : Set ℕ} (h : cls _ B = e (cls _ A)) (hA : Null d A) : Null d' B := by
  obtain ⟨E, hE⟩ := cls_surj _ (e.symm (cls (Null d') ∅))
  rw [T.null_iff_cls, h, ← e.le_symm_apply, ← hE]
  exact S.cls_le.2 (S.null_mono Set.sdiff_subset hA)

theorem tail (S : Sys d) (A : ℕ → Set ℕ)
    (hA : ∀ k, ∀ᶠ n in atTop, d n (A k) ≤ (1 / 2 : ℝ) ^ k) :
    ∃ B : ℕ → Set ℕ, (∀ k, (A k \ B k).Finite) ∧ Antitone B ∧
      ∀ k n, d n (B k) ≤ 2 * (1 / 2 : ℝ) ^ k := by
  choose g hg using S.loc
  have h1 : ∀ k, ∃ m ≥ k, ∀ n, d n (A k \ Set.Iio m) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hA k)
    refine ⟨k + ∑ n ∈ Finset.range N, g n, by omega, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (S.mono n _ _ Set.sdiff_subset).trans (hN n hn)
    · have h2 : g n ≤ k + ∑ n ∈ Finset.range N, g n :=
        (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (not_le.1 hn))).trans (by omega)
      have h3 := S.mono n _ _ (Set.sdiff_subset_sdiff_right (s := A k) (Set.Iio_subset_Iio h2))
      rw [hg] at h3
      exact h3.trans (by positivity)
  choose m hm hd using h1
  refine ⟨fun k => {x | ∃ i ≥ k, x ∈ A i ∧ m i ≤ x}, fun k => ?_, ?_, fun k n => ?_⟩
  · refine (Set.finite_Iio (m k)).subset fun x hx => ?_
    by_contra hx'
    exact hx.2 ⟨k, le_rfl, hx.1, not_lt.1 hx'⟩
  · rintro k l hkl x ⟨i, hi, hx⟩
    exact ⟨i, hkl.trans hi, hx⟩
  · have h2 : {x | ∃ i ≥ k, x ∈ A i ∧ m i ≤ x} ⊆
        (⋃ i ∈ Finset.Ico k (k + g n), A i \ Set.Iio (m i)) ∪ (Set.univ \ Set.Iio (g n)) := by
      rintro x ⟨i, hi, hx, hmx⟩
      by_cases hxg : x < g n
      · left
        have := hm i
        simp only [Set.mem_iUnion]
        exact ⟨i, Finset.mem_Ico.2 ⟨hi, by omega⟩, hx, not_lt.2 hmx⟩
      · exact Or.inr ⟨trivial, hxg⟩
    have h3 : ∑ i ∈ Finset.Ico k (k + g n), (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ k := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [pow_add]
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
    calc _ ≤ _ := S.mono n _ _ h2
      _ ≤ _ := S.union n _ _
      _ ≤ _ := add_le_add (S.biUnion_le _ _ n) (hg n _).le
      _ ≤ _ := by
        rw [add_zero]
        exact (Finset.sum_le_sum fun i _ => hd i n).trans h3

theorem diag (S : Sys d) {ε : ℝ} (hε : 0 < ε) (C R : ℕ → Set ℕ)
    (hC : ∀ p, ∃ᶠ n in atTop, ε < d n (C p)) (hR : ∀ m p, m ≤ p → C p ⊆ R m) :
    ∃ D : Set ℕ, (∀ m, (D \ R m).Finite) ∧ ¬ Null d D := by
  choose g hg using S.loc
  have h1 : ∀ p, ∃ K ≥ p, ε / 2 < d K (C p \ Set.Iio p) := by
    intro p
    have h2 := (S.fin (Set.Iio p) (Set.finite_Iio p)).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨K, h3, h4, h5⟩ := ((hC p).and_eventually (h2.and (eventually_ge_atTop p))).exists
    refine ⟨K, h5, ?_⟩
    have h6 := S.union K (C p \ Set.Iio p) (Set.Iio p)
    rw [Set.sdiff_union_self] at h6
    have h7 := S.mono K _ _ (Set.subset_union_left (s := C p) (t := Set.Iio p))
    linarith
  choose K hK hd using h1
  refine ⟨{x | ∃ p, x ∈ C p ∧ p ≤ x ∧ x < g (K p)}, fun m => ?_, fun h => ?_⟩
  · refine (Set.finite_Iio (∑ p ∈ Finset.range m, g (K p))).subset ?_
    rintro x ⟨⟨p, hx, -, hx'⟩, hxm⟩
    have hp : p < m := not_le.1 fun hp => hxm (hR m p hp hx)
    exact hx'.trans_le (Finset.single_le_sum (f := fun p => g (K p)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hp))
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (half_pos hε)))
    have h2 := hN (K N) (hK N)
    have h3 : C N \ Set.Iio N ⊆ {x | ∃ p, x ∈ C p ∧ p ≤ x ∧ x < g (K p)} ∪
        (Set.univ \ Set.Iio (g (K N))) := by
      rintro x ⟨hx, hxN⟩
      by_cases hxg : x < g (K N)
      · exact Or.inl ⟨N, hx, not_lt.1 hxN, hxg⟩
      · exact Or.inr ⟨trivial, hxg⟩
    have h4 := S.mono (K N) _ _ h3
    have h5 := S.union (K N) {x | ∃ p, x ∈ C p ∧ p ≤ x ∧ x < g (K p)}
      (Set.univ \ Set.Iio (g (K N)))
    have h6 := hg (K N) Set.univ
    have h7 := hd N
    linarith

theorem cont (S : Sys d) (T : Sys d') (e : SetsMod (Null d) ≃o SetsMod (Null d')) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ A B : Set ℕ, cls _ B = e (cls _ A) →
      (∀ᶠ n in atTop, d n A ≤ δ) → ∀ᶠ n in atTop, d' n B ≤ ε := by
  by_contra H
  have h1 : ∀ k : ℕ, ∃ A B : Set ℕ, cls _ B = e (cls _ A) ∧
      (∀ᶠ n in atTop, d n A ≤ (1 / 2 : ℝ) ^ k) ∧ ∃ᶠ n in atTop, ε < d' n B := by
    intro k
    by_contra H'
    refine H ⟨(1 / 2 : ℝ) ^ k, by positivity, fun A B hAB hA => ?_⟩
    by_contra hB
    exact H' ⟨A, B, hAB, hA, (not_eventually.1 hB).mono fun n hn => not_le.1 hn⟩
  choose A B hAB hA hB using h1
  obtain ⟨A', hfin, hanti, hbd⟩ := S.tail A hA
  choose R hR using fun k => cls_surj _ (e (cls _ (A' k)))
  have hBR : ∀ p, ∀ i ≤ p, Null d' (B p \ R i) := by
    intro p i hi
    rw [← T.cls_le, hAB, hR, e.le_iff_le, S.cls_le]
    exact S.fin _ ((hfin p).subset (Set.sdiff_subset_sdiff_right (hanti hi)))
  have hC : ∀ p, ∃ᶠ n in atTop, ε / 2 < d' n {x | ∀ i ≤ p, x ∈ R i} := by
    intro p
    have h2 : Null d' (⋃ i ∈ Finset.range (p + 1), B p \ R i) :=
      T.null_biUnion _ _ fun i hi => hBR p i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    refine ((hB p).and_eventually (h2.eventually (gt_mem_nhds (half_pos hε)))).mono ?_
    rintro n ⟨h3, h4⟩
    have h5 : B p ⊆ {x | ∀ i ≤ p, x ∈ R i} ∪ ⋃ i ∈ Finset.range (p + 1), B p \ R i := by
      intro x hx
      by_cases hx' : ∀ i ≤ p, x ∈ R i
      · exact Or.inl hx'
      · push Not at hx'
        obtain ⟨i, hi, hxi⟩ := hx'
        refine Or.inr ?_
        simp only [Set.mem_iUnion]
        exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2 hi), hx, hxi⟩
    have h6 := (T.mono n _ _ h5).trans (T.union n _ _)
    linarith
  obtain ⟨D, hD, hDn⟩ := T.diag (half_pos hε) _ R hC fun m p h x hx => hx m h
  obtain ⟨a, ha⟩ := cls_surj _ (e.symm (cls _ D))
  have ha' : cls _ D = e (cls _ a) := by rw [ha, e.apply_symm_apply]
  have h2 : ∀ k, Null d (a \ A' k) := by
    intro k
    rw [← S.cls_le, ← e.le_iff_le, ← ha', ← hR, T.cls_le]
    exact T.fin _ (hD k)
  refine hDn (S.null_map T e ha' ((S.null_iff a).2 fun η hη => ?_))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [(S.null_iff _).1 (h2 k) (η / 2) (by positivity)] with n hn
  have h3 := S.mono n a (A' k ∪ a \ A' k) (by rw [Set.union_sdiff_self]; exact Set.subset_union_right)
  have h4 := S.union n (A' k) (a \ A' k)
  have h5 := hbd k n
  linarith

end Sys


noncomputable def W (f : ℕ → ℝ) (A : Set ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, A.indicator f k

noncomputable def dd (f : ℕ → ℝ) (h : ℕ → ℕ) (n : ℕ) (A : Set ℕ) : ℝ :=
  W f (h '' A) n / ∑ k ∈ Finset.range n, f k

section Weights

variable {f : ℕ → ℝ}

theorem W_mono (hf : ∀ n, 0 ≤ f n) {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) : W f A n ≤ W f B n :=
  Finset.sum_le_sum fun k _ => Set.indicator_le_indicator_of_subset h hf k

theorem W_mono_right (hf : ∀ n, 0 ≤ f n) (A : Set ℕ) {m n : ℕ} (h : m ≤ n) :
    W f A m ≤ W f A n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => Set.indicator_nonneg (fun _ _ => hf _) _

theorem W_nonneg (hf : ∀ n, 0 ≤ f n) (A : Set ℕ) (n : ℕ) : 0 ≤ W f A n :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hf _) _

theorem W_le (hf : ∀ n, 0 ≤ f n) (A : Set ℕ) (n : ℕ) : W f A n ≤ ∑ k ∈ Finset.range n, f k :=
  Finset.sum_le_sum fun k _ => Set.indicator_le_self' (fun _ _ => hf _) k

theorem W_union (hf : ∀ n, 0 ≤ f n) (A B : Set ℕ) (n : ℕ) :
    W f (A ∪ B) n ≤ W f A n + W f B n := by
  rw [W, W, W, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have := hf k
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, this]

theorem W_succ_of_notMem {A : Set ℕ} {n : ℕ} (h : n ∉ A) : W f A (n + 1) = W f A n := by
  rw [W, Finset.sum_range_succ, Set.indicator_of_notMem h, W, add_zero]

theorem sys (hf : ∀ n, 0 ≤ f n) (hF : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop)
    {h : ℕ → ℕ} (hfin : ∀ k, (h ⁻¹' {k}).Finite) : Sys (dd f h) where
  nonneg n A := div_nonneg (W_nonneg hf _ n) (Finset.sum_nonneg fun k _ => hf k)
  mono n A B hAB := div_le_div_of_nonneg_right (W_mono hf (Set.image_mono hAB) n)
    (Finset.sum_nonneg fun k _ => hf k)
  union n A B := by
    rw [dd, dd, dd, ← add_div, Set.image_union]
    exact div_le_div_of_nonneg_right (W_union hf _ _ n) (Finset.sum_nonneg fun k _ => hf k)
  loc n := by
    obtain ⟨g, hg⟩ := ((Set.finite_Iio n).preimage' fun k _ => hfin k).bddAbove
    refine ⟨g + 1, fun A => ?_⟩
    have h1 : W f (h '' (A \ Set.Iio (g + 1))) n = 0 := by
      refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem ?_ _
      rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx (Nat.lt_succ_iff.2 (hg (Finset.mem_range.1 hk)))
    rw [dd, h1, zero_div]
  fin A hA := by
    have hA' := hA.image h
    refine squeeze_zero (fun n => div_nonneg (W_nonneg hf _ n) (Finset.sum_nonneg fun k _ => hf k))
      (fun n => div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => hf k))
      ((tendsto_const_nhds (x := ∑ k ∈ hA'.toFinset, f k)).div_atTop hF)
    classical
    rw [W, Finset.sum_indicator_eq_sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hf k
    simpa using (Finset.mem_filter.1 hk).2

theorem sum_W_le (hf : ∀ n, 0 ≤ f n) {ι : Type} [Fintype ι] (Y : ι → Set ℕ)
    (hY : ∀ i j x, x ∈ Y i → x ∈ Y j → i = j) (n : ℕ) :
    ∑ i, W f (Y i) n ≤ ∑ k ∈ Finset.range n, f k := by
  simp only [W]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : ∃ i, k ∈ Y i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => Set.indicator_of_notMem
      (fun hk => hj (hY j i k hk hi)) _) (by simp), Set.indicator_of_mem hi]
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (h i) _]
    exact hf k

def thin (f : ℕ → ℝ) (δ : ℝ) (Y : Set ℕ) : Set ℕ :=
  {x | x ∈ Y ∧ W f Y (x + 1) < δ * ∑ k ∈ Finset.range (x + 1), f k}

theorem W_thin (hf : ∀ n, 0 ≤ f n) {δ : ℝ} (hδ : 0 < δ) (Y : Set ℕ) (n : ℕ) :
    W f (thin f δ Y) n ≤ δ * ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    by_cases hn : n ∈ thin f δ Y
    · exact (W_mono hf (show thin f δ Y ⊆ Y from fun x hx => hx.1) _).trans hn.2.le
    · rw [W_succ_of_notMem hn, Finset.sum_range_succ]
      have := mul_nonneg hδ.le (hf n)
      linarith

theorem W_thick (hf : ∀ n, 0 ≤ f n) {δ : ℝ} (hδ : 0 < δ) {Y Z : Set ℕ}
    (hZ : Z ⊆ Y \ thin f δ Y) {N : ℕ}
    (hN : ∀ n ≥ N, W f Z n ≤ δ ^ 2 * ∑ k ∈ Finset.range n, f k) (n : ℕ) :
    W f Z n ≤ ∑ k ∈ Finset.range N, f k + δ * W f Y n := by
  induction n with
  | zero =>
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hf k
    simpa [W] using this
  | succ n ih =>
    by_cases hn : n ∈ Z
    · by_cases hnN : N ≤ n + 1
      · have h1 : δ * ∑ k ∈ Finset.range (n + 1), f k ≤ W f Y (n + 1) :=
          not_lt.1 fun h => (hZ hn).2 ⟨(hZ hn).1, h⟩
        have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
        have h3 := hN _ hnN
        have h4 := Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hf k
        nlinarith
      · have h1 := (W_mono_right hf Z (not_le.1 hnN).le).trans (W_le hf Z N)
        have h2 := mul_nonneg hδ.le (W_nonneg hf Y (n + 1))
        linarith
    · rw [W_succ_of_notMem hn]
      have := mul_le_mul_of_nonneg_left (W_mono_right hf Y n.le_succ) hδ.le
      linarith

theorem spread (hf : ∀ n, 0 ≤ f n)
    (hF : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop) {J K : Type} [Fintype J]
    (B : J → K → Set ℕ) (hB : ∀ i j s t x, x ∈ B i s → x ∈ B j t → i = j) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ j s, ∀ᶠ n in atTop, dd f id n (B j s) ≤ δ ^ 2) :
    ∃ V : J → Set ℕ, (∀ j, ∀ᶠ n in atTop, dd f id n (V j) ≤ δ) ∧
      ∀ s, ∀ᶠ n in atTop, dd f id n (⋃ j ∈ Finset.univ, B j s \ V j) ≤ 2 * δ := by
  have T := sys hf hF (h := id) fun k => Set.finite_singleton k
  refine ⟨fun j => thin f δ (⋃ s, B j s), fun j => ?_, fun s => ?_⟩
  · filter_upwards [hF.eventually_gt_atTop 0] with n hn
    rw [dd, Set.image_id, div_le_iff₀ hn]
    exact W_thin hf hδ _ n
  · have h1 : ∀ j, ∃ N, ∀ n ≥ N, W f (B j s) n ≤ δ ^ 2 * ∑ k ∈ Finset.range n, f k := by
      intro j
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hs j s).and (hF.eventually_gt_atTop 0))
      refine ⟨N, fun n hn => ?_⟩
      have h2 := (hN n hn).1
      rwa [dd, Set.image_id, div_le_iff₀ (hN n hn).2] at h2
    choose N hN using h1
    filter_upwards [hF.eventually_gt_atTop 0,
      hF.eventually_ge_atTop ((∑ j, ∑ k ∈ Finset.range (N j), f k) / δ)] with n hn hn'
    refine (T.biUnion_le _ _ n).trans ?_
    simp only [dd, Set.image_id]
    rw [← Finset.sum_div, div_le_iff₀ hn]
    rw [div_le_iff₀ hδ] at hn'
    have h3 : ∀ j ∈ Finset.univ, W f (B j s \ thin f δ (⋃ s, B j s)) n ≤
        ∑ k ∈ Finset.range (N j), f k + δ * W f (⋃ s, B j s) n := fun j _ =>
      W_thick hf hδ (Set.sdiff_subset_sdiff_left (Set.subset_iUnion _ s))
        (fun n hn => (W_mono hf Set.sdiff_subset n).trans (hN j n hn)) n
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
    have h5 := sum_W_le hf (fun j => ⋃ s, B j s) (fun i j x hi hj => by
      obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hi
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hj
      exact hB i j s t x hs ht) n
    have h6 := mul_le_mul_of_nonneg_left h5 hδ.le
    linarith

end Weights

theorem one_sum : Tendsto (fun n => ∑ _k ∈ Finset.range n, (1 : ℝ)) atTop atTop := by
  simpa using tendsto_natCast_atTop_atTop (R := ℝ)

section Fibres

variable {h : ℕ → ℕ}

def piece (h : ℕ → ℕ) (M : ℕ) (j s : ZMod M) : Set ℕ :=
  {x | Nat.count (fun y => h y = h x) x = j.val ∧ (h x : ZMod M) = j + s}

theorem exists_rank {k M : ℕ} (hfin : (h ⁻¹' {k}).Finite) (hM : M ≤ (h ⁻¹' {k}).ncard) {j : ℕ}
    (hj : j < M) : ∃ x, h x = k ∧ Nat.count (fun y => h y = h x) x = j := by
  have h1 : ∀ hf : (Set.ofPred fun y => h y = k).Finite, j < hf.toFinset.card := by
    intro hf
    rw [← Set.ncard_eq_toFinset_card _ hf]
    exact hj.trans_le hM
  have h2 := Nat.nth_mem_of_lt_card (p := fun y => h y = k) hfin (h1 hfin)
  refine ⟨Nat.nth (fun y => h y = k) j, h2, ?_⟩
  simp only [h2]
  exact Nat.count_nth h1

theorem residue {M : ℕ} [NeZero M] (c : ZMod M) (n : ℕ) :
    W (fun _ => 1) {k : ℕ | (k : ZMod M) = c} n ≤ n / M + 1 := by
  classical
  have h1 : W (fun _ => 1) {k : ℕ | (k : ZMod M) = c} n =
      (Nat.count (· ≡ c.val [MOD M]) n : ℕ) := by
    rw [W, Nat.count_eq_card_filter_range, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Set.indicator_apply, ← ZMod.natCast_eq_natCast_iff]
  rw [h1, Nat.count_modEq_card _ (NeZero.pos M)]
  push_cast
  refine add_le_add Nat.cast_div_le ?_
  split_ifs <;> simp

theorem piece_small (M : ℕ) [NeZero M] (j s : ZMod M) {η : ℝ} (hη : 1 / (M : ℝ) < η) :
    ∀ᶠ n in atTop, dd (fun _ => 1) h n (piece h M j s) ≤ η := by
  have h1 : Tendsto (fun n : ℕ => 1 / (M : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 / (M : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h2 : W (fun _ => 1) (h '' piece h M j s) n ≤ n / M + 1 := by
    refine (W_mono (fun _ => zero_le_one) ?_ n).trans (residue (j + s) n)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  rw [dd, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_le_iff₀ hn0']
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_right hn.le hn0'.le
  have h4 : (1 / (M : ℝ) + 1 / (n : ℝ)) * n = n / M + 1 := by
    field_simp
  linarith

theorem gather (hsurj : Function.Surjective h) (hfin : ∀ k, (h ⁻¹' {k}).Finite)
    (hcard : Tendsto (fun k => (h ⁻¹' {k}).ncard) atTop atTop) (M : ℕ) [NeZero M]
    (P Q : ZMod M → Set ℕ)
    (hE : ∀ j s, Null (dd (fun _ => 1) h) (piece h M j s \ (P j ∪ Q s)))
    (hP : ∀ j, ∀ᶠ n in atTop, dd (fun _ => 1) h n (P j) ≤ 1 / 4)
    (hQ : ∀ s, ∀ᶠ n in atTop, dd (fun _ => 1) h n (Q s) ≤ 1 / 4) : False := by
  have S := sys (f := fun _ => 1) (fun _ => zero_le_one) one_sum hfin
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hcard.eventually_ge_atTop M)
  set E : Set ℕ := h ⁻¹' Set.Iio K ∪
    ⋃ j ∈ Finset.univ, ⋃ s ∈ Finset.univ, piece h M j s \ (P j ∪ Q s) with hEdef
  have hEn : Null (dd (fun _ => 1) h) E :=
    S.null_union (S.fin _ ((Set.finite_Iio K).preimage' fun k _ => hfin k))
      (S.null_biUnion _ _ fun j _ => S.null_biUnion _ _ fun s _ => hE j s)
  let I : Set ℕ → ℕ → ℝ := fun A => (h '' A).indicator fun _ => 1
  have hI : ∀ A k, 0 ≤ I A k := fun A k => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : ∀ k, (M : ℝ) ≤ M * I E k + (∑ j, I (P j) k + ∑ s, I (Q s) k) := by
    intro k
    by_cases hk : k ∈ h '' E
    · have h2 : I E k = 1 := Set.indicator_of_mem hk _
      rw [h2, mul_one]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hI (P j) k
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hI (Q j) k
      linarith
    · have hKk : K ≤ k := by
        by_contra hlt
        obtain ⟨x, rfl⟩ := hsurj k
        exact hk ⟨x, Or.inl (not_le.1 hlt), rfl⟩
      have h3 : ∀ j ∈ (Finset.univ : Finset (ZMod M)), (1 : ℝ) ≤ I (P j) k + I (Q (k - j)) k := by
        intro j _
        obtain ⟨x, hx, hxj⟩ := exists_rank (hfin k) (hK k hKk) (ZMod.val_lt j)
        have hxp : x ∈ piece h M j (k - j) := ⟨hxj, by rw [hx]; ring⟩
        have hxE : x ∉ E := fun hxE => hk ⟨x, hxE, hx⟩
        have hxPQ : x ∈ P j ∪ Q (k - j) := by
          by_contra hno
          refine hxE (Or.inr ?_)
          simp only [Set.mem_iUnion]
          exact ⟨j, Finset.mem_univ _, k - j, Finset.mem_univ _, hxp, hno⟩
        rcases hxPQ with hx' | hx'
        · have : I (P j) k = 1 := Set.indicator_of_mem (show k ∈ h '' P j from ⟨x, hx', hx⟩) _
          linarith [hI (Q (k - j)) k]
        · have : I (Q (k - j)) k = 1 :=
            Set.indicator_of_mem (show k ∈ h '' Q (k - j) from ⟨x, hx', hx⟩) _
          linarith [hI (P j) k]
      have h4 := Finset.sum_le_sum h3
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one] at h4
      have h5 : ∑ j, I (Q (k - j)) k = ∑ s, I (Q s) k :=
        Equiv.sum_comp (Equiv.subLeft (k : ZMod M)) fun s => I (Q s) k
      have h6 := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (hI E k)
      linarith
  obtain ⟨n, hn, hnE, hnP, hnQ⟩ := ((eventually_gt_atTop 0).and
    (((S.null_iff E).1 hEn (1 / 4) (by norm_num)).and
      ((eventually_all.2 hP).and (eventually_all.2 hQ)))).exists
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd : ∀ A, dd (fun _ => 1) h n A ≤ 1 / 4 → ∑ k ∈ Finset.range n, I A k ≤ 1 / 4 * n := by
    intro A hA
    rwa [dd, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_le_iff₀ hn0] at hA
  have h7 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => h1 k
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_comm (s := Finset.range n)] at h7
  have h8 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hd _ (hnP j)
  have h9 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hd _ (hnQ j)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h8 h9
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have h10 := mul_le_mul_of_nonneg_left (hd _ hnE) hM.le
  have h11 := mul_pos hM hn0
  linarith

end Fibres

theorem Sys.cls_mono {d : ℕ → Set ℕ → ℝ} (S : Sys d) {A B : Set ℕ} (h : A ⊆ B) :
    cls (Null d) A ≤ cls (Null d) B := by
  rw [S.cls_le, Set.sdiff_eq_empty.2 h]
  exact S.null_empty

theorem no_iso {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hF : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop) {h : ℕ → ℕ}
    (hsurj : Function.Surjective h) (hfin : ∀ k, (h ⁻¹' {k}).Finite)
    (hcard : Tendsto (fun k => (h ⁻¹' {k}).ncard) atTop atTop)
    (e : SetsMod (Null (dd (fun _ => 1) h)) ≃o SetsMod (Null (dd f id))) : False := by
  have S := sys (f := fun _ => 1) (fun _ => zero_le_one) one_sum hfin
  have T := sys hf hF (h := id) fun k => Set.finite_singleton k
  obtain ⟨δ, hδ, H1⟩ := T.cont S e.symm (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨η, hη, H2⟩ := S.cont T e (show 0 < (δ / 2) ^ 2 by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  have hM : 1 / ((m + 1 : ℕ) : ℝ) < η := by
    push_cast
    exact hm
  choose B hB using fun j s : ZMod (m + 1) => cls_surj _ (e (cls _ (piece h (m + 1) j s)))
  have hBB : ∀ i j s t, i ≠ j → Null (dd f id) (B i s ∩ B j t) := by
    intro i j s t hne
    obtain ⟨a, ha⟩ := cls_surj _ (e.symm (cls _ (B i s ∩ B j t)))
    have h1 : ∀ u v, B i s ∩ B j t ⊆ B u v →
        Null (dd (fun _ => 1) h) (a \ piece h (m + 1) u v) := by
      intro u v huv
      rw [← S.cls_le, ha, e.symm_apply_le, ← hB]
      exact T.cls_mono huv
    refine S.null_map T e (A := a) (by rw [ha, e.apply_symm_apply]) (S.null_mono (fun x hx => ?_)
      (S.null_union (h1 i s Set.inter_subset_left) (h1 j t Set.inter_subset_right)))
    by_cases hx1 : x ∈ piece h (m + 1) i s
    · exact Or.inr ⟨hx, fun hx2 => hne (ZMod.val_injective _ (hx1.1.symm.trans hx2.1))⟩
    · exact Or.inl ⟨hx, hx1⟩
  let B' : ZMod (m + 1) → ZMod (m + 1) → Set ℕ := fun j s =>
    {x | x ∈ B j s ∧ ∀ i t, x ∈ B i t → i = j}
  have hB' : ∀ j s, Null (dd f id) (B j s \ B' j s) := by
    intro j s
    refine T.null_mono (fun x hx => ?_) (T.null_biUnion (Finset.univ.erase j)
      (fun i => ⋃ t ∈ Finset.univ, B i t ∩ B j s) fun i hi =>
        T.null_biUnion _ _ fun t _ => hBB i j t s (Finset.ne_of_mem_erase hi))
    have hx2 : ¬ ∀ i t, x ∈ B i t → i = j := fun h => hx.2 ⟨hx.1, h⟩
    push Not at hx2
    obtain ⟨i, t, hxi, hne⟩ := hx2
    simp only [Set.mem_iUnion]
    exact ⟨i, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, t, Finset.mem_univ _, hxi, hx.1⟩
  obtain ⟨V, hV, hZ⟩ := spread hf hF B' (fun i j s t x hi hj => hj.2 i s hi.1) (half_pos hδ)
    fun j s => (H2 _ _ (hB j s) (piece_small _ j s hM)).mono fun n hn =>
      (T.mono n (B' j s) (B j s) fun x hx => hx.1).trans hn
  choose P hP using fun j => cls_surj _ (e.symm (cls _ (V j)))
  choose Q hQ using fun s => cls_surj _ (e.symm (cls _ (⋃ j ∈ Finset.univ, B' j s \ V j)))
  refine gather hsurj hfin hcard (m + 1) P Q (fun j s => ?_)
    (fun j => H1 _ _ (hP j) ((hV j).mono fun n hn => hn.trans (by linarith)))
    (fun s => H1 _ _ (hQ s) ((hZ s).mono fun n hn => hn.trans (by linarith)))
  obtain ⟨G, hG⟩ := cls_surj _ (e (cls _ (P j ∪ Q s)))
  rw [← S.cls_le, ← e.le_iff_le, ← hB, ← hG, T.cls_le]
  have h1 : Null (dd f id) (V j \ G) := by
    rw [← T.cls_le, hG, ← e.symm_apply_le, ← hP]
    exact S.cls_mono Set.subset_union_left
  have h2 : Null (dd f id) ((⋃ j ∈ Finset.univ, B' j s \ V j) \ G) := by
    rw [← T.cls_le, hG, ← e.symm_apply_le, ← hQ]
    exact S.cls_mono Set.subset_union_right
  refine T.null_mono (fun x hx => ?_) (T.null_union (hB' j s) (T.null_union h1 h2))
  by_cases hx1 : x ∈ B' j s
  · by_cases hx2 : x ∈ V j
    · exact Or.inr (Or.inl ⟨hx2, hx.2⟩)
    · refine Or.inr (Or.inr ⟨?_, hx.2⟩)
      simp only [Set.mem_iUnion]
      exact ⟨j, Finset.mem_univ _, hx1, hx2⟩
  · exact Or.inl ⟨hx.1, hx1⟩

theorem embeds {d d' : ℕ → Set ℕ → ℝ} (S : Sys d) (T : Sys d') (g : ℕ → ℕ)
    (hg : ∀ A, Null d A ↔ Null d' (g ⁻¹' A)) :
    ∃ φ : SetsMod (Null d) ↪o SetsMod (Null d'), ∀ A, φ (cls _ A) = cls _ (g ⁻¹' A) := by
  have hm : ∀ s, s ∈ dualFilter (Null d) ↔ g ⁻¹' s ∈ dualFilter (Null d') := by
    intro s
    rw [mem_dualFilter S.null_empty (fun _ _ => S.null_mono) (fun _ _ => S.null_union),
      mem_dualFilter T.null_empty (fun _ _ => T.null_mono) (fun _ _ => T.null_union), hg,
      Set.preimage_compl]
  have hg' : Tendsto g (dualFilter (Null d')) (dualFilter (Null d)) := fun s hs => (hm s).1 hs
  refine ⟨OrderEmbedding.ofMapLEIff (fun a => a.compTendsto g hg') fun a b => ?_, fun A => rfl⟩
  induction a using Germ.inductionOn with
  | _ a =>
    induction b using Germ.inductionOn with
    | _ b =>
      rw [Germ.coe_compTendsto, Germ.coe_compTendsto, Germ.coe_le, Germ.coe_le]
      exact (hm {x | a x ≤ b x}).symm

theorem W_one (A : Set ℕ) (n : ℕ) : W (fun _ => 1) A n = ((A ∩ Set.Iio n).ncard : ℝ) := by
  classical
  have h1 : A ∩ Set.Iio n = ((Finset.range n).filter (· ∈ A) : Finset ℕ) := by
    ext x
    simp [and_comm]
  rw [h1, Set.ncard_coe_finset, W, Finset.sum_indicator_eq_sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

theorem densityZero_iff (A : Set ℕ) :
    DensityZero A ↔ Tendsto (fun n : ℕ => W (fun _ => 1) A n / n) atTop (𝓝 0) := by
  simp only [DensityZero, W_one]

theorem imageDensityZero_eq (h : ℕ → ℕ) :
    ImageDensityZero h = Null (dd (fun _ => 1) h) := by
  funext A
  simp [ImageDensityZero, densityZero_iff, Null, dd]

theorem weightZero_eq (f : ℕ → ℝ) : WeightZero f = Null (dd f id) := by
  funext A
  simp [WeightZero, Null, dd, W]

theorem densityZero_eq : DensityZero = WeightZero fun _ => 1 := by
  funext A
  simp [densityZero_iff, WeightZero, W]

theorem sum_inv (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (k : ℝ)⁻¹ = (harmonic n : ℝ) := by
  rw [Finset.sum_range_succ', harmonic]
  simp

theorem logDensityZero_eq : LogDensityZero = WeightZero fun i => (i : ℝ)⁻¹ := by
  funext A
  have hf : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun n => by positivity
  have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log n ≤ harmonic n ∧ (harmonic n : ℝ) ≤ 2 * Real.log n := by
    filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
    refine ⟨(Real.log_le_log (Nat.cast_pos.2 hn0) ?_).trans (log_add_one_le_harmonic n), ?_⟩
    · push_cast
      linarith
    · linarith [harmonic_le_one_add_log n]
  rw [WeightZero, ← tendsto_add_atTop_iff_nat 1]
  simp only [sum_inv]
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · refine squeeze_zero' ?_ ?_ h
    · filter_upwards [h1, h2] with n hn hn'
      exact div_nonneg (W_nonneg hf A _) (by linarith)
    · filter_upwards [h1, h2] with n hn hn'
      exact div_le_div_of_nonneg_left (W_nonneg hf A _) (by linarith) hn'.1
  · have h3 := h.const_mul 2
    rw [mul_zero] at h3
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [h1] with n hn
      exact div_nonneg (W_nonneg hf A _) (by linarith)
    · filter_upwards [h1, h2] with n hn hn'
      have h4 : (0 : ℝ) < Real.log n := by linarith
      rw [← mul_div_assoc, div_le_div_iff₀ h4 (by linarith)]
      have := mul_le_mul_of_nonneg_left hn'.2 (W_nonneg hf A (n + 1))
      rw [W] at this
      linarith

noncomputable def dy (A : Set ℕ) (b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ b), A.indicator (fun _ => (1 : ℝ)) (2 ^ b + i)

theorem dy_nonneg (A : Set ℕ) (b : ℕ) : 0 ≤ dy A b / 2 ^ b :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (by positivity)

theorem dy_le {A B : Set ℕ} {b : ℕ}
    (h : ∀ k, 2 ^ b ≤ k → k < 2 ^ (b + 1) → k ∈ A → k ∈ B) : dy A b / 2 ^ b ≤ dy B b / 2 ^ b := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  have h1 := Finset.mem_range.1 hi
  by_cases hA : 2 ^ b + i ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (h _ (by omega) (by rw [pow_succ]; omega) hA)]
  · rw [Set.indicator_of_notMem hA]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem W_two_pow (A : Set ℕ) (b : ℕ) :
    W (fun _ => 1) A (2 ^ (b + 1)) = W (fun _ => 1) A (2 ^ b) + dy A b := by
  rw [W, pow_succ, mul_two, Finset.sum_range_add, W, dy]

theorem dyadic (A : Set ℕ) :
    DensityZero A ↔ Tendsto (fun b => dy A b / 2 ^ b) atTop (𝓝 0) := by
  have h0 : ∀ _ : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  rw [densityZero_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := ((h.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero (dy_nonneg A) (fun b => ?_) h1
    have h2 := W_nonneg h0 A (2 ^ b)
    have h3 : (0 : ℝ) < 2 ^ b := by positivity
    simp only [Function.comp]
    rw [W_two_pow]
    push_cast
    rw [pow_succ, ← mul_div_assoc, div_le_div_iff₀ h3 (by positivity)]
    nlinarith
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (div_nonneg (W_nonneg h0 A n) n.cast_nonneg), fun ε hε => ?_⟩
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
      (h.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
    have key : ∀ b ≥ b₀, W (fun _ => 1) A (2 ^ b) ≤ 2 ^ b₀ + ε / 4 * 2 ^ b := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base =>
        have h1 := W_le h0 A (2 ^ b₀)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
        push_cast at h1
        have : 0 ≤ ε / 4 * 2 ^ b₀ := by positivity
        linarith
      | succ b hb ih =>
        have h1 := hb₀ b hb
        rw [div_lt_iff₀ (by positivity)] at h1
        rw [W_two_pow, pow_succ]
        linarith
    filter_upwards [eventually_ge_atTop (2 ^ b₀),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * 2 ^ b₀ / ε)] with n hn hn'
    have hn0 : 0 < n := (Nat.two_pow_pos b₀).trans_le hn
    have h1 : W (fun _ => 1) A n ≤ W (fun _ => 1) A (2 ^ (Nat.log 2 n + 1)) :=
      W_mono_right h0 A (Nat.lt_pow_succ_log_self one_lt_two n).le
    have h2 := key (Nat.log 2 n + 1) ((Nat.le_log_of_pow_le one_lt_two hn).trans (Nat.le_succ _))
    have h3 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    rw [div_lt_iff₀ hε] at hn'
    rw [div_lt_iff₀ (Nat.cast_pos.2 hn0)]
    rw [pow_succ (2 : ℝ)] at h2
    linarith

theorem sum_mod (u : ℕ → ℝ) (p q : ℕ) :
    ∑ i ∈ Finset.range (q * p), u (i % p) = q * ∑ i ∈ Finset.range p, u i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range p, u ((q * p + x) % p) = ∑ i ∈ Finset.range p, u i :=
      Finset.sum_congr rfl fun x hx => by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
    rw [this]
    push_cast
    ring

theorem choices {h : ℕ → ℕ} (hsurj : Function.Surjective h) (hfin : ∀ k, (h ⁻¹' {k}).Finite) :
    ∃ (r : ℕ → ℕ) (c : ℕ → ℕ → ℕ), (∀ b, r b ≤ b) ∧ Tendsto r atTop atTop ∧
      (∀ b k, h (c b k) = k) ∧
      ∀ m A, ∃ b, r b = m ∧ ∀ k < 2 ^ (m + 1), k ∈ h '' A → c b k ∈ A := by
  classical
  let sec : Finset ℕ → ℕ → ℕ := fun a k =>
    if H : ∃ x ∈ a, h x = k then H.choose else (hsurj k).choose
  have hU : ∀ m, (h ⁻¹' Set.Iio (2 ^ (m + 1))).Finite := fun m =>
    (Set.finite_Iio _).preimage' fun k _ => hfin k
  let U : ℕ → Finset ℕ := fun m => (hU m).toFinset
  let a : ℕ → Finset ℕ := fun b => (Encodable.decode b.unpair.2).getD ∅
  let good : ℕ → Prop := fun b => a b ⊆ U b.unpair.1 ∧ Encodable.encode (a b) = b.unpair.2
  refine ⟨fun b => if good b then b.unpair.1 else b, fun b => sec (a b), fun b => ?_, ?_,
    fun b k => ?_, fun m A => ?_⟩
  · dsimp only
    split_ifs
    · exact Nat.unpair_left_le b
    · exact le_rfl
  · refine tendsto_atTop.2 fun K => ?_
    have h1 : (Set.Iio K ∪ ⋃ m ∈ Finset.range K,
        (fun s : Finset ℕ => Nat.pair m (Encodable.encode s)) '' (U m).powerset).Finite :=
      (Set.finite_Iio K).union ((Finset.range K).finite_toSet.biUnion fun m _ =>
        ((U m).powerset.finite_toSet).image _)
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [h1.eventually_cofinite_notMem] with b hb
    by_contra hlt
    refine hb ?_
    split_ifs at hlt with hg
    · refine Or.inr ?_
      simp only [Set.mem_iUnion]
      refine ⟨b.unpair.1, Finset.mem_range.2 (not_le.1 hlt), a b, Finset.mem_powerset.2 hg.1, ?_⟩
      dsimp only
      rw [hg.2, Nat.pair_unpair]
    · exact Or.inl (not_le.1 hlt)
  · dsimp only [sec]
    split_ifs with H
    · exact H.choose_spec.2
    · exact (hsurj k).choose_spec
  · have h1 : a (Nat.pair m (Encodable.encode ((U m).filter (· ∈ A)))) = (U m).filter (· ∈ A) := by
      simp [a]
    refine ⟨Nat.pair m (Encodable.encode ((U m).filter (· ∈ A))), ?_, fun k hk hkA => ?_⟩
    · refine (ite_eq_left ⟨?_, ?_⟩).trans (by simp)
      · rw [h1, Nat.unpair_pair]
        exact Finset.filter_subset _ _
      · rw [h1, Nat.unpair_pair]
    · obtain ⟨x, hx, rfl⟩ := hkA
      have H : ∃ y ∈ (U m).filter (· ∈ A), h y = h x :=
        ⟨x, Finset.mem_filter.2 ⟨(hU m).mem_toFinset.2 hk, hx⟩, rfl⟩
      simp only [h1, sec]
      rw [dite_eq_left H]
      exact (Finset.mem_filter.1 H.choose_spec.1).2

theorem rb_image {h : ℕ → ℕ} (hsurj : Function.Surjective h) (hfin : ∀ k, (h ⁻¹' {k}).Finite) :
    RudinBlassLE (ImageDensityZero h) DensityZero := by
  obtain ⟨r, c, hr, hrt, hc, hhit⟩ := choices hsurj hfin
  let g : ℕ → ℕ := fun m =>
    c (Nat.log 2 m) (2 ^ r (Nat.log 2 m) + m % 2 ^ r (Nat.log 2 m))
  have hlog : Tendsto (Nat.log 2) atTop atTop := tendsto_atTop.2 fun K =>
    (eventually_ge_atTop (2 ^ K)).mono fun n hn => Nat.le_log_of_pow_le one_lt_two hn
  have key : ∀ A b, dy (g ⁻¹' A) b / 2 ^ b = dy (c b ⁻¹' A) (r b) / 2 ^ r b := by
    intro A b
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (hr b)
    have h1 : dy (g ⁻¹' A) b = ((2 ^ q : ℕ) : ℝ) * dy (c b ⁻¹' A) (r b) := by
      rw [dy, dy, ← sum_mod (fun i => (c b ⁻¹' A).indicator (fun _ => (1 : ℝ)) (2 ^ r b + i)),
        ← pow_add, ← hq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 : Nat.log 2 (2 ^ b + i) = b := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
        (by rw [pow_succ]; have := Finset.mem_range.1 hi; omega)
      have h3 : (2 ^ b + i) % 2 ^ r b = i % 2 ^ r b := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (hr b)), zero_add, Nat.mod_mod]
      have h4 : g (2 ^ b + i) = c b (2 ^ r b + i % 2 ^ r b) := by
        simp only [g]
        rw [h2, h3]
      by_cases hA : c b (2 ^ r b + i % 2 ^ r b) ∈ A
      · rw [Set.indicator_of_mem (show 2 ^ b + i ∈ g ⁻¹' A by rwa [Set.mem_preimage, h4]),
          Set.indicator_of_mem (show 2 ^ r b + i % 2 ^ r b ∈ c b ⁻¹' A from hA)]
      · rw [Set.indicator_of_notMem (show 2 ^ b + i ∉ g ⁻¹' A by rwa [Set.mem_preimage, h4]),
          Set.indicator_of_notMem (show 2 ^ r b + i % 2 ^ r b ∉ c b ⁻¹' A from hA)]
    have h4 : (2 : ℝ) ^ b = 2 ^ q * 2 ^ r b := by rw [← pow_add, ← hq]
    rw [h1, h4]
    push_cast
    exact mul_div_mul_left _ _ (by positivity)
  refine ⟨g, fun y => ?_, fun A => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((hrt.comp hlog).eventually_gt_atTop (h y))
    refine (Set.finite_Iio N).subset fun m hm => ?_
    by_contra hmN
    have h1 : h y < r (Nat.log 2 m) := hN m (not_lt.1 hmN)
    have h2 : h (g m) = 2 ^ r (Nat.log 2 m) + m % 2 ^ r (Nat.log 2 m) := hc _ _
    rw [show g m = y from hm] at h2
    have h3 : r (Nat.log 2 m) < 2 ^ r (Nat.log 2 m) := Nat.lt_two_pow_self
    omega
  · rw [ImageDensityZero, dyadic, dyadic]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · refine squeeze_zero (dy_nonneg _) (fun b => ?_) (H.comp hrt)
      rw [key]
      exact dy_le fun k _ _ hk => ⟨c b k, hk, hc b k⟩
    · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
        ha.trans_le (dy_nonneg _ n), fun ε hε => ?_⟩
      obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (H.eventually (gt_mem_nhds hε))
      filter_upwards [eventually_ge_atTop b₀] with m hm
      obtain ⟨b, rfl, hb⟩ := hhit m A
      refine lt_of_le_of_lt (dy_le (B := c b ⁻¹' A) fun k _ hk hkA => hb k hk hkA) ?_
      rw [← key]
      exact hb₀ b (hm.trans (hr b))

theorem coarse_density (h : ℕ → ℕ) (hsurj : Function.Surjective h)
    (hfin : ∀ k, (h ⁻¹' {k}).Finite)
    (hcard : Tendsto (fun k => (h ⁻¹' {k}).ncard) atTop atTop) :
    (RudinBlassLE (ImageDensityZero h) DensityZero ∧
      RudinBlassLE DensityZero (ImageDensityZero h)) ∧
    (Nonempty (SetsMod (ImageDensityZero h) ↪o SetsMod DensityZero) ∧
      Nonempty (SetsMod DensityZero ↪o SetsMod (ImageDensityZero h))) ∧
    (∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
      Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop →
      IsEmpty (SetsMod (ImageDensityZero h) ≃o SetsMod (WeightZero f)) ∧
      ¬ ∃ σ : ℕ ≃ ℕ, ∀ A : Set ℕ, ImageDensityZero h A ↔ WeightZero f (σ '' A)) ∧
    IsEmpty (SetsMod (ImageDensityZero h) ≃o SetsMod DensityZero) ∧
    IsEmpty (SetsMod (ImageDensityZero h) ≃o SetsMod LogDensityZero) := by
  have h1 := rb_image hsurj hfin
  have h2 : RudinBlassLE DensityZero (ImageDensityZero h) :=
    ⟨h, hfin, fun A => by rw [ImageDensityZero, Set.image_preimage_eq A hsurj]⟩
  have hone : ∀ _ : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have S := sys (f := fun _ => 1) hone one_sum hfin
  have D := sys (f := fun _ => 1) hone one_sum (h := id) fun k => Set.finite_singleton k
  have main : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
      Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop →
      IsEmpty (SetsMod (ImageDensityZero h) ≃o SetsMod (WeightZero f)) := by
    intro f hf hF
    rw [imageDensityZero_eq, weightZero_eq]
    exact ⟨fun e => no_iso hf hF hsurj hfin hcard e⟩
  refine ⟨⟨h1, h2⟩, ⟨?_, ?_⟩, fun f hf hF => ⟨main f hf hF, ?_⟩, ?_, ?_⟩
  · rw [densityZero_eq, weightZero_eq, imageDensityZero_eq] at *
    obtain ⟨g, -, hg⟩ := h1
    exact ⟨(embeds S D g hg).choose⟩
  · rw [densityZero_eq, weightZero_eq, imageDensityZero_eq] at *
    obtain ⟨g, -, hg⟩ := h2
    exact ⟨(embeds D S g hg).choose⟩
  · rintro ⟨σ, hσ⟩
    have h3 := main f hf hF
    have T := sys hf hF (h := id) fun k => Set.finite_singleton k
    rw [weightZero_eq, imageDensityZero_eq] at *
    obtain ⟨φ, hφ⟩ := embeds S T σ.symm fun A => by
      rw [hσ, σ.image_eq_preimage_symm]
    refine h3.false (RelIso.ofSurjective φ fun a => ?_)
    obtain ⟨A, rfl⟩ := cls_surj _ a
    exact ⟨cls _ (σ ⁻¹' A), by rw [hφ, ← Set.preimage_comp]; simp⟩
  · rw [densityZero_eq]
    exact main _ hone one_sum
  · rw [logDensityZero_eq]
    refine main _ (fun n => by positivity) ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [sum_inv]
    exact tendsto_atTop_mono log_add_one_le_harmonic
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

theorem sqrt_fibres : Function.Surjective Nat.sqrt ∧ (∀ k, (Nat.sqrt ⁻¹' {k}).Finite) ∧
    Tendsto (fun k => (Nat.sqrt ⁻¹' {k}).ncard) atTop atTop := by
  have h1 : ∀ k, Nat.sqrt ⁻¹' {k} = Finset.Ico (k * k) ((k + 1) * (k + 1)) := by
    intro k
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_Ico, Set.mem_Ico]
    rw [eq_comm]
    exact Nat.eq_sqrt
  refine ⟨fun k => ⟨k * k, Nat.sqrt_eq k⟩, fun k => ?_, ?_⟩
  · rw [h1]
    exact Finset.finite_toSet _
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    rw [h1, Set.ncard_coe_finset, Nat.card_Ico, id]
    have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    omega

end Erdos1123.CoarseDensity
