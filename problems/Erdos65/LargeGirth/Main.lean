import Mathlib

namespace Erdos65.LargeGirth

open Finset
open scoped Classical

universe u v w

def cycleLengths {V : Type u} (G : SimpleGraph V) : Set ℕ :=
  {l | ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l}

noncomputable def reciprocalSum {V : Type u} (G : SimpleGraph V) : ℝ :=
  ∑' l : cycleLengths G, (1 : ℝ) / ((l : ℕ) : ℝ)

noncomputable def fStar (α : ℝ) (g : ℕ) : EReal :=
  ⨅ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : α * n < G.edgeSet.ncard) (_ : (g : ℕ∞) < G.egirth),
    (reciprocalSum G : EReal)

section

variable {V : Type u} {G : SimpleGraph V}

structure IsP (G : SimpleGraph V) (h : ℕ) (q : ℕ → V) : Prop where
  adj : ∀ i, i < h → G.Adj (q i) (q (i + 1))
  inj : ∀ i j, i ≤ h → j ≤ h → q i = q j → i = j

theorem IsP.mono {h k : ℕ} {q : ℕ → V} (hq : IsP G h q) (hk : k ≤ h) : IsP G k q :=
  ⟨fun i hi => hq.adj i (by omega), fun i j hi hj => hq.inj i j (by omega) (by omega)⟩

theorem IsP.shift {h i k : ℕ} {q : ℕ → V} (hq : IsP G h q) (hk : i + k ≤ h) :
    IsP G k (fun s => q (i + s)) :=
  ⟨fun s hs => hq.adj (i + s) (by omega),
    fun s t hs ht e => by have := hq.inj (i + s) (i + t) (by omega) (by omega) e; omega⟩

theorem IsP.congr {h : ℕ} {q r : ℕ → V} (hq : IsP G h q) (e : ∀ i, i ≤ h → r i = q i) :
    IsP G h r :=
  ⟨fun i hi => by rw [e i (by omega), e (i + 1) (by omega)]; exact hq.adj i hi,
    fun i j hi hj h1 => hq.inj i j hi hj (by rw [← e i hi, ← e j hj]; exact h1)⟩

theorem exists_walk (G : SimpleGraph V) : ∀ (h : ℕ) (q : ℕ → V),
    (∀ i, i < h → G.Adj (q i) (q (i + 1))) →
    ∃ w : G.Walk (q 0) (q h), w.length = h ∧ ∀ i, i ≤ h → w.getVert i = q i := by
  intro h
  induction h with
  | zero =>
    intro q _
    exact ⟨SimpleGraph.Walk.nil, rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      rfl⟩
  | succ h ih =>
    intro q hq
    obtain ⟨w, hw, hv⟩ := ih (fun s => q (s + 1)) (fun i hi => hq (i + 1) (by omega))
    refine ⟨SimpleGraph.Walk.cons (hq 0 (by omega)) w, by simp [hw], ?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [SimpleGraph.Walk.getVert_cons_succ]
      exact hv i (by omega)

theorem IsP.exists_walk {h : ℕ} {q : ℕ → V} (hq : IsP G h q) :
    ∃ w : G.Walk (q 0) (q h), w.IsPath ∧ w.length = h ∧ ∀ i, i ≤ h → w.getVert i = q i := by
  obtain ⟨w, hw, hv⟩ := LargeGirth.exists_walk G h q hq.adj
  refine ⟨w, ?_, hw, hv⟩
  rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
  intro i hi j hj e
  have hi' : i ≤ h := by rw [← hw]; exact hi
  have hj' : j ≤ h := by rw [← hw]; exact hj
  rw [hv i hi', hv j hj'] at e
  exact hq.inj i j hi' hj' e

theorem uniq {g a c : ℕ} {p q : ℕ → V} (hg : ∀ l ∈ cycleLengths G, g ≤ l)
    (hp : IsP G a p) (hq : IsP G c q) (h0 : p 0 = q 0) (h1 : p a = q c) (hlt : a + c < g) :
    a = c ∧ ∀ i, i ≤ a → p i = q i := by
  obtain ⟨w, hw, hwl, hwv⟩ := hp.exists_walk
  obtain ⟨w', hw', hwl', hwv'⟩ := hq.exists_walk
  have key : w = w'.copy h0.symm h1.symm := by
    by_contra hne
    obtain ⟨u', v', p', q', hp', hq', hc⟩ :=
      hw.exists_isCycle_of_ne (q := w'.copy h0.symm h1.symm) (by simpa using hw') hne
    have h2 := hg _ ⟨_, _, hc, rfl⟩
    obtain ⟨r1, r2, e1⟩ := hp'
    obtain ⟨r3, r4, e2⟩ := hq'
    have h3 := congrArg SimpleGraph.Walk.length e1
    have h4 := congrArg SimpleGraph.Walk.length e2
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_copy] at h2 h3 h4
    omega
  have hac : a = c := by
    have := congrArg SimpleGraph.Walk.length key
    simp only [SimpleGraph.Walk.length_copy] at this
    omega
  refine ⟨hac, fun i hi => ?_⟩
  rw [← hwv i hi, ← hwv' i (by omega), key, SimpleGraph.Walk.getVert_copy]

theorem closed_cycle {m : ℕ} {r : ℕ → V} (hm : 3 ≤ m) (hr : IsP G (m - 1) r)
    (hc : G.Adj (r (m - 1)) (r 0)) : m ∈ cycleLengths G := by
  obtain ⟨w, hw, hwl, hwv⟩ := hr.exists_walk
  refine ⟨_, SimpleGraph.Walk.cons hc w, ?_, by simp [hwl]; omega⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨hw, fun hmem => ?_⟩
  rw [Sym2.eq_swap, hw.mk_start_mem_edges_iff] at hmem
  have h1 := hmem.1
  have h2 : w.snd = r 1 := hwv 1 (by omega)
  rw [h2] at h1
  have := hr.inj (m - 1) 1 (by omega) (by omega) h1
  omega

theorem two_paths_cycle {h : ℕ} {p q : ℕ → V} (h2 : 2 ≤ h) (hp : IsP G h p) (hq : IsP G h q)
    (h0 : p 0 = q 0) (h1 : p h = q h)
    (hd : ∀ i j, 0 < i → i < h → 0 < j → j < h → p i ≠ q j) : 2 * h ∈ cycleLengths G := by
  have hr : IsP G (2 * h - 1) (fun k => if k ≤ h then p k else q (2 * h - k)) := by
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases h3 : i + 1 ≤ h
      · simp only [h3, ite_true, show i ≤ h by omega]
        exact hp.adj i (by omega)
      · by_cases h4 : i ≤ h
        · obtain rfl : i = h := by omega
          simp only [le_refl, ite_true, h3, ite_false, h1]
          have := (hq.adj (i - 1) (by omega)).symm
          rw [show i - 1 + 1 = i by omega] at this
          rw [show 2 * i - (i + 1) = i - 1 by omega]
          exact this
        · simp only [h3, h4, ite_false]
          have := (hq.adj (2 * h - (i + 1)) (by omega)).symm
          rw [show 2 * h - (i + 1) + 1 = 2 * h - i by omega] at this
          exact this
    · have key : ∀ i j, i ≤ h → h < j → j ≤ 2 * h - 1 → p i ≠ q (2 * h - j) := by
        intro i j hi hj hj' e
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [h0] at e
          have := hq.inj _ _ (by omega) (by omega) e
          omega
        · rcases Nat.lt_or_ge i h with h5 | h5
          · exact hd i (2 * h - j) hi0 h5 (by omega) (by omega) e
          · obtain rfl : i = h := by omega
            rw [h1] at e
            have := hq.inj _ _ (by omega) (by omega) e
            omega
      intro i j hi hj e
      by_cases h3 : i ≤ h <;> by_cases h4 : j ≤ h
      · simp only [h3, h4, ite_true] at e
        exact hp.inj i j h3 h4 e
      · simp only [h3, h4, ite_true, ite_false] at e
        exact absurd e (key i j h3 (by omega) hj)
      · simp only [h3, h4, ite_true, ite_false] at e
        exact absurd e.symm (key j i h4 (by omega) hi)
      · simp only [h3, h4, ite_false] at e
        have := hq.inj _ _ (by omega) (by omega) e
        omega
  refine closed_cycle (by omega) hr ?_
  simp only [show ¬ (2 * h - 1 ≤ h) by omega, ite_false, Nat.zero_le, ite_true, h0]
  rw [show 2 * h - (2 * h - 1) = 0 + 1 by omega]
  exact (hq.adj 0 (by omega)).symm

end

section

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

noncomputable def cw (G : SimpleGraph V) (v : V) : ℝ := ((G.degree v : ℝ) - 1)⁻¹

noncomputable def wt (G : SimpleGraph V) (h : ℕ) (q : ℕ → V) : ℝ := ∏ i ∈ range h, cw G (q i)

def pset (G : SimpleGraph V) (f x : V) (h : ℕ) : Set (ℕ → V) :=
  {q | IsP G h q ∧ q 0 = x ∧ q 1 ≠ f ∧ ∀ k, h ≤ k → q k = q h}

theorem pset_finite (G : SimpleGraph V) (f x : V) (h : ℕ) : (pset G f x h).Finite := by
  refine Set.Finite.of_injOn (f := fun (q : ℕ → V) (i : Fin (h + 1)) => q i)
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro p hp q hq e
  funext k
  rcases Nat.lt_or_ge k (h + 1) with hk | hk
  · exact congrFun e ⟨k, hk⟩
  · rw [hp.2.2.2 k (by omega), hq.2.2.2 k (by omega)]
    exact congrFun e ⟨h, by omega⟩

noncomputable def ps (G : SimpleGraph V) (f x : V) (h : ℕ) : Finset (ℕ → V) :=
  (pset_finite G f x h).toFinset

theorem mem_ps {f x : V} {h : ℕ} {q : ℕ → V} : q ∈ ps G f x h ↔
    IsP G h q ∧ q 0 = x ∧ q 1 ≠ f ∧ ∀ k, h ≤ k → q k = q h := by
  simp [ps, pset]

theorem ps_ext {f x f' x' : V} {h : ℕ} {p q : ℕ → V} (hp : p ∈ ps G f x h)
    (hq : q ∈ ps G f' x' h) (e : ∀ k, k ≤ h → p k = q k) : p = q := by
  rw [mem_ps] at hp hq
  funext k
  rcases Nat.lt_or_ge k h with hk | hk
  · exact e k hk.le
  · rw [hp.2.2.2 k hk, hq.2.2.2 k hk]
    exact e h le_rfl

def tr (i : ℕ) (q : ℕ → V) : ℕ → V := fun k => q (min k i)

def sh (i : ℕ) (q : ℕ → V) : ℕ → V := fun k => q (i + k)

noncomputable def ex (h : ℕ) (q : ℕ → V) (z : V) : ℕ → V := fun k => if k ≤ h then q k else z

theorem tr_mem {f x : V} {h i : ℕ} {q : ℕ → V} (hq : q ∈ ps G f x h) (h1 : 1 ≤ i) (hi : i ≤ h) :
    tr i q ∈ ps G f x i := by
  rw [mem_ps] at hq ⊢
  refine ⟨(hq.1.mono hi).congr fun k hk => ?_, ?_, ?_, fun k hk => ?_⟩
  · simp [tr, min_eq_left hk]
  · simpa [tr] using hq.2.1
  · simpa [tr, min_eq_left h1] using hq.2.2.1
  · simp [tr, min_eq_right hk]

theorem sh_mem {f x : V} {h i : ℕ} {q : ℕ → V} (hq : q ∈ ps G f x h) (h1 : 1 ≤ i) (hi : i ≤ h) :
    sh i q ∈ ps G (tr i q (i - 1)) (tr i q i) (h - i) := by
  rw [mem_ps] at hq ⊢
  refine ⟨hq.1.shift (by omega), by simp [tr, sh], ?_, fun k hk => ?_⟩
  · simp only [tr, sh, min_eq_left (show i - 1 ≤ i by omega)]
    intro e
    rcases Nat.lt_or_ge i h with h2 | h2
    · have := hq.1.inj _ _ (by omega) (by omega) e
      omega
    · obtain rfl : i = h := by omega
      rw [hq.2.2.2 (i + 1) (by omega)] at e
      have := hq.1.inj _ _ (by omega) (by omega) e
      omega
  · simp only [sh]
    rw [hq.2.2.2 (i + k) (by omega), show i + (h - i) = h by omega]

theorem wt_split (h i : ℕ) (hi : i ≤ h) (q : ℕ → V) :
    wt G h q = wt G i (tr i q) * wt G (h - i) (sh i q) := by
  unfold wt
  rw [show range h = range (i + (h - i)) by congr 1; omega, prod_range_add]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp [tr, min_eq_left hk.le]

theorem cw_nonneg (h2 : ∀ v, 2 ≤ G.degree v) (v : V) : 0 ≤ cw G v := by
  have : (2 : ℝ) ≤ G.degree v := by exact_mod_cast h2 v
  exact inv_nonneg.2 (by linarith)

theorem cw_le_one (h2 : ∀ v, 2 ≤ G.degree v) (v : V) : cw G v ≤ 1 := by
  have : (2 : ℝ) ≤ G.degree v := by exact_mod_cast h2 v
  exact inv_le_one_of_one_le₀ (by linarith)

theorem wt_nonneg (h2 : ∀ v, 2 ≤ G.degree v) (h : ℕ) (q : ℕ → V) : 0 ≤ wt G h q :=
  prod_nonneg fun _ _ => cw_nonneg h2 _

theorem decomp (h2 : ∀ v, 2 ≤ G.degree v) (f x : V) {h i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ h)
    (Φ : (ℕ → V) → (ℕ → V) → ℝ) (hΦ : ∀ p r, 0 ≤ Φ p r) :
    ∑ q ∈ ps G f x h, wt G h q * Φ (tr i q) (sh i q) ≤
      ∑ p ∈ ps G f x i, wt G i p *
        ∑ r ∈ ps G (p (i - 1)) (p i) (h - i), wt G (h - i) r * Φ p r := by
  simp_rw [mul_sum]
  rw [sum_sigma']
  have hinj : Set.InjOn (fun q : ℕ → V => (⟨tr i q, sh i q⟩ : Σ _ : ℕ → V, ℕ → V))
      (ps G f x h : Set (ℕ → V)) := by
    intro p _ q _ e
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    funext k
    rcases Nat.lt_or_ge k i with hk | hk
    · have := congrFun e.1 k
      simpa [tr, min_eq_left hk.le] using this
    · have := congrFun e.2 (k - i)
      simpa [sh, show i + (k - i) = k by omega] using this
  calc ∑ q ∈ ps G f x h, wt G h q * Φ (tr i q) (sh i q)
      = ∑ q ∈ ps G f x h, (fun s : (Σ _ : ℕ → V, ℕ → V) =>
          wt G i s.1 * (wt G (h - i) s.2 * Φ s.1 s.2)) ⟨tr i q, sh i q⟩ := by
        refine sum_congr rfl fun q _ => ?_
        rw [wt_split h i hi q, mul_assoc]
    _ = ∑ s ∈ (ps G f x h).image
          (fun q : ℕ → V => (⟨tr i q, sh i q⟩ : Σ _ : ℕ → V, ℕ → V)),
          wt G i s.1 * (wt G (h - i) s.2 * Φ s.1 s.2) := by
        rw [sum_image hinj]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ =>
          mul_nonneg (wt_nonneg h2 _ _) (mul_nonneg (wt_nonneg h2 _ _) (hΦ _ _))
        intro s hs
        rw [mem_image] at hs
        obtain ⟨q, hq, rfl⟩ := hs
        rw [mem_sigma]
        exact ⟨tr_mem hq h1 hi, sh_mem hq h1 hi⟩

noncomputable def Av (G : SimpleGraph V) (f x y : V) (h : ℕ) : ℝ :=
  ∑ q ∈ ps G f x h, wt G h q * if q h = y then 1 else 0

noncomputable def Sv (G : SimpleGraph V) (f x : V) (h : ℕ) : ℝ := ∑ q ∈ ps G f x h, wt G h q

noncomputable def Mv (G : SimpleGraph V) (h : ℕ) : ℝ :=
  ⨆ t : V × V × V, if G.Adj t.1 t.2.1 then Av G t.1 t.2.1 t.2.2 h else 0

theorem Av_nonneg (h2 : ∀ v, 2 ≤ G.degree v) (f x y : V) (h : ℕ) : 0 ≤ Av G f x y h :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nonneg h2 _ _) (by split_ifs <;> norm_num)

theorem Sv_nonneg (h2 : ∀ v, 2 ≤ G.degree v) (f x : V) (h : ℕ) : 0 ≤ Sv G f x h :=
  sum_nonneg fun _ _ => wt_nonneg h2 _ _

theorem Av_le_Mv {f x : V} (hf : G.Adj f x) (y : V) (h : ℕ) : Av G f x y h ≤ Mv G h := by
  have := le_ciSup (f := fun t : V × V × V =>
    if G.Adj t.1 t.2.1 then Av G t.1 t.2.1 t.2.2 h else 0) (Set.finite_range _).bddAbove (f, x, y)
  rw [ite_eq_left hf] at this
  exact this

theorem Mv_nonneg (h2 : ∀ v, 2 ≤ G.degree v) (h : ℕ) : 0 ≤ Mv G h :=
  Real.iSup_nonneg fun t => by
    split_ifs
    · exact Av_nonneg h2 _ _ _ _
    · exact le_rfl

theorem Mv_le {h : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ f x y, G.Adj f x → Av G f x y h ≤ B) : Mv G h ≤ B :=
  Real.iSup_le (fun t => by
    split_ifs with h1
    · exact H _ _ _ h1
    · exact hB) hB

end

section

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem sum_inj {ι : Type v} {κ : Type w} (s : Finset ι) (t : Finset κ) (e : ι → κ)
    (he : ∀ i ∈ s, e i ∈ t) (hinj : Set.InjOn e (s : Set ι)) (F : ι → ℝ) (H : κ → ℝ)
    (hF : ∀ i ∈ s, F i ≤ H (e i)) (hH : ∀ k ∈ t, 0 ≤ H k) :
    ∑ i ∈ s, F i ≤ ∑ k ∈ t, H k :=
  calc ∑ i ∈ s, F i ≤ ∑ i ∈ s, H (e i) := sum_le_sum hF
    _ = ∑ k ∈ s.image e, H k := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun k hk => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hk; exact he i hi)
        (fun k hk _ => hH k hk)

theorem step_sum (h2 : ∀ v, 2 ≤ G.degree v) {f x : V} (hf : G.Adj f x) :
    ∑ _z ∈ (G.neighborFinset x).erase f, cw G x = 1 := by
  rw [sum_const, card_erase_of_mem (by simpa using hf.symm), G.card_neighborFinset_eq_degree]
  have h3 := h2 x
  have h4 : (2 : ℝ) ≤ G.degree x := by exact_mod_cast h3
  rw [nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  exact mul_inv_cancel₀ (by linarith)

theorem wt_ex (h : ℕ) (q : ℕ → V) (z : V) :
    wt G (h + 1) (ex h q z) = wt G h q * cw G (q h) := by
  unfold wt
  rw [prod_range_succ]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    simp [ex, hk.le]
  · simp [ex]

theorem ex_mem {f x z : V} {h : ℕ} {q : ℕ → V} (hq : q ∈ ps G f x h) (hz : G.Adj (q h) z)
    (ha : ∀ k, k ≤ h → q k ≠ z) (h0 : h = 0 → z ≠ f) : ex h q z ∈ ps G f x (h + 1) := by
  rw [mem_ps] at hq ⊢
  refine ⟨⟨fun i hi => ?_, fun i j hi hj e => ?_⟩, ?_, ?_, fun k hk => ?_⟩
  · by_cases h1 : i < h
    · simp only [ex, h1.le, show i + 1 ≤ h by omega, ite_true]
      exact hq.1.adj i h1
    · obtain rfl : i = h := by omega
      simpa [ex] using hz
  · by_cases h1 : i ≤ h <;> by_cases h2 : j ≤ h
    · simp only [ex, h1, h2, ite_true] at e
      exact hq.1.inj i j h1 h2 e
    · simp only [ex, h1, h2, ite_true, ite_false] at e
      exact absurd e (ha i h1)
    · simp only [ex, h1, h2, ite_true, ite_false] at e
      exact absurd e.symm (ha j h2)
    · omega
  · simpa [ex] using hq.2.1
  · by_cases h1 : 1 ≤ h
    · simpa [ex, h1] using hq.2.2.1
    · simpa [ex, h1] using h0 (by omega)
  · simp [ex, show ¬ k ≤ h by omega]

theorem Sv_one_le (h2 : ∀ v, 2 ≤ G.degree v) {f x : V} (hf : G.Adj f x) : Sv G f x 1 ≤ 1 := by
  rw [← step_sum h2 hf]
  refine sum_inj _ _ (fun q => q 1) ?_ ?_ _ (fun _ => cw G x) ?_ fun _ _ => cw_nonneg h2 _
  · intro q hq
    rw [mem_ps] at hq
    rw [mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨hq.2.2.1, ?_⟩
    have := hq.1.adj 0 (by omega)
    rwa [hq.2.1] at this
  · intro p hp q hq e
    refine ps_ext hp hq fun k hk => ?_
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [(mem_ps.1 hp).2.1, (mem_ps.1 hq).2.1]
    · exact e
  · intro q hq
    simp [wt, (mem_ps.1 hq).2.1]

theorem ps_adj {f x : V} {h : ℕ} {q : ℕ → V} (hq : q ∈ ps G f x h) (h1 : 1 ≤ h) :
    G.Adj (q (h - 1)) (q h) := by
  have := (mem_ps.1 hq).1.adj (h - 1) (by omega)
  rwa [show h - 1 + 1 = h by omega] at this

theorem Sv_anti (h2 : ∀ v, 2 ≤ G.degree v) (f x : V) {h : ℕ} (h1 : 1 ≤ h) :
    Sv G f x (h + 1) ≤ Sv G f x h := by
  have h3 := decomp h2 f x (h := h + 1) h1 (by omega) (fun _ _ => 1) (fun _ _ => zero_le_one)
  simp only [mul_one, show h + 1 - h = 1 by omega] at h3
  refine h3.trans (sum_le_sum fun p hp => ?_)
  exact mul_le_of_le_one_right (wt_nonneg h2 _ _) (Sv_one_le h2 (ps_adj hp h1))

theorem mass (h2 : ∀ v, 2 ≤ G.degree v) (f x y : V) {h i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ h)
    (χ : (ℕ → V) → ℝ) (hχ : ∀ p, 0 ≤ χ p) :
    ∑ q ∈ ps G f x h, wt G h q * (χ (tr i q) * if q h = y then 1 else 0) ≤
      (∑ p ∈ ps G f x i, wt G i p * χ p) * Mv G (h - i) := by
  have h3 := decomp h2 f x h1 hi (fun p r => χ p * if r (h - i) = y then 1 else 0)
    (fun p r => mul_nonneg (hχ p) (by split_ifs <;> norm_num))
  simp only [sh, show i + (h - i) = h by omega] at h3
  refine h3.trans ?_
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h2 _ _)
  have h4 := Av_le_Mv (ps_adj hp h1) y (h - i)
  calc _ = χ p * Av G (p (i - 1)) (p i) y (h - i) := by
        unfold Av
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hχ p)

theorem Mv_anti (h2 : ∀ v, 2 ≤ G.degree v) (h : ℕ) : Mv G (h + 1) ≤ Mv G h := by
  refine Mv_le (Mv_nonneg h2 h) fun f x y hf => ?_
  have h3 := mass h2 f x y (h := h + 1) (i := 1) le_rfl (by omega) (fun _ => 1)
    (fun _ => zero_le_one)
  simp only [mul_one, one_mul, show h + 1 - 1 = h by omega] at h3
  refine h3.trans ?_
  have h4 := Sv_one_le h2 hf
  unfold Sv at h4
  exact mul_le_of_le_one_left (Mv_nonneg h2 h) h4

theorem wt_block (h2 : ∀ v, 2 ≤ G.degree v) {K : ℕ}
    (hK : ∀ q : ℕ → V, IsP G (K - 1) q → ∃ i, i < K ∧ 3 ≤ G.degree (q i))
    {h : ℕ} {q : ℕ → V} (hq : IsP G h q) : ∀ m, K * m ≤ h → wt G (K * m) q ≤ (1 / 2) ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [wt]
  | succ m ih =>
    intro hm
    have hm' : K * (m + 1) = K * m + K := by ring
    have h3 := ih (by omega)
    unfold wt at h3 ⊢
    rw [hm', prod_range_add, pow_succ]
    refine mul_le_mul h3 ?_ (prod_nonneg fun _ _ => cw_nonneg h2 _) (by positivity)
    obtain ⟨i, hi, hd⟩ := hK (fun s => q (K * m + s)) (hq.shift (by omega))
    rw [← mul_prod_erase _ _ (mem_range.2 hi)]
    have h5 : cw G (q (K * m + i)) ≤ 1 / 2 := by
      have : (3 : ℝ) ≤ G.degree (q (K * m + i)) := by exact_mod_cast hd
      unfold cw
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul h5
          (prod_le_one₀ (fun _ _ => cw_nonneg h2 _) fun _ _ => cw_le_one h2 _)
          (prod_nonneg fun _ _ => cw_nonneg h2 _) (by norm_num)
      _ = _ := mul_one _

theorem wt_le (h2 : ∀ v, 2 ≤ G.degree v) {K : ℕ}
    (hK : ∀ q : ℕ → V, IsP G (K - 1) q → ∃ i, i < K ∧ 3 ≤ G.degree (q i))
    {h : ℕ} {q : ℕ → V} (hq : IsP G h q) : wt G h q ≤ (1 / 2) ^ (h / K) := by
  have h3 := Nat.mul_div_le h K
  refine le_trans ?_ (wt_block h2 hK hq (h / K) h3)
  unfold wt
  conv_lhs => rw [show h = K * (h / K) + (h - K * (h / K)) by omega, prod_range_add]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => cw_nonneg h2 _)
    (prod_le_one₀ (fun _ _ => cw_nonneg h2 _) fun _ _ => cw_le_one h2 _)

theorem Mv_short (h2 : ∀ v, 2 ≤ G.degree v) {K g : ℕ}
    (hg : ∀ l ∈ cycleLengths G, g ≤ l)
    (hK : ∀ q : ℕ → V, IsP G (K - 1) q → ∃ i, i < K ∧ 3 ≤ G.degree (q i))
    {h : ℕ} (hh : 2 * h < g) : Mv G h ≤ (1 / 2) ^ (h / K) := by
  refine Mv_le (by positivity) fun f x y _ => ?_
  unfold Av
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hc : ((ps G f x h).filter fun q => q h = y).card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    rw [mem_filter] at hp hq
    have h5 := mem_ps.1 hp.1
    have h6 := mem_ps.1 hq.1
    exact ps_ext hp.1 hq.1 (uniq hg h5.1 h6.1 (by rw [h5.2.1, h6.2.1]) (by rw [hp.2, hq.2])
      (by omega)).2
  calc _ ≤ ∑ _q ∈ (ps G f x h).filter (fun q => q h = y), ((1 : ℝ) / 2) ^ (h / K) :=
        sum_le_sum fun q hq => wt_le h2 hK (mem_ps.1 (mem_filter.1 hq).1).1
    _ = ((ps G f x h).filter fun q => q h = y).card * ((1 : ℝ) / 2) ^ (h / K) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 1 * ((1 : ℝ) / 2) ^ (h / K) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := one_mul _

theorem close_le (h2 : ∀ v, 2 ≤ G.degree v) {u z : V} (hu : G.Adj u z) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ ps G u z k, wt G k r *
      (cw G (r k) * if G.Adj (r k) u ∧ ∀ s, s ≤ k → r s ≠ u then 1 else 0) ≤ Mv G (k + 1) := by
  refine le_trans ?_ (Av_le_Mv hu u (k + 1))
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_inj _ _ (fun r => ex k r u) ?_ ?_ _ _ ?_ fun r _ =>
    mul_nonneg (wt_nonneg h2 _ _) (by split_ifs <;> norm_num)
  · intro r hr
    rw [mem_filter] at hr
    exact ex_mem hr.1 hr.2.1 hr.2.2 (by omega)
  · intro p hp q hq e
    rw [mem_coe, mem_filter] at hp hq
    refine ps_ext hp.1 hq.1 fun s hs => ?_
    have := congrFun e s
    simpa [ex, hs] using this
  · intro r _
    simp only [wt_ex]
    simp [ex]

theorem loop_le (h2 : ∀ v, 2 ≤ G.degree v) (f x : V) {h t : ℕ} (ht : t + 2 ≤ h) :
    ∑ q ∈ ps G f x h, wt G h q * (cw G (q h) * if G.Adj (q h) (q t) then 1 else 0) ≤
      Sv G f x (t + 1) * Mv G (h - t) := by
  have h3 := decomp h2 f x (h := h) (i := t + 1) (by omega) (by omega)
    (fun p r => cw G (r (h - (t + 1))) *
      if G.Adj (r (h - (t + 1))) (p t) ∧ ∀ s, s ≤ h - (t + 1) → r s ≠ p t then 1 else 0)
    (fun p r => mul_nonneg (cw_nonneg h2 _) (by split_ifs <;> norm_num))
  refine le_trans (le_of_eq ?_) (h3.trans ?_)
  · refine sum_congr rfl fun q hq => ?_
    have h4 := (mem_ps.1 hq).1
    have h5 : ∀ s, s ≤ h - (t + 1) → q (t + 1 + s) ≠ q t := fun s hs e => by
      have := h4.inj _ _ (by omega) (by omega) e
      omega
    simp only [sh, tr, show t + 1 + (h - (t + 1)) = h by omega, min_eq_left (Nat.le_succ t)]
    have h6 : (G.Adj (q h) (q t) ∧ ∀ s, s ≤ h - (t + 1) → q (t + 1 + s) ≠ q t) ↔
        G.Adj (q h) (q t) := ⟨fun a => a.1, fun a => ⟨a, h5⟩⟩
    simp only [h6]
  · unfold Sv
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (wt_nonneg h2 _ _)
    have h4 := ps_adj hp (by omega)
    have h5 := close_le h2 h4 (k := h - (t + 1)) (by omega)
    rw [show h - (t + 1) + 1 = h - t by omega] at h5
    exact h5

theorem survive (h2 : ∀ v, 2 ≤ G.degree v) {g : ℕ} (hg3 : 3 ≤ g)
    (hg : ∀ l ∈ cycleLengths G, g ≤ l) {f x : V} (hf : G.Adj f x) (h : ℕ) :
    Sv G f x h ≤ Sv G f x (h + 1) +
      ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1), Sv G f x (t + 1) * Mv G (h - t) := by
  let pr : (ℕ → V) → V := fun q => if h = 0 then f else q (h - 1)
  let Nb : (ℕ → V) → Finset V := fun q => (G.neighborFinset (q h)).erase (pr q)
  have hpr : ∀ q ∈ ps G f x h, G.Adj (pr q) (q h) := by
    intro q hq
    by_cases h0 : h = 0
    · subst h0
      simpa [pr, (mem_ps.1 hq).2.1] using hf
    · simpa [pr, h0] using ps_adj hq (by omega)
  have hone : ∀ q ∈ ps G f x h, wt G h q = ∑ _z ∈ Nb q, wt G h q * cw G (q h) := by
    intro q hq
    rw [← mul_sum, step_sum h2 (hpr q hq), mul_one]
  have hcase : ∀ q ∈ ps G f x h, ∀ z ∈ Nb q, (1 : ℝ) ≤
      (if ∀ k, k ≤ h → q k ≠ z then 1 else 0) +
      ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1), if q t = z then 1 else 0 := by
    intro q hq z hz
    have hnn : ∀ t ∈ (range h).filter (fun t => g + t ≤ h + 1),
        (0 : ℝ) ≤ if q t = z then 1 else 0 := fun t _ => by split_ifs <;> norm_num
    by_cases ha : ∀ k, k ≤ h → q k ≠ z
    · rw [ite_eq_left ha]
      linarith [sum_nonneg hnn]
    · rw [ite_eq_right ha, zero_add]
      push Not at ha
      obtain ⟨k, hk, hkz⟩ := ha
      rw [mem_erase, SimpleGraph.mem_neighborFinset] at hz
      have hq1 := (mem_ps.1 hq).1
      have hk1 : k ≠ h := by
        rintro rfl
        rw [hkz] at hz
        exact hz.2.ne rfl
      have hk2 : k ≠ h - 1 := by
        rintro rfl
        apply hz.1
        simp [pr, show h ≠ 0 by omega, hkz]
      have hcyc : h - k + 1 ∈ cycleLengths G := by
        refine closed_cycle (r := fun s => q (k + s)) (by omega) (hq1.shift (by omega)) ?_
        simp only [show k + (h - k + 1 - 1) = h by omega, add_zero, hkz]
        exact hz.2
      have := hg _ hcyc
      have hmem : k ∈ (range h).filter (fun t => g + t ≤ h + 1) := by
        rw [mem_filter, mem_range]
        omega
      have h7 := single_le_sum hnn hmem
      simpa [hkz] using h7
  have hA : ∑ q ∈ ps G f x h, ∑ z ∈ Nb q, wt G h q * cw G (q h) *
      (if ∀ k, k ≤ h → q k ≠ z then 1 else 0) ≤ Sv G f x (h + 1) := by
    rw [sum_sigma']
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_inj _ _ (fun s : (Σ _ : ℕ → V, V) => ex h s.1 s.2) ?_ ?_ _ _ ?_ fun r _ =>
      wt_nonneg h2 _ _
    · rintro ⟨q, z⟩ hs
      rw [mem_filter, mem_sigma] at hs
      obtain ⟨⟨hq, hz⟩, ha⟩ := hs
      dsimp only at hq hz ha
      rw [mem_erase, SimpleGraph.mem_neighborFinset] at hz
      refine ex_mem hq hz.2 ha fun h0 => ?_
      have := hz.1
      simpa [pr, h0] using this
    · rintro ⟨p, z⟩ hp ⟨q, z'⟩ hq e
      rw [mem_coe, mem_filter, mem_sigma] at hp hq
      have e1 : p = q := ps_ext hp.1.1 hq.1.1 fun s hs => by
        have := congrFun e s
        simpa [ex, hs] using this
      have e2 : z = z' := by
        have := congrFun e (h + 1)
        simpa [ex] using this
      rw [e1, e2]
    · rintro ⟨q, z⟩ _
      rw [wt_ex]
  have hB : ∀ t ∈ (range h).filter (fun t => g + t ≤ h + 1),
      ∑ q ∈ ps G f x h, ∑ z ∈ Nb q, wt G h q * cw G (q h) * (if q t = z then 1 else 0) ≤
        Sv G f x (t + 1) * Mv G (h - t) := by
    intro t ht
    rw [mem_filter, mem_range] at ht
    refine le_trans (sum_le_sum fun q hq => ?_) (loop_le h2 f x (h := h) (t := t) (by omega))
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (cw_nonneg h2 _))
      (wt_nonneg h2 _ _)
    rw [sum_ite_eq]
    by_cases h5 : q t ∈ Nb q
    · have h6 := h5
      rw [mem_erase, SimpleGraph.mem_neighborFinset] at h6
      rw [ite_eq_left h5, ite_eq_left h6.2]
    · rw [ite_eq_right h5]
      split_ifs <;> norm_num
  calc Sv G f x h = ∑ q ∈ ps G f x h, ∑ _z ∈ Nb q, wt G h q * cw G (q h) := sum_congr rfl hone
    _ ≤ ∑ q ∈ ps G f x h, ∑ z ∈ Nb q, (wt G h q * cw G (q h) *
          (if ∀ k, k ≤ h → q k ≠ z then 1 else 0) +
          ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1),
            wt G h q * cw G (q h) * if q t = z then 1 else 0) := by
        refine sum_le_sum fun q hq => sum_le_sum fun z hz => ?_
        rw [← mul_sum, ← mul_add]
        exact le_mul_of_one_le_right (mul_nonneg (wt_nonneg h2 _ _) (cw_nonneg h2 _))
          (hcase q hq z hz)
    _ = (∑ q ∈ ps G f x h, ∑ z ∈ Nb q, wt G h q * cw G (q h) *
          (if ∀ k, k ≤ h → q k ≠ z then 1 else 0)) +
        ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1), ∑ q ∈ ps G f x h, ∑ z ∈ Nb q,
          wt G h q * cw G (q h) * if q t = z then 1 else 0 := by
        simp_rw [sum_add_distrib]
        congr 1
        exact (sum_congr rfl fun q _ => sum_comm).trans sum_comm
    _ ≤ _ := add_le_add hA (sum_le_sum hB)

theorem Sv_zero {f x : V} (hf : G.Adj f x) : Sv G f x 0 = 1 := by
  have : ps G f x 0 = {fun _ => x} := by
    ext q
    rw [mem_ps, mem_singleton]
    constructor
    · intro hq
      funext k
      rw [hq.2.2.2 k (by omega), hq.2.1]
    · rintro rfl
      exact ⟨⟨fun i hi => by omega, fun i j hi hj _ => by omega⟩, rfl, hf.ne', fun _ _ => rfl⟩
  simp [Sv, this, wt]

theorem Sv_card {f x : V} : Sv G f x (Fintype.card V) = 0 := by
  have : ps G f x (Fintype.card V) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    have h1 := (mem_ps.1 hq).1
    have := Fintype.card_le_of_injective (fun i : Fin (Fintype.card V + 1) => q i) (by
      intro i j e
      exact Fin.ext (h1.inj i j (by omega) (by omega) e))
    simp at this
  simp [Sv, this]

end

section

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

noncomputable def cl (γ : ℕ → V) (n : ℕ) (P : ℕ → V) : ℕ :=
  Nat.findGreatest (fun i => ∀ s, s ≤ i → P s = γ s) n

theorem exists_short {g b : ℕ} (hg : ∀ l ∈ cycleLengths G, g ≤ l) (hb : 1 ≤ b) (hbg : 4 * b ≤ g)
    (x y : V) : ∃ γ : ℕ → V, ∀ (d : ℕ) (δ : ℕ → V), d ≤ 2 * b - 2 → IsP G d δ → δ 0 = x →
      δ d = y → ∀ s, s ≤ d → δ s = γ s := by
  by_cases h : ∃ (d : ℕ) (δ : ℕ → V), d ≤ 2 * b - 2 ∧ IsP G d δ ∧ δ 0 = x ∧ δ d = y
  · obtain ⟨d, δ, hd, hδ, h0, h1⟩ := h
    refine ⟨δ, fun d' δ' hd' hδ' h0' h1' => ?_⟩
    exact (uniq hg hδ' hδ (h0'.trans h0.symm) (h1'.trans h1.symm) (by omega)).2
  · refine ⟨fun _ => x, fun d δ hd hδ h0 h1 => ?_⟩
    exact absurd ⟨d, δ, hd, hδ, h0, h1⟩ h

theorem claim_one {b h : ℕ} (hb : 1 ≤ b) (hh : 2 * b ≤ h) {x y : V} {γ : ℕ → V}
    (hγ : ∀ (d : ℕ) (δ : ℕ → V), d ≤ 2 * b - 2 → IsP G d δ → δ 0 = x →
      δ d = y → ∀ s, s ≤ d → δ s = γ s)
    {P Q : ℕ → V} (hP : IsP G h P) (hQ : IsP G h Q) (hP0 : P 0 = x) (hQ0 : Q 0 = x)
    (hQh : Q h = y) (hcl : cl γ (2 * b) P = cl γ (2 * b) Q) {i j : ℕ} (hi : i < b)
    (hj : j ≤ h) (hjb : h - j < b) : P i ≠ Q j := by
  intro e
  have hex : ∃ i, ∃ j, j ≤ h ∧ h - j < b ∧ P i = Q j := ⟨i, j, hj, hjb, e⟩
  obtain ⟨j', hj', hjb', e'⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ i := Nat.find_min' hex ⟨j, hj, hjb, e⟩
  have hmin : ∀ k, k < Nat.find hex → ∀ j, j ≤ h → h - j < b → P k ≠ Q j :=
    fun k hk j hj hjb he => Nat.find_min hex hk ⟨j, hj, hjb, he⟩
  generalize Nat.find hex = i' at *
  have hδ : IsP G (i' + (h - j')) (fun k => if k ≤ i' then P k else Q (j' + (k - i'))) := by
    refine ⟨fun k hk => ?_, ?_⟩
    · by_cases h1 : k + 1 ≤ i'
      · simp only [h1, show k ≤ i' by omega, ite_true]
        exact hP.adj k (by omega)
      · by_cases h2 : k ≤ i'
        · obtain rfl : k = i' := by omega
          simp only [le_refl, h1, ite_true, ite_false, e']
          rw [show j' + (k + 1 - k) = j' + 1 by omega]
          exact hQ.adj j' (by omega)
        · simp only [h1, h2, ite_false]
          rw [show j' + (k + 1 - i') = j' + (k - i') + 1 by omega]
          exact hQ.adj _ (by omega)
    · have key : ∀ k l, k ≤ i' → i' < l → l ≤ i' + (h - j') → P k ≠ Q (j' + (l - i')) := by
        intro k l hk hl hl' he
        rcases Nat.lt_or_ge k i' with h3 | h3
        · exact hmin k h3 _ (by omega) (by omega) he
        · obtain rfl : k = i' := by omega
          rw [e'] at he
          have := hQ.inj _ _ (by omega) (by omega) he
          omega
      intro k l hk hl he
      by_cases h1 : k ≤ i' <;> by_cases h2 : l ≤ i'
      · simp only [h1, h2, ite_true] at he
        exact hP.inj k l (by omega) (by omega) he
      · simp only [h1, h2, ite_true, ite_false] at he
        exact absurd he (key k l h1 (by omega) hl)
      · simp only [h1, h2, ite_true, ite_false] at he
        exact absurd he.symm (key l k h2 (by omega) hk)
      · simp only [h1, h2, ite_false] at he
        have := hQ.inj _ _ (by omega) (by omega) he
        omega
  have hend : (fun k => if k ≤ i' then P k else Q (j' + (k - i'))) (i' + (h - j')) = y := by
    by_cases h1 : h = j'
    · subst h1
      simp only [Nat.sub_self, add_zero, le_refl, ite_true]
      rw [e', hQh]
    · simp only [show ¬ (i' + (h - j') ≤ i') by omega, ite_false]
      rw [show j' + (i' + (h - j') - i') = h by omega, hQh]
  have hall := hγ _ _ (by omega) hδ (by simp [hP0]) hend
  have hPγ : ∀ s, s ≤ i' → P s = γ s := fun s hs => by
    have := hall s (by omega)
    simpa only [hs, ite_true] using this
  have h3 : i' ≤ cl γ (2 * b) P := Nat.le_findGreatest (by omega) hPγ
  have h4 : ∀ s, s ≤ cl γ (2 * b) Q → Q s = γ s :=
    Nat.findGreatest_spec (P := fun i => ∀ s, s ≤ i → Q s = γ s) (Nat.zero_le _) fun s hs => by
      obtain rfl : s = 0 := by omega
      rw [hQ0, ← hP0]
      exact hPγ 0 (by omega)
  have h5 := h4 i' (by omega)
  rw [← hPγ i' le_rfl, e'] at h5
  have := hQ.inj _ _ (by omega) (by omega) h5
  omega

theorem pair_geom {g b h : ℕ} (hg : ∀ l ∈ cycleLengths G, g ≤ l) (hb : 1 ≤ b)
    (hbg : 4 * b ≤ g) (hh : 2 * b ≤ h)
    (hE : ∀ r, r ≤ 2 * b - 2 → 2 * (h - r) ∉ cycleLengths G)
    {P Q : ℕ → V} (hP : IsP G h P) (hQ : IsP G h Q) (h0 : P 0 = Q 0) (h1 : P h = Q h)
    (hPQ : ∀ i j, i < b → j ≤ h → h - j < b → P i ≠ Q j)
    (hQP : ∀ i j, i < b → j ≤ h → h - j < b → Q i ≠ P j) :
    (∀ s, s ≤ b → Q s = P s) ∨ (∀ s, s ≤ b → Q (h - b + s) = P (h - b + s)) ∨
      ∃ i j, 0 < i ∧ i < h ∧ 0 < j ∧ j < h ∧ P i = Q j ∧
        (b ≤ min i (h - i) ∨ b ≤ min j (h - j)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨s1, hs1, hn1⟩, ⟨s2, hs2, hn2⟩, hcon⟩ := hcon
  have hex1 : ∃ s, Q s ≠ P s := ⟨s1, hn1⟩
  have hex2 : ∃ s, Q (h - s) ≠ P (h - s) := ⟨b - s2, by
    rwa [show h - (b - s2) = h - b + s2 by omega]⟩
  have ha1 := Nat.find_spec hex1
  have ha2 : Nat.find hex1 ≤ b := (Nat.find_min' hex1 hn1).trans hs1
  have ha3 : ∀ k, k < Nat.find hex1 → Q k = P k := fun k hk => not_not.1 (Nat.find_min hex1 hk)
  have he1 := Nat.find_spec hex2
  have he2 : Nat.find hex2 ≤ b := (Nat.find_min' hex2 (m := b - s2) (by
    rwa [show h - (b - s2) = h - b + s2 by omega])).trans (by omega)
  have he3 : ∀ k, k < Nat.find hex2 → Q (h - k) = P (h - k) :=
    fun k hk => not_not.1 (Nat.find_min hex2 hk)
  generalize Nat.find hex1 = a at *
  generalize Nat.find hex2 = e at *
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h3
    · exact absurd h0.symm ha1
    · exact h3
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h3
    · exact absurd h1.symm he1
    · exact h3
  by_cases hint : ∃ i j, a - 1 < i ∧ i < h - (e - 1) ∧ a - 1 < j ∧ j < h - (e - 1) ∧ P i = Q j
  · obtain ⟨i, j, hi1, hi2, hj1, hj2, hij⟩ := hint
    have h5 := hcon i j (by omega) (by omega) (by omega) (by omega) hij
    rcases Nat.lt_or_ge i b with hib | hib <;> rcases Nat.lt_or_ge j b with hjb | hjb
    · have h6 := uniq hg (hP.mono (show i ≤ h by omega)) (hQ.mono (show j ≤ h by omega)) h0 hij
        (by omega)
      exact ha1 (h6.2 a (by omega)).symm
    · exact hPQ i j hib (by omega) (by omega) hij
    · exact hQP j i hjb (by omega) (by omega) hij.symm
    · have h6 := uniq hg (hP.shift (show i + (h - i) ≤ h by omega))
        (hQ.shift (show j + (h - j) ≤ h by omega)) (by simpa using hij)
        (by simp only [show i + (h - i) = h by omega, show j + (h - j) = h by omega]; exact h1)
        (by omega)
      have h7 := h6.2 (h - e - i) (by omega)
      have h8 : i = j := by omega
      subst h8
      simp only [show i + (h - e - i) = h - e by omega] at h7
      exact he1 h7.symm
  · push Not at hint
    have h5 := two_paths_cycle (G := G) (h := h - (a - 1) - (e - 1)) (by omega)
      (hP.shift (show a - 1 + (h - (a - 1) - (e - 1)) ≤ h by omega))
      (hQ.shift (show a - 1 + (h - (a - 1) - (e - 1)) ≤ h by omega))
      (by simpa using (ha3 (a - 1) (by omega)).symm)
      (by
        simp only [show a - 1 + (h - (a - 1) - (e - 1)) = h - (e - 1) by omega]
        exact (he3 (e - 1) (by omega)).symm)
      (fun i j hi hi' hj hj' => hint _ _ (by omega) (by omega) (by omega) (by omega))
    refine hE (a - 1 + (e - 1)) (by omega) ?_
    rwa [show h - (a - 1 + (e - 1)) = h - (a - 1) - (e - 1) by omega]

theorem mass_prefix (h2 : ∀ v, 2 ≤ G.degree v) {f x : V} (y : V) {h b : ℕ}
    (hb : 1 ≤ b) (hh : b ≤ h) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ q, IsP G b q → wt G b q ≤ β)
    (P : ℕ → V) :
    ∑ q ∈ ps G f x h, wt G h q *
      ((if ∀ s, s ≤ b → q s = P s then 1 else 0) * if q h = y then 1 else 0) ≤
      β * Mv G (h - b) := by
  have h3 := mass h2 f x y hb hh (fun p => if p = tr b P then 1 else 0)
    (fun p => by split_ifs <;> norm_num)
  refine le_trans (le_of_eq ?_) (h3.trans (mul_le_mul_of_nonneg_right ?_ (Mv_nonneg h2 _)))
  · refine sum_congr rfl fun q _ => ?_
    have h4 : (tr b q = tr b P) ↔ ∀ s, s ≤ b → q s = P s := by
      constructor
      · intro e s hs
        simpa [tr, min_eq_left hs] using congrFun e s
      · intro e
        funext s
        exact e _ (min_le_right _ _)
    simp only [h4]
  · simp_rw [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    split_ifs with h5
    · exact hβ _ (mem_ps.1 h5).1
    · exact hβ0

theorem mass_suffix (h2 : ∀ v, 2 ≤ G.degree v) {f x : V} (hf : G.Adj f x) {h b : ℕ}
    (hb : b < h) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ q, IsP G b q → wt G b q ≤ β)
    (P : ℕ → V) (hP : ∀ k, h ≤ k → P k = P h) :
    ∑ q ∈ ps G f x h, wt G h q *
      (if ∀ s, s ≤ b → q (h - b + s) = P (h - b + s) then 1 else 0) ≤ β * Mv G (h - b) := by
  have h3 := decomp h2 f x (h := h) (i := h - b) (by omega) (by omega)
    (fun p r => (if p (h - b) = P (h - b) then 1 else 0) * if r = sh (h - b) P then 1 else 0)
    (fun p r => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
  refine le_trans (sum_le_sum fun q hq => ?_) (h3.trans ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h2 _ _)
    by_cases h4 : ∀ s, s ≤ b → q (h - b + s) = P (h - b + s)
    · have h5 : tr (h - b) q (h - b) = P (h - b) := by
        simpa [tr] using h4 0 (by omega)
      have h6 : sh (h - b) q = sh (h - b) P := by
        funext k
        simp only [sh]
        rcases Nat.lt_or_ge k b with h7 | h7
        · exact h4 k h7.le
        · rw [(mem_ps.1 hq).2.2.2 _ (by omega), hP _ (by omega)]
          have := h4 b le_rfl
          rwa [show h - b + b = h by omega] at this
      rw [ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, one_mul]
    · rw [ite_eq_right h4]
      exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  · rw [show h - (h - b) = b by omega]
    have h4 : ∀ p ∈ ps G f x (h - b), wt G (h - b) p *
        ∑ r ∈ ps G (p (h - b - 1)) (p (h - b)) b, wt G b r *
          ((if p (h - b) = P (h - b) then 1 else 0) * if r = sh (h - b) P then 1 else 0) ≤
        β * (wt G (h - b) p * if p (h - b) = P (h - b) then 1 else 0) := by
      intro p _
      have h5 : ∑ r ∈ ps G (p (h - b - 1)) (p (h - b)) b, wt G b r *
          (if r = sh (h - b) P then (1 : ℝ) else 0) ≤ β := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq']
        split_ifs with h5
        · exact hβ _ (mem_ps.1 h5).1
        · exact hβ0
      calc _ = (wt G (h - b) p * if p (h - b) = P (h - b) then 1 else 0) *
            ∑ r ∈ ps G (p (h - b - 1)) (p (h - b)) b, wt G b r *
              (if r = sh (h - b) P then (1 : ℝ) else 0) := by
            rw [mul_assoc, mul_sum _ _ (ite _ _ _)]
            congr 1
            exact sum_congr rfl fun r _ => by ring
        _ ≤ (wt G (h - b) p * if p (h - b) = P (h - b) then 1 else 0) * β :=
            mul_le_mul_of_nonneg_left h5
              (mul_nonneg (wt_nonneg h2 _ _) (by split_ifs <;> norm_num))
        _ = _ := mul_comm _ _
    refine (sum_le_sum h4).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Av_le_Mv hf (P (h - b)) (h - b)) hβ0

theorem mass_mid (h2 : ∀ v, 2 ≤ G.degree v) {f x : V} (hf : G.Adj f x) (y z : V) {h j : ℕ}
    (hj : 1 ≤ j) (hh : j ≤ h) :
    ∑ q ∈ ps G f x h, wt G h q * ((if z = q j then 1 else 0) * if q h = y then 1 else 0) ≤
      Mv G j * Mv G (h - j) := by
  have h3 := mass h2 f x y hj hh (fun p => if p j = z then 1 else 0)
    (fun p => by split_ifs <;> norm_num)
  refine le_trans (le_of_eq ?_) (h3.trans
    (mul_le_mul_of_nonneg_right (Av_le_Mv hf z j) (Mv_nonneg h2 _)))
  refine sum_congr rfl fun q _ => ?_
  simp only [tr, min_self, eq_comm]

theorem card_depth {h m : ℕ} :
    ((Ioo 0 h).filter fun i => min i (h - i) ≤ m).card ≤ 2 * m := by
  have : ((Ioo 0 h).filter fun i => min i (h - i) ≤ m) ⊆ Ioc 0 m ∪ Ico (h - m) h := by
    intro i hi
    rw [mem_filter, mem_Ioo] at hi
    rw [mem_union, mem_Ioc, mem_Ico]
    omega
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ioc, Nat.card_Ico]
  omega

noncomputable def Rv (G : SimpleGraph V) (β : ℝ) (b h : ℕ) : ℝ :=
  2 * (β * Mv G (h - b)) +
    4 * ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j))

theorem class_le (h2 : ∀ v, 2 ≤ G.degree v) {g b h : ℕ} (hg : ∀ l ∈ cycleLengths G, g ≤ l)
    (hb : 1 ≤ b) (hbg : 4 * b ≤ g) (hh : 2 * b ≤ h)
    (hE : ∀ r, r ≤ 2 * b - 2 → 2 * (h - r) ∉ cycleLengths G)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ q, IsP G b q → wt G b q ≤ β)
    {f x y : V} (hf : G.Adj f x) (T : Finset (ℕ → V)) (hT : ∀ q ∈ T, q ∈ ps G f x h ∧ q h = y)
    (hcl : ∀ P ∈ T, ∀ Q ∈ T, ∀ i j, i < b → j ≤ h → h - j < b → P i ≠ Q j) :
    ∑ q ∈ T, wt G h q ≤ Rv G β b h := by
  let ψ : (ℕ → V) → (ℕ → V) → ℝ := fun P Q => ∑ j ∈ Icc b (h - b),
    ∑ i ∈ (Ioo 0 h).filter (fun i => min i (h - i) ≤ min j (h - j)), if P i = Q j then 1 else 0
  have hψ0 : ∀ P Q, 0 ≤ ψ P Q := fun P Q =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hψ1 : ∀ P Q : ℕ → V, ∀ i j, 0 < i → i < h → b ≤ j → j ≤ h - b →
      min i (h - i) ≤ min j (h - j) → P i = Q j → 1 ≤ ψ P Q := by
    intro P Q i j hi hi' hj hj' hm e
    have h3 : (1 : ℝ) ≤ ∑ i ∈ (Ioo 0 h).filter (fun i => min i (h - i) ≤ min j (h - j)),
        if P i = Q j then 1 else 0 := by
      have := single_le_sum (f := fun i => if P i = Q j then (1 : ℝ) else 0)
        (s := (Ioo 0 h).filter (fun i => min i (h - i) ≤ min j (h - j)))
        (fun _ _ => by split_ifs <;> norm_num) (show i ∈ _ by
          rw [mem_filter, mem_Ioo]; exact ⟨⟨hi, hi'⟩, hm⟩)
      simpa [e] using this
    refine h3.trans (single_le_sum (f := fun j => ∑ i ∈ (Ioo 0 h).filter
      (fun i => min i (h - i) ≤ min j (h - j)), if P i = Q j then (1 : ℝ) else 0)
      (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_Icc.2 ⟨hj, hj'⟩))
  let α1 : (ℕ → V) → (ℕ → V) → ℝ := fun P Q => if ∀ s, s ≤ b → Q s = P s then 1 else 0
  let α2 : (ℕ → V) → (ℕ → V) → ℝ :=
    fun P Q => if ∀ s, s ≤ b → Q (h - b + s) = P (h - b + s) then 1 else 0
  have hα1 : ∀ P Q, 0 ≤ α1 P Q := fun P Q => by simp only [α1]; split_ifs <;> norm_num
  have hα2 : ∀ P Q, 0 ≤ α2 P Q := fun P Q => by simp only [α2]; split_ifs <;> norm_num
  have hcover : ∀ P ∈ T, ∀ Q ∈ T, 1 ≤ α1 P Q + α2 P Q + ψ P Q + ψ Q P := by
    intro P hP Q hQ
    have hp := mem_ps.1 (hT P hP).1
    have hq := mem_ps.1 (hT Q hQ).1
    have h5 := hα1 P Q
    have h6 := hα2 P Q
    have h7 := hψ0 P Q
    have h8 := hψ0 Q P
    rcases pair_geom hg hb hbg hh hE hp.1 hq.1 (hp.2.1.trans hq.2.1.symm)
      ((hT P hP).2.trans (hT Q hQ).2.symm) (hcl P hP Q hQ) (hcl Q hQ P hP) with h3 | h3 | h3
    · have : α1 P Q = 1 := ite_eq_left h3
      linarith
    · have : α2 P Q = 1 := ite_eq_left h3
      linarith
    · obtain ⟨i, j, hi, hi', hj, hj', e, hm⟩ := h3
      rcases le_total (min i (h - i)) (min j (h - j)) with h4 | h4
      · have := hψ1 P Q i j hi hi' (by omega) (by omega) h4 e
        linarith
      · have := hψ1 Q P j i hj hj' (by omega) (by omega) h4 e.symm
        linarith
  set W := ∑ q ∈ T, wt G h q with hW
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => wt_nonneg h2 _ _
  have hsub : ∀ Φ : (ℕ → V) → ℝ, (∀ q, 0 ≤ Φ q) → ∑ q ∈ T, wt G h q * Φ q ≤
      ∑ q ∈ ps G f x h, wt G h q * (Φ q * if q h = y then 1 else 0) := by
    intro Φ hΦ
    calc ∑ q ∈ T, wt G h q * Φ q
        = ∑ q ∈ T, wt G h q * (Φ q * if q h = y then 1 else 0) :=
          sum_congr rfl fun q hq => by rw [ite_eq_left (hT q hq).2, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q hq => (hT q hq).1) fun q _ _ =>
          mul_nonneg (wt_nonneg h2 _ _) (mul_nonneg (hΦ q) (by split_ifs <;> norm_num))
  have hB1 : ∀ P ∈ T, ∑ Q ∈ T, wt G h Q * α1 P Q ≤ β * Mv G (h - b) := fun P _ =>
    (hsub (α1 P) (hα1 P)).trans (mass_prefix h2 y hb (by omega) hβ0 hβ P)
  have hB2 : ∀ P ∈ T, ∑ Q ∈ T, wt G h Q * α2 P Q ≤ β * Mv G (h - b) := fun P hP =>
    (sum_le_sum_of_subset_of_nonneg (fun q hq => (hT q hq).1) fun q _ _ =>
      mul_nonneg (wt_nonneg h2 _ _) (hα2 P q)).trans
      (mass_suffix h2 hf (by omega) hβ0 hβ P (mem_ps.1 (hT P hP).1).2.2.2)
  have hB3 : ∀ P ∈ T, ∑ Q ∈ T, wt G h Q * ψ P Q ≤
      2 * ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j)) := by
    intro P _
    simp only [ψ]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [mem_Icc] at hj
    rw [sum_comm]
    have hMM : 0 ≤ Mv G j * Mv G (h - j) := mul_nonneg (Mv_nonneg h2 _) (Mv_nonneg h2 _)
    calc _ ≤ ∑ _i ∈ (Ioo 0 h).filter (fun i => min i (h - i) ≤ min j (h - j)),
          Mv G j * Mv G (h - j) := by
          refine sum_le_sum fun i _ => ?_
          refine (hsub (fun Q => if P i = Q j then 1 else 0)
            (fun q => by split_ifs <;> norm_num)).trans ?_
          exact mass_mid h2 hf y (P i) (by omega) (by omega)
      _ = (((Ioo 0 h).filter (fun i => min i (h - i) ≤ min j (h - j))).card : ℝ) *
          (Mv G j * Mv G (h - j)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 * min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_depth) hMM
      _ = _ := by push_cast; ring
  have hWW : W * W ≤ W * Rv G β b h := by
    calc W * W = ∑ P ∈ T, ∑ Q ∈ T, wt G h P * wt G h Q := by rw [hW, sum_mul_sum]
      _ ≤ ∑ P ∈ T, ∑ Q ∈ T, (wt G h P * (wt G h Q * (α1 P Q + α2 P Q + ψ P Q)) +
            wt G h Q * (wt G h P * ψ Q P)) := by
          refine sum_le_sum fun P hP => sum_le_sum fun Q hQ => ?_
          have h3 := hcover P hP Q hQ
          have h4 := mul_nonneg (wt_nonneg h2 h P) (wt_nonneg h2 h Q)
          nlinarith [mul_le_mul_of_nonneg_left h3 h4]
      _ = ∑ P ∈ T, wt G h P * (∑ Q ∈ T, wt G h Q * α1 P Q + ∑ Q ∈ T, wt G h Q * α2 P Q +
            ∑ Q ∈ T, wt G h Q * ψ P Q) + ∑ P ∈ T, wt G h P * ∑ Q ∈ T, wt G h Q * ψ P Q := by
          simp_rw [sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun P _ => ?_
            rw [← mul_sum, ← sum_add_distrib, ← sum_add_distrib]
            congr 1
            exact sum_congr rfl fun Q _ => by ring
          · rw [sum_comm]
            exact sum_congr rfl fun P _ => by rw [mul_sum]
      _ ≤ ∑ P ∈ T, wt G h P * (β * Mv G (h - b) + β * Mv G (h - b) +
            2 * ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j))) +
          ∑ P ∈ T, wt G h P *
            (2 * ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j))) := by
          refine add_le_add (sum_le_sum fun P hP => ?_) (sum_le_sum fun P hP => ?_)
          · exact mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add (hB1 P hP) (hB2 P hP)) (hB3 P hP)) (wt_nonneg h2 _ _)
          · exact mul_le_mul_of_nonneg_left (hB3 P hP) (wt_nonneg h2 _ _)
      _ = W * Rv G β b h := by
          rw [← sum_mul, ← sum_mul, ← hW]
          unfold Rv
          ring
  have hR0 : 0 ≤ Rv G β b h := by
    unfold Rv
    have h3 : 0 ≤ ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j)) :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Mv_nonneg h2 _) (Mv_nonneg h2 _))
    have h4 := mul_nonneg hβ0 (Mv_nonneg h2 (G := G) (h - b))
    linarith
  rcases hW0.eq_or_lt with h3 | h3
  · rw [← h3]
    exact hR0
  · exact le_of_mul_le_mul_left hWW h3

theorem lemma_R (h2 : ∀ v, 2 ≤ G.degree v) {g b h : ℕ} (hg : ∀ l ∈ cycleLengths G, g ≤ l)
    (hb : 1 ≤ b) (hbg : 4 * b ≤ g) (hh : 2 * b ≤ h)
    (hE : ∀ r, r ≤ 2 * b - 2 → 2 * (h - r) ∉ cycleLengths G)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ q, IsP G b q → wt G b q ≤ β) :
    Mv G h ≤ ((2 * b + 1 : ℕ) : ℝ) * Rv G β b h := by
  have hR0 : 0 ≤ Rv G β b h := by
    unfold Rv
    have h3 : 0 ≤ ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (Mv G j * Mv G (h - j)) :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Mv_nonneg h2 _) (Mv_nonneg h2 _))
    have h4 := mul_nonneg hβ0 (Mv_nonneg h2 (G := G) (h - b))
    linarith
  refine Mv_le (mul_nonneg (Nat.cast_nonneg _) hR0) fun f x y hf => ?_
  obtain ⟨γ, hγ⟩ := exists_short hg hb hbg x y
  unfold Av
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := range (2 * b + 1)) (g := cl γ (2 * b))
    (fun q _ => mem_range.2 (Nat.lt_succ_of_le (Nat.findGreatest_le _)))]
  refine (sum_le_sum fun c _ => class_le h2 hg hb hbg hh hE hβ0 hβ (y := y) hf _ ?_ ?_).trans ?_
  · intro q hq
    rw [mem_filter, mem_filter] at hq
    exact hq.1
  · intro P hP Q hQ i j hi hj hjb
    rw [mem_filter, mem_filter] at hP hQ
    have hp := mem_ps.1 hP.1.1
    have hq := mem_ps.1 hQ.1.1
    exact claim_one hb hh hγ hp.1 hq.1 hp.2.1 hq.2.1 hQ.1.2 (hP.2.trans hQ.2.symm) hi hj hjb
  · rw [sum_const, card_range, nsmul_eq_mul]

end

section

theorem half_pow_le {K : ℕ} (hK : 1 ≤ K) (h : ℕ) :
    ((1 : ℝ) / 2) ^ (h / K) ≤ 2 * Real.exp (-(11 * (1 / (16 * K)) * h)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (h : ℝ) ≤ K * ((h / K : ℕ) + 1) := by
    have := Nat.lt_mul_div_succ h (show 0 < K by omega)
    exact_mod_cast this.le
  have h2 := Real.log_two_gt_d9
  have h3 : ((1 : ℝ) / 2) ^ (h / K) = Real.exp (-((h / K : ℕ) * Real.log 2)) := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast,
      one_div, inv_pow]
  have h4 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  rw [h3]
  conv_rhs => rw [h4]
  rw [← Real.exp_add, Real.exp_le_exp]
  have h5 : 11 * (1 / (16 * (K : ℝ))) * h ≤ 11 / 16 * ((h / K : ℕ) + 1) := by
    rw [show 11 * (1 / (16 * (K : ℝ))) * h = 11 / 16 * (h / K) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ hK']
    linarith
  have h6 : (0 : ℝ) ≤ ((h / K : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem num_one {K u : ℝ} (hK : 1 ≤ K) (hu : 800 * K ^ 2 ≤ u) :
    2 * (1 + 2 * u) ^ 3 ≤ Real.exp (1 / (16 * K) * u) := by
  have hK' : 0 < K := by linarith
  set v := 1 / (16 * K) * u with hv
  have h1 : u = 16 * K * v := by rw [hv]; field_simp
  have h2 : 50 * K ≤ v := by
    rw [hv, one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  have h3 : u ≤ 32 / 100 * v ^ 2 := by rw [h1]; nlinarith
  have h4 : 50 ≤ v := by linarith
  have h5 : 1 + 2 * u ≤ 6404 / 10000 * v ^ 2 := by nlinarith
  have h6 := Real.pow_div_factorial_le_exp v (by linarith) 10
  refine le_trans ?_ h6
  have h7 : (1 + 2 * u) ^ 3 ≤ (6404 / 10000 * v ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by nlinarith) h5 3
  have h8 : (50 : ℝ) ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
  have h9 : (0 : ℝ) ≤ v ^ 6 := by positivity
  rw [show ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 by norm_num [Nat.factorial]]
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right h8 h9]

theorem num_two {K m : ℝ} (hK : 1 ≤ K) (hm : 400 * K ^ 2 ≤ m) :
    384 * (1 + m) ^ 4 * m ^ 2 ≤ Real.exp (10 * (1 / (16 * K)) * m) := by
  have hK' : 0 < K := by linarith
  set v := 10 * (1 / (16 * K)) * m with hv
  have h1 : m = 16 / 10 * K * v := by rw [hv]; field_simp
  have h2 : 250 * K ≤ v := by
    rw [hv, show 10 * (1 / (16 * K)) * m = 10 * m / (16 * K) by field_simp,
      le_div_iff₀ (by linarith)]
    nlinarith
  have h3 : m ≤ 64 / 10000 * v ^ 2 := by rw [h1]; nlinarith
  have h4 : 250 ≤ v := by linarith
  have hm0 : 0 ≤ m := by nlinarith
  have h5 : 1 + m ≤ 65 / 10000 * v ^ 2 := by nlinarith
  have h6 := Real.pow_div_factorial_le_exp v (by linarith) 12
  refine le_trans ?_ h6
  have h7 : (1 + m) ^ 4 ≤ (65 / 10000 * v ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith) h5 4
  have h8 : m ^ 2 ≤ (64 / 10000 * v ^ 2) ^ 2 := pow_le_pow_left₀ hm0 h3 2
  have h9 : (0 : ℝ) ≤ v ^ 12 := by positivity
  rw [show ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 by norm_num [Nat.factorial]]
  rw [le_div_iff₀ (by norm_num)]
  have h10 : (1 + m) ^ 4 * m ^ 2 ≤ (65 / 10000 * v ^ 2) ^ 4 * (64 / 10000 * v ^ 2) ^ 2 :=
    mul_le_mul h7 h8 (by positivity) (by positivity)
  have h11 : (65 / 10000 * v ^ 2) ^ 4 * (64 / 10000 * v ^ 2) ^ 2 =
      (65 / 10000) ^ 4 * (64 / 10000) ^ 2 * v ^ 12 := by ring
  rw [h11] at h10
  nlinarith

noncomputable def ph (r t : ℝ) : ℝ := Real.exp (-(r * t)) * ((1 + t) ^ 3)⁻¹

theorem ph_pos {r t : ℝ} (ht : 0 ≤ t) : 0 < ph r t :=
  mul_pos (Real.exp_pos _) (inv_pos.2 (by positivity))

theorem ph_anti {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t) : ph r t ≤ ph r s := by
  unfold ph
  refine mul_le_mul ?_ ?_ (inv_nonneg.2 (by have := hs.trans hst; positivity)) (Real.exp_pos _).le
  · rw [Real.exp_le_exp]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 3)

theorem ph_shift {r s t m : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hst : t ≤ s + m) : ph r s ≤ Real.exp (r * m) * (1 + m) ^ 3 * ph r t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ph_anti hr ht hst) (by positivity))
  unfold ph
  have h1 : Real.exp (-(r * s)) = Real.exp (r * m) * Real.exp (-(r * (s + m))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : ((1 + s) ^ 3)⁻¹ ≤ (1 + m) ^ 3 * ((1 + (s + m)) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) 3
  calc _ = Real.exp (r * m) * Real.exp (-(r * (s + m))) * ((1 + s) ^ 3)⁻¹ := by rw [h1]
    _ ≤ Real.exp (r * m) * Real.exp (-(r * (s + m))) * ((1 + m) ^ 3 * ((1 + (s + m)) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem ph_mul {r s t a w : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : a ≤ s) (ht : a ≤ t)
    (hw : 0 ≤ w) (hst : w ≤ s + t) : ph r s * ph r t ≤ 8 * ((1 + a) ^ 3)⁻¹ * ph r w := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ph_anti hr hw hst) (by positivity))
  unfold ph
  have h1 : Real.exp (-(r * (s + t))) = Real.exp (-(r * s)) * Real.exp (-(r * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs0 : 0 ≤ s := ha.trans hs
  have ht0 : 0 ≤ t := ha.trans ht
  have h2 : (1 + a) * (1 + (s + t)) ≤ 2 * ((1 + s) * (1 + t)) := by
    rcases le_total s t with h | h
    · nlinarith [mul_nonneg hs0 ht0]
    · nlinarith [mul_nonneg hs0 ht0]
  have h3 : ((1 + s) ^ 3)⁻¹ * ((1 + t) ^ 3)⁻¹ ≤ 8 * ((1 + a) ^ 3)⁻¹ * ((1 + (s + t)) ^ 3)⁻¹ := by
    rw [← mul_inv, mul_assoc, ← mul_inv, ← mul_pow, ← mul_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ (2 * ((1 + s) * (1 + t))) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = _ := by ring
  rw [h1]
  calc _ = Real.exp (-(r * s)) * Real.exp (-(r * t)) * (((1 + s) ^ 3)⁻¹ * ((1 + t) ^ 3)⁻¹) := by
        ring
    _ ≤ Real.exp (-(r * s)) * Real.exp (-(r * t)) *
        (8 * ((1 + a) ^ 3)⁻¹ * ((1 + (s + t)) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem sum_cube {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∑ m ∈ Icc 1 N, (m : ℝ) * ((1 + p * m) ^ 3)⁻¹ ≤ 1 / p ^ 2 * (1 - (1 + p * N)⁻¹) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : 0 < 1 + p * N := by positivity
    have h2 : 0 < 1 + p * (N + 1) := by positivity
    push_cast
    have h3 : ((N : ℝ) + 1) * ((1 + p * (N + 1)) ^ 3)⁻¹ ≤
        1 / p ^ 2 * ((1 + p * N)⁻¹ - (1 + p * (N + 1))⁻¹) := by
      have h4 : 1 / p ^ 2 * ((1 + p * N)⁻¹ - (1 + p * (N + 1))⁻¹) =
          1 / (p * ((1 + p * N) * (1 + p * (N + 1)))) := by
        field_simp
        ring
      rw [h4, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : (N + 1) * p * (1 + p * N) ≤ (1 + p * (N + 1)) * (1 + p * (N + 1)) := by
        have : 0 ≤ p * N := by positivity
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h5 h2.le]
    linarith

noncomputable def Pn (E : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ j ∈ E.filter (fun j => j ≤ h), (1 - 1 / (j : ℝ))

noncomputable def Un (E : Finset ℕ) (h : ℕ) : ℝ := h * Pn E h

section Un

variable {E : Finset ℕ} (hE : ∀ j ∈ E, 2 ≤ j)

include hE

theorem fac_pos {j : ℕ} (hj : j ∈ E) : 0 < 1 - 1 / (j : ℝ) := by
  have : (2 : ℝ) ≤ j := by exact_mod_cast hE j hj
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem fac_le {j : ℕ} : 1 - 1 / (j : ℝ) ≤ 1 := by
  have : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
  linarith

theorem Pn_pos (h : ℕ) : 0 < Pn E h :=
  prod_pos fun _ hj => fac_pos hE (mem_filter.1 hj).1

theorem Pn_le_one (h : ℕ) : Pn E h ≤ 1 :=
  prod_le_one₀ (fun _ hj => (fac_pos hE (mem_filter.1 hj).1).le) fun _ _ => fac_le hE

theorem Pn_sub {s t : Finset ℕ} (hst : s ⊆ t) (ht : t ⊆ E) :
    ∏ j ∈ t, (1 - 1 / (j : ℝ)) ≤ ∏ j ∈ s, (1 - 1 / (j : ℝ)) := by
  rw [← prod_sdiff hst]
  exact mul_le_of_le_one_left (prod_nonneg fun j hj => (fac_pos hE (ht (hst hj))).le)
    (prod_le_one₀ (fun j hj => (fac_pos hE (ht (mem_sdiff.1 hj).1)).le) fun _ _ => fac_le hE)

theorem Pn_anti {i j : ℕ} (hij : i ≤ j) : Pn E j ≤ Pn E i :=
  Pn_sub hE (fun k hk => by
    rw [mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans hij⟩) (filter_subset _ _)

theorem le_Pn (h : ℕ) : ∏ j ∈ E, (1 - 1 / (j : ℝ)) ≤ Pn E h :=
  Pn_sub hE (filter_subset _ _) subset_rfl

theorem Un_nonneg (h : ℕ) : 0 ≤ Un E h := mul_nonneg (Nat.cast_nonneg _) (Pn_pos hE h).le

theorem Un_le (h : ℕ) : Un E h ≤ h := mul_le_of_le_one_right (Nat.cast_nonneg _) (Pn_le_one hE h)

theorem le_Un (h : ℕ) : (∏ j ∈ E, (1 - 1 / (j : ℝ))) * h ≤ Un E h := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_Pn hE h) (Nat.cast_nonneg _)

theorem Un_add (i j : ℕ) : Un E (i + j) ≤ Un E i + Un E j := by
  unfold Un
  push_cast
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Pn_anti hE (Nat.le_add_right _ _)) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (Pn_anti hE (Nat.le_add_left _ _)) (Nat.cast_nonneg _))

theorem Un_mem {h : ℕ} (hh : h + 1 ∈ E) : Un E (h + 1) = Un E h := by
  unfold Un Pn
  have h1 : E.filter (fun j => j ≤ h + 1) = insert (h + 1) (E.filter fun j => j ≤ h) := by
    ext j
    rw [mem_insert, mem_filter, mem_filter]
    constructor
    · rintro ⟨h2, h3⟩
      rcases Nat.lt_or_ge h j with h4 | h4
      · left; omega
      · right; exact ⟨h2, h4⟩
    · rintro (rfl | h2)
      · exact ⟨hh, le_rfl⟩
      · exact ⟨h2.1, by omega⟩
  rw [h1, prod_insert (by rw [mem_filter]; omega), ← mul_assoc]
  congr 1
  push_cast
  have : (h : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end Un

end

section

theorem sym_sum {b h : ℕ} (hh : 2 * b ≤ h) (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    ∑ j ∈ Icc b (h - b), F (min j (h - j)) ≤ 2 * ∑ m ∈ Icc b (h / 2), F m := by
  rw [← sum_filter_add_sum_filter_not (Icc b (h - b)) (fun j => j ≤ h / 2), two_mul]
  refine add_le_add ?_ ?_
  · refine sum_inj _ _ (fun j => j) ?_ (fun _ _ _ _ e => e) _ _ ?_ fun _ _ => hF _
    · intro j hj
      rw [mem_filter, mem_Icc] at hj
      rw [mem_Icc]
      omega
    · intro j hj
      rw [mem_filter, mem_Icc] at hj
      rw [show min j (h - j) = j by omega]
  · refine sum_inj _ _ (fun j => h - j) ?_ ?_ _ _ ?_ fun _ _ => hF _
    · intro j hj
      rw [mem_filter, mem_Icc] at hj
      rw [mem_Icc]
      omega
    · intro i hi j hj e
      rw [mem_coe, mem_filter, mem_Icc] at hi hj
      dsimp only at e
      omega
    · intro j hj
      rw [mem_filter, mem_Icc] at hj
      rw [show min j (h - j) = h - j by omega]

theorem decay {K g u : ℕ} (hK : 1 ≤ K) (hu : 800 * K ^ 2 ≤ u) (hug : 2 * u < g)
    {M : ℕ → ℝ} (hM0 : ∀ h, 0 ≤ M h) (hMa : ∀ h, M (h + 1) ≤ M h)
    (hMs : ∀ h, 2 * h < g → M h ≤ (1 / 2) ^ (h / K))
    {E : Finset ℕ} (hE : ∀ j ∈ E, 2 ≤ j)
    (hR : ∀ h, 2 * (400 * K ^ 2) ≤ h → h ∉ E → M h ≤ ((2 * (400 * K ^ 2) + 1 : ℕ) : ℝ) *
      (2 * ((1 / 2) ^ (400 * K) * M (h - 400 * K ^ 2)) +
        4 * ∑ j ∈ Icc (400 * K ^ 2) (h - 400 * K ^ 2),
          ((min j (h - j) : ℕ) : ℝ) * (M j * M (h - j))))
    {p : ℝ} (hp : p = ∏ j ∈ E, (1 - 1 / (j : ℝ)))
    (hC : Real.exp (-(8 * (1 / (16 * K)) * u)) ≤ p ^ 2 / (1000 * (400 * K ^ 2))) :
    ∀ h, u ≤ h → M h ≤ Real.exp (-(8 * (1 / (16 * K)) * u)) * ph (1 / (16 * K)) (Un E h) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ hK
  have hp0 : 0 < p := by rw [hp]; exact prod_pos fun j hj => fac_pos hE hj
  set r : ℝ := 1 / (16 * K) with hr
  have hr0 : 0 < r := by positivity
  set C := Real.exp (-(8 * r * u)) with hCdef
  have hC0 : 0 < C := Real.exp_pos _
  obtain ⟨b, hb⟩ : ∃ b, b = 400 * K ^ 2 := ⟨_, rfl⟩
  have hbr : (b : ℝ) = 400 * (K : ℝ) ^ 2 := by rw [hb]; push_cast; ring
  rw [← hb] at hR
  rw [← hbr] at hC
  have hb1 : 1 ≤ b := by omega
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hMle : ∀ i j, i ≤ j → M j ≤ M i := fun i j hij => antitone_nat_of_succ_le hMa hij
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro huh
  have hphU := ph_pos (r := r) (Un_nonneg hE h)
  rcases Nat.lt_or_ge (2 * u) h with h2u | h2u
  swap
  · have h1 : M h ≤ 2 * Real.exp (-(11 * r * u)) :=
      (hMle u h huh).trans ((hMs u hug).trans (half_pow_le hK u))
    have h2 : ph r (2 * u) ≤ ph r (Un E h) := by
      refine ph_anti hr0.le (Un_nonneg hE h) ((Un_le hE h).trans ?_)
      exact_mod_cast h2u
    have h3 := num_one hKr (u := u) (by exact_mod_cast hu)
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 hC0.le))
    unfold ph
    have h4 : Real.exp (-(11 * r * u)) =
        C * Real.exp (-(r * (2 * u))) * (Real.exp (r * u))⁻¹ := by
      rw [hCdef, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h5 : 2 * (Real.exp (r * u))⁻¹ ≤ ((1 + 2 * (u : ℝ)) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      exact h3
    calc _ = C * Real.exp (-(r * (2 * u))) * (2 * (Real.exp (r * u))⁻¹) := by rw [h4]; ring
      _ ≤ C * Real.exp (-(r * (2 * u))) * ((1 + 2 * (u : ℝ)) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  · by_cases hmem : h ∈ E
    · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      rw [Un_mem hE hmem]
      exact (hMa k).trans (ih k (by omega) (by omega))
    · have hshift : ∀ m, m ≤ h → u ≤ h - m → 1 ≤ m → M (h - m) ≤
          C * (Real.exp (r * m) * (1 + m) ^ 3 * ph r (Un E h)) := by
        intro m hm hum hm1
        refine (ih (h - m) (by omega) hum).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
        refine ph_shift hr0.le (Un_nonneg hE _) (Nat.cast_nonneg _) (Un_nonneg hE _) ?_
        have h3 := Un_add hE (h - m) m
        rw [show h - m + m = h by omega] at h3
        linarith [Un_le hE m]
      set F := C * ph r (Un E h) with hF
      have hF0 : 0 < F := mul_pos hC0 hphU
      have hnum : ∀ m : ℕ, b ≤ m → 2 * (1 + (m : ℝ)) ^ 3 * Real.exp (-(10 * r * m)) ≤
          1 / (192 * (1 + m) * m ^ 2) := by
        intro m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hb1.trans hm
        have h3 := num_two hKr (m := m) (by rw [← hbr]; exact_mod_cast hm)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (one_mul _).symm))
        ring
      have hsmall : ∀ m, b ≤ m → m ≤ h → u ≤ h - m → (1 / 2 : ℝ) ^ (m / K) * M (h - m) ≤
          F * (1 / (192 * (1 + m) * m ^ 2)) := by
        intro m hm hmh hum
        calc _ ≤ (2 * Real.exp (-(11 * r * m))) *
              (C * (Real.exp (r * m) * (1 + m) ^ 3 * ph r (Un E h))) :=
              mul_le_mul (half_pow_le hK m) (hshift m hmh hum (by omega)) (hM0 _) (by positivity)
          _ = F * (2 * (1 + (m : ℝ)) ^ 3 * Real.exp (-(10 * r * m))) := by
              rw [show Real.exp (-(10 * r * m)) = Real.exp (-(11 * r * m)) * Real.exp (r * m) by
                rw [← Real.exp_add]; congr 1; ring, hF]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hnum m hm) hF0.le
      have hpart1 : (1 / 2 : ℝ) ^ (400 * K) * M (h - b) ≤ F * (1 / (192 * b)) := by
        have h3 := hsmall b le_rfl (by omega) (by omega)
        rw [show b / K = 400 * K by
          rw [hb, show 400 * K ^ 2 = K * (400 * K) by ring]
          exact Nat.mul_div_cancel_left _ (by omega)] at h3
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hF0.le)
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [mul_le_mul hb1r hb1r zero_le_one (by positivity : (0 : ℝ) ≤ b)]
      have hterm : ∀ m ∈ Icc b (h / 2), (m : ℝ) * (M m * M (h - m)) ≤
          F * (1 / 192 * ((m : ℝ) ^ 2)⁻¹ + 8 * C * (m * ((1 + p * m) ^ 3)⁻¹)) := by
        intro m hm
        rw [mem_Icc] at hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hb1.trans hm.1
        rcases Nat.lt_or_ge m u with h3 | h3
        · have h4 := hsmall m hm.1 (by omega) (by omega)
          have h5 : M m * M (h - m) ≤ F * (1 / (192 * (1 + m) * m ^ 2)) :=
            (mul_le_mul_of_nonneg_right (hMs m (by omega)) (hM0 _)).trans h4
          have h6 : (m : ℝ) * (1 / (192 * (1 + m) * m ^ 2)) ≤ 1 / 192 * ((m : ℝ) ^ 2)⁻¹ := by
            rw [show (m : ℝ) * (1 / (192 * (1 + m) * m ^ 2)) =
              1 / 192 * ((m : ℝ) ^ 2)⁻¹ * (m / (1 + m)) by field_simp]
            refine mul_le_of_le_one_right (by positivity) ?_
            rw [div_le_one (by positivity)]
            linarith
          calc _ ≤ (m : ℝ) * (F * (1 / (192 * (1 + m) * m ^ 2))) :=
                mul_le_mul_of_nonneg_left h5 (by positivity)
            _ = F * ((m : ℝ) * (1 / (192 * (1 + m) * m ^ 2))) := by ring
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left (h6.trans ?_) hF0.le
                have : 0 ≤ 8 * C * (m * ((1 + p * m) ^ 3)⁻¹) := by positivity
                linarith
        · have h4 := ih m (by omega) h3
          have h5 := ih (h - m) (by omega) (by omega)
          have h6 := le_Un hE m
          have h7 := le_Un hE (h - m)
          rw [← hp] at h6 h7
          have h8 : p * (m : ℝ) ≤ p * ((h - m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m ≤ h - m)) hp0.le
          have h9 := Un_add hE m (h - m)
          rw [show m + (h - m) = h by omega] at h9
          have h10 := ph_mul hr0.le (by positivity : 0 ≤ p * (m : ℝ)) h6 (h8.trans h7)
            (Un_nonneg hE h) h9
          have h11 : M m * M (h - m) ≤ F * (8 * C * ((1 + p * m) ^ 3)⁻¹) := by
            calc _ ≤ (C * ph r (Un E m)) * (C * ph r (Un E (h - m))) :=
                  mul_le_mul h4 h5 (hM0 _) (mul_nonneg hC0.le (ph_pos (Un_nonneg hE _)).le)
              _ = C * C * (ph r (Un E m) * ph r (Un E (h - m))) := by ring
              _ ≤ C * C * (8 * ((1 + p * m) ^ 3)⁻¹ * ph r (Un E h)) :=
                  mul_le_mul_of_nonneg_left h10 (by positivity)
              _ = _ := by rw [hF]; ring
          calc _ ≤ (m : ℝ) * (F * (8 * C * ((1 + p * m) ^ 3)⁻¹)) :=
                mul_le_mul_of_nonneg_left h11 (by positivity)
            _ = F * (8 * C * (m * ((1 + p * m) ^ 3)⁻¹)) := by ring
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left ?_ hF0.le
                have : 0 ≤ 1 / 192 * ((m : ℝ) ^ 2)⁻¹ := by positivity
                linarith
      have hsq : ∑ m ∈ Icc b (h / 2), ((m : ℝ) ^ 2)⁻¹ ≤ 2 / b := by
        have h3 := sum_Ioo_inv_sq_le (α := ℝ) (b - 1) (h / 2 + 1)
        have h4 : Ioo (b - 1) (h / 2 + 1) = Icc b (h / 2) := by
          ext m
          rw [mem_Ioo, mem_Icc]
          omega
        rw [h4, Nat.cast_sub hb1] at h3
        simpa using h3
      have hcu : ∑ m ∈ Icc b (h / 2), (m : ℝ) * ((1 + p * m) ^ 3)⁻¹ ≤ 1 / p ^ 2 := by
        calc _ ≤ ∑ m ∈ Icc 1 (h / 2), (m : ℝ) * ((1 + p * m) ^ 3)⁻¹ :=
              sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hb1) fun _ _ _ => by positivity
          _ ≤ 1 / p ^ 2 * (1 - (1 + p * (h / 2 : ℕ))⁻¹) := sum_cube hp0 _
          _ ≤ 1 / p ^ 2 * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : 0 ≤ (1 + p * ((h / 2 : ℕ) : ℝ))⁻¹ := by positivity
              linarith
          _ = _ := mul_one _
      have hsum : ∑ m ∈ Icc b (h / 2), (m : ℝ) * (M m * M (h - m)) ≤
          F * (1 / 192 * (2 / b) + 8 / (1000 * b)) := by
        refine (sum_le_sum hterm).trans ?_
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) ?_) hF0.le
        calc _ ≤ 8 * C * (1 / p ^ 2) := mul_le_mul_of_nonneg_left hcu (by positivity)
          _ ≤ 8 * (p ^ 2 / (1000 * b)) * (1 / p ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = _ := by field_simp
      have hsym : ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (M j * M (h - j)) ≤
          2 * ∑ m ∈ Icc b (h / 2), (m : ℝ) * (M m * M (h - m)) := by
        refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_))
          (sym_sum (by omega) (fun m => (m : ℝ) * (M m * M (h - m)))
            fun m => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hM0 _) (hM0 _)))
        rw [mem_Icc] at hj
        rcases le_total j (h - j) with h3 | h3
        · rw [min_eq_left h3]
        · rw [min_eq_right h3, show h - (h - j) = j by omega, mul_comm (M j)]
      have h3 := hR h (by omega) hmem
      refine h3.trans ?_
      have h4 : 2 * ((1 / 2 : ℝ) ^ (400 * K) * M (h - b)) +
          4 * ∑ j ∈ Icc b (h - b), ((min j (h - j) : ℕ) : ℝ) * (M j * M (h - j)) ≤
          F * (1 / (3 * b)) := by
        calc _ ≤ 2 * (F * (1 / (192 * b))) +
              4 * (2 * (F * (1 / 192 * (2 / b) + 8 / (1000 * b)))) := by linarith
          _ = F * ((2 / 192 + 16 / 192 + 64 / 1000) / b) := by
              field_simp
              ring
          _ ≤ F * ((1 / 3) / b) := by
              refine mul_le_mul_of_nonneg_left ?_ hF0.le
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := by field_simp
      calc _ ≤ ((2 * b + 1 : ℕ) : ℝ) * (F * (1 / (3 * b))) :=
            mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
        _ = F * (((2 * b + 1 : ℕ) : ℝ) / (3 * b)) := by ring
        _ ≤ F * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hF0.le
            rw [div_le_one (by positivity)]
            push_cast
            linarith
        _ = _ := mul_one _

theorem alive {x C : ℝ} {g u : ℕ} (hx : 0 < x) (hx1 : x ≤ 1) (hC0 : 0 ≤ C) (hC : C ≤ (x / 2) ^ 2)
    (hug : 2 * u < g) {M S : ℕ → ℝ} (hM : ∀ h, u ≤ h → M h ≤ C * Real.exp (-(2 * x * h)))
    (hS0 : S 0 = 1)
    (hS : ∀ h, S h ≤ S (h + 1) +
      ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1), S (t + 1) * M (h - t)) :
    ∀ h, 0 < S h ∧ Real.exp (-x) * S h ≤ S (h + 1) := by
  set l := Real.exp (-x) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hl1 : x / 2 ≤ 1 - l := by
    have h1 : l * (1 + x) ≤ 1 := by
      have h2 := Real.add_one_le_exp x
      have h3 : l * Real.exp x = 1 := by rw [hl, ← Real.exp_add]; simp
      nlinarith
    nlinarith
  have hl2 : l < 1 := by linarith
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  have hpos : 0 < S h := by
    rcases Nat.eq_zero_or_pos h with rfl | h1
    · rw [hS0]; exact one_pos
    · have h2 := ih (h - 1) (by omega)
      rw [show h - 1 + 1 = h by omega] at h2
      exact (mul_pos hl0 h2.1).trans_le h2.2
  refine ⟨hpos, ?_⟩
  have hback : ∀ k, k ≤ h → l ^ k * S (h - k) ≤ S h := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hk
      have h2 := (ih (h - (k + 1)) (by omega)).2
      rw [show h - (k + 1) + 1 = h - k by omega] at h2
      calc _ = l ^ k * (l * S (h - (k + 1))) := by ring
        _ ≤ l ^ k * S (h - k) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := ihk (by omega)
  have hterm : ∀ t ∈ (range h).filter (fun t => g + t ≤ h + 1),
      S (t + 1) * M (h - t) ≤ C * S h * l ^ (h - t) := by
    intro t ht
    rw [mem_filter, mem_range] at ht
    have h1 := hM (h - t) (by omega)
    have h2 := hback (h - (t + 1)) (by omega)
    rw [show h - (h - (t + 1)) = t + 1 by omega] at h2
    have h3 : Real.exp (-(2 * x * ((h - t : ℕ) : ℝ))) = l ^ (h - t) * l ^ (h - t) := by
      rw [hl, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have h4 : 0 < S (t + 1) := by
      rcases Nat.lt_or_ge (t + 1) h with h5 | h5
      · exact (ih (t + 1) h5).1
      · rwa [show t + 1 = h by omega]
    have h5 : l ^ (h - t) ≤ l ^ (h - (t + 1)) := pow_le_pow_of_le_one hl0.le hl2.le (by omega)
    rw [h3] at h1
    calc _ ≤ S (t + 1) * (C * (l ^ (h - t) * l ^ (h - t))) := mul_le_mul_of_nonneg_left h1 h4.le
      _ = C * l ^ (h - t) * (l ^ (h - t) * S (t + 1)) := by ring
      _ ≤ C * l ^ (h - t) * (l ^ (h - (t + 1)) * S (t + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h4.le) (by positivity)
      _ ≤ C * l ^ (h - t) * S h := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hgeo : ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1), l ^ (h - t) ≤ (1 - l)⁻¹ := by
    refine le_trans ?_ (Summable.sum_le_tsum (range (h + 1)) (fun i _ => by positivity)
      (summable_geometric_of_lt_one hl0.le hl2) |>.trans (tsum_geometric_of_lt_one hl0.le hl2).le)
    refine sum_inj _ _ (fun t => h - t) ?_ ?_ _ _ (fun _ _ => le_rfl) fun _ _ => by positivity
    · intro t _
      rw [mem_range]
      omega
    · intro s hs t ht e
      rw [mem_coe, mem_filter, mem_range] at hs ht
      dsimp only at e
      omega
  have hsum : ∑ t ∈ (range h).filter (fun t => g + t ≤ h + 1), S (t + 1) * M (h - t) ≤
      (1 - l) * S h := by
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have h6 : 0 < 1 - l := by linarith
    have h7 : C ≤ (1 - l) ^ 2 := hC.trans (pow_le_pow_left₀ (by linarith) hl1 2)
    calc _ ≤ C * S h * (1 - l)⁻¹ := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ (1 - l) ^ 2 * S h * (1 - l)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hpos.le) (by positivity)
      _ = _ := by field_simp
  have := hS h
  linarith

theorem final_num {K g u : ℕ} (hK : 1 ≤ K) (hg : 1602 * K ^ 2 ≤ g) (hu : g ≤ 2 * u + 2) {p s : ℝ}
    (hp : Real.exp (-(8 * (400 * K ^ 2) * s)) ≤ p)
    (h : p ^ 2 / (1000 * (400 * K ^ 2)) < Real.exp (-(8 * (1 / (16 * K)) * u))) :
    (g : ℝ) / (40000 * K ^ 3) ≤ s := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hgr : 1602 * (K : ℝ) ^ 2 ≤ g := by exact_mod_cast hg
  have hur : (g : ℝ) ≤ 2 * u + 2 := by exact_mod_cast hu
  have h1 : Real.exp (-(16 * (400 * K ^ 2) * s)) ≤ p ^ 2 := by
    calc _ = Real.exp (-(8 * (400 * K ^ 2) * s)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hp 2
  have h2 : 1000 * (400 * (K : ℝ) ^ 2) ≤ Real.exp (20 * K) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (20 * K) (by positivity) 8)
    rw [show ((Nat.factorial 8 : ℕ) : ℝ) = 40320 by norm_num [Nat.factorial],
      le_div_iff₀ (by norm_num), mul_pow]
    have h3 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 8 := pow_le_pow_right₀ hKr (by norm_num)
    nlinarith [sq_nonneg (K : ℝ)]
  rw [div_lt_iff₀ (by positivity)] at h
  have h3 : Real.exp (-(16 * (400 * K ^ 2) * s)) <
      Real.exp (-(8 * (1 / (16 * K)) * u) + 20 * K) := by
    rw [Real.exp_add]
    exact h1.trans_lt (h.trans_le (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
  rw [Real.exp_lt_exp] at h3
  rw [div_le_iff₀ (by positivity)]
  have h4 : 8 * (1 / (16 * (K : ℝ))) * u * K = u / 2 := by
    field_simp
    ring
  have h5 := mul_lt_mul_of_pos_right h3 (by positivity : (0 : ℝ) < K)
  have h6 : (-(8 * (1 / (16 * (K : ℝ))) * u) + 20 * K) * K = -(u / 2) + 20 * K ^ 2 := by
    rw [add_mul, neg_mul, h4]
    ring
  rw [h6] at h5
  nlinarith [sq_nonneg (K : ℝ)]

end

section

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem cycle_le_card {l : ℕ} (hl : l ∈ cycleLengths G) : l ≤ Fintype.card V := by
  obtain ⟨v, c, hc, rfl⟩ := hl
  have h1 := hc.support_nodup.length_le_card
  simpa using h1

theorem reciprocalSum_eq (G : SimpleGraph V) : reciprocalSum G =
    ∑ l ∈ (range (Fintype.card V + 1)).filter (fun l => l ∈ cycleLengths G), 1 / (l : ℝ) := by
  unfold reciprocalSum
  rw [tsum_subtype (cycleLengths G) (fun l : ℕ => 1 / (l : ℝ)),
    tsum_eq_sum (s := (range (Fintype.card V + 1)).filter (fun l => l ∈ cycleLengths G))]
  · exact sum_congr rfl fun l hl => Set.indicator_of_mem (mem_filter.1 hl).2 _
  · intro l hl
    refine Set.indicator_of_notMem (fun h => hl ?_) _
    rw [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (cycle_le_card h), h⟩

theorem core (h2 : ∀ v, 2 ≤ G.degree v) {K g : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ q : ℕ → V, IsP G (K - 1) q → ∃ i, i < K ∧ 3 ≤ G.degree (q i))
    (hg : ∀ l ∈ cycleLengths G, g ≤ l) (hgK : 1602 * K ^ 2 ≤ g) {f x : V} (hf : G.Adj f x) :
    (g : ℝ) / (40000 * K ^ 3) ≤ reciprocalSum G := by
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ hK1
  obtain ⟨b, hb⟩ : ∃ b, b = 400 * K ^ 2 := ⟨_, rfl⟩
  have hbr : (b : ℝ) = 400 * (K : ℝ) ^ 2 := by rw [hb]; push_cast; ring
  obtain ⟨u, hu⟩ : ∃ u, u = (g - 1) / 2 := ⟨_, rfl⟩
  let A : Finset ℕ := (range (Fintype.card V + 1)).filter (fun e => 2 * e ∈ cycleLengths G)
  let E : Finset ℕ := A.biUnion fun e => (range (2 * b - 1)).image fun r => e + r
  have hA : ∀ e ∈ A, g ≤ 2 * e := fun e he => hg _ (mem_filter.1 he).2
  have hmemE : ∀ j, j ∈ E ↔ ∃ e ∈ A, ∃ r, r < 2 * b - 1 ∧ e + r = j := by
    intro j
    simp only [E, mem_biUnion, mem_image, mem_range]
  have hE : ∀ j ∈ E, 2 ≤ j := by
    intro j hj
    obtain ⟨e, he, r, _, rfl⟩ := (hmemE j).1 hj
    have := hA e he
    omega
  have hEnot : ∀ h, 2 * b ≤ h → h ∉ E → ∀ r, r ≤ 2 * b - 2 → 2 * (h - r) ∉ cycleLengths G := by
    intro h hh hn r hr hc
    refine hn ((hmemE h).2 ⟨h - r, ?_, r, by omega, by omega⟩)
    have := cycle_le_card hc
    rw [mem_filter, mem_range]
    exact ⟨by omega, hc⟩
  have hβ : ∀ q, IsP G b q → wt G b q ≤ ((1 : ℝ) / 2) ^ (400 * K) := by
    intro q hq
    have h3 := wt_le h2 hK hq
    rwa [show b / K = 400 * K by
      rw [hb, show 400 * K ^ 2 = K * (400 * K) by ring]
      exact Nat.mul_div_cancel_left _ (by omega)] at h3
  set p : ℝ := ∏ j ∈ E, (1 - 1 / (j : ℝ)) with hp
  have hp0 : 0 < p := prod_pos fun j hj => fac_pos hE hj
  have hp1 : p ≤ 1 := prod_le_one₀ (fun j hj => (fac_pos hE hj).le) fun _ _ => fac_le hE
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hmain : p ^ 2 / (1000 * (400 * (K : ℝ) ^ 2)) <
      Real.exp (-(8 * (1 / (16 * K)) * u)) := by
    by_contra hcon
    push Not at hcon
    have hdec := decay (g := g) hK1 (by omega : 800 * K ^ 2 ≤ u) (by omega) (Mv_nonneg h2 (G := G))
      (Mv_anti h2) (fun h hh => Mv_short h2 hg hK hh) hE (by
        intro h hh hn
        rw [← hb] at hh ⊢
        have := lemma_R h2 hg (by omega : 1 ≤ b) (by omega) hh (hEnot h hh hn)
          (by positivity) hβ
        unfold Rv at this
        exact this) hp hcon
    have hal := alive (x := p / (32 * K)) (C := Real.exp (-(8 * (1 / (16 * (K : ℝ))) * u)))
      (g := g) (u := u) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith)) (Real.exp_pos _).le (by
        refine hcon.trans ?_
        rw [show (p / (32 * K) / 2) ^ 2 = p ^ 2 / (4096 * (K : ℝ) ^ 2) by field_simp; ring]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith [sq_nonneg (K : ℝ)]) (by omega) (M := Mv G) (S := Sv G f x) (by
        intro h hh
        refine (hdec h hh).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        unfold ph
        have h5 := le_Un hE h
        rw [← hp] at h5
        have h6 := Un_nonneg hE h
        refine (mul_le_of_le_one_right (Real.exp_pos _).le
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))).trans ?_
        rw [Real.exp_le_exp, neg_le_neg_iff]
        calc _ = 1 / (16 * (K : ℝ)) * (p * h) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)) (Sv_zero hf)
      (survive h2 (by omega) hg hf) (Fintype.card V)
    rw [Sv_card] at hal
    exact lt_irrefl _ hal.1
  refine final_num hK1 hgK (u := u) (by omega) ?_ hmain
  rw [← hbr]
  have h3 : ∀ j ∈ E, Real.exp (-(2 * (1 / (j : ℝ)))) ≤ 1 - 1 / (j : ℝ) := by
    intro j hj
    have h4 : (2 : ℝ) ≤ j := by exact_mod_cast hE j hj
    have h5 : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
    have h6 : 0 < 1 / (j : ℝ) := by positivity
    generalize 1 / (j : ℝ) = t at *
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h7 := Real.add_one_le_exp (2 * t)
    nlinarith
  have h4 : ∑ j ∈ E, 1 / (j : ℝ) ≤ 4 * b * reciprocalSum G := by
    have h5 : ∑ j ∈ E, 1 / (j : ℝ) ≤ ∑ a ∈ A ×ˢ range (2 * b - 1), 1 / (a.1 : ℝ) := by
      have hch : ∀ j ∈ E, ∃ a : ℕ × ℕ, a ∈ A ×ˢ range (2 * b - 1) ∧ a.1 + a.2 = j := by
        intro j hj
        obtain ⟨e, he, r, hr, rfl⟩ := (hmemE j).1 hj
        exact ⟨(e, r), mem_product.2 ⟨he, mem_range.2 hr⟩, rfl⟩
      let c : ℕ → ℕ × ℕ := fun j => if hj : j ∈ E then (hch j hj).choose else (0, 0)
      have hc : ∀ j ∈ E, c j ∈ A ×ˢ range (2 * b - 1) ∧ (c j).1 + (c j).2 = j := by
        intro j hj
        simp only [c, hj, dite_true]
        exact (hch j hj).choose_spec
      refine sum_inj _ _ c (fun j hj => (hc j hj).1) ?_ _ _ ?_ fun _ _ => by positivity
      · intro i hi j hj e
        rw [← (hc i hi).2, ← (hc j hj).2, e]
      · intro j hj
        have h6 := hc j hj
        have h7 := hA _ (mem_product.1 h6.1).1
        refine one_div_le_one_div_of_le ?_ ?_
        · have : 0 < (c j).1 := by omega
          exact_mod_cast this
        · have : (c j).1 ≤ j := by omega
          exact_mod_cast this
    have h6 : ∑ e ∈ A, 1 / (2 * (e : ℝ)) ≤ reciprocalSum G := by
      rw [reciprocalSum_eq]
      refine sum_inj _ _ (fun e => 2 * e) ?_ ?_ _ _ ?_ fun _ _ => by positivity
      · intro e he
        have := (mem_filter.1 he).2
        rw [mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le (cycle_le_card this), this⟩
      · intro i _ j _ e
        dsimp only at e
        omega
      · intro e _
        push_cast
        exact le_rfl
    refine h5.trans ?_
    rw [sum_product]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_sum]
    have h7 : ∑ e ∈ A, 1 / (e : ℝ) = 2 * ∑ e ∈ A, 1 / (2 * (e : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by ring
    rw [h7]
    have h8 : ((2 * b - 1 : ℕ) : ℝ) ≤ 2 * b := by
      have : 2 * b - 1 ≤ 2 * b := by omega
      exact_mod_cast this
    have h9 : 0 ≤ ∑ e ∈ A, 1 / (2 * (e : ℝ)) := sum_nonneg fun _ _ => by positivity
    calc _ ≤ 2 * (b : ℝ) * (2 * ∑ e ∈ A, 1 / (2 * (e : ℝ))) :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 4 * b * ∑ e ∈ A, 1 / (2 * (e : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  calc _ ≤ Real.exp (∑ j ∈ E, -(2 * (1 / (j : ℝ)))) := by
        rw [Real.exp_le_exp, sum_neg_distrib, ← mul_sum]
        linarith
    _ = ∏ j ∈ E, Real.exp (-(2 * (1 / (j : ℝ)))) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) h3

theorem edge_split (T : Finset V) : G.edgeSet.ncard ≤
    (G.induce ((Tᶜ : Finset V) : Set V)).edgeSet.ncard + (T.biUnion fun v => G.incidenceFinset v).card := by
  have h1 : G.edgeSet ⊆ (Sym2.map Subtype.val '' (G.induce ((Tᶜ : Finset V) : Set V)).edgeSet) ∪
      ((T.biUnion (fun v => G.incidenceFinset v) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a c =>
    rw [SimpleGraph.mem_edgeSet] at he
    by_cases ha : a ∈ T
    · right
      rw [mem_coe, mem_biUnion]
      exact ⟨a, ha, by
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
        exact ⟨he, Or.inl rfl⟩⟩
    · by_cases hc : c ∈ T
      · right
        rw [mem_coe, mem_biUnion]
        exact ⟨c, hc, by
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
          exact ⟨he, Or.inr rfl⟩⟩
      · left
        exact ⟨s(⟨a, by simpa using ha⟩, ⟨c, by simpa using hc⟩), by
          rw [SimpleGraph.mem_edgeSet]; exact he, rfl⟩
  calc _ ≤ _ := Set.ncard_le_ncard h1 (Set.toFinite _)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_coe_finset _).le

theorem touch_path {K : ℕ} {q : ℕ → V} (hq : IsP G (K - 1) q)
    (hd : ∀ i, i < K → G.degree (q i) ≤ 2) : ∀ j, j < K →
    (((range (j + 1)).image q).biUnion fun v => G.incidenceFinset v).card ≤ j + 2 := by
  intro j
  induction j with
  | zero =>
    intro h0
    simpa using hd 0 h0
  | succ j ih =>
    intro hj
    rw [range_add_one, image_insert, biUnion_insert, union_comm, ← union_sdiff_self_eq_union]
    have h0 := ih (by omega)
    have h1 := hd (j + 1) hj
    have hadj := hq.adj j (by omega)
    have h3 : s(q j, q (j + 1)) ∈ G.incidenceFinset (q (j + 1)) := by
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
      exact ⟨hadj, Or.inr rfl⟩
    have h2 : G.incidenceFinset (q (j + 1)) \
        (((range (j + 1)).image q).biUnion fun v => G.incidenceFinset v) ⊆
        (G.incidenceFinset (q (j + 1))).erase s(q j, q (j + 1)) := by
      intro e he
      rw [mem_sdiff] at he
      rw [mem_erase]
      refine ⟨?_, he.1⟩
      rintro rfl
      apply he.2
      rw [mem_biUnion]
      refine ⟨q j, mem_image_of_mem _ (mem_range.2 (by omega)), ?_⟩
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
      exact ⟨hadj, Or.inl rfl⟩
    have h4 := card_le_card h2
    rw [card_erase_of_mem h3, SimpleGraph.card_incidenceFinset_eq_degree] at h4
    refine (card_union_le _ _).trans ?_
    omega

theorem sum_induce_le (S : Set V) : reciprocalSum (G.induce S) ≤ reciprocalSum G ∧
    cycleLengths (G.induce S) ⊆ cycleLengths G := by
  have h1 : cycleLengths (G.induce S) ⊆ cycleLengths G := by
    rintro l ⟨v, c, hc, rfl⟩
    refine ⟨_, c.map (SimpleGraph.Embedding.induce S).toHom, ?_, SimpleGraph.Walk.length_map _ _⟩
    exact (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (SimpleGraph.Embedding.induce (G := G) S).injective).2 hc
  refine ⟨?_, h1⟩
  rw [reciprocalSum_eq, reciprocalSum_eq]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro l hl
  rw [mem_filter] at hl ⊢
  exact ⟨mem_range.2 (Nat.lt_succ_of_le (cycle_le_card (h1 hl.2))), h1 hl.2⟩

theorem minimal_case {α : ℝ} (hα : 1 < α) {K g : ℕ} (hK1 : 1 ≤ K) (hKα : 1 ≤ K * (α - 1))
    [Nonempty V] (he : α * Fintype.card V ≤ G.edgeSet.ncard)
    (hmin : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) < α * S.card)
    (hg : ∀ l ∈ cycleLengths G, g ≤ l) (hgK : 1602 * K ^ 2 ≤ g) :
    (g : ℝ) / (40000 * K ^ 3) ≤ reciprocalSum G := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hnr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hrem : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty →
      α * T.card < (T.biUnion fun v => G.incidenceFinset v).card := by
    intro T hT hTc
    have h1 := hmin Tᶜ hTc (by
      intro h
      rw [compl_eq_univ_iff] at h
      exact hT.ne_empty h)
    have h2 : (G.edgeSet.ncard : ℝ) ≤ (G.induce ((Tᶜ : Finset V) : Set V)).edgeSet.ncard +
        (T.biUnion fun v => G.incidenceFinset v).card := by exact_mod_cast edge_split T
    have h3 : ((Tᶜ : Finset V).card : ℝ) = Fintype.card V - T.card := by
      rw [card_compl, Nat.cast_sub (card_le_univ T)]
    rw [h3] at h1
    nlinarith
  have hedge : ∃ f x, G.Adj f x := by
    by_contra hcon
    push Not at hcon
    have h1 : G.edgeSet = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with
      | _ a c => exact hcon a c
    rw [h1, Set.ncard_empty] at he
    push_cast at he
    nlinarith
  obtain ⟨f, x, hf⟩ := hedge
  have h2 : ∀ v, 2 ≤ G.degree v := by
    intro v
    have hc : (({v} : Finset V)ᶜ).Nonempty := by
      by_cases h : f = v
      · exact ⟨x, by simpa [← h] using hf.ne'⟩
      · exact ⟨f, by simpa using h⟩
    have h1 := hrem {v} (singleton_nonempty v) hc
    rw [singleton_biUnion, SimpleGraph.card_incidenceFinset_eq_degree, card_singleton] at h1
    have h3 : (1 : ℝ) < G.degree v := by push_cast at h1; linarith
    have h4 : 1 < G.degree v := by exact_mod_cast h3
    omega
  refine core h2 hK1 ?_ hg hgK hf
  intro q hq
  by_contra hcon
  push Not at hcon
  have hd : ∀ i, i < K → G.degree (q i) ≤ 2 := fun i hi => by have := hcon i hi; omega
  have hT : ((range K).image q).card = K := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    rw [mem_coe, mem_range] at hi hj
    exact hq.inj i j (by omega) (by omega) e
  have hTne : ((range K).image q).Nonempty := by
    rw [← card_pos, hT]
    omega
  by_cases hc : (((range K).image q)ᶜ).Nonempty
  · have h1 := hrem _ hTne hc
    have h3 := touch_path hq hd (K - 1) (by omega)
    rw [show K - 1 + 1 = K by omega] at h3
    rw [hT] at h1
    have h4 : (((((range K).image q).biUnion fun v => G.incidenceFinset v).card : ℕ) : ℝ) ≤ K + 1 := by
      have : (((range K).image q).biUnion fun v => G.incidenceFinset v).card ≤ K + 1 := by omega
      exact_mod_cast this
    linarith
  · rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc
    have h1 : ∀ v, G.degree v = 2 := by
      intro v
      have h3 : v ∈ (range K).image q := by rw [hc]; exact mem_univ v
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h3
      exact le_antisymm (hd i (mem_range.1 hi)) (h2 _)
    have h3 := G.sum_degrees_eq_twice_card_edges
    simp only [h1, sum_const, card_univ, smul_eq_mul] at h3
    have h4 : G.edgeSet.ncard = Fintype.card V := by
      rw [Set.ncard_eq_toFinset_card']
      have : G.edgeSet.toFinset = G.edgeFinset := rfl
      rw [this]
      omega
    rw [h4] at he
    nlinarith

theorem quantitative {α : ℝ} (hα : 1 < α) {K g : ℕ} (hK1 : 1 ≤ K) (hKα : 1 ≤ K * (α - 1))
    (hgK : 1602 * K ^ 2 ≤ g) : ∀ (n : ℕ) (V : Type u) [Fintype V] [Nonempty V]
    (G : SimpleGraph V), Fintype.card V = n → α * Fintype.card V ≤ G.edgeSet.ncard →
    (∀ l ∈ cycleLengths G, g ≤ l) → (g : ℝ) / (40000 * K ^ 3) ≤ reciprocalSum G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G hn he hg
  by_cases hmin : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) < α * S.card
  · exact minimal_case hα hK1 hKα he hmin hg hgK
  · push Not at hmin
    obtain ⟨S, hS, hSu, hSe⟩ := hmin
    have h1 : S.card < Fintype.card V := card_lt_card (ssubset_univ_iff.2 hSu)
    have : Nonempty (S : Set V) := by
      obtain ⟨v, hv⟩ := hS
      exact ⟨⟨v, hv⟩⟩
    have h2 : Fintype.card (S : Set V) = S.card := by simp
    have h3 := sum_induce_le (G := G) (S : Set V)
    refine (ih S.card (by omega) (S : Set V) (G.induce (S : Set V)) h2 ?_
      fun l hl => hg l (h3.2 hl)).trans h3.1
    rw [h2]
    exact hSe

theorem linear_bound {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) {α : ℝ} {g : ℕ}
    (hα : 1 < α) (hg : 1602 * ⌈1 / (α - 1)⌉₊ ^ 2 ≤ g)
    (he : α * Fintype.card V ≤ G.edgeSet.ncard) (hG : (g : ℕ∞) ≤ G.egirth) :
    (g : ℝ) / (40000 * (⌈1 / (α - 1)⌉₊ : ℝ) ^ 3) ≤ reciprocalSum G := by
  have h1 : 0 < 1 / (α - 1) := one_div_pos.2 (by linarith)
  refine quantitative hα (Nat.ceil_pos.2 h1) ?_ hg _ V G rfl he ?_
  · have h2 := Nat.le_ceil (1 / (α - 1))
    rwa [div_le_iff₀ (by linarith)] at h2
  · rintro l ⟨v, c, hc, rfl⟩
    exact_mod_cast SimpleGraph.le_egirth.1 hG v c hc

theorem unbounded {α : ℝ} (hα : 1 < α) (B : ℝ) : ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
    ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      α * Fintype.card V ≤ G.edgeSet.ncard → (g : ℕ∞) ≤ G.egirth → B ≤ reciprocalSum G := by
  have h1 : 0 < 1 / (α - 1) := one_div_pos.2 (by linarith)
  have h2 : (0 : ℝ) < (⌈1 / (α - 1)⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.2 h1
  refine ⟨max (1602 * ⌈1 / (α - 1)⌉₊ ^ 2) ⌈40000 * (⌈1 / (α - 1)⌉₊ : ℝ) ^ 3 * B⌉₊, ?_⟩
  intro g hg V _ _ G he hG
  refine le_trans ?_ (linear_bound G hα ((le_max_left _ _).trans hg) he hG)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hg)

end

section

theorem open_at {V : Type u} {H : SimpleGraph V} {x y : V} (c : H.Walk x x) (hc : c.IsCycle)
    (he : s(x, y) ∈ c.edges) :
    ∃ p : H.Walk x y, s(x, y) ∉ p.edges ∧ p.length + 1 = c.length := by
  cases c with
  | nil => simp at he
  | @cons _ v _ h p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have hv : y = v := by
        rw [Sym2.eq_iff] at he
        rcases he with he | he
        · exact he.2
        · exact he.2.trans he.1
      subst hv
      exact ⟨p.reverse, by simpa using hc.2, by simp⟩
    · have hyv : s(x, y) ≠ s(x, v) := fun e => hc.2 (e ▸ he)
      have hq : p.reverse.IsPath := hc.1.reverse
      have heq : s(x, y) ∈ p.reverse.edges := by simpa using he
      have hlen : p.reverse.length = p.length := by simp
      generalize p.reverse = q at hq heq hlen
      cases q with
      | nil => simp at heq
      | @cons _ w _ h' q' =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at heq
        have hnot : s(x, y) ∉ q'.edges := fun h1 =>
          hq.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h1)
        have hw : y = w := by
          rcases heq with h1 | h1
          · rw [Sym2.eq_iff] at h1
            rcases h1 with h1 | h1
            · exact h1.2
            · exact h1.2.trans h1.1
          · exact absurd h1 hnot
        subst hw
        refine ⟨SimpleGraph.Walk.cons h q'.reverse, ?_, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_reverse,
            List.mem_reverse]
          rintro (h1 | h1)
          · exact hyv h1
          · exact hnot h1
        · simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at hlen ⊢
          omega

theorem open_cycle {V : Type u} {H : SimpleGraph V} {v x y : V} (c : H.Walk v v)
    (hc : c.IsCycle) (he : s(x, y) ∈ c.edges) :
    ∃ p : H.Walk x y, s(x, y) ∉ p.edges ∧ p.length + 1 = c.length := by
  have hx : x ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he
  have h1 := open_at (c.rotate x hx) (hc.rotate hx) (y := y)
    ((c.rotate_edges x hx).mem_iff.2 he)
  obtain ⟨p, hp, hl⟩ := h1
  refine ⟨p, hp, hl.trans ?_⟩
  simp

theorem ball_card {V : Type u} [Fintype V] {H : SimpleGraph V} {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ v, H.degree v ≤ d) (x : V) : ∀ k : ℕ,
    (univ.filter fun y => ∃ w : H.Walk x y, w.length ≤ k).card + 1 ≤ d ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    have h1 : (univ.filter fun y => ∃ w : H.Walk x y, w.length ≤ 0) ⊆ {x} := by
      intro y hy
      obtain ⟨w, hw⟩ := (mem_filter.1 hy).2
      rw [mem_singleton]
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (p := w) (by omega)).symm
    have h2 := card_le_card h1
    rw [card_singleton] at h2
    simp only [zero_add, pow_one]
    omega
  | succ k ih =>
    have h1 : (univ.filter fun y => ∃ w : H.Walk x y, w.length ≤ k + 1) ⊆
        insert x ((univ.filter fun y => ∃ w : H.Walk x y, w.length ≤ k).biUnion
          fun z => H.neighborFinset z) := by
      intro y hy
      obtain ⟨w, hw⟩ := (mem_filter.1 hy).2
      rw [mem_insert]
      have hl : w.reverse.length = w.length := by simp
      generalize w.reverse = r at hl
      cases r with
      | nil => left; rfl
      | @cons _ z _ h r' =>
        right
        rw [mem_biUnion]
        refine ⟨z, mem_filter.2 ⟨mem_univ _, r'.reverse, ?_⟩, ?_⟩
        · simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at hl ⊢
          omega
        · rw [SimpleGraph.mem_neighborFinset]
          exact h.symm
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have h3 := card_biUnion_le_card_mul
      (univ.filter fun y => ∃ w : H.Walk x y, w.length ≤ k) (fun z => H.neighborFinset z) d
      (fun z _ => by rw [H.card_neighborFinset_eq_degree]; exact hd z)
    have h4 := Nat.mul_le_mul_right d ih
    rw [add_mul, one_mul, ← pow_succ] at h4
    omega

theorem edge_step {V : Type u} {H : SimpleGraph V} {x y a c : V}
    (h : (H ⊔ SimpleGraph.edge x y).Adj a c) (hne : s(a, c) ≠ s(x, y)) : H.Adj a c := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
  rcases h with h | h
  · exact h
  · exact absurd (Sym2.eq_iff.2 h.1) hne

theorem step_down {V : Type u} {H : SimpleGraph V} {x y a c : V}
    (p : (H ⊔ SimpleGraph.edge x y).Walk a c) (hp : s(x, y) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ H.edgeSet := by
  intro e he
  have h1 := p.edges_subset_edgeSet he
  have h2 : e ≠ s(x, y) := fun h => hp (h ▸ he)
  induction e using Sym2.ind with
  | _ a' c' => exact edge_step h1 h2

theorem exists_dense {d g : ℕ} (hd2 : 2 ≤ d) (hg2 : 2 ≤ g) :
    ∃ H : SimpleGraph (Fin (2 * d ^ g)), (∀ l ∈ cycleLengths H, g < l) ∧
      d * d ^ g ≤ 2 * H.edgeSet.ncard := by
  let Good : Set (SimpleGraph (Fin (2 * d ^ g))) :=
    {H | (∀ v, H.degree v ≤ d) ∧ ∀ l ∈ cycleLengths H, g < l}
  have hbot : (⊥ : SimpleGraph (Fin (2 * d ^ g))) ∈ Good := by
    refine ⟨fun v => by simp, ?_⟩
    rintro l ⟨v, c, hc, rfl⟩
    exact absurd hc (SimpleGraph.isAcyclic_bot c)
  obtain ⟨H, hH, hmax⟩ := Set.exists_max_image Good (fun H => H.edgeSet.ncard)
    (Set.toFinite _) ⟨_, hbot⟩
  refine ⟨H, hH.2, ?_⟩
  set A : Finset (Fin (2 * d ^ g)) := univ.filter fun v => H.degree v < d with hA
  have hAcard : A.card ≤ d ^ g := by
    by_contra hcon
    push Not at hcon
    have hAne : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := hAne
    have hball := ball_card hd2 hH.1 x (g - 1)
    rw [show g - 1 + 1 = g by omega] at hball
    obtain ⟨y, hy, hyB⟩ := exists_mem_notMem_of_card_lt_card
      (show (univ.filter fun y => ∃ w : H.Walk x y, w.length ≤ g - 1).card < A.card by omega)
    have hfar : ∀ w : H.Walk x y, g ≤ w.length := by
      intro w
      by_contra hw
      exact hyB (mem_filter.2 ⟨mem_univ _, w, by omega⟩)
    have hxy : x ≠ y := by
      rintro rfl
      have := hfar SimpleGraph.Walk.nil
      simp at this
      omega
    have hnadj : ¬ H.Adj x y := by
      intro h
      have := hfar (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
      simp at this
      omega
    have hdx := (mem_filter.1 hx).2
    have hdy := (mem_filter.1 hy).2
    obtain ⟨H', hH'⟩ : ∃ H', H' = H ⊔ SimpleGraph.edge x y := ⟨_, rfl⟩
    have hstep : ∀ a c, H'.Adj a c → s(a, c) ≠ s(x, y) → H.Adj a c := by
      intro a c h
      rw [hH'] at h
      exact edge_step h
    have hgood : H' ∈ Good := by
      constructor
      · intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hvx : v = x
        · subst hvx
          have h1 : H'.neighborFinset v ⊆
              insert y (H.neighborFinset v) := by
            intro z hz
            rw [SimpleGraph.mem_neighborFinset] at hz
            rw [mem_insert, SimpleGraph.mem_neighborFinset]
            by_cases h2 : z = y
            · exact Or.inl h2
            · exact Or.inr (hstep _ _ hz (by
                rw [Ne, Sym2.eq_iff]
                rintro (h3 | h3)
                · exact h2 h3.2
                · exact hxy h3.1))
          have h2 := (card_le_card h1).trans (card_insert_le _ _)
          rw [H.card_neighborFinset_eq_degree] at h2
          omega
        · by_cases hvy : v = y
          · subst hvy
            have h1 : H'.neighborFinset v ⊆
                insert x (H.neighborFinset v) := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset] at hz
              rw [mem_insert, SimpleGraph.mem_neighborFinset]
              by_cases h2 : z = x
              · exact Or.inl h2
              · exact Or.inr (hstep _ _ hz (by
                  rw [Ne, Sym2.eq_iff]
                  rintro (h3 | h3)
                  · exact hxy h3.1.symm
                  · exact h2 h3.2))
            have h2 := (card_le_card h1).trans (card_insert_le _ _)
            rw [H.card_neighborFinset_eq_degree] at h2
            omega
          · have h1 : H'.neighborFinset v ⊆ H.neighborFinset v := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset] at hz ⊢
              refine hstep _ _ hz ?_
              rw [Ne, Sym2.eq_iff]
              rintro (h3 | h3)
              · exact hvx h3.1
              · exact hvy h3.1
            have h2 := card_le_card h1
            rw [H.card_neighborFinset_eq_degree] at h2
            exact h2.trans (hH.1 v)
      · subst hH'
        rintro l ⟨v, c, hc, rfl⟩
        by_cases he : s(x, y) ∈ c.edges
        · obtain ⟨p, hp, hl⟩ := open_cycle c hc he
          have h1 := hfar (p.transfer H (step_down p hp))
          rw [SimpleGraph.Walk.length_transfer] at h1
          omega
        · have h1 := hH.2 _ ⟨v, c.transfer H (step_down c he), hc.transfer _, rfl⟩
          rwa [SimpleGraph.Walk.length_transfer] at h1
    have h1 := hmax _ hgood
    rw [hH'] at h1
    have h2 : H.edgeSet ⊂ (H ⊔ SimpleGraph.edge x y).edgeSet := by
      rw [SimpleGraph.edgeSet_ssubset_edgeSet]
      refine lt_of_le_of_ne le_sup_left fun h => hnadj ?_
      rw [h, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
    have h3 := Set.ncard_lt_ncard h2 (Set.toFinite _)
    omega
  have h1 : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  rw [h1, ← H.sum_degrees_eq_twice_card_edges]
  have h2 : (Aᶜ).card * d ≤ ∑ v ∈ Aᶜ, H.degree v := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun v hv => ?_
    rw [mem_compl, hA, mem_filter] at hv
    push Not at hv
    exact hv (mem_univ v)
  have h3 : d ^ g ≤ (Aᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  calc _ = d ^ g * d := mul_comm _ _
    _ ≤ (Aᶜ).card * d := Nat.mul_le_mul_right d h3
    _ ≤ _ := h2.trans (sum_le_sum_of_subset (subset_univ _))

theorem harmonic_tail (N : ℕ) (hN : 2 ≤ N) :
    ∑ l ∈ Icc 3 N, 1 / (l : ℝ) ≤ Real.log N - Real.log 2 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [Real.log_div (by positivity) h1.ne', inv_div] at h2
    have h3 : 1 - (n : ℝ) / (n + 1) = 1 / (n + 1) := by field_simp; ring
    rw [h3] at h2
    push_cast
    linarith

theorem reciprocalSum_le {V : Type u} [Fintype V] (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    reciprocalSum G ≤ Real.log (Fintype.card V) - Real.log 2 := by
  refine le_trans ?_ (harmonic_tail _ hV)
  rw [reciprocalSum_eq]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro l hl
  rw [mem_filter, mem_range] at hl
  obtain ⟨v, c, hc, hlen⟩ := hl.2
  have := hc.three_le_length
  rw [mem_Icc]
  omega

theorem fStar_le {α : ℝ} (hα : 1 < α) {g : ℕ} (hg : 2 ≤ g) :
    fStar α g ≤ ((g * Real.log (⌈4 * α⌉₊ + 1) : ℝ) : EReal) := by
  obtain ⟨d, hd⟩ : ∃ d, d = ⌈4 * α⌉₊ + 1 := ⟨_, rfl⟩
  have h1 : 4 * α < d := by
    have := Nat.le_ceil (4 * α)
    rw [hd]
    push_cast
    linarith
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) < d := by linarith
    exact_mod_cast this.le
  have hdr : (0 : ℝ) < d := by linarith
  obtain ⟨H, hH, hE⟩ := exists_dense hd2 hg
  have hpow : 1 ≤ d ^ g := Nat.one_le_pow _ _ (by omega)
  have hedge : α * ((2 * d ^ g : ℕ) : ℝ) < H.edgeSet.ncard := by
    have h2 : (d : ℝ) * (d : ℝ) ^ g ≤ 2 * H.edgeSet.ncard := by exact_mod_cast hE
    have h3 : 4 * α * (d : ℝ) ^ g < d * (d : ℝ) ^ g :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    push_cast
    linarith
  have hgirth : (g : ℕ∞) < H.egirth := by
    refine lt_of_lt_of_le (b := ((g + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self g) ?_
    rw [SimpleGraph.le_egirth]
    intro a w hw
    exact_mod_cast hH _ ⟨a, w, hw, rfl⟩
  have hle : fStar α g ≤ (reciprocalSum H : EReal) := by
    unfold fStar
    refine iInf_le_of_le (2 * d ^ g) ?_
    refine iInf_le_of_le H ?_
    refine iInf_le_of_le hedge ?_
    exact iInf_le_of_le hgirth le_rfl
  refine hle.trans ?_
  rw [EReal.coe_le_coe_iff]
  refine (reciprocalSum_le H (by rw [Fintype.card_fin]; omega)).trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hd]
  push_cast
  ring

theorem le_fStar {α : ℝ} (hα : 1 < α) {g : ℕ} (hg : 1602 * ⌈1 / (α - 1)⌉₊ ^ 2 ≤ g) :
    (((g : ℝ) / (40000 * (⌈1 / (α - 1)⌉₊ : ℝ) ^ 3) : ℝ) : EReal) ≤ fStar α g := by
  refine le_iInf fun n => le_iInf fun G => le_iInf fun he => le_iInf fun hG => ?_
  rw [EReal.coe_le_coe_iff]
  have : Nonempty (Fin n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : G.edgeSet = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro e
        induction e using Sym2.ind with
        | _ a c => exact a.elim0
      rw [h1, Set.ncard_empty] at he
      simp at he
    · exact ⟨⟨0, hn⟩⟩
  exact linear_bound G hα hg (by rw [Fintype.card_fin]; exact he.le) hG.le

theorem fStar_tendsto {α : ℝ} (hα : 1 < α) :
    Filter.Tendsto (fStar α) Filter.atTop (nhds ⊤) := by
  have h1 : 0 < 1 / (α - 1) := one_div_pos.2 (by linarith)
  have h2 : (0 : ℝ) < (⌈1 / (α - 1)⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.2 h1
  rw [EReal.tendsto_nhds_top_iff_real]
  intro B
  filter_upwards [Filter.eventually_ge_atTop (max (1602 * ⌈1 / (α - 1)⌉₊ ^ 2)
    ⌈40000 * (⌈1 / (α - 1)⌉₊ : ℝ) ^ 3 * (B + 1)⌉₊)] with g hg
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one B))
    (le_trans ?_ (le_fStar hα ((le_max_left _ _).trans hg)))
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (by positivity), mul_comm]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hg)

theorem large_girth {α : ℝ} (hα : 1 < α) :
    (∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) (g : ℕ),
      1602 * ⌈1 / (α - 1)⌉₊ ^ 2 ≤ g → α * Fintype.card V ≤ G.edgeSet.ncard →
      (g : ℕ∞) ≤ G.egirth →
      (g : ℝ) / (40000 * (⌈1 / (α - 1)⌉₊ : ℝ) ^ 3) ≤ reciprocalSum G) ∧
    (∀ B : ℝ, ∃ g₀ : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      α * Fintype.card V ≤ G.edgeSet.ncard → (g₀ : ℕ∞) ≤ G.egirth → B ≤ reciprocalSum G) ∧
    (∀ g : ℕ, 1602 * ⌈1 / (α - 1)⌉₊ ^ 2 ≤ g →
      (((g : ℝ) / (40000 * (⌈1 / (α - 1)⌉₊ : ℝ) ^ 3) : ℝ) : EReal) ≤ fStar α g ∧
      fStar α g ≤ ((g * Real.log (⌈4 * α⌉₊ + 1) : ℝ) : EReal)) ∧
    Filter.Tendsto (fStar α) Filter.atTop (nhds ⊤) := by
  have h1 : 0 < ⌈1 / (α - 1)⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 (by linarith))
  refine ⟨fun V _ _ G g hg he hG => linear_bound G hα hg he hG, fun B => ?_, fun g hg => ?_,
    fStar_tendsto hα⟩
  · obtain ⟨g₀, h0⟩ := unbounded.{u} hα B
    exact ⟨g₀, h0 g₀ le_rfl⟩
  · have h2 : 1 ≤ ⌈1 / (α - 1)⌉₊ ^ 2 := Nat.one_le_pow _ _ h1
    exact ⟨le_fStar hα hg, fStar_le hα (by omega)⟩

end

end Erdos65.LargeGirth
