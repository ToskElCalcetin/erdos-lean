import Mathlib

open Finset

namespace Erdos151.ClawFreeGraphs

def IsClawFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

def IsBigMaximalClique {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V => G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

def IsCliqueTransversal {V : Type} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s : Finset V, IsBigMaximalClique G s → ∃ v ∈ s, v ∈ T

noncomputable def cliqueTransversalNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k}

noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

section corte

variable {V : Type} [DecidableEq V]

def Linked (w : V → V → ℤ) (U : Finset V) : Prop :=
  ∀ A ⊆ U, A.Nonempty → A ≠ U → ∃ x ∈ A, ∃ y ∈ U \ A, 0 < w x y

theorem linked_insert {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) {U : Finset V}
    (h : Linked w U) {b c : V} (hb : b ∈ U) (hbc : 0 < w b c) : Linked w (insert c U) := by
  intro A hA hne hU
  by_cases hbA : b ∈ A
  · by_cases hcA : c ∈ A
    · obtain ⟨x, hx, y, hy, hxy⟩ := h (A ∩ U) inter_subset_right ⟨b, by simp [hbA, hb]⟩ (by
        intro e
        apply hU
        apply Subset.antisymm hA
        grind)
      exact ⟨x, by grind, y, by grind, hxy⟩
    · exact ⟨b, hbA, c, by grind, hbc⟩
  · by_cases hcA : c ∈ A
    · exact ⟨c, hcA, b, by grind, by rw [hw]; exact hbc⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := h A (by grind) hne (by grind)
      exact ⟨x, hx, y, by grind, hxy⟩

theorem linked_singleton (w : V → V → ℤ) (a : V) : Linked w {a} := by
  intro A hA hne hU
  exact absurd ((subset_singleton_iff.1 hA).resolve_left hne.ne_empty) hU

theorem linked_sdiff {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) {U C H : Finset V} {r q : V}
    (hU : Linked w U) (hr : r ∈ U) (hCU : C ⊆ U) (hrC : r ∉ C) (hHC : H ⊆ C) (hq : q ∈ C)
    (hqr : 0 < w q r) (hC : ∀ c ∈ U, c ≠ r → c ∉ C → ∀ b ∈ C, ¬ 0 < w b c)
    (h : H = C ∨ q ∉ H ∧ Linked w (C \ H)) : Linked w (U \ H) := by
  have key : ∀ A ⊆ U \ H, A.Nonempty → r ∉ A → ∃ x ∈ A, ∃ y ∈ (U \ H) \ A, 0 < w x y := by
    intro A hA hne hrA
    by_cases hAC : (A ∩ C).Nonempty
    · obtain ⟨z, hz⟩ := hAC
      have hzA := hA (mem_inter.1 hz).1
      rcases h with rfl | ⟨hqH, hL⟩
      · grind
      · by_cases e : A ∩ C = C \ H
        · exact ⟨q, (mem_inter.1 (e.symm.subset (mem_sdiff.2 ⟨hq, hqH⟩))).1, r, by grind, hqr⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := hL (A ∩ C) (by grind) ⟨z, hz⟩ e
          exact ⟨x, by grind, y, by grind, hxy⟩
    · rw [not_nonempty_iff_eq_empty] at hAC
      obtain ⟨x, hx, y, hy, hxy⟩ := hU A (by grind) hne (by grind)
      have hxC : x ∉ C := fun hc ↦ by
        have : x ∈ A ∩ C := mem_inter.2 ⟨hx, hc⟩
        simp [hAC] at this
      have hyC : y ∉ C := fun hc ↦ hC x (by grind) (by grind) hxC y hc (by rw [hw]; exact hxy)
      exact ⟨x, hx, y, by grind, hxy⟩
  intro A hA hne hAU
  by_cases hrA : r ∈ A
  · obtain ⟨x, hx, y, hy, hxy⟩ := key ((U \ H) \ A) sdiff_subset (by
      rw [sdiff_nonempty]
      exact fun h' ↦ hAU (Subset.antisymm hA h')) (by grind)
    exact ⟨y, by grind, x, hx, by rw [hw]; exact hxy⟩
  · exact key A hA hne hrA

theorem peel {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0) (n : ℕ) :
    ∀ (U : Finset V) (r : V), #U = n → r ∈ U → 2 ≤ #U → Linked w U →
      ∃ H ⊆ U, ∃ c ∈ H, 2 ≤ #H ∧ (∀ x ∈ H, x ≠ c → 0 < w c x) ∧
        (∀ x ∈ H, ∀ y ∈ H, x ≠ c → y ≠ c → ¬ 0 < w x y) ∧
        (H = U ∨ r ∉ H ∧ Linked w (U \ H)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U r hn hr h2 hL
  by_cases hE : ∃ x ∈ U, ∃ y ∈ U, x ≠ r ∧ y ≠ r ∧ 0 < w x y
  · obtain ⟨x, hx, y, hy, hxr, hyr, hxy⟩ := hE
    classical
    have hxy' : x ≠ y := by
      rintro rfl
      simp [h0] at hxy
    obtain ⟨C, hC, hmax⟩ := exists_max_image
      ((U.erase r).powerset.filter fun C ↦ x ∈ C ∧ y ∈ C ∧ Linked w C) card
      ⟨insert y {x}, by
        simp only [mem_filter, mem_powerset]
        refine ⟨by grind, by simp, by simp, linked_insert hw (linked_singleton w x) (by simp) hxy⟩⟩
    simp only [mem_filter, mem_powerset] at hC hmax
    obtain ⟨hCU, hxC, hyC, hCL⟩ := hC
    have hrC : r ∉ C := fun h ↦ by simpa using hCU h
    have hCU' : C ⊆ U := hCU.trans (erase_subset _ _)
    have hC' : ∀ c ∈ U, c ≠ r → c ∉ C → ∀ b ∈ C, ¬ 0 < w b c := by
      intro c hc hcr hcC b hb hbc
      have := hmax (insert c C) ⟨by grind, by grind, by grind, linked_insert hw hCL hb hbc⟩
      rw [card_insert_of_notMem hcC] at this
      omega
    obtain ⟨q, hq, z, hz, hqz⟩ := hL C hCU' ⟨x, hxC⟩ (fun h ↦ hrC (h ▸ hr))
    have hzr : z = r := by
      by_contra h
      exact hC' z (by grind) h (by grind) q hq hqz
    subst hzr
    obtain ⟨H, hHC, c, hc, hH2, hs, hi, hH⟩ := ih #C (by
      rw [← hn]
      exact card_lt_card ⟨hCU', fun h ↦ hrC (h hr)⟩) C q rfl hq
      (one_lt_card.2 ⟨x, hxC, y, hyC, hxy'⟩) hCL
    refine ⟨H, hHC.trans hCU', c, hc, hH2, hs, hi, Or.inr ⟨fun h ↦ hrC (hHC h), ?_⟩⟩
    exact linked_sdiff hw hL hr hCU' hrC hHC hq hqz hC' hH
  · push Not at hE
    refine ⟨U, Subset.rfl, r, hr, h2, ?_, ?_, Or.inl rfl⟩
    · intro x hx hxr
      obtain ⟨x', hx', y, hy, hxy⟩ := hL {x} (by simpa using hx) (by simp) (by
        intro h
        rw [← h] at h2
        simp at h2)
      rw [mem_singleton] at hx'
      subst hx'
      have : y = r := by
        by_contra h
        have := hE x' hx y (by grind) hxr h
        omega
      subst this
      rw [hw]
      exact hxy
    · intro x hx y hy hxr hyr
      have := hE x hx y hy hxr hyr
      omega

def form (w : V → V → ℤ) (U : Finset V) (s : V → ℤ) : ℤ :=
  ∑ x ∈ U, ∑ y ∈ U, w x y * (s x * s y)

def Signs (s : V → ℤ) : Prop := ∀ x, s x = 1 ∨ s x = -1

omit [DecidableEq V] in
theorem form_congr {w : V → V → ℤ} {U : Finset V} {s t : V → ℤ} (h : ∀ v ∈ U, s v = t v) :
    form w U s = form w U t :=
  sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ by rw [h x hx, h y hy]

theorem form_insert {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0)
    {U : Finset V} {x : V} (hx : x ∉ U) (s : V → ℤ) :
    form w (insert x U) s = form w U s + 2 * s x * ∑ v ∈ U, w x v * s v := by
  have e : ∑ y ∈ U, w y x * (s y * s x) = s x * ∑ v ∈ U, w x v * s v := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by rw [hw y x]; ring
  have e' : ∑ y ∈ U, w x y * (s x * s y) = s x * ∑ v ∈ U, w x v * s v := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  unfold form
  rw [sum_insert hx, sum_insert hx, h0, e']
  simp_rw [sum_insert hx]
  rw [sum_add_distrib, e]
  ring

theorem form_pair {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0)
    {U : Finset V} {x y : V} (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) (s : V → ℤ) (p q : ℤ) :
    form w (insert x (insert y U)) (Function.update (Function.update s x p) y q) =
      form w U s + 2 * p * ∑ v ∈ U, w x v * s v + 2 * q * ∑ v ∈ U, w y v * s v
        + 2 * w x y * p * q := by
  have e : ∀ v ∈ U, Function.update (Function.update s x p) y q v = s v := by
    intro v hv
    rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind)]
  have e' : ∀ z, ∑ v ∈ U, w z v * Function.update (Function.update s x p) y q v
      = ∑ v ∈ U, w z v * s v := fun z ↦ sum_congr rfl fun v hv ↦ by rw [e v hv]
  rw [form_insert hw h0 (by simp [hxy, hx]), form_insert hw h0 hy, form_congr e, sum_insert hy, e',
    e', Function.update_self, Function.update_of_ne hxy, Function.update_self]
  ring

theorem form_split {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) {U H : Finset V} (hH : H ⊆ U)
    (s : V → ℤ) : form w U s = form w (U \ H) s
      + 2 * ∑ x ∈ H, ∑ y ∈ U \ H, w x y * (s x * s y) + form w H s := by
  have e : ∑ x ∈ U \ H, ∑ y ∈ H, w x y * (s x * s y)
      = ∑ x ∈ H, ∑ y ∈ U \ H, w x y * (s x * s y) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [hw x y]; ring
  have f : ∀ x, ∑ y ∈ U, w x y * (s x * s y)
      = ∑ y ∈ U \ H, w x y * (s x * s y) + ∑ y ∈ H, w x y * (s x * s y) :=
    fun x ↦ (sum_sdiff hH).symm
  unfold form
  rw [← sum_sdiff hH, sum_congr rfl fun x _ ↦ f x, sum_congr rfl fun x _ ↦ f x,
    sum_add_distrib, sum_add_distrib, e]
  ring

theorem form_star {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0)
    (hn : ∀ x y, 0 ≤ w x y) {H : Finset V} {c : V} (hc : c ∈ H)
    (h1 : ∀ x ∈ H, x ≠ c → 0 < w c x)
    (h2 : ∀ x ∈ H, ∀ y ∈ H, x ≠ c → y ≠ c → ¬ 0 < w x y) :
    form w H (fun v ↦ if v = c then 1 else -1) ≤ -2 * (#H - 1) := by
  rw [← insert_erase hc, form_insert hw h0 (by simp), card_insert_of_notMem (by simp)]
  have e : form w (H.erase c) (fun v ↦ if v = c then 1 else -1) = 0 := by
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
    rw [mem_erase] at hx hy
    have := h2 x hx.2 y hy.2 hx.1 hy.1
    have := hn x y
    rw [show w x y = 0 by omega, zero_mul]
  have e' : ∑ v ∈ H.erase c, w c v * (if v = c then 1 else -1) ≤ ∑ v ∈ H.erase c, (-1 : ℤ) := by
    refine sum_le_sum fun v hv ↦ ?_
    rw [mem_erase] at hv
    have := h1 v hv.2 hv.1
    rw [ite_eq_right hv.1]
    omega
  rw [e, ite_eq_left rfl]
  simp only [sum_const, nsmul_eq_mul] at e'
  push_cast
  linarith

theorem star_gain {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0)
    (hn : ∀ x y, 0 ≤ w x y) {U H : Finset V} (hH : H ⊆ U) {c : V} (hc : c ∈ H)
    (h1 : ∀ x ∈ H, x ≠ c → 0 < w c x)
    (h2 : ∀ x ∈ H, ∀ y ∈ H, x ≠ c → y ≠ c → ¬ 0 < w x y)
    (hT : ∀ s, Signs s → 1 - (#U : ℤ) ≤ form w U s) (s : V → ℤ) (hs : Signs s) :
    1 - (#(U \ H) : ℤ) + (#H - 2) ≤ form w (U \ H) s := by
  have hcard : (#(U \ H) : ℤ) = #U - #H := by
    rw [card_sdiff_of_subset hH, Nat.cast_sub (card_le_card hH)]
  set t : ℤ → V → ℤ := fun e v ↦ if v ∈ H then e * (if v = c then 1 else -1) else s v with ht
  have hts : ∀ e : ℤ, e = 1 ∨ e = -1 → Signs (t e) := by
    intro e he x
    have := hs x
    simp only [ht]
    split_ifs <;> omega
  have a1 := hT _ (hts 1 (Or.inl rfl))
  have a2 := hT _ (hts (-1) (Or.inr rfl))
  rw [form_split hw hH] at a1 a2
  have b : ∀ e, form w (U \ H) (t e) = form w (U \ H) s := fun e ↦ form_congr fun v hv ↦ by
    simp only [ht]
    rw [ite_eq_right (mem_sdiff.1 hv).2]
  have b' : ∀ e : ℤ, e = 1 ∨ e = -1 →
      form w H (t e) = form w H (fun v ↦ if v = c then 1 else -1) := by
    intro e he
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    simp only [ht]
    rw [ite_eq_left hx, ite_eq_left hy]
    rcases he with rfl | rfl <;> ring
  have b'' : ∑ x ∈ H, ∑ y ∈ U \ H, w x y * (t (-1) x * t (-1) y)
      = - ∑ x ∈ H, ∑ y ∈ U \ H, w x y * (t 1 x * t 1 y) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y hy ↦ ?_
    simp only [ht]
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right (mem_sdiff.1 hy).2, ite_eq_right (mem_sdiff.1 hy).2]
    ring
  rw [b, b' _ (Or.inl rfl)] at a1
  rw [b, b' _ (Or.inr rfl), b''] at a2
  have := form_star hw h0 hn hc h1 h2
  linarith

theorem signs_update {s : V → ℤ} (hs : Signs s) {x : V} {p : ℤ} (hp : p = 1 ∨ p = -1) :
    Signs (Function.update s x p) := by
  intro v
  by_cases h : v = x
  · subst h
    simpa using hp
  · rw [Function.update_of_ne h]
    exact hs v

def Rigid (w : V → V → ℤ) (U : Finset V) : Prop :=
  (∀ r ∈ U, ∀ b ∈ U, ∃ s, Signs s ∧ s r = s b ∧ form w U s = 1 - #U ∧
    form w U (Function.update s r (-s r)) = 1 - #U) ∧
  (∀ x ∈ U, ∀ y ∈ U, w x y ≤ 1) ∧ ∃ t : ℤ, form w U (fun _ ↦ 1) = 3 * (#U - 1) + 8 * t

theorem rigid_step {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0)
    (hn : ∀ x y, 0 ≤ w x y) {U : Finset V} (hL : Linked w U) (h2 : 2 ≤ #U)
    (hT : ∀ s, Signs s → 1 - (#U : ℤ) ≤ form w U s)
    (ih : ∀ U' : Finset V, #U' < #U → Linked w U' →
      (∀ s, Signs s → 1 - (#U' : ℤ) ≤ form w U' s) → Rigid w U') (r : V) (hr : r ∈ U) :
    ∃ x y U', x ∉ U' ∧ y ∉ U' ∧ x ≠ y ∧ U = insert x (insert y U') ∧ r ∈ U' ∧ Rigid w U' ∧
      w x y = 1 ∧ ∀ s, Signs s → form w U' s = 1 - #U' →
        ∑ v ∈ U', w x v * s v = ∑ v ∈ U', w y v * s v ∧
        -1 ≤ ∑ v ∈ U', w x v * s v ∧ ∑ v ∈ U', w x v * s v ≤ 1 := by
  obtain ⟨H, hHU, c, hc, hH2, hs, hi, hH⟩ := peel hw h0 _ U r rfl hr h2 hL
  have gain := star_gain hw h0 hn hHU hc hs hi hT
  rcases hH with rfl | ⟨hrH, hL'⟩
  · have := gain (fun _ ↦ 1) fun _ ↦ Or.inl rfl
    simp [form] at this
    omega
  have hcard : #(U \ H) + #H = #U := card_sdiff_add_card_eq_card hHU
  have hR : Rigid w (U \ H) := by
    refine ih _ (by omega) hL' fun s hs' ↦ ?_
    have := gain s hs'
    omega
  have hrU : r ∈ U \ H := mem_sdiff.2 ⟨hr, hrH⟩
  obtain ⟨s₀, hs₀, -, hs₀', -⟩ := hR.1 r hrU r hrU
  have hH2' : #H = 2 := by
    have := gain s₀ hs₀
    omega
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hH2'
  have hwxy : 1 ≤ w x y := by
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hs y (by simp) hxy.symm
    · rw [hw]
      exact hs x (by simp) hxy
  have hU : U = insert x (insert y (U \ {x, y})) := by
    ext v
    have := @hHU v
    simp only [mem_insert, mem_singleton, mem_sdiff] at this ⊢
    tauto
  have hxU : x ∉ U \ {x, y} := by simp
  have hyU : y ∉ U \ {x, y} := by simp
  have key : ∀ s, Signs s → form w (U \ {x, y}) s = 1 - #(U \ {x, y}) →
      ∀ p q : ℤ, (p = 1 ∨ p = -1) → (q = 1 ∨ q = -1) →
      -2 ≤ 2 * p * ∑ v ∈ U \ {x, y}, w x v * s v + 2 * q * ∑ v ∈ U \ {x, y}, w y v * s v
        + 2 * w x y * p * q := by
    intro s hs hf p q hp hq
    have := hT _ (signs_update (x := y) (signs_update (x := x) hs hp) hq)
    have e := form_pair hw h0 hxU hyU hxy s p q
    rw [← hU] at e
    rw [e, hf] at this
    omega
  refine ⟨x, y, U \ {x, y}, hxU, hyU, hxy, hU, hrU, hR, ?_, ?_⟩
  · have a := key s₀ hs₀ hs₀' 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have b := key s₀ hs₀ hs₀' (-1) 1 (Or.inr rfl) (Or.inl rfl)
    omega
  · intro s hs hf
    have a := key s hs hf 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have b := key s hs hf (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have c := key s hs hf 1 1 (Or.inl rfl) (Or.inl rfl)
    have d := key s hs hf (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem sum_flip {w : V → V → ℤ} {U : Finset V} {u : V} (hu : u ∈ U) (z : V) (s : V → ℤ) :
    ∑ v ∈ U, w z v * Function.update s u (-s u) v = ∑ v ∈ U, w z v * s v - 2 * w z u * s u := by
  rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hu, Function.update_self,
    sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (ne_of_mem_erase hv)]]
  ring

theorem rigid {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x) (h0 : ∀ x, w x x = 0)
    (hn : ∀ x y, 0 ≤ w x y) (n : ℕ) : ∀ U : Finset V, #U = n → Linked w U →
      (∀ s, Signs s → 1 - (#U : ℤ) ≤ form w U s) → Rigid w U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUn hL hT
  have hne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := hT (fun _ ↦ 1) fun _ ↦ Or.inl rfl
    simp [form] at this
  by_cases h1 : #U = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    refine ⟨?_, ?_, 0, by simp [form, h0]⟩
    · intro r hr b hb
      rw [mem_singleton] at hr hb
      subst hr hb
      exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, rfl, by simp [form, h0], by simp [form, h0]⟩
    · intro x hx y hy
      rw [mem_singleton] at hx hy
      subst hx hy
      simp [h0]
  have h2 : 2 ≤ #U := by
    have := hne.card_pos
    omega
  have step := rigid_step hw h0 hn hL h2 hT fun U' h ↦ ih _ (hUn ▸ h) U' rfl
  refine ⟨?_, ?_⟩
  · intro r hr b hb
    obtain ⟨x, y, U', hx, hy, hxy, hU, hrU, hR, hw1, hA⟩ := step r hr
    have hcard : (#U : ℤ) = #U' + 2 := by
      rw [hU, card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem hy]
      push_cast
      ring
    have build : ∀ s, Signs s → form w U' s = 1 - #U' →
        form w U' (Function.update s r (-s r)) = 1 - #U' → ∀ p : ℤ, (p = 1 ∨ p = -1) →
        s r = Function.update (Function.update s x p) y (-p) b →
        ∃ s, Signs s ∧ s r = s b ∧ form w U s = 1 - #U ∧
          form w U (Function.update s r (-s r)) = 1 - #U := by
      intro s hs hf hf' p hp hb'
      have hpq : -p = 1 ∨ -p = -1 := by omega
      have hpp : p * -p = -1 := by rcases hp with rfl | rfl <;> norm_num
      have hrx : r ≠ x := fun h ↦ hx (h ▸ hrU)
      have hry : r ≠ y := fun h ↦ hy (h ▸ hrU)
      have good : ∀ s', Signs s' → form w U' s' = 1 - #U' →
          form w U (Function.update (Function.update s' x p) y (-p)) = 1 - #U := by
        intro s' hs' hf
        have e := form_pair hw h0 hx hy hxy s' p (-p)
        rw [← hU, (hA s' hs' hf).1, hf, hw1] at e
        rw [e, hcard]
        linear_combination 2 * hpp
      refine ⟨Function.update (Function.update s x p) y (-p),
        signs_update (signs_update hs hp) hpq, ?_, good s hs hf, ?_⟩
      · rw [← hb', Function.update_of_ne hry, Function.update_of_ne hrx]
      · rw [Function.update_of_ne hry, Function.update_of_ne hrx, Function.update_comm hry.symm,
          Function.update_comm hrx.symm]
        refine good _ (signs_update hs ?_) hf'
        have := hs r
        omega
    rw [hU, mem_insert, mem_insert] at hb
    rcases hb with rfl | rfl | hb
    · obtain ⟨s, hs, -, hf, hf'⟩ := hR.1 r hrU r hrU
      refine build s hs hf hf' (s r) (hs r) ?_
      rw [Function.update_of_ne hxy, Function.update_self]
    · obtain ⟨s, hs, -, hf, hf'⟩ := hR.1 r hrU r hrU
      refine build s hs hf hf' (-s r) (by have := hs r; omega) ?_
      rw [Function.update_self, neg_neg]
    · obtain ⟨s, hs, he, hf, hf'⟩ := hR.1 r hrU b hb
      refine build s hs hf hf' 1 (Or.inl rfl) ?_
      rw [Function.update_of_ne (by rintro rfl; exact hy hb),
        Function.update_of_ne (by rintro rfl; exact hx hb),
        he]
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨x, y, U', hx, hy, hxy, hU, hrU, hR, hw1, hA⟩ := step r hr
    have flip : ∀ u ∈ U', ∃ s, Signs s ∧
        (-1 ≤ ∑ v ∈ U', w x v * s v ∧ ∑ v ∈ U', w x v * s v ≤ 1) ∧
        -1 ≤ ∑ v ∈ U', w x v * s v - 2 * w x u * s u ∧
        ∑ v ∈ U', w x v * s v - 2 * w x u * s u ≤ 1 ∧ w x u = w y u := by
      intro u hu
      obtain ⟨s, hs, -, hf, hf'⟩ := hR.1 u hu u hu
      have a := hA s hs hf
      have b := hA _ (signs_update hs (by have := hs u; omega)) hf'
      rw [sum_flip hu, sum_flip hu] at b
      refine ⟨s, hs, a.2, b.2.1, b.2.2, ?_⟩
      have e := b.1
      rw [a.1] at e
      rcases hs u with h | h <;> rw [h] at e <;> omega
    have small : ∀ u ∈ U', w x u ≤ 1 := by
      intro u hu
      obtain ⟨s, hs, a, b, c, -⟩ := flip u hu
      rcases hs u with h | h <;> rw [h] at b c <;> omega
    have twin : ∀ u ∈ U', w x u = w y u := fun u hu ↦ (flip u hu).choose_spec.2.2.2.2
    refine ⟨?_, ?_⟩
    · have hx' : ∀ v ∈ U, w x v ≤ 1 := by
        intro v hv
        rw [hU, mem_insert, mem_insert] at hv
        rcases hv with rfl | rfl | hv
        · simp [h0]
        · exact hw1.le
        · exact small v hv
      have hy' : ∀ v ∈ U, w y v ≤ 1 := by
        intro v hv
        rw [hU, mem_insert, mem_insert] at hv
        rcases hv with rfl | rfl | hv
        · rw [hw]
          exact hw1.le
        · simp [h0]
        · rw [← twin v hv]
          exact small v hv
      intro a ha b hb
      have ha' := ha
      have hb' := hb
      rw [hU, mem_insert, mem_insert] at ha' hb'
      rcases ha' with rfl | rfl | ha'
      · exact hx' b hb
      · exact hy' b hb
      rcases hb' with rfl | rfl | hb'
      · rw [hw]
        exact hx' a ha
      · rw [hw]
        exact hy' a ha
      · exact hR.2.1 a ha' b hb'
    · obtain ⟨t, ht⟩ := hR.2.2
      obtain ⟨u, hu, hxu⟩ : ∃ u ∈ U', w x u = 1 := by
        obtain ⟨z, hz, u, hu, hzu⟩ := hL {x, y} (by rw [hU]; grind) (by simp) (by
          intro h
          rw [← h] at hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hx hrU
          · exact hy hrU)
        have hu' : u ∈ U' := by
          rw [hU] at hu
          simp only [mem_insert, mem_singleton, mem_sdiff] at hu
          tauto
        refine ⟨u, hu', ?_⟩
        have := small u hu'
        have := twin u hu'
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> omega
      obtain ⟨s, hs, a, b, c, -⟩ := flip u hu
      have odd : ∃ m : ℤ, ∑ v ∈ U', w x v * 1 = 2 * m + 1 := by
        have ev : ∃ m : ℤ, ∑ v ∈ U', w x v * 1 - ∑ v ∈ U', w x v * s v = 2 * m := by
          refine ⟨∑ v ∈ U', if s v = 1 then 0 else w x v, ?_⟩
          rw [← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun v _ ↦ ?_
          rcases hs v with h | h <;> rw [h] <;> norm_num
          ring
        obtain ⟨m, hm⟩ := ev
        rw [hxu] at b c
        rcases hs u with h | h <;> rw [h] at b c
        · exact ⟨m, by omega⟩
        · exact ⟨m - 1, by omega⟩
      obtain ⟨m, hm⟩ := odd
      refine ⟨t + m, ?_⟩
      have hm' : ∑ v ∈ U', w y v * 1 = 2 * m + 1 := by
        rw [← hm]
        exact sum_congr rfl fun v hv ↦ by rw [twin v hv]
      rw [hU, form_insert hw h0 (by simp [hxy, hx]), form_insert hw h0 hy, sum_insert hy, ht, hm,
        hm', card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem hy, hw1]
      push_cast
      ring

end corte

section grafo

open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

noncomputable def pairs (G : SimpleGraph V) (x y : V) : ℤ :=
  if x = y then 0 else #{v | G.Adj v x ∧ G.Adj v y}

theorem pairs_symm (x y : V) : pairs G x y = pairs G y x := by
  unfold pairs
  simp only [eq_comm (a := x), and_comm (a := G.Adj _ x)]

theorem pairs_self (x : V) : pairs G x x = 0 := by simp [pairs]

theorem pairs_nonneg (x y : V) : 0 ≤ pairs G x y := by
  unfold pairs
  split_ifs <;> positivity

theorem pairs_pos {x y v : V} (hxy : x ≠ y) (hx : G.Adj v x) (hy : G.Adj v y) :
    0 < pairs G x y := by
  rw [pairs, ite_eq_right hxy]
  exact_mod_cast card_pos.2 ⟨v, by simp [hx, hy]⟩

theorem pairs_unique {x y v v' : V} (h : pairs G x y ≤ 1) (hxy : x ≠ y) (hx : G.Adj v x)
    (hy : G.Adj v y) (hx' : G.Adj v' x) (hy' : G.Adj v' y) : v = v' := by
  rw [pairs, ite_eq_right hxy] at h
  have h' : #{v | G.Adj v x ∧ G.Adj v y} ≤ 1 := by exact_mod_cast h
  exact card_le_one.1 h' v (by simp [hx, hy]) v' (by simp [hx', hy'])

theorem exists_base (hc : IsClawFree G)
    (hG : ∀ A : Finset V, A.Nonempty → A ≠ univ → ∃ x ∈ A, ∃ y ∉ A, G.Adj x y) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ (∀ v ∉ I, ∃ x ∈ I, G.Adj v x) ∧
      Linked (pairs G) I := by
  obtain ⟨I₀, hI₀, hmax₀⟩ := exists_max_image
    (univ.filter fun I : Finset V ↦ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hI₀ hmax₀
  have dom : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → #I = #I₀ →
      ∀ v ∉ I, ∃ x ∈ I, G.Adj v x := by
    intro I hI hcard v hv
    by_contra! h
    have := hmax₀ (insert v I) (by
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.irrefl hxy
      · exact h y hy hxy
      · exact h x hx hxy.symm
      · exact hI x hx y hy hxy)
    rw [card_insert_of_notMem hv] at this
    omega
  obtain ⟨⟨I, B⟩, hIB, hmax⟩ := exists_max_image
    (univ.filter fun p : Finset V × Finset V ↦ (∀ x ∈ p.1, ∀ y ∈ p.1, ¬ G.Adj x y) ∧
      #p.1 = #I₀ ∧ p.2 ⊆ p.1 ∧ Linked (pairs G) p.2) (fun p ↦ #p.2) ⟨(I₀, ∅), by
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨hI₀, empty_subset _, ?_⟩
        intro A hA hne
        exact absurd (subset_empty.1 hA) hne.ne_empty⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hIB hmax
  obtain ⟨hI, hcard, hBI, hB⟩ := hIB
  have hd := dom I hI hcard
  by_cases hBeq : B = I
  · exact ⟨I, hI, hd, hBeq ▸ hB⟩
  exfalso
  have grow : ∀ I' c, (∀ x ∈ I', ∀ y ∈ I', ¬ G.Adj x y) → #I' = #I₀ → c ∉ B → insert c B ⊆ I' →
      ¬ Linked (pairs G) (insert c B) := by
    intro I' c h1 h2 h3 h4 h5
    have := hmax I' (insert c B) ⟨h1, h2, h4, h5⟩
    rw [card_insert_of_notMem h3] at this
    omega
  obtain ⟨i, hi, hiB⟩ : ∃ i ∈ I, i ∉ B := by
    by_contra! h
    exact hBeq (Subset.antisymm hBI h)
  have hBne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact grow I i hI hcard hiB (by simpa using hi) (by simpa using linked_singleton _ i)
  have star : ∀ v, ∀ b ∈ B, ∀ c ∈ I, c ∉ B → G.Adj v b → ¬ G.Adj v c := by
    intro v b hb c hcI hcB hvb hvc
    exact grow I c hI hcard hcB (insert_subset hcI hBI)
      (linked_insert pairs_symm hB hb (pairs_pos (fun h ↦ hcB (h ▸ hb)) hvb hvc))
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨w, hw, u, hu, hwu⟩ := hG (univ.filter fun v ↦ v ∈ B ∨ v ∉ I ∧ ∃ b ∈ B, G.Adj v b)
    ⟨b₀, by simp [hb₀]⟩ (by
      intro h
      have := mem_univ i
      rw [← h] at this
      simp [hi, hiB] at this)
  simp only [mem_filter, mem_univ, true_and, not_or, not_and, not_exists] at hw hu
  obtain ⟨huB, hu'⟩ := hu
  have hwB : w ∉ B := by
    intro h
    exact hu' (fun h' ↦ hI w (hBI h) u h' hwu) w h hwu.symm
  obtain ⟨hwI, b, hb, hwb⟩ := hw.resolve_left hwB
  have huI : u ∉ I := fun h ↦ star w b hb u h huB hwb hwu
  obtain ⟨a, ha, hua⟩ := hd u huI
  have haB : a ∉ B := fun h ↦ hu' huI a h hua
  have huniq : ∀ x ∈ I, G.Adj u x → x = a := by
    intro x hx hux
    by_contra hxa
    have hxB : x ∉ B := fun h ↦ hu' huI x h hux
    rcases hc u a x w hua hux hwu.symm (Ne.symm hxa) (fun h ↦ hwI (h ▸ ha))
      (fun h ↦ hwI (h ▸ hx)) with h | h | h
    · exact hI a ha x hx h
    · exact star w b hb a ha haB hwb h.symm
    · exact star w b hb x hx hxB hwb h.symm
  refine grow (insert u (I.erase a)) u ?_ ?_ huB ?_ ?_
  · intro x hx y hy hxy
    simp only [mem_insert, mem_erase] at hx hy
    rcases hx with rfl | ⟨hxa, hx⟩ <;> rcases hy with rfl | ⟨hya, hy⟩
    · exact G.irrefl hxy
    · exact hya (huniq y hy hxy)
    · exact hxa (huniq x hx hxy.symm)
    · exact hI x hx y hy hxy
  · rw [card_insert_of_notMem (by simp [huI]), card_erase_add_one ha, hcard]
  · refine insert_subset_insert _ fun x hx ↦ mem_erase.2 ⟨fun h ↦ haB (h ▸ hx), hBI hx⟩
  · exact linked_insert pairs_symm hB hb (pairs_pos (fun h ↦ huB (h ▸ hb)) hwb hwu)

theorem pairs_sum (I : Finset V) (f : V → V → ℤ) (hf : ∀ x, f x x = 0) :
    ∑ x ∈ I, ∑ y ∈ I, pairs G x y * f x y =
      ∑ v, ∑ x ∈ I.filter (G.Adj v), ∑ y ∈ I.filter (G.Adj v), f x y := by
  have e : ∀ x y, pairs G x y * f x y =
      ∑ v, if G.Adj v x then (if G.Adj v y then f x y else 0) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [hf]
    · rw [pairs, ite_eq_right hxy, card_filter]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y <;> simp [h1, h2]
  simp_rw [e]
  rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_filter]
  split_ifs <;> simp

noncomputable def Cut (G : SimpleGraph V) (I : Finset V) (s : V → ℤ) : Finset V :=
  univ.filter fun v ↦ ∃ x ∈ I, ∃ y ∈ I, G.Adj v x ∧ G.Adj v y ∧ s x ≠ s y

theorem mem_Cut {I : Finset V} {s : V → ℤ} {v : V} :
    v ∈ Cut G I s ↔ ∃ x ∈ I, ∃ y ∈ I, G.Adj v x ∧ G.Adj v y ∧ s x ≠ s y := by simp [Cut]

theorem label_le_two (hc : IsClawFree G) {I : Finset V} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (v : V) : #(I.filter (G.Adj v)) ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 h
  rw [mem_filter] at hx hy hz
  rcases hc v x y z hx.2 hy.2 hz.2 hxy hxz hyz with h | h | h
  · exact hI _ hx.1 _ hy.1 h
  · exact hI _ hx.1 _ hz.1 h
  · exact hI _ hy.1 _ hz.1 h

theorem form_Cut (hc : IsClawFree G) {I : Finset V} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {s : V → ℤ} (hs : Signs s) :
    form (pairs G) I (fun _ ↦ 1) - form (pairs G) I s = 4 * #(Cut G I s) := by
  have e : form (pairs G) I (fun _ ↦ 1) - form (pairs G) I s =
      ∑ x ∈ I, ∑ y ∈ I, pairs G x y * (1 - s x * s y) := by
    unfold form
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ ↦ by ring
  rw [e, pairs_sum I (fun x y ↦ 1 - s x * s y)
    (fun x ↦ by rcases hs x with h | h <;> rw [h] <;> norm_num), Cut, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have hm : (∃ x ∈ I, ∃ y ∈ I, G.Adj v x ∧ G.Adj v y ∧ s x ≠ s y) ↔
      ∃ x ∈ I.filter (G.Adj v), ∃ y ∈ I.filter (G.Adj v), s x ≠ s y := by
    simp only [mem_filter]
    exact ⟨fun ⟨x, hx, y, hy, h1, h2, h⟩ ↦ ⟨x, ⟨hx, h1⟩, y, ⟨hy, h2⟩, h⟩,
      fun ⟨x, ⟨hx, h1⟩, y, ⟨hy, h2⟩, h⟩ ↦ ⟨x, hx, y, hy, h1, h2, h⟩⟩
  simp only [hm]
  have h2 := label_le_two hc hI v
  generalize I.filter (G.Adj v) = N at h2
  obtain h | h | h : #N = 0 ∨ #N = 1 ∨ #N = 2 := by omega
  · rw [card_eq_zero] at h
    subst h
    simp
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h
    rcases hs x with h | h <;> simp [h]
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h
    rw [sum_pair hxy, sum_pair hxy, sum_pair hxy]
    rcases hs x with h | h <;> rcases hs y with h' | h' <;> simp [h, h']

theorem form_one (hc : IsClawFree G) {I : Finset V} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    form (pairs G) I (fun _ ↦ 1) = 2 * #{v | #(I.filter (G.Adj v)) = 2} := by
  have e : form (pairs G) I (fun _ ↦ 1) =
      ∑ x ∈ I, ∑ y ∈ I, pairs G x y * (if x = y then 0 else 1) := by
    unfold form
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases h : x = y
    · subst h
      simp [pairs_self]
    · simp [h]
  rw [e, pairs_sum I (fun x y ↦ if x = y then 0 else 1) (by simp), card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have h2 := label_le_two hc hI v
  generalize I.filter (G.Adj v) = N at h2
  obtain h | h | h : #N = 0 ∨ #N = 1 ∨ #N = 2 := by omega
  · rw [card_eq_zero] at h
    subst h
    simp
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h
    simp
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h
    rw [sum_pair hxy, sum_pair hxy, sum_pair hxy]
    simp [hxy, hxy.symm]

theorem card_parts (hc : IsClawFree G) {I : Finset V} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hd : ∀ v ∉ I, ∃ x ∈ I, G.Adj v x) :
    Fintype.card V = #I + #{v | #(I.filter (G.Adj v)) = 1} + #{v | #(I.filter (G.Adj v)) = 2} := by
  have e : #I = #(univ.filter fun v ↦ v ∈ I) := by simp
  rw [e, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ I
  · have : I.filter (G.Adj v) = ∅ := filter_eq_empty_iff.2 fun x hx ↦ hI v hv x hx
    simp [hv, this]
  · obtain ⟨x, hx, hvx⟩ := hd v hv
    have h1 : 0 < #(I.filter (G.Adj v)) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hvx⟩⟩
    have h2 := label_le_two hc hI v
    obtain h | h : #(I.filter (G.Adj v)) = 1 ∨ #(I.filter (G.Adj v)) = 2 := by omega
    · simp [hv, h]
    · simp [hv, h]

end grafo

section mitad

open scoped Classical

variable {V : Type} {G : SimpleGraph V} {l : V → V} {s : V → ℤ} {a : V}

def Half (G : SimpleGraph V) (l : V → V) (s : V → ℤ) (T : Finset V) : Prop :=
  (∀ u ∈ T, ∀ w ∈ T, G.Adj u w → l u ≠ l w → s (l u) = s (l w)) ∧
  ∀ K ⊆ T, G.IsClique (K : Set V) → (∃ u ∈ K, ∃ w ∈ K, l u ≠ l w) →
    ∃ v ∉ K, ∀ x ∈ K, G.Adj v x

theorem half_of_same {T : Finset V} (h : ∀ u ∈ T, ∀ w ∈ T, l u = l w) : Half G l s T :=
  ⟨fun u hu w hw _ h' ↦ absurd (h u hu w hw) h',
    fun _ hK _ ⟨u, hu, w, hw, h'⟩ ↦ absurd (h u (hK hu) w (hK hw)) h'⟩

theorem half_pick {C T₁ T₂ : Finset V} (h1 : T₁ ⊆ C) (h2 : T₂ ⊆ C) (hcard : #T₁ + #T₂ = #C)
    (H1 : Half G l s T₁) (H2 : Half G l s T₂) (ha : (∀ t ∈ T₁, l t ≠ a) ∨ ∀ t ∈ T₂, l t ≠ a) :
    ∃ T ⊆ C, Half G l s T ∧ (#C < 2 * #T ∨ #C = 2 * #T ∧ ∀ t ∈ T, l t ≠ a) := by
  rcases lt_trichotomy (#T₁) (#T₂) with h | h | h
  · exact ⟨T₂, h2, H2, Or.inl (by omega)⟩
  · rcases ha with ha | ha
    · exact ⟨T₁, h1, H1, Or.inr ⟨by omega, ha⟩⟩
    · exact ⟨T₂, h2, H2, Or.inr ⟨by omega, ha⟩⟩
  · exact ⟨T₁, h1, H1, Or.inl (by omega)⟩

def Cross (G : SimpleGraph V) (l : V → V) (P : Finset V) : SimpleGraph V where
  Adj u w := u ∈ P ∧ w ∈ P ∧ G.Adj u w ∧ l u ≠ l w
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.2 rfl⟩

def Tame (G : SimpleGraph V) (l : V → V) (P : Finset V) : Prop :=
  ∀ u ∈ P, ∀ x ∈ P, ∀ y ∈ P, G.Adj u x → G.Adj u y → x ≠ y → l x ≠ l u → l y ≠ l u → G.Adj x y

theorem near_step {P : Finset V} (hd : Tame G l P) {t₁ t₂ t₃ b c : V} (h1 : t₁ ∈ P) (h2 : t₂ ∈ P)
    (h3 : t₃ ∈ P) (hb : b ∈ P) (hc : c ∈ P) (h12 : l t₁ ≠ l t₂) (h13 : l t₁ ≠ l t₃)
    (h23 : l t₂ ≠ l t₃) (a13 : G.Adj t₁ t₃) (a23 : G.Adj t₂ t₃) (hbc : G.Adj b c)
    (hl : l b ≠ l c) (n1 : b = t₁ ∨ G.Adj b t₁) (n2 : b = t₂ ∨ G.Adj b t₂)
    (n3 : b = t₃ ∨ G.Adj b t₃) : c = t₃ ∨ G.Adj c t₃ := by
  by_contra! hcon
  obtain ⟨hne, hna⟩ := hcon
  by_cases e : l b = l t₃
  · by_cases e1 : l c = l t₁
    · have e2 : l c ≠ l t₂ := fun h ↦ h12 (e1.symm.trans h)
      have b2 : G.Adj b t₂ := n2.resolve_left (by rintro rfl; exact h23 e)
      have c2 : G.Adj c t₂ := hd b hb c hc t₂ h2 hbc b2 (by rintro rfl; exact e2 rfl) hl.symm
        (fun h ↦ h23 (h.trans e))
      exact hna (hd t₂ h2 c hc t₃ h3 c2.symm a23 hne e2 h23.symm)
    · have b1 : G.Adj b t₁ := n1.resolve_left (by rintro rfl; exact h13 e)
      have c1 : G.Adj c t₁ := hd b hb c hc t₁ h1 hbc b1 (by rintro rfl; exact e1 rfl) hl.symm
        (fun h ↦ h13 (h.trans e))
      exact hna (hd t₁ h1 c hc t₃ h3 c1.symm a13 hne e1 h13.symm)
  · rcases n3 with rfl | n3
    · exact hna hbc.symm
    · exact hna (hd b hb c hc t₃ h3 hbc n3 hne hl.symm (Ne.symm e))

theorem half_component {P : Finset V} (hd : Tame G l P) (hs : Signs s) (a : V) {c₀ : V}
    (h0 : c₀ ∈ P) : ∃ T ⊆ P.filter (fun v ↦ (Cross G l P).Reachable c₀ v), Half G l s T ∧
      (#(P.filter fun v ↦ (Cross G l P).Reachable c₀ v) < 2 * #T ∨
        #(P.filter fun v ↦ (Cross G l P).Reachable c₀ v) = 2 * #T ∧ ∀ t ∈ T, l t ≠ a) := by
  set X := Cross G l P with hX
  set C := P.filter fun v ↦ X.Reachable c₀ v with hC
  have memC : ∀ {v}, v ∈ C ↔ v ∈ P ∧ X.Reachable c₀ v := by simp [hC]
  have closed : ∀ u ∈ C, ∀ w, X.Adj u w → w ∈ C := fun u hu w huw ↦
    memC.2 ⟨huw.2.1, (memC.1 hu).2.trans huw.reachable⟩
  by_cases hA : ∃ u ∈ C, ∃ x y, X.Adj u x ∧ X.Adj u y ∧ l x ≠ l y
  · obtain ⟨u, hu, x, y, hux, huy, hxy⟩ := hA
    have hx := closed u hu x hux
    have hy := closed u hu y huy
    obtain ⟨huP, hxP, aux, lux⟩ := hux
    obtain ⟨-, hyP, auy, luy⟩ := huy
    have axy : G.Adj x y :=
      hd u huP x hxP y hyP aux auy (by rintro rfl; exact hxy rfl) lux.symm luy.symm
    have near : ∀ v, X.Reachable u v →
        (v = u ∨ G.Adj v u) ∧ (v = x ∨ G.Adj v x) ∧ (v = y ∨ G.Adj v y) := by
      intro v hv
      rw [SimpleGraph.reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact ⟨Or.inl rfl, Or.inr aux, Or.inr auy⟩
      | tail _ hbc ih =>
        obtain ⟨n1, n2, n3⟩ := ih
        obtain ⟨hb, hc, abc, lbc⟩ := hbc
        exact ⟨near_step hd hxP hyP huP hb hc hxy lux.symm luy.symm aux.symm auy.symm abc lbc
            n2 n3 n1,
          near_step hd huP hyP hxP hb hc luy lux hxy.symm aux axy.symm abc lbc n1 n3 n2,
          near_step hd huP hxP hyP hb hc lux luy hxy auy axy abc lbc n1 n2 n3⟩
    have clique : ∀ v ∈ C, ∀ w ∈ C, v ≠ w → G.Adj v w := by
      intro v hv w hw hvw
      obtain ⟨v1, v2, v3⟩ := near v ((memC.1 hu).2.symm.trans (memC.1 hv).2)
      obtain ⟨w1, w2, w3⟩ := near w ((memC.1 hu).2.symm.trans (memC.1 hw).2)
      obtain ⟨t, ht, tv, tw, avt, awt⟩ : ∃ t ∈ P, l t ≠ l v ∧ l t ≠ l w ∧
          (v = t ∨ G.Adj v t) ∧ (w = t ∨ G.Adj w t) := by
        by_cases e1 : l u ≠ l v ∧ l u ≠ l w
        · exact ⟨u, huP, e1.1, e1.2, v1, w1⟩
        by_cases e2 : l x ≠ l v ∧ l x ≠ l w
        · exact ⟨x, hxP, e2.1, e2.2, v2, w2⟩
        exact ⟨y, hyP, by grind, by grind, v3, w3⟩
      have avt' : G.Adj v t := avt.resolve_left (by rintro rfl; exact tv rfl)
      have awt' : G.Adj w t := awt.resolve_left (by rintro rfl; exact tw rfl)
      exact hd t ht v (memC.1 hv).1 w (memC.1 hw).1 avt'.symm awt'.symm hvw tv.symm tw.symm
    have hC3 : 2 < #C := two_lt_card.2 ⟨u, hu, x, hx, y, hy, aux.ne, auy.ne, axy.ne⟩
    by_cases both : (∃ v ∈ C, s (l v) = s a) ∧ ∃ v ∈ C, ¬ s (l v) = s a
    · obtain ⟨⟨v₁, hv₁, e₁⟩, v₂, hv₂, e₂⟩ := both
      refine half_pick (filter_subset (fun v ↦ s (l v) = s a) C) (filter_subset (fun v ↦ ¬ s (l v) = s a) C)
        (card_filter_add_card_filter_not _) ⟨?_, ?_⟩ ⟨?_, ?_⟩
        (Or.inr fun t ht h ↦ (mem_filter.1 ht).2 (by rw [h]))
      · intro p hp q hq _ _
        rw [(mem_filter.1 hp).2, (mem_filter.1 hq).2]
      · intro K hK _ _
        have hn : v₂ ∉ K := fun h ↦ e₂ (mem_filter.1 (hK h)).2
        exact ⟨v₂, hn, fun z hz ↦ clique v₂ hv₂ z (mem_filter.1 (hK hz)).1
          (by rintro rfl; exact hn hz)⟩
      · intro p hp q hq _ _
        have h1 := (mem_filter.1 hp).2
        have h2 := (mem_filter.1 hq).2
        have := hs (l p)
        have := hs (l q)
        have := hs a
        omega
      · intro K hK _ _
        have hn : v₁ ∉ K := fun h ↦ (mem_filter.1 (hK h)).2 e₁
        exact ⟨v₁, hn, fun z hz ↦ clique v₁ hv₁ z (mem_filter.1 (hK hz)).1
          (by rintro rfl; exact hn hz)⟩
    · have all : ∀ v ∈ C, ∀ w ∈ C, s (l v) = s (l w) := by
        intro v hv w hw
        by_contra hvw
        have := hs (l v)
        have := hs (l w)
        have := hs a
        by_cases h : s (l v) = s a
        · exact both ⟨⟨v, hv, h⟩, w, hw, fun h' ↦ hvw (h.trans h'.symm)⟩
        · exact both ⟨⟨w, hw, by omega⟩, v, hv, h⟩
      refine ⟨C.erase u, erase_subset _ _, ⟨?_, ?_⟩, Or.inl ?_⟩
      · intro p hp q hq _ _
        exact all p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
      · intro K hK _ _
        have hn : u ∉ K := fun h ↦ notMem_erase u C (hK h)
        exact ⟨u, hn, fun z hz ↦ clique u hu z (mem_of_mem_erase (hK hz))
          (by rintro rfl; exact hn hz)⟩
      · rw [card_erase_of_mem hu]
        omega
  · push Not at hA
    have hc₀ : c₀ ∈ C := memC.2 ⟨h0, SimpleGraph.Reachable.refl _⟩
    refine half_pick (filter_subset (fun v ↦ l v = l c₀) C) (filter_subset (fun v ↦ ¬ l v = l c₀) C)
      (card_filter_add_card_filter_not _)
      (half_of_same fun p hp q hq ↦ (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
      (half_of_same ?_) ?_
    · by_cases hc : ∃ c₁, X.Adj c₀ c₁
      · obtain ⟨c₁, hc₁⟩ := hc
        have inv : ∀ v, X.Reachable c₀ v → (l v = l c₀ ∧ ∀ z, X.Adj v z → l z = l c₁) ∨
            (l v = l c₁ ∧ ∀ z, X.Adj v z → l z = l c₀) := by
          intro v hv
          rw [SimpleGraph.reachable_iff_reflTransGen] at hv
          induction hv with
          | refl => exact Or.inl ⟨rfl, fun z hz ↦ hA c₀ hc₀ z c₁ hz hc₁⟩
          | @tail b c hab hbc ih =>
            have hcC : c ∈ C := memC.2 ⟨hbc.2.1,
              ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hab).trans hbc.reachable⟩
            rcases ih with ⟨e, f⟩ | ⟨e, f⟩
            · exact Or.inr ⟨f c hbc, fun z hz ↦ (hA c hcC z b hz hbc.symm).trans e⟩
            · exact Or.inl ⟨f c hbc, fun z hz ↦ (hA c hcC z b hz hbc.symm).trans e⟩
        have h2 : ∀ p ∈ C.filter fun v ↦ ¬ l v = l c₀, l p = l c₁ := by
          intro p hp
          rw [mem_filter] at hp
          rcases inv p (memC.1 hp.1).2 with h | h
          · exact absurd h.1 hp.2
          · exact h.1
        intro p hp q hq
        rw [h2 p hp, h2 q hq]
      · intro p hp
        exfalso
        rw [mem_filter] at hp
        have := (memC.1 hp.1).2
        rw [SimpleGraph.reachable_iff_reflTransGen] at this
        rcases this.cases_head with h | ⟨c, h, -⟩
        · exact hp.2 (by rw [h])
        · exact hc ⟨c, h⟩
    · by_cases ha : l c₀ = a
      · exact Or.inr fun t ht h ↦ (mem_filter.1 ht).2 (h.trans ha.symm)
      · exact Or.inl fun t ht h ↦ ha ((mem_filter.1 ht).2.symm.trans h)

theorem half_all {P : Finset V} (hd : Tame G l P) (hs : Signs s) (a : V) :
    ∃ T ⊆ P, Half G l s T ∧ (#P < 2 * #T ∨ #P = 2 * #T ∧ ∀ t ∈ T, l t ≠ a) := by
  set X := Cross G l P with hX
  have comp : ∀ c : X.ConnectedComponent, ∃ T ⊆ P.filter (fun v ↦ X.connectedComponentMk v = c),
      Half G l s T ∧ (#(P.filter fun v ↦ X.connectedComponentMk v = c) < 2 * #T ∨
        #(P.filter fun v ↦ X.connectedComponentMk v = c) = 2 * #T ∧ ∀ t ∈ T, l t ≠ a) := by
    intro c
    by_cases h : ∃ c₀ ∈ P, X.connectedComponentMk c₀ = c
    · obtain ⟨c₀, h0, rfl⟩ := h
      have e : P.filter (fun v ↦ X.connectedComponentMk v = X.connectedComponentMk c₀) =
          P.filter fun v ↦ X.Reachable c₀ v := by
        refine filter_congr fun v _ ↦ ?_
        rw [SimpleGraph.ConnectedComponent.eq]
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      rw [e]
      exact half_component hd hs a h0
    · refine ⟨∅, empty_subset _, half_of_same (by simp), Or.inr ⟨?_, by simp⟩⟩
      rw [card_empty, mul_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun v hv h' ↦ h ⟨v, hv, h'⟩
  choose T hsub hhalf hcard using comp
  have mk_eq : ∀ {u w}, u ∈ P → w ∈ P → G.Adj u w → l u ≠ l w →
      X.connectedComponentMk u = X.connectedComponentMk w := fun hu hw h h' ↦
    SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ⟨hu, hw, h, h'⟩)
  have memT : ∀ {v}, v ∈ P.filter (fun v ↦ v ∈ T (X.connectedComponentMk v)) →
      v ∈ T (X.connectedComponentMk v) := fun h ↦ (mem_filter.1 h).2
  refine ⟨P.filter fun v ↦ v ∈ T (X.connectedComponentMk v), filter_subset _ _, ⟨?_, ?_⟩, ?_⟩
  · intro u hu w hw huw hl
    refine (hhalf (X.connectedComponentMk u)).1 u (memT hu) w ?_ huw hl
    rw [mk_eq (mem_filter.1 hu).1 (mem_filter.1 hw).1 huw hl]
    exact memT hw
  · rintro K hK hKc ⟨u, hu, w, hw, hl⟩
    refine (hhalf (X.connectedComponentMk u)).2 K ?_ hKc ⟨u, hu, w, hw, hl⟩
    have hP : ∀ {q}, q ∈ K → q ∈ P := fun h ↦ (mem_filter.1 (hK h)).1
    have adj : ∀ {p q}, p ∈ K → q ∈ K → l p ≠ l q → G.Adj p q := fun hp hq h ↦
      hKc (mem_coe.2 hp) (mem_coe.2 hq) (by rintro rfl; exact h rfl)
    intro q hq
    have e : X.connectedComponentMk q = X.connectedComponentMk u := by
      by_cases h : l q = l u
      · have h' : l q ≠ l w := h ▸ hl
        rw [mk_eq (hP hq) (hP hw) (adj hq hw h') h', mk_eq (hP hu) (hP hw) (adj hu hw hl) hl]
      · exact mk_eq (hP hq) (hP hu) (adj hq hu h) h
    rw [← e]
    exact memT (hK hq)
  · have fiber : ∀ c, (P.filter fun v ↦ v ∈ T (X.connectedComponentMk v)).filter
        (fun v ↦ X.connectedComponentMk v = c) = T c := by
      intro c
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨-, h⟩, rfl⟩
        exact h
      · intro h
        have h' := mem_filter.1 (hsub c h)
        exact ⟨⟨h'.1, by rw [h'.2]; exact h⟩, h'.2⟩
    have e1 : #P = ∑ c ∈ P.image X.connectedComponentMk,
        #(P.filter fun v ↦ X.connectedComponentMk v = c) :=
      card_eq_sum_card_image _ _
    have e2 : #(P.filter fun v ↦ v ∈ T (X.connectedComponentMk v)) =
        ∑ c ∈ P.image X.connectedComponentMk, #(T c) := by
      rw [card_eq_sum_card_fiberwise (f := X.connectedComponentMk)
        (t := P.image X.connectedComponentMk)
        (fun v hv ↦ mem_coe.2 (mem_image_of_mem _ (mem_filter.1 (mem_coe.1 hv)).1))]
      exact sum_congr rfl fun c _ ↦ by rw [fiber]
    rw [e1, e2, mul_sum]
    by_cases h : ∃ c ∈ P.image X.connectedComponentMk,
        #(P.filter fun v ↦ X.connectedComponentMk v = c) < 2 * #(T c)
    · refine Or.inl (sum_lt_sum (fun c _ ↦ ?_) h)
      rcases hcard c with h | h
      · exact h.le
      · exact h.1.le
    · push Not at h
      refine Or.inr ⟨sum_congr rfl fun c hc ↦ ?_, fun t ht ↦ ?_⟩
      · exact ((hcard c).resolve_left (h c hc).not_gt).1
      · refine ((hcard (X.connectedComponentMk t)).resolve_left (h _ ?_).not_gt).2 t (memT ht)
        exact mem_image_of_mem _ (mem_filter.1 ht).1

end mitad

section armado

open scoped Classical

def Good {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ K ⊆ S, G.IsClique (K : Set V) → 2 ≤ #K → ∃ v ∉ K, ∀ x ∈ K, G.Adj v x

def Labels {V : Type} (G : SimpleGraph V) (I : Finset V) (l : V → V) (P : Finset V) : Prop :=
  ∀ v ∈ P, v ∉ I ∧ l v ∈ I ∧ G.Adj v (l v) ∧ ∀ x ∈ I, G.Adj v x → x = l v

variable {V : Type} [Fintype V] {G : SimpleGraph V} {I P T : Finset V} {l : V → V} {s : V → ℤ}

omit [Fintype V] in
theorem meet (hc : IsClawFree G) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) {e w x y : V}
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) (ex : G.Adj e x) (ey : G.Adj e y) (hw : w ∉ I)
    (hew : G.Adj e w) : G.Adj w x ∨ G.Adj w y := by
  rcases hc e x y w ex ey hew hxy (by rintro rfl; exact hw hx) (by rintro rfl; exact hw hy)
    with h | h | h
  · exact absurd h (hI x hx y hy)
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem notMem_Cut (hP : Labels G I l P) {u : V} (hu : u ∈ P) : u ∉ Cut G I s := by
  intro h
  obtain ⟨x, hx, y, hy, ux, uy, hxy⟩ := mem_Cut.1 h
  exact hxy (by rw [(hP u hu).2.2.2 x hx ux, (hP u hu).2.2.2 y hy uy])

theorem good_union (hc : IsClawFree G) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hs : Signs s)
    (hP : Labels G I l P) (hTP : T ⊆ P) (hT : Half G l s T) : Good G (Cut G I s ∪ T) := by
  intro K hK hKc h2
  have notI : ∀ q ∈ K, q ∉ I := by
    intro q hq hqI
    rcases mem_union.1 (hK hq) with h | h
    · obtain ⟨x, hx, -, -, h, -⟩ := mem_Cut.1 h
      exact hI q hqI x hx h
    · exact (hP q (hTP h)).1 hqI
  by_cases com : ∃ i ∈ I, ∀ q ∈ K, G.Adj i q
  · obtain ⟨i, hi, h⟩ := com
    exact ⟨i, fun h' ↦ notI i h' hi, h⟩
  push Not at com
  have two : ∀ p ∈ K, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.Adj p x → G.Adj p y → ∀ q ∈ K,
      G.Adj q x ∨ G.Adj q y := by
    intro p hp x hx y hy hxy px py q hq
    by_cases h : p = q
    · subst h
      exact Or.inl px
    · exact meet hc hI hx hy hxy px py (notI q hq) (hKc (mem_coe.2 hp) (mem_coe.2 hq) h)
  by_cases hu : ∃ u ∈ K, u ∈ T
  · obtain ⟨u, hu, huT⟩ := hu
    obtain ⟨-, luI, ulu, uuniq⟩ := hP u (hTP huT)
    obtain ⟨w, hw, hwl⟩ := com (l u) luI
    have hwl' : ¬ G.Adj w (l u) := fun h ↦ hwl h.symm
    have hwT : w ∈ T := by
      refine (mem_union.1 (hK hw)).resolve_left fun h ↦ ?_
      obtain ⟨x, hx, y, hy, wx, wy, hs⟩ := mem_Cut.1 h
      rcases two w hw x hx y hy (by rintro rfl; exact hs rfl) wx wy u hu with h | h
      · exact hwl' (uuniq x hx h ▸ wx)
      · exact hwl' (uuniq y hy h ▸ wy)
    obtain ⟨-, lwI, wlw, wuniq⟩ := hP w (hTP hwT)
    have hl : l u ≠ l w := fun h ↦ hwl' (h ▸ wlw)
    have huw : u ≠ w := by
      rintro rfl
      exact hl rfl
    have hs := hT.1 u huT w hwT (hKc (mem_coe.2 hu) (mem_coe.2 hw) huw) hl
    refine hT.2 K (fun q hq ↦ (mem_union.1 (hK hq)).resolve_left fun h ↦ ?_) hKc
      ⟨u, hu, w, hw, hl⟩
    obtain ⟨x, hx, y, hy, qx, qy, hs'⟩ := mem_Cut.1 h
    have hxy : x ≠ y := by
      rintro rfl
      exact hs' rfl
    rcases two q hq x hx y hy hxy qx qy u hu with a1 | a1 <;>
      rcases two q hq x hx y hy hxy qx qy w hw with a2 | a2
    · exact hl ((uuniq x hx a1).symm.trans (wuniq x hx a2))
    · exact hs' (by rw [uuniq x hx a1, wuniq y hy a2, hs])
    · exact hs' (by rw [uuniq y hy a1, wuniq x hx a2, hs])
    · exact hl ((uuniq y hy a1).symm.trans (wuniq y hy a2))
  · push Not at hu
    have cut : ∀ q ∈ K, ∃ x ∈ I, ∃ y ∈ I, G.Adj q x ∧ G.Adj q y ∧ s x ≠ s y := fun q hq ↦
      mem_Cut.1 ((mem_union.1 (hK hq)).resolve_right (hu q hq))
    have other : ∀ p ∈ K, ∀ t, ∃ z ∈ I, G.Adj p z ∧ s z ≠ s t := by
      intro p hp t
      obtain ⟨x, hx, y, hy, px, py, hxy⟩ := cut p hp
      by_cases h : s x = s t
      · exact ⟨y, hy, py, fun h' ↦ hxy (h.trans h'.symm)⟩
      · exact ⟨x, hx, px, h⟩
    obtain ⟨u, hu'⟩ := card_pos.1 (show 0 < #K by omega)
    obtain ⟨x, hx, y, hy, ux, uy, hxy⟩ := cut u hu'
    have hxy' : x ≠ y := by
      rintro rfl
      exact hxy rfl
    obtain ⟨w, hw, hwx⟩ := com x hx
    obtain ⟨q, hq, hqy⟩ := com y hy
    have hwx' : ¬ G.Adj w x := fun h ↦ hwx h.symm
    have hqy' : ¬ G.Adj q y := fun h ↦ hqy h.symm
    have wy := (two u hu' x hx y hy hxy' ux uy w hw).resolve_left hwx'
    have qx := (two u hu' x hx y hy hxy' ux uy q hq).resolve_right hqy'
    obtain ⟨z, hz, wz, hzy⟩ := other w hw y
    have qz := (two w hw z hz y hy (by rintro rfl; exact hzy rfl) wz wy q hq).resolve_right hqy'
    obtain ⟨t, ht, qt, htx⟩ := other q hq x
    have hzx : s z = s x := by
      have := hs x
      have := hs y
      have := hs z
      omega
    exfalso
    rcases hc q x z t qx qz qt (by rintro rfl; exact hwx' wz) (by rintro rfl; exact htx rfl)
      (by rintro rfl; exact htx hzx) with h | h | h
    · exact hI x hx z hz h
    · exact hI x hx t ht h
    · exact hI z hz t ht h

theorem good_insert (hc : IsClawFree G) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hP : Labels G I l P) (hTP : T ⊆ P) {u : V} (hu : u ∈ P) (hT : ∀ t ∈ T, l t ≠ l u)
    (hg : Good G (Cut G I s ∪ T)) (hw : ∀ x ∈ I, pairs G (l u) x ≤ 1)
    (hz : (∃ q ∈ Cut G I s, G.Adj q (l u) ∧ ¬ G.Adj q u) →
      ∃ z, G.Adj z (l u) ∧ ¬ G.Adj z u ∧ z ≠ u ∧ z ∉ Cut G I s) :
    Good G (insert (l u) (Cut G I s ∪ T)) := by
  intro K hK hKc h2
  by_cases haK : l u ∈ K
  swap
  · exact hg K (fun q hq ↦ (mem_insert.1 (hK hq)).resolve_left
      (by rintro rfl; exact haK hq)) hKc h2
  obtain ⟨huI, haI, hua, huu⟩ := hP u hu
  have cut : ∀ q ∈ K, q ≠ l u → q ∈ Cut G I s ∧ G.Adj q (l u) := by
    intro q hq hqa
    have h1 : G.Adj q (l u) := hKc (mem_coe.2 hq) (mem_coe.2 haK) hqa
    refine ⟨(mem_union.1 ((mem_insert.1 (hK hq)).resolve_left hqa)).resolve_right fun h ↦ ?_, h1⟩
    exact hT q h ((hP q (hTP h)).2.2.2 _ haI h1).symm
  have huK : u ∉ K := fun h ↦ notMem_Cut hP hu (cut u h hua.ne).1
  by_cases all : ∀ q ∈ K, q ≠ l u → G.Adj q u
  · refine ⟨u, huK, fun q hq ↦ ?_⟩
    by_cases h : q = l u
    · rw [h]
      exact hua
    · exact (all q hq h).symm
  push Not at all
  obtain ⟨q₀, hq₀, hq₀a, hq₀u⟩ := all
  obtain ⟨z, za, zu, hzu, hzC⟩ := hz ⟨q₀, (cut q₀ hq₀ hq₀a).1, (cut q₀ hq₀ hq₀a).2, hq₀u⟩
  have none : ∀ r ∈ K, r ≠ l u → ¬ G.Adj r u := by
    intro r hr hra hru
    obtain ⟨hrC, hra'⟩ := cut r hr hra
    obtain ⟨x, hx, hxa, rx⟩ : ∃ x ∈ I, x ≠ l u ∧ G.Adj r x := by
      obtain ⟨x, hx, y, hy, rx, ry, hxy⟩ := mem_Cut.1 hrC
      by_cases h : x = l u
      · exact ⟨y, hy, by rintro rfl; exact hxy (by rw [h]), ry⟩
      · exact ⟨x, hx, h, rx⟩
    have hrq : r ≠ q₀ := by
      rintro rfl
      exact hq₀u hru
    have rq : G.Adj r q₀ := hKc (mem_coe.2 hr) (mem_coe.2 hq₀) hrq
    have hq₀I : q₀ ∉ I := fun h ↦ hI q₀ h _ haI (cut q₀ hq₀ hq₀a).2
    rcases hc r u q₀ x hru rq rx (by rintro rfl; exact huK hq₀) (by rintro rfl; exact huI hx)
      (by rintro rfl; exact hq₀I hx) with h | h | h
    · exact hq₀u h.symm
    · exact hxa (huu x hx h)
    · exact hrq (pairs_unique (hw x hx) hxa.symm hra' rx (cut q₀ hq₀ hq₀a).2 h)
  refine ⟨z, fun h ↦ hzC (cut z h za.ne).1, fun q hq ↦ ?_⟩
  by_cases h : q = l u
  · rw [h]
    exact za
  · obtain ⟨hqC, qa⟩ := cut q hq h
    rcases hc (l u) u q z hua.symm qa.symm za.symm (by rintro rfl; exact huK hq) hzu.symm
      (by rintro rfl; exact hzC hqC) with h' | h' | h'
    · exact absurd h'.symm (none q hq h)
    · exact absurd h'.symm zu
    · exact h'.symm

theorem connected_case (hc : IsClawFree G)
    (hG : ∀ A : Finset V, A.Nonempty → A ≠ univ → ∃ x ∈ A, ∃ y ∉ A, G.Adj x y) :
    ∃ S : Finset V, Good G S ∧ 2 * Fintype.card V ≤ 5 * #S := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨∅, fun K hK _ h ↦ by rw [subset_empty.1 hK] at h; simp at h, by simp⟩
  obtain ⟨I, hI, hd, hL⟩ := exists_base hc hG
  have hn := card_parts hc hI hd
  have h1 := form_one hc hI
  set P : Finset V := {v | #(I.filter (G.Adj v)) = 1} with hPdef
  have hlab : ∀ v, ∃ x, v ∈ P → v ∉ I ∧ x ∈ I ∧ G.Adj v x ∧ ∀ y ∈ I, G.Adj v y → y = x := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨x, hx⟩ := card_eq_one.1 (mem_filter.1 hv).2
      have hx' : x ∈ I.filter (G.Adj v) := by simp [hx]
      rw [mem_filter] at hx'
      refine ⟨x, fun _ ↦ ⟨fun h ↦ hI v h x hx'.1 hx'.2, hx'.1, hx'.2, fun y hy hvy ↦ ?_⟩⟩
      have : y ∈ I.filter (G.Adj v) := mem_filter.2 ⟨hy, hvy⟩
      simpa [hx] using this
    · exact ⟨v, fun h ↦ absurd h hv⟩
  choose l hP using hlab
  replace hP : Labels G I l P := hP
  have tame : Tame G l P := by
    intro u hu x hx y hy ux uy hxy lx ly
    obtain ⟨huI, haI, hua, -⟩ := hP u hu
    rcases hc u (l u) x y hua ux uy (by rintro h; exact (hP x hx).1 (h ▸ haI))
      (by rintro h; exact (hP y hy).1 (h ▸ haI)) hxy with h | h | h
    · exact absurd ((hP x hx).2.2.2 _ haI h.symm).symm lx
    · exact absurd ((hP y hy).2.2.2 _ haI h.symm).symm ly
    · exact h
  have gI : Good G I := by
    intro K hK hKc h2
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
    exact absurd (hKc (mem_coe.2 hx) (mem_coe.2 hy) hxy) (hI x (hK hx) y (hK hy))
  have hdis : ∀ {s : V → ℤ} {T : Finset V}, T ⊆ P → #(Cut G I s ∪ T) = #(Cut G I s) + #T :=
    fun hTP ↦ card_union_of_disjoint (disjoint_left.2 fun q hq hqT ↦ notMem_Cut hP (hTP hqT) hq)
  by_cases hT : ∀ s, Signs s → 1 - (#I : ℤ) ≤ form (pairs G) I s
  · have hR := rigid pairs_symm pairs_self pairs_nonneg _ I rfl hL hT
    by_cases hp : P.Nonempty
    · obtain ⟨u, hu⟩ := hp
      obtain ⟨huI, haI, hua, huu⟩ := hP u hu
      obtain ⟨s, hs, hf, hz⟩ : ∃ s, Signs s ∧ form (pairs G) I s = 1 - #I ∧
          ((∃ q ∈ Cut G I s, G.Adj q (l u) ∧ ¬ G.Adj q u) →
            ∃ z, G.Adj z (l u) ∧ ¬ G.Adj z u ∧ z ≠ u ∧ z ∉ Cut G I s) := by
        by_cases hz : ∃ z, G.Adj z (l u) ∧ ¬ G.Adj z u ∧ z ≠ u ∧ ∃ b ∈ I, b ≠ l u ∧ G.Adj z b
        · obtain ⟨z, za, zu, hzu, b, hb, hba, zb⟩ := hz
          obtain ⟨s, hs, hsb, hf, -⟩ := hR.1 (l u) haI b hb
          refine ⟨s, hs, hf, fun _ ↦ ⟨z, za, zu, hzu, fun h ↦ ?_⟩⟩
          obtain ⟨x, hx, y, hy, zx, zy, hxy⟩ := mem_Cut.1 h
          have lab : ∀ t ∈ I, G.Adj z t → s t = s b := by
            intro t ht zt
            by_contra h
            rcases hc z (l u) b t za zb zt hba.symm (by rintro rfl; exact h hsb)
              (by rintro rfl; exact h rfl) with h' | h' | h'
            · exact hI _ haI b hb h'
            · exact hI _ haI t ht h'
            · exact hI b hb t ht h'
          exact hxy (by rw [lab x hx zx, lab y hy zy])
        · obtain ⟨s, hs, -, hf, -⟩ := hR.1 (l u) haI (l u) haI
          refine ⟨s, hs, hf, fun ⟨q, hq, qa, qu⟩ ↦ absurd ⟨q, qa, qu, ?_, ?_⟩ hz⟩
          · rintro rfl
            exact notMem_Cut hP hu hq
          · obtain ⟨x, hx, y, hy, qx, qy, hxy⟩ := mem_Cut.1 hq
            by_cases h : x = l u
            · exact ⟨y, hy, by rintro rfl; exact hxy (by rw [h]), qy⟩
            · exact ⟨x, hx, h, qx⟩
      obtain ⟨T, hTP, hH, hcard⟩ := half_all tame hs (l u)
      have hg := good_union hc hI hs hP hTP hH
      have h4 := form_Cut hc hI hs
      have h5 := hdis (s := s) hTP
      by_cases big : 2 * Fintype.card V ≤ 5 * #I
      · exact ⟨I, gI, big⟩
      rcases hcard with h | ⟨h, hTa⟩
      · exact ⟨_, hg, by omega⟩
      · refine ⟨_, good_insert hc hI hP hTP hu hTa hg (fun x hx ↦ hR.2.1 _ haI x hx) hz, ?_⟩
        rw [card_insert_of_notMem, h5]
        · omega
        · intro h'
          rcases mem_union.1 h' with h' | h'
          · obtain ⟨x, hx, -, -, h', -⟩ := mem_Cut.1 h'
            exact hI _ haI x hx h'
          · exact (hP _ (hTP h')).1 haI
    · rw [not_nonempty_iff_eq_empty] at hp
      have hIne : I.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        have := hT (fun _ ↦ 1) fun _ ↦ Or.inl rfl
        simp [form] at this
      obtain ⟨r, hr⟩ := hIne
      obtain ⟨s, hs, -, hf, -⟩ := hR.1 r hr r hr
      obtain ⟨t, ht⟩ := hR.2.2
      have h4 := form_Cut hc hI hs
      have hg := good_union (T := ∅) hc hI hs hP (empty_subset _) (half_of_same (by simp))
      rw [union_empty] at hg
      rw [hp, card_empty] at hn
      by_cases big : 2 * Fintype.card V ≤ 5 * #I
      · exact ⟨I, gI, big⟩
      · exact ⟨_, hg, by omega⟩
  · push Not at hT
    obtain ⟨s, hs, hf⟩ := hT
    obtain ⟨T, hTP, hH, hcard⟩ := half_all tame hs v₀
    have hg := good_union hc hI hs hP hTP hH
    have h4 := form_Cut hc hI hs
    have h5 := hdis (s := s) hTP
    by_cases big : 2 * Fintype.card V ≤ 5 * #I
    · exact ⟨I, gI, big⟩
    · exact ⟨_, hg, by omega⟩

omit [Fintype V] in
theorem good_part (hc : IsClawFree G) (B : Finset V)
    (ih : ∀ G' : SimpleGraph B, IsClawFree G' →
      ∃ S : Finset B, Good G' S ∧ 2 * Fintype.card B ≤ 5 * #S) :
    ∃ S ⊆ B, 2 * #B ≤ 5 * #S ∧ ∀ K ⊆ S, G.IsClique (K : Set V) → 2 ≤ #K →
      ∃ v ∉ K, ∀ x ∈ K, G.Adj v x := by
  obtain ⟨S, hS, hcard⟩ := ih (G.comap Subtype.val) (by
    intro v a b c ha hb hc' hab hac hbc
    exact hc v a b c ha hb hc' (fun h ↦ hab (Subtype.ext h)) (fun h ↦ hac (Subtype.ext h))
      (fun h ↦ hbc (Subtype.ext h)))
  refine ⟨S.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  · rw [card_map]
    simpa using hcard
  · intro K hK hKc h2
    have hKB : ∀ x ∈ K, x ∈ B := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 (hK hx)
      exact y.2
    obtain ⟨v, hv, h⟩ := hS (K.subtype (· ∈ B)) (by
      intro x hx
      obtain ⟨y, hy, e⟩ := mem_map.1 (hK (mem_subtype.1 hx))
      rwa [← Subtype.ext (a1 := y) (a2 := x) e]) (by
      intro x hx y hy hxy
      exact hKc (mem_subtype.1 hx) (mem_subtype.1 hy) (fun h ↦ hxy (Subtype.ext h))) (by
      rwa [card_subtype, filter_true_of_mem hKB])
    exact ⟨v, fun h' ↦ hv (mem_subtype.2 h'), fun x hx ↦ h ⟨x, hKB x hx⟩ (mem_subtype.2 hx)⟩

theorem good_exists (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsClawFree G →
    Fintype.card V = n → ∃ S : Finset V, Good G S ∧ 2 * Fintype.card V ≤ 5 * #S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G hc hn
  by_cases hG : ∀ A : Finset V, A.Nonempty → A ≠ univ → ∃ x ∈ A, ∃ y ∉ A, G.Adj x y
  · exact connected_case hc hG
  push Not at hG
  obtain ⟨A, hA, hA', hsep⟩ := hG
  have hsum := card_compl_add_card A
  have hlt : #A < Fintype.card V := (card_lt_iff_ne_univ A).2 hA'
  have hpos := hA.card_pos
  obtain ⟨S₁, h1, c1, g1⟩ := good_part hc A fun G' h ↦
    ih (#A) (by omega) A G' h (Fintype.card_coe A)
  obtain ⟨S₂, h2, c2, g2⟩ := good_part hc Aᶜ fun G' h ↦
    ih (#Aᶜ) (by omega) (Aᶜ : Finset V) G' h (Fintype.card_coe _)
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · intro K hK hKc hK2
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < #K by omega)
    have adj : ∀ p ∈ K, p ≠ q → G.Adj q p := fun p hp h ↦
      hKc (mem_coe.2 hq) (mem_coe.2 hp) h.symm
    by_cases hqA : q ∈ A
    · refine g1 K (fun p hp ↦ (mem_union.1 (hK hp)).resolve_right fun h ↦ ?_) hKc hK2
      have hpA := mem_compl.1 (h2 h)
      exact hsep q hqA p hpA (adj p hp (by rintro rfl; exact hpA hqA))
    · refine g2 K (fun p hp ↦ (mem_union.1 (hK hp)).resolve_left fun h ↦ ?_) hKc hK2
      have hpA := h1 h
      exact hsep p hpA q hqA (adj p hp (by rintro rfl; exact hqA hpA)).symm
  · rw [card_union_of_disjoint (disjoint_left.2 fun x h h' ↦ mem_compl.1 (h2 h') (h1 h))]
    omega

theorem tau_le {S : Finset V} (hS : Good G S) :
    cliqueTransversalNumber G ≤ Fintype.card V - #S := by
  refine Nat.sInf_le ⟨Sᶜ, ?_, card_compl S⟩
  intro s hs
  by_contra! h
  obtain ⟨v, hv, h'⟩ := hS s (fun x hx ↦ by simpa using h x hx) hs.1.1 hs.2
  refine hv (hs.1.2 (y := insert v s) ?_ (subset_insert _ _) (mem_insert_self v s))
  change G.IsClique ((insert v s : Finset V) : Set V)
  rw [coe_insert, SimpleGraph.isClique_insert]
  exact ⟨hs.1.1, fun b hb _ ↦ h' b hb⟩

end armado

section ejemplos

def Near (i j : ℕ) : Prop := (i + 1) % 5 = j % 5 ∨ (j + 1) % 5 = i % 5

def cyc (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val / 5 = j.val / 5 ∧ Near i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun i h ↦ by
    have := h.2
    unfold Near at this
    omega⟩

def blow (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := Near i j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    unfold Near at h
    omega⟩

theorem near_triangle {i j k : ℕ} (h1 : Near i j) (h2 : Near i k) (h3 : Near j k) : False := by
  unfold Near at h1 h2 h3
  omega

theorem cyc_claw (n : ℕ) : IsClawFree (cyc n) := by
  rintro v a b c ⟨ha, ha'⟩ ⟨hb, hb'⟩ ⟨hc, hc'⟩ hab hac hbc
  exfalso
  rw [Ne, Fin.ext_iff] at hab hac hbc
  unfold Near at ha' hb' hc'
  omega

theorem cyc_cover {n : ℕ} {T : Finset (Fin n)} (hT : IsCliqueTransversal (cyc n) T) {i j : Fin n}
    (h : (cyc n).Adj i j) : i ∈ T ∨ j ∈ T := by
  have big : IsBigMaximalClique (cyc n) {i, j} := by
    refine ⟨⟨?_, ?_⟩, by rw [card_pair h.ne]⟩
    · change (cyc n).IsClique ((({i, j} : Finset (Fin n)) : Set (Fin n)))
      rw [coe_pair, SimpleGraph.isClique_pair]
      exact fun _ ↦ h
    · intro t ht hle k hk
      by_contra hkij
      rw [mem_insert, mem_singleton, not_or] at hkij
      have hi : i ∈ t := hle (by simp)
      have hj : j ∈ t := hle (by simp)
      exact near_triangle h.2 (ht hi hk (Ne.symm hkij.1)).2 (ht hj hk (Ne.symm hkij.2)).2
  obtain ⟨v, hv, hvT⟩ := hT {i, j} big
  rw [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inl hvT
  · exact Or.inr hvT

theorem count_cover (n : ℕ) (d c : ℕ → ℕ) (hc : ∀ m, c (m + 1) = c m + d m)
    (h : ∀ i j, i < n → j < n → i / 5 = j / 5 → Near i j → 1 ≤ d i + d j) : 3 * n / 5 ≤ c n := by
  have near : ∀ i j, i < n → j < n → i / 5 = j / 5 → ((i + 1) % 5 = j % 5) → 1 ≤ d i + d j :=
    fun i j h1 h2 h3 h4 ↦ h i j h1 h2 h3 (Or.inl h4)
  have main : ∀ q, 5 * q ≤ n → 3 * q ≤ c (5 * q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      have := ih (by omega)
      have a0 := near (5 * q) (5 * q + 1) (by omega) (by omega) (by omega) (by omega)
      have a1 := near (5 * q + 1) (5 * q + 2) (by omega) (by omega) (by omega) (by omega)
      have a2 := near (5 * q + 2) (5 * q + 3) (by omega) (by omega) (by omega) (by omega)
      have a3 := near (5 * q + 3) (5 * q + 4) (by omega) (by omega) (by omega) (by omega)
      have a4 := near (5 * q + 4) (5 * q) (by omega) (by omega) (by omega) (by omega)
      rw [show 5 * (q + 1) = 5 * q + 4 + 1 by ring, hc, hc, hc, hc, hc]
      omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have h0 := main q (by omega)
  interval_cases r
  · rw [add_zero]
    omega
  · rw [hc]
    omega
  · have a0 := near (5 * q) (5 * q + 1) (by omega) (by omega) (by omega) (by omega)
    rw [hc, hc]
    omega
  · have a0 := near (5 * q) (5 * q + 1) (by omega) (by omega) (by omega) (by omega)
    rw [hc, hc, hc]
    omega
  · have a0 := near (5 * q) (5 * q + 1) (by omega) (by omega) (by omega) (by omega)
    have a2 := near (5 * q + 2) (5 * q + 3) (by omega) (by omega) (by omega) (by omega)
    rw [hc, hc, hc, hc]
    omega

theorem card_range_succ (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    #((range (m + 1)).filter p) = #((range m).filter p) + if p m then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem cyc_tau (n : ℕ) : 3 * n / 5 ≤ cliqueTransversalNumber (cyc n) := by
  classical
  obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem (s := {k | ∃ T : Finset (Fin n),
    IsCliqueTransversal (cyc n) T ∧ #T = k}) ⟨_, univ, fun s hs ↦ by
      obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #s by have := hs.2; omega)
      exact ⟨v, hv, mem_univ v⟩, rfl⟩
  rw [cliqueTransversalNumber, ← hcard]
  have e : T.map Fin.valEmbedding = (range n).filter fun m ↦ ∃ h : m < n, (⟨m, h⟩ : Fin n) ∈ T := by
    ext m
    simp only [mem_map, Fin.valEmbedding_apply, mem_filter, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, x.2, hx⟩
    · rintro ⟨-, h, hm⟩
      exact ⟨_, hm, rfl⟩
  rw [← card_map Fin.valEmbedding, e]
  refine count_cover n _ (fun m ↦ #((range m).filter fun m ↦ ∃ h : m < n, (⟨m, h⟩ : Fin n) ∈ T))
    (fun m ↦ card_range_succ _ m) fun i j hi hj hij hn ↦ ?_
  rcases cyc_cover hT (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) ⟨hij, hn⟩ with h | h
  · rw [ite_eq_left (show ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ T from ⟨hi, h⟩)]
    omega
  · rw [ite_eq_left (show ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ T from ⟨hj, h⟩)]
    omega

theorem residues (R : Finset (Fin 5)) (h : ∀ x ∈ R, ∀ y ∈ R, ¬ (x.val + 1) % 5 = y.val) :
    ∃ c < 5, ∀ x ∈ R, x.val = c ∨ x.val = (c + 2) % 5 := by
  revert R
  decide

theorem count_two (c : ℕ) (hc : c < 5) (n : ℕ) :
    5 * #((range n).filter fun m ↦ m % 5 = c ∨ m % 5 = (c + 2) % 5) ≤ 2 * n + 4 := by
  have main : ∀ q, #((range (5 * q)).filter fun m ↦ m % 5 = c ∨ m % 5 = (c + 2) % 5) = 2 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 5 * (q + 1) = 5 * q + 4 + 1 by ring, card_range_succ, card_range_succ,
        card_range_succ, card_range_succ, card_range_succ, ih]
      interval_cases c <;> split_ifs <;> omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have h0 := main q
  interval_cases r
  · rw [add_zero, h0]
    omega
  · rw [card_range_succ, h0]
    split_ifs <;> omega
  · rw [card_range_succ, card_range_succ, h0]
    interval_cases c <;> split_ifs <;> omega
  · rw [card_range_succ, card_range_succ, card_range_succ, h0]
    interval_cases c <;> split_ifs <;> omega
  · rw [card_range_succ, card_range_succ, card_range_succ, card_range_succ, h0]
    interval_cases c <;> split_ifs <;> omega

theorem H_le (n : ℕ) : 5 * H n ≤ 2 * n + 4 := by
  suffices H n ≤ (2 * n + 4) / 5 by omega
  refine csSup_le ⟨0, fun G _ ↦ ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩ fun k hk ↦ ?_
  obtain ⟨s, hs⟩ := hk (blow n) (by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact near_triangle hab hac hbc)
  rw [SimpleGraph.isNIndepSet_iff] at hs
  obtain ⟨hs, rfl⟩ := hs
  obtain ⟨c, hc, h⟩ := residues
    (s.image fun i : Fin n ↦ (⟨i.val % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5)) (by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    have hij : (blow n).Adj i j := Or.inl (by simpa using hxy)
    exact hs (mem_coe.2 hi) (mem_coe.2 hj) hij.ne hij)
  have hle : #s ≤ #((range n).filter fun m ↦ m % 5 = c ∨ m % 5 = (c + 2) % 5) := by
    rw [← card_map Fin.valEmbedding]
    refine card_le_card fun m hm ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hm
    exact mem_filter.2 ⟨mem_range.2 i.2, h _ (mem_image_of_mem _ hi)⟩
  have := count_two c hc n
  omega

end ejemplos

theorem clique_transversal_claw_free :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsClawFree G →
      5 * cliqueTransversalNumber G ≤ 3 * n ∧ cliqueTransversalNumber G ≤ n - H n) ∧
    (∀ n : ℕ, ∃ G : SimpleGraph (Fin n), IsClawFree G ∧
      cliqueTransversalNumber G = 3 * n / 5) := by
  have main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsClawFree G →
      5 * cliqueTransversalNumber G ≤ 3 * n ∧ cliqueTransversalNumber G ≤ n - H n := by
    intro n G hc
    obtain ⟨S, hS, h⟩ := good_exists n (Fin n) G hc (Fintype.card_fin n)
    have h1 := tau_le hS
    have h2 := card_le_univ S
    have h3 := H_le n
    rw [Fintype.card_fin] at h h1 h2
    omega
  refine ⟨main, fun n ↦ ⟨cyc n, cyc_claw n, le_antisymm ?_ (cyc_tau n)⟩⟩
  have := (main n (cyc n) (cyc_claw n)).1
  omega

end Erdos151.ClawFreeGraphs
