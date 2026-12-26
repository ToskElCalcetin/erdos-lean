import Mathlib

namespace Erdos558.EvenColours

open Finset

def colourGraph {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (i : Fin k) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ c s(u, v) = i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def ramseyNumber (k : ℕ) {W : Type} (H : SimpleGraph W) : ℕ :=
  sInf {N : ℕ | ∀ c : Sym2 (Fin N) → Fin k, ∃ i : Fin k, H.IsContained (colourGraph c i)}

section weights

variable {V : Type} [Fintype V]

theorem even_sum (F : V → V → ℤ) (hs : ∀ v w, F v w = F w v) (h0 : ∀ v, F v v = 0) :
    Even (∑ v, ∑ w, F v w) := by
  rw [even_iff_two_dvd]
  have key : (((∑ v, ∑ w, F v w : ℤ)) : ZMod 2) = 0 := by
    rw [← Fintype.sum_prod_type']
    push_cast
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hs p.2 p.1]
      exact CharTwo.add_self_eq_zero _
    · intro p _ hp heq
      apply hp
      have h1 : p.2 = p.1 := congrArg Prod.fst heq
      rw [h1, h0]
      simp
    · intro p _
      exact Finset.mem_univ _
    · intro p _
      exact Prod.swap_swap p
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp key

structure Good (A : V → V → ℤ) (t : ℤ) : Prop where
  zero_one : ∀ u v, A u v = 0 ∨ A u v = 1
  symm : ∀ u v, A u v = A v u
  diag : ∀ u, A u u = 0
  codeg : ∀ u v, u ≠ v → ∑ w, A u w * A v w ≤ t

def deg (A : V → V → ℤ) (u : V) : ℤ := ∑ w, A u w

variable {A : V → V → ℤ} {t : ℤ}

theorem Good.nonneg (h : Good A t) (u v : V) : 0 ≤ A u v := by
  rcases h.zero_one u v with h | h <;> simp [h]

theorem Good.sq (h : Good A t) (u v : V) : A u v * A u v = A u v := by
  rcases h.zero_one u v with h | h <;> simp [h]

theorem Good.codeg_self (h : Good A t) (u : V) : ∑ w, A u w * A u w = deg A u :=
  Finset.sum_congr rfl fun w _ => h.sq u w

variable [DecidableEq V]

theorem Good.two_path (h : Good A t) (u : V) :
    ∑ w, A u w * deg A w = deg A u + ∑ v ∈ univ.erase u, ∑ w, A u w * A v w := by
  have h1 : ∑ w, A u w * deg A w = ∑ v, ∑ w, A u w * A v w := by
    simp only [deg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [h.symm v w]
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), h.codeg_self]

theorem card_erase_cast (u : V) : (((univ.erase u).card : ℕ) : ℤ) = Fintype.card V - 1 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  push_cast [Nat.cast_sub h1]
  ring

theorem Good.two_path_le (h : Good A t) (u : V) :
    ∑ w, A u w * deg A w ≤ deg A u + t * (Fintype.card V - 1) := by
  rw [h.two_path u]
  have h2 : ∑ v ∈ univ.erase u, ∑ w, A u w * A v w ≤ ∑ _v ∈ univ.erase u, t :=
    Finset.sum_le_sum fun v hv => h.codeg u v (Finset.ne_of_mem_erase hv).symm
  rw [Finset.sum_const, nsmul_eq_mul, card_erase_cast] at h2
  linarith

theorem Good.two_path_lt (h : Good A t) (ht : Odd t) (u : V) (hu : Odd (deg A u)) :
    ∑ w, A u w * deg A w + 1 ≤ deg A u + t * (Fintype.card V - 1) := by
  by_contra hcon
  have heq : ∑ v ∈ univ.erase u, ∑ w, A u w * A v w = ∑ _v ∈ univ.erase u, t := by
    have h1 := h.two_path u
    have h2 : ∑ v ∈ univ.erase u, ∑ w, A u w * A v w ≤ ∑ _v ∈ univ.erase u, t :=
      Finset.sum_le_sum fun v hv => h.codeg u v (Finset.ne_of_mem_erase hv).symm
    have h3 : ∑ _v ∈ univ.erase u, t = t * (Fintype.card V - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_cast]; ring
    rw [h3] at h2 ⊢
    linarith
  have hall := (Finset.sum_eq_sum_iff_of_le
    (fun v hv => h.codeg u v (Finset.ne_of_mem_erase hv).symm)).mp heq
  have hev : Even (∑ v, ∑ w, A u v * A u w * A v w) := by
    apply even_sum
    · intro v w
      rw [h.symm v w]; ring
    · intro v
      rw [h.diag v]; ring
  have hval : ∑ v, ∑ w, A u v * A u w * A v w = t * deg A u := by
    rw [deg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = u
    · subst hv
      simp [h.diag v]
    · have := hall v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
      calc ∑ w, A u v * A u w * A v w = A u v * ∑ w, A u w * A v w := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
        _ = t * A u v := by rw [this]; ring
  rw [hval] at hev
  exact (Int.not_even_iff_odd.mpr (ht.mul hu)) hev

theorem step_two (h : Good A t) (ht : Odd t) (k j : ℤ) (hk : Even k)
    (hn : (Fintype.card V : ℤ) = k * (t * k + 1) + 1 - j) :
    (t * j + 1) * Fintype.card V ≤ (t * k - 1) * ∑ v, (t * k + 1 - deg A v) +
      (t * j + 2) * ((univ.filter fun v => 1 ≤ t * k + 1 - deg A v).card : ℤ) := by
  set f : V → ℤ := fun v => t * k + 1 - deg A v with hf
  have hdeg : ∀ v, deg A v = t * k + 1 - f v := fun v => by simp [hf]
  have hdnn : ∀ v, 0 ≤ deg A v := fun v => Finset.sum_nonneg fun w _ => h.nonneg v w
  have hlocal : ∀ u, t * j - t * k * f u + (if f u = 0 then 1 else 0) ≤ ∑ w, A u w * f w := by
    intro u
    have hsum : ∑ w, A u w * f w = (t * k + 1) * deg A u - ∑ w, A u w * deg A w := by
      simp only [hf, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [deg]; ring
    rw [hsum]
    by_cases h0 : f u = 0
    · have hd : deg A u = t * k + 1 := by rw [hdeg u, h0]; ring
      have hodd : Odd (deg A u) := by
        rw [hd]; exact (hk.mul_left t).add_one
      have := h.two_path_lt ht u hodd
      rw [ite_eq_left h0, h0]
      rw [hn] at this
      rw [hd] at this ⊢
      linarith
    · have := h.two_path_le u
      rw [ite_eq_right h0]
      rw [hn] at this
      rw [hdeg u] at this ⊢
      linarith
  set S := univ.filter fun v => f v ≤ 0 with hS
  have hleft : ∑ u ∈ S, ∑ w, A u w * f w ≤ ∑ w, (if 1 ≤ f w then f w * deg A w else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.sum_mul]
    have h1 : 0 ≤ ∑ u ∈ S, A u w := Finset.sum_nonneg fun u _ => h.nonneg u w
    have h2 : ∑ u ∈ S, A u w ≤ deg A w := by
      have : deg A w = ∑ u, A u w := Finset.sum_congr rfl fun u _ => h.symm w u
      rw [this]
      exact Finset.sum_le_univ_sum_of_nonneg fun u => h.nonneg u w
    by_cases hw : 1 ≤ f w
    · rw [ite_eq_left hw]; nlinarith
    · rw [ite_eq_right hw]; nlinarith
  have hright : ∑ u ∈ S, (t * j - t * k * f u + (if f u = 0 then 1 else 0)) ≤
      ∑ u ∈ S, ∑ w, A u w * f w := Finset.sum_le_sum fun u _ => hlocal u
  have hpoint : ∀ v, (if 1 ≤ f v then f v * deg A v else 0) -
      (if f v ≤ 0 then (t * j - t * k * f v + (if f v = 0 then 1 else 0)) else 0) ≤
      (t * k - 1) * f v - (t * j + 1) + (t * j + 2) * (if 1 ≤ f v then 1 else 0) := by
    intro v
    rw [hdeg v]
    rcases lt_trichotomy (f v) 0 with hv | hv | hv
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      linarith
    · rw [hv]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      nlinarith [sq_nonneg (f v - 1)]
  have hright' : ∑ v, (if f v ≤ 0 then (t * j - t * k * f v + (if f v = 0 then 1 else 0)) else 0) ≤
      ∑ u ∈ S, ∑ w, A u w * f w := by
    rw [← Finset.sum_filter]; exact hright
  have htot := Finset.sum_le_sum fun v (_ : v ∈ univ) => hpoint v
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_boole] at htot
  change (t * j + 1) * (Fintype.card V : ℤ) ≤ (t * k - 1) * ∑ v, f v +
    (t * j + 2) * ((univ.filter fun v => 1 ≤ f v).card : ℤ)
  linarith

theorem step_three (h : Good A t) (ht1 : 1 ≤ t) (k j : ℤ) (hj : 1 ≤ j)
    (hkj : t * j ^ 2 + 2 * j + 1 ≤ k)
    (hn : (Fintype.card V : ℤ) = k * (t * k + 1) + 1 - j)
    (hD : ∑ v, (t * k + 1 - deg A v) ≤ j * (t * k + 1)) :
    ((univ.filter fun v => 1 ≤ t * k + 1 - deg A v).card : ℤ) ≤
      j * (t * k + 1) + t * j ^ 2 - 1 := by
  by_contra hcon
  push Not at hcon
  have hq0 : 0 ≤ t * j ^ 2 := by positivity
  have hK0 : 0 ≤ j * (t * k + 1) := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = j * (t * k + 1) + t * j ^ 2 :=
    ⟨(j * (t * k + 1) + t * j ^ 2).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨U, hUL, hUc⟩ := Finset.exists_subset_card_eq
    (s := univ.filter fun v => 1 ≤ t * k + 1 - deg A v) (n := u) (by
      have : (u : ℤ) ≤ ((univ.filter fun v => 1 ≤ t * k + 1 - deg A v).card : ℤ) := by
        rw [hu]; linarith
      exact_mod_cast this)
  set W := univ \ U with hW
  set s : ℤ := (W.card : ℤ) with hs
  have hsval : s = k * (t * k + 1) + 1 - j - (j * (t * k + 1) + t * j ^ 2) := by
    have h1 : W.card + U.card = Fintype.card V := by
      rw [hW, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U), Finset.card_univ]
    have h2 : (W.card : ℤ) + U.card = Fintype.card V := by exact_mod_cast h1
    rw [hUc, hu, hn] at h2
    linarith
  have hUf : (u : ℤ) ≤ ∑ v ∈ U, (t * k + 1 - deg A v) := by
    have h1 : ∑ _v ∈ U, (1 : ℤ) ≤ ∑ v ∈ U, (t * k + 1 - deg A v) :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp (hUL hv)).2
    rw [Finset.sum_const, hUc, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hWdeg : s * (t * k + 1) + t * j ^ 2 ≤ ∑ v ∈ W, deg A v := by
    have h1 : ∑ v ∈ W, (t * k + 1 - deg A v) + ∑ v ∈ U, (t * k + 1 - deg A v) =
        ∑ v, (t * k + 1 - deg A v) := Finset.sum_sdiff (Finset.subset_univ U)
    have h2 : ∑ v ∈ W, (t * k + 1 - deg A v) = s * (t * k + 1) - ∑ v ∈ W, deg A v := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  set a : V → ℤ := fun w => ∑ v ∈ W, A v w with ha
  have hasum : ∑ w, a w = ∑ v ∈ W, deg A v := by
    rw [ha, Finset.sum_comm]; rfl
  have hasq : ∑ w, a w * a w ≤ ∑ v ∈ W, deg A v + t * (s * (s - 1)) := by
    have h1 : ∑ w, a w * a w = ∑ v ∈ W, ∑ v' ∈ W, ∑ w, A v w * A v' w := by
      simp only [ha, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    rw [h1]
    have h2 : ∀ v ∈ W, ∑ v' ∈ W, ∑ w, A v w * A v' w ≤ deg A v + t * (s - 1) := by
      intro v hv
      rw [← Finset.add_sum_erase _ _ hv, h.codeg_self]
      have h3 : ∑ v' ∈ W.erase v, ∑ w, A v w * A v' w ≤ ∑ _v' ∈ W.erase v, t :=
        Finset.sum_le_sum fun v' hv' => h.codeg v v' (Finset.ne_of_mem_erase hv').symm
      have h4 : (((W.erase v).card : ℕ) : ℤ) = s - 1 := by
        have h5 : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
        rw [Finset.card_erase_of_mem hv, Nat.cast_sub h5, hs]; norm_num
      rw [Finset.sum_const, nsmul_eq_mul, h4] at h3
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    apply le_of_eq
    rw [← hs]; ring
  set c : ℤ := t * (k - j) with hc
  have hpt : ∀ w, 2 * c * a w - c * (c + 1) ≤ a w * a w - a w := by
    intro w
    have : 0 ≤ (a w - c) * (a w - c - 1) := by
      rcases le_or_gt (a w) c with h1 | h1
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith [Int.add_one_le_iff.mpr h1])
    linarith [this, mul_sub (a w - c) (a w - c) 1,
      show (a w - c) * (a w - c - 1) = a w * a w - a w - 2 * c * a w + c * (c + 1) by ring]
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ univ) => hpt w
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, hasum] at hsum
  have hc0 : 0 ≤ c := by
    rw [hc]; apply mul_nonneg <;> nlinarith
  have hmain : 2 * c * (s * (t * k + 1) + t * j ^ 2) - Fintype.card V * (c * (c + 1)) ≤
      t * (s * (s - 1)) := by
    have := mul_le_mul_of_nonneg_left hWdeg (show 0 ≤ 2 * c by linarith)
    linarith
  have hid : 2 * c * (s * (t * k + 1) + t * j ^ 2) - Fintype.card V * (c * (c + 1)) -
      t * (s * (s - 1)) =
      t * j * (t * (j + 1) * (k - j) - (t * j + 1) * (t * j ^ 2 + j - 1)) := by
    rw [hsval, hn, hc]; ring
  have hbr : 0 < t * (j + 1) * (k - j) - (t * j + 1) * (t * j ^ 2 + j - 1) := by
    have h1 : t * (j + 1) * (t * j ^ 2 + j + 1) ≤ t * (j + 1) * (k - j) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 0 ≤ t * (t - 1) * j ^ 2 := by
      have : 0 ≤ t - 1 := by linarith
      positivity
    have h3 : 0 ≤ (t - 1) * j := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have : 0 < t * j * (t * (j + 1) * (k - j) - (t * j + 1) * (t * j ^ 2 + j - 1)) := by
    positivity
  linarith

theorem extremal (h : Good A t) (ht1 : 1 ≤ t) (ht : Odd t) (k j : ℤ) (hk : Even k)
    (hj : 1 ≤ j) (hkj : t * j ^ 2 + 2 * j + 1 ≤ k)
    (hn : (Fintype.card V : ℤ) = k * (t * k + 1) + 1 - j) :
    j * (t * k + 1) < ∑ v, (t * k + 1 - deg A v) := by
  by_contra hD
  push Not at hD
  have h2 := step_two h ht k j hk hn
  have h3 := step_three h ht1 k j hj hkj hn hD
  have hk1 : 1 ≤ k := by nlinarith [sq_nonneg j]
  have htk : 0 ≤ t * k - 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hD htk
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t * j + 2 by nlinarith)
  rw [hn] at h2
  have h6 : (t * k + 1) * (k - t * j ^ 2 - j) ≤
      (t * j + 1) * (j - 1) + (t * j + 2) * (t * j ^ 2 - 1) := by nlinarith
  have h7 : t * (t * j ^ 2 + 2 * j + 1) + 1 ≤ t * k + 1 := by nlinarith
  have h8 : (t * (t * j ^ 2 + 2 * j + 1) + 1) * (j + 1) ≤
      (t * k + 1) * (k - t * j ^ 2 - j) :=
    mul_le_mul h7 (by linarith) (by linarith) (by linarith)
  have h9 : 0 ≤ t * (t - 1) * j ^ 2 := by
    have : 0 ≤ t - 1 := by linarith
    positivity
  have h10 : 0 < t * j := by positivity
  nlinarith

end weights

def ind {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (i : Fin k) (u v : Fin N) : ℤ :=
  if u ≠ v ∧ c s(u, v) = i then 1 else 0

theorem good_of_free {N k t : ℕ} (c : Sym2 (Fin N) → Fin k) (i : Fin k)
    (hfree : ¬ (completeBipartiteGraph (Fin 2) (Fin (t + 1))).IsContained (colourGraph c i)) :
    Good (ind c i) (t : ℤ) where
  zero_one u v := by unfold ind; split_ifs <;> simp
  symm u v := by unfold ind; rw [Sym2.eq_swap]; simp only [ne_comm]
  diag u := by simp [ind]
  codeg u v huv := by
    by_contra hcon
    push Not at hcon
    apply hfree
    have h1 : ∑ w, ind c i u w * ind c i v w =
        ((univ.filter fun w => (u ≠ w ∧ c s(u, w) = i) ∧ (v ≠ w ∧ c s(v, w) = i)).card : ℤ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold ind
      by_cases h1 : u ≠ w ∧ c s(u, w) = i <;> by_cases h2 : v ≠ w ∧ c s(v, w) = i <;> simp [h1, h2]
    rw [h1] at hcon
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (n := t + 1)
      (show t + 1 ≤ _ by exact_mod_cast hcon)
    have he : ∀ a : Fin (t + 1), (u ≠ T.orderEmbOfFin hTc a ∧ c s(u, T.orderEmbOfFin hTc a) = i) ∧
        (v ≠ T.orderEmbOfFin hTc a ∧ c s(v, T.orderEmbOfFin hTc a) = i) := fun a =>
      (Finset.mem_filter.mp (hT (T.orderEmbOfFin_mem hTc a))).2
    have hside : ∀ (b : Fin 2) (a : Fin (t + 1)),
        (colourGraph c i).Adj (if b = 0 then u else v) (T.orderEmbOfFin hTc a) := by
      intro b a
      by_cases hb : b = 0
      · rw [ite_eq_left hb]; exact (he a).1
      · rw [ite_eq_right hb]; exact (he a).2
    refine ⟨⟨⟨Sum.elim (fun b => if b = 0 then u else v) (T.orderEmbOfFin hTc), ?_⟩, ?_⟩⟩
    · rintro (a | a) (b | b) hab
      · simp at hab
      · exact hside a b
      · exact (hside b a).symm
      · simp at hab
    · rintro (a | a) (b | b) hab
      · simp only [RelHom.coeFn_mk, Sum.elim_inl] at hab
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · rw [ha, hb]
        · rw [ite_eq_left ha, ite_eq_right hb] at hab; exact absurd hab huv
        · rw [ite_eq_right ha, ite_eq_left hb] at hab; exact absurd hab.symm huv
        · have : a = b := by omega
          rw [this]
      · exact absurd hab (hside a b).ne
      · exact absurd hab.symm (hside b a).ne
      · simp only [RelHom.coeFn_mk, Sum.elim_inr] at hab
        rw [(T.orderEmbOfFin hTc).injective hab]

theorem sum_deg {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (v : Fin N) :
    ∑ i, deg (ind c i) v = N - 1 := by
  simp only [deg]
  rw [Finset.sum_comm]
  have h1 : ∀ w, ∑ i, ind c i v w = if v ≠ w then 1 else 0 := by
    intro w
    by_cases h : v = w
    · simp [ind, h]
    · simp [ind, h]
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (univ.filter fun w => v ≠ w) = univ.erase v := by
    ext w; simp [ne_comm]
  rw [h2, card_erase_cast, Fintype.card_fin]

theorem ramsey_le {k N : ℕ} {W : Type} {H : SimpleGraph W}
    (h : ∀ c : Sym2 (Fin N) → Fin k, ∃ i : Fin k, H.IsContained (colourGraph c i)) :
    ramseyNumber k H ≤ N :=
  Nat.sInf_le h

theorem even_colours (t k j : ℕ) (ht : Odd t) (hk : Even k) (hj : 1 ≤ j)
    (hkj : t * j ^ 2 + 2 * j + 1 ≤ k) :
    ramseyNumber k (completeBipartiteGraph (Fin 2) (Fin (t + 1))) + j ≤ t * k ^ 2 + k + 1 := by
  have hjle : j ≤ t * k ^ 2 + k + 1 := by nlinarith [Nat.zero_le (t * j ^ 2), Nat.zero_le (t * k ^ 2)]
  obtain ⟨N, hN⟩ : ∃ N, N + j = t * k ^ 2 + k + 1 := ⟨t * k ^ 2 + k + 1 - j, by omega⟩
  rw [← hN]
  apply Nat.add_le_add_right
  apply ramsey_le
  intro c
  by_contra hcon
  have hg : ∀ i, Good (ind c i) (t : ℤ) := fun i => good_of_free c i fun hi => hcon ⟨i, hi⟩
  have hNz : (N : ℤ) = k * (t * k + 1) + 1 - j := by
    have : ((N + j : ℕ) : ℤ) = ((t * k ^ 2 + k + 1 : ℕ) : ℤ) := by rw [hN]
    push_cast at this
    linear_combination this
  have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht.pos
  have hex : ∀ i, (j : ℤ) * (t * k + 1) + 1 ≤ ∑ v, ((t : ℤ) * k + 1 - deg (ind c i) v) := fun i =>
    Int.add_one_le_iff.mpr (extremal (hg i) ht1 (by exact_mod_cast ht) k j (by exact_mod_cast hk)
      (by exact_mod_cast hj) (by exact_mod_cast hkj) (by rw [Fintype.card_fin]; exact hNz))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => hex i
  rw [Finset.sum_comm] at hsum
  have h1 : ∀ v, ∑ i, ((t : ℤ) * k + 1 - deg (ind c i) v) = j := by
    intro v
    rw [Finset.sum_sub_distrib, sum_deg, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, hNz]
    ring
  simp only [h1] at hsum
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hNz] at hsum
  have hk0 : (1 : ℤ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hj0 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  nlinarith

end Erdos558.EvenColours
