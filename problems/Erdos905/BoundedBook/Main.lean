import Mathlib

namespace Erdos905.BoundedBook

open Finset SimpleGraph Classical

universe u

lemma few_inner {h b t I M a : ℤ} (hI : I ≤ b) (hM : M + 1 + a ^ 2 ≤ I) (hM0 : 0 ≤ M)
    (hb : h - a - M ≤ b) (ht : I * (h - a) - M * I ≤ t) : b * (h + 1 - b) ≤ t := by
  have ha : a ≤ a ^ 2 := by
    rcases le_or_gt a 0 with h0 | h0
    · nlinarith
    · nlinarith
  have h1 : 0 ≤ I * ((h - a - M) - (h + 1 - I)) := mul_nonneg (by nlinarith) (by linarith)
  have h2 : 0 ≤ (b - I) * (I + b - (h + 1)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma many_inner {n h b t I e : ℤ} (hn : n = 2 * h ∨ n = 2 * h + 1) (hh : 1 ≤ h)
    (he : n ^ 2 + 3 ≤ 4 * e) (hc : n ^ 2 * I + 4 * e ^ 2 ≤ 6 * t * n + n ^ 2 * e)
    (hI : b + 1 ≤ I) (hb : h ≤ 2 * b) : h * (I + 1) ≤ 3 * t := by
  have h1 : 3 * n ^ 2 ≤ 4 * e * (4 * e - n ^ 2) := by nlinarith [sq_nonneg n]
  have hn0 : 0 < n := by omega
  have h2 : n * (n * (4 * I + 3)) ≤ n * (24 * t) := by nlinarith
  have h3 := le_of_mul_le_mul_left h2 hn0
  rcases hn with rfl | rfl
  · have he' : h ^ 2 + 1 ≤ e := by
      have : (2 * h) ^ 2 = 4 * h ^ 2 := by ring
      omega
    have h4 : h ^ 2 ≤ e * (e - h ^ 2) := by nlinarith [sq_nonneg h]
    have h5 : (4 * h) * (h * (I + 1)) ≤ (4 * h) * (3 * t) := by nlinarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  · nlinarith

lemma window {h b t I : ℤ} (hh : 1 ≤ h) (hb : h + 1 ≤ 2 * b) (hI : b + 1 ≤ I)
    (h4 : h * (I + 1) ≤ 3 * t) (ht : t + 1 ≤ b * (h + 1 - b)) :
    6 ≤ h ∧ 4 * I < 3 * h + 2 ∧ I ≤ 3 * (h - b) + 1 := by
  have h1 : 2 * h * (2 * I - (h + 1)) + 9 + 3 * (2 * b - (h + 1)) ^ 2 ≤ h ^ 2 := by nlinarith
  have h2 : 6 ≤ h := by
    by_contra hc
    have : h ≤ 5 := by omega
    nlinarith [sq_nonneg (2 * b - (h + 1))]
  refine ⟨h2, ?_, ?_⟩
  · have h3 : h * (2 * (2 * I - (h + 1))) < h * h := by nlinarith [sq_nonneg (2 * b - (h + 1))]
    have := lt_of_mul_lt_mul_left h3 (by linarith)
    linarith
  · have h3 : h * (I + 1) < h * (3 * (h - b + 1)) := by
      by_cases hk : 0 ≤ h - b
      · nlinarith [mul_nonneg hk (by linarith : (0 : ℤ) ≤ h - b + 1)]
      · exfalso
        have : h + 1 - b ≤ 0 := by omega
        nlinarith
    have := lt_of_mul_lt_mul_left h3 (by linarith)
    linarith

lemma loaded {h b t I M W a : ℤ} (hh : 1 ≤ h) (hb : h + 1 ≤ 2 * b) (hbh : b ≤ h)
    (hI : b + 1 ≤ I) (ha : 0 ≤ a) (hM0 : 0 ≤ M) (hM : M + 1 + a ^ 2 ≤ I) (hW0 : 0 ≤ W)
    (h2 : I * (h - a) - M * W ≤ t)
    (h4 : h * (I + 1) ≤ 3 * t) (ht : t + 1 ≤ b * (h + 1 - b)) :
    b + 1 ≤ W ∧ (I - W) * (I - 1 - a) + 1 ≤ (I - b) * (I - 1 - (h - b)) := by
  obtain ⟨-, -, hk⟩ := window hh hb hI h4 ht
  have haa : 0 ≤ a * (a - 1) := by
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; simp
    · exact mul_nonneg ha (by omega)
  have hak : a ≤ h - b := by
    by_contra hc
    have : h - b + 1 ≤ a := by omega
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ h - b) (by linarith : (0 : ℤ) ≤ h - b)]
  have h6 : (I - W) * (I - 1 - a) + 1 ≤ (I - b) * (I - 1 - (h - b)) := by
    nlinarith [mul_nonneg hW0 (by linarith : 0 ≤ I - 1 - a ^ 2 - M), mul_nonneg haa hW0]
  refine ⟨?_, h6⟩
  by_contra hc
  have hW : W ≤ b := by omega
  have h7 : 0 ≤ (b - W) * (I - 1 - a) := mul_nonneg (by linarith) (by nlinarith)
  have h8 : 0 ≤ (I - b) * (h - b - a) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma rest_le {h b I W a : ℤ} (hh : 6 ≤ h) (hb : h + 1 ≤ 2 * b)
    (hI : 4 * I < 3 * h + 2) (ha : 0 ≤ a) (haI : a ^ 2 + 2 ≤ I) (hbW : b + 1 ≤ W)
    (h7 : (I - W) * (I - 1 - a) + 1 ≤ (I - b) * (I - 1 - (h - b))) :
    I - W ≤ 2 * W - (h + 1) := by
  by_contra hc
  set J := 2 * I - (h + 1) with hJ
  have hR : J < 3 * (I - W) := by linarith
  have h1 : 4 * ((I - b) * (I - 1 - (h - b))) = J ^ 2 - (2 * b - (h + 1)) ^ 2 := by
    rw [hJ]; ring
  have hx : 0 ≤ I - 1 - a := by nlinarith
  have hJ0 : 0 < J := by linarith
  have h2 : J * (4 * (I - 1 - a)) < J * (3 * J) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (I - W) - J) hx, sq_nonneg (2 * b - (h + 1))]
  have h3 := lt_of_mul_lt_mul_left h2 hJ0.le
  have h4 : 3 * h - 3 ≤ 8 * a := by omega
  nlinarith

lemma ends_zero {h w R β : ℤ} (hh : 6 ≤ h) (hw : 2 ≤ w) (hR : R ≤ w)
    (hm : 2 * (h + 1) * w + w ^ 2 + β ^ 2 + 20 ≤ 4 * (h + 1) + 4 * (w + 2 * R)) :
    w = 2 ∧ R = 2 := by
  have hβ := sq_nonneg β
  have hz : w = 2 := by
    by_contra hne
    have h3 : 3 ≤ w := by omega
    have := mul_pos (by linarith : 0 < w - 2) (by linarith : 0 < 2 * (h + 1) + w - 10)
    nlinarith
  subst hz
  exact ⟨rfl, by linarith⟩

lemma ends_one {h w R β ρ : ℤ} (hh : 6 ≤ h) (hw : 2 ≤ w) (hR0 : 0 ≤ R) (hR : R ≤ w)
    (hJ : 2 * (w + 2 * R) < h) (hρ : 1 + ρ ≤ w + R)
    (hm : 2 * (h + 1) * w + w ^ 2 + β ^ 2 + 4 ≤ 4 * (2 * w + R - ρ) + 8 * ρ) : False := by
  have hβ := sq_nonneg β
  have hww : 2 * w ≤ w ^ 2 := by nlinarith
  rcases le_or_gt 8 h with h8 | h8
  · have := mul_nonneg (by linarith : 0 ≤ h - 8) (by linarith : 0 ≤ w)
    linarith
  · have h0 : R = 0 := by omega
    have := mul_nonneg (by linarith : 0 ≤ h - 6) (by linarith : 0 ≤ w)
    linarith

lemma ends_two {h w R β ρ p : ℤ} (hw : 2 ≤ w) (hR0 : 0 ≤ R) (hR : R ≤ w)
    (hJ : 2 * (w + 2 * R) < h) (hh : 6 ≤ h) (hρ : 0 ≤ ρ) (hp : 2 ≤ p)
    (hm : 2 * (h + 1) * w + w ^ 2 + β ^ 2 + 4 ≤
      4 * p * (2 * w + R + 2 - ρ - 2 * p) + 8 * ρ) : False := by
  have hβ := sq_nonneg β
  have h12 : 0 ≤ ρ * (p - 2) := mul_nonneg hρ (by linarith)
  have hs := sq_nonneg (2 * w + R + 2 - 4 * p)
  have h13 : 2 * (2 * (h + 1) * w + w ^ 2 + β ^ 2 + 4) ≤ (2 * w + R + 2) ^ 2 := by linarith
  have h14 : (R + 2) * (R + 2) ≤ (R + 2) * (2 * w) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h15 : w * (4 * (h + 1)) < w * (2 * w + 6 * (R + 2)) := by linarith
  have h16 := lt_of_mul_lt_mul_left h15 (by linarith)
  linarith

lemma ends_sum {W I h ρ i₁ i₂ r₁ r₂ : ℤ} (hi : i₁ + i₂ = W) (h₁ : i₁ ≤ r₁)
    (h12 : r₁ ≤ r₂) (hr : 2 * h - I + ρ ≤ r₁ + r₂) (hp : r₁ ≤ W) :
    W ^ 2 - (W - r₁) * (3 * W + I - 2 * h - ρ - 2 * (W - r₁)) ≤ i₁ * r₁ + i₂ * r₂ := by
  have h1 : 0 ≤ (i₂ - (W - r₁)) * (r₂ - r₁) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (W - r₁) * (r₂ - (2 * h - I + ρ - r₁)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : i₁ = W - i₂ := by linarith
  subst h3
  linarith

lemma two_ends {h b t I M W a i₁ i₂ r₁ r₂ ρ : ℤ} (hh : 6 ≤ h) (hb : h + 1 ≤ 2 * b)
    (hI : 4 * I < 3 * h + 2) (ha : 0 ≤ a) (hM : M + 1 + a ^ 2 ≤ I) (hbW : b + 1 ≤ W)
    (hW : W ≤ I) (h7 : (I - W) * (I - 1 - a) + 1 ≤ (I - b) * (I - 1 - (h - b)))
    (hi : i₁ + i₂ = W) (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) (h₁ : i₁ ≤ r₁) (hρ : 0 ≤ ρ)
    (hρM : ρ + 1 ≤ M) (hr₁ : h - a - M + ρ ≤ r₁) (hr : 2 * h - M - 1 + ρ ≤ r₁ + r₂)
    (h12 : r₁ ≤ r₂) (h8 : i₁ * r₁ + i₂ * r₂ - 2 * ρ ≤ t) (ht : t + 1 ≤ b * (h + 1 - b)) :
    False := by
  have haa : a ≤ a ^ 2 := by nlinarith
  have ha0 := sq_nonneg a
  have hRw := rest_le hh hb hI ha (by linarith) hbW h7
  have hw2 : 2 ≤ 2 * W - (h + 1) := by linarith
  have hJ : 2 * ((2 * W - (h + 1)) + 2 * (I - W)) < h := by linarith
  rcases le_or_gt W r₁ with hp | hp
  · have h9 := mul_nonneg hi₁ (by linarith : 0 ≤ r₁ - W)
    have h9' := mul_nonneg hi₂ (by linarith : 0 ≤ r₂ - W)
    have h9'' : W ^ 2 = i₁ * W + i₂ * W := by rw [← hi]; ring
    obtain ⟨e1, e2⟩ := ends_zero (β := 2 * b - (h + 1)) hh hw2 hRw (by linarith)
    have hW' : W = I - 2 := by linarith
    have hh' : h = 2 * I - 7 := by linarith
    subst hW' hh'
    have h10 := sq_nonneg (b - (I - 3))
    nlinarith
  · have h9 := ends_sum hi h₁ h12 (by linarith : 2 * h - I + ρ ≤ r₁ + r₂) hp.le
    obtain ⟨p, hp'⟩ : ∃ p, p = W - r₁ := ⟨_, rfl⟩
    rw [← hp'] at h9
    have hpE : p + ρ ≤ (2 * W - (h + 1)) + (I - W) := by linarith
    have hp1 : 1 ≤ p := by omega
    rcases eq_or_lt_of_le hp1 with h1 | h1
    · subst h1
      exact ends_one (β := 2 * b - (h + 1)) hh hw2 (by linarith) hRw hJ hpE (by linarith)
    · exact ends_two (β := 2 * b - (h + 1)) (p := p) hw2 (by linarith) hRw hJ hh hρ h1
        (by linarith)

section Graph

variable {V : Type u} [Fintype V]

lemma sum_nbr (H : SimpleGraph V) (f : V → ℤ) :
    ∑ u, ∑ v ∈ H.neighborFinset u, (f u + f v) = 2 * ∑ u, (H.degree u : ℤ) * f u := by
  have h1 : ∑ u, ∑ v ∈ H.neighborFinset u, f v = ∑ u, ∑ v ∈ H.neighborFinset u, f u := by
    simp only [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [H.adj_comm]
  simp only [sum_add_distrib, h1, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

def opp (s : V → Bool) (v : V) : ℕ := #{u | s v ≠ s u}

lemma opp_add_opp (s : V → Bool) {x y : V} (h : s x ≠ s y) : opp s x + opp s y = Fintype.card V := by
  rw [opp, opp, ← card_univ, ← card_filter_add_card_filter_not (s := univ) fun u => s x ≠ s u]
  congr 2
  ext u
  simp only [mem_filter, mem_univ, true_and]
  cases hx : s x <;> cases hy : s y <;> cases hu : s u <;> simp_all

lemma product_le {α β n : ℕ} (h : α + β = n) (h' : α ≤ β) :
    2 * ((α : ℤ) * β) + 2 * (((n / 2 : ℕ) : ℤ) - α) ^ 2 ≤ 2 * ((n ^ 2 / 4 : ℕ) : ℤ) := by
  obtain ⟨a, ha⟩ : ∃ a, n / 2 = α + a := ⟨n / 2 - α, by omega⟩
  have ha0 : (0 : ℤ) ≤ a := by positivity
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have h1 : k = α + a := by omega
    have h2 : β = α + 2 * a := by omega
    have h3 : n ^ 2 / 4 = k ^ 2 := by
      have : n ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
      omega
    rw [h3, ha, h2, h1]
    push_cast
    nlinarith
  · have h1 : k = α + a := by omega
    have h2 : β = α + 2 * a + 1 := by omega
    have h3 : n ^ 2 / 4 = k ^ 2 + k := by
      have : n ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
      omega
    rw [h3, ha, h2, h1]
    push_cast
    nlinarith

lemma sizes (s : V → Bool) : ∃ a : ℤ, 0 ≤ a ∧ (∀ v, ((Fintype.card V / 2 : ℕ) : ℤ) - a ≤ opp s v) ∧
    ∑ v, (opp s v : ℤ) + 2 * a ^ 2 ≤ 2 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℤ) := by
  obtain ⟨α, hα⟩ : ∃ α, α = #{u | s u = true} := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = #{u | ¬ s u = true} := ⟨_, rfl⟩
  have hab : α + β = Fintype.card V := by
    rw [hα, hβ, card_filter_add_card_filter_not, card_univ]
  have ho : ∀ v, opp s v = if s v = true then β else α := by
    intro v
    rw [opp, hα, hβ]
    split_ifs with h
    · rw [h]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and]
      exact ne_comm
    · rw [Bool.not_eq_true] at h
      rw [h]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and]
      cases s u <;> decide
  have hs : ∑ v, (opp s v : ℤ) = 2 * ((α : ℤ) * β) := by
    have : ∑ v, opp s v = α * β + β * α := by
      simp only [ho, sum_ite, sum_const, smul_eq_mul, ← hα, ← hβ]
    have h2 := congrArg (Nat.cast : ℕ → ℤ) this
    push_cast at h2
    rw [h2]
    ring
  rcases le_total α β with h | h
  · refine ⟨((Fintype.card V / 2 : ℕ) : ℤ) - α, by omega, fun v => ?_, ?_⟩
    · rw [ho]; split_ifs <;> omega
    · rw [hs]; exact product_le hab h
  · refine ⟨((Fintype.card V / 2 : ℕ) : ℤ) - β, by omega, fun v => ?_, ?_⟩
    · rw [ho]; split_ifs <;> omega
    · rw [hs, mul_comm (α : ℤ)]; exact product_le (by omega) h

variable [DecidableEq V]

lemma degree_add_le (H : SimpleGraph V) {x y : V} (hxy : x ≠ y) (h : ¬ H.Adj x y) :
    H.degree x + H.degree y ≤ #H.edgeFinset := by
  rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree,
    ← card_union_of_disjoint]
  · exact card_le_card (union_subset (H.incidenceFinset_subset x) (H.incidenceFinset_subset y))
  · rw [Finset.disjoint_left]
    intro e he hf
    rw [mem_incidenceFinset] at he hf
    exact h (H.adj_of_mem_incidenceSet hxy he hf)

lemma outside (H : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    #(H.edgeFinset \ (H.incidenceFinset x ∪ H.incidenceFinset y)) + (H.degree x + H.degree y) ≤
      #H.edgeFinset + 1 := by
  have h1 := card_sdiff_add_card_eq_card
    (union_subset (H.incidenceFinset_subset x) (H.incidenceFinset_subset y))
  have h2 := card_union_add_card_inter (H.incidenceFinset x) (H.incidenceFinset y)
  have h3 : #(H.incidenceFinset x ∩ H.incidenceFinset y) ≤ 1 := by
    rw [← card_singleton s(x, y)]
    refine card_le_card fun e he => ?_
    rw [mem_inter, mem_incidenceFinset, mem_incidenceFinset] at he
    exact mem_singleton.2 (H.incidenceSet_inter_incidenceSet_subset hxy he)
  simp only [card_incidenceFinset_eq_degree] at h2
  omega

lemma ordered (G : SimpleGraph V) :
    ∑ x, ∑ y, ∑ z, (if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then (1 : ℤ) else 0) =
      6 * #(G.cliqueFinset 3) := by
  have h1 : #{p : V × V × V | G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2} =
      #(G.cliqueFinset 3) * 6 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => ({p.1, p.2.1, p.2.2} : Finset V))
      (t := G.cliqueFinset 3)]
    · refine sum_const_nat fun T hT => ?_
      rw [mem_cliqueFinset_iff, is3Clique_iff] at hT
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT
      have h2 : ({p ∈ ({p : V × V × V | G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧
          G.Adj p.2.1 p.2.2} : Finset (V × V × V)) |
          ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}} : Finset (V × V × V)) =
          {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
        ext ⟨x, y, z⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hxy, hxz, hyz⟩, hT⟩
          have hx : x ∈ ({a, b, c} : Finset V) := by rw [← hT]; simp
          have hy : y ∈ ({a, b, c} : Finset V) := by rw [← hT]; simp
          have hz : z ∈ ({a, b, c} : Finset V) := by rw [← hT]; simp
          have h3 := hxy.ne
          have h4 := hxz.ne
          have h5 := hyz.ne
          simp only [mem_insert, mem_singleton] at hx hy hz
          clear hT hxy hxz hyz
          grind
        · have e1 := hab.symm
          have e2 := hac.symm
          have e3 := hbc.symm
          rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          refine ⟨⟨by assumption, by assumption, by assumption⟩, ?_⟩ <;>
          · ext v
            grind
      have h3 := hab.ne
      have h4 := hac.ne
      have h5 := hbc.ne
      rw [h2]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> grind
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      rw [mem_coe, mem_cliqueFinset_iff]
      exact is3Clique_triple_iff.2 hp
  have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
  rw [card_filter] at h2
  push_cast at h2
  rw [Fintype.sum_prod_type] at h2
  simp only [Fintype.sum_prod_type] at h2
  rw [h2]
  ring

def inner (G : SimpleGraph V) (s : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s u = s v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def cross (G : SimpleGraph V) (s : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s u ≠ s v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def missing (G : SimpleGraph V) (s : V → Bool) : SimpleGraph V where
  Adj u v := ¬ G.Adj u v ∧ s u ≠ s v
  symm := ⟨fun _ _ h => ⟨fun h' => h.1 h'.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

noncomputable def codeg (G : SimpleGraph V) (s : V → Bool) (u v : V) : ℕ :=
  #((cross G s).neighborFinset u ∩ (cross G s).neighborFinset v)

variable (G : SimpleGraph V) (s : V → Bool)

lemma inner_add_cross (v : V) :
    (inner G s).degree v + (cross G s).degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rw [← card_union_of_disjoint]
  · congr 1
    ext u
    rw [mem_union, mem_filter, mem_filter, mem_filter]
    simp only [inner, cross, mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro u h1 h2
    exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2

lemma cross_add_missing (v : V) :
    (cross G s).degree v + (missing G s).degree v = opp s v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, opp]
  rw [← card_union_of_disjoint]
  · congr 1
    ext u
    rw [mem_union, mem_filter, mem_filter, mem_filter]
    simp only [missing, cross, mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro u h1 h2
    exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2.1

lemma codeg_sum :
    ∑ u, ∑ v ∈ (inner G s).neighborFinset u, (codeg G s u v : ℤ) ≤ 2 * #(G.cliqueFinset 3) := by
  obtain ⟨f, hf⟩ : ∃ f : V → V → V → ℤ, f = fun x y z =>
      if (inner G s).Adj x y ∧ (cross G s).Adj x z ∧ (cross G s).Adj y z then 1 else 0 := ⟨_, rfl⟩
  have h1 : ∑ u, ∑ v ∈ (inner G s).neighborFinset u, (codeg G s u v : ℤ) =
      ∑ x, ∑ y, ∑ z, f x y z := by
    refine sum_congr rfl fun u _ => ?_
    rw [neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [codeg, neighborFinset_eq_filter, neighborFinset_eq_filter, ← filter_and, card_filter]
      push_cast
      refine sum_congr rfl fun w _ => ?_
      simp only [hf, h, true_and]
    · simp [hf, h]
  have h2 : ∑ x, ∑ y, ∑ z, f y z x = ∑ x, ∑ y, ∑ z, f x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  have h3 : ∑ x, ∑ y, ∑ z, f z x y = ∑ x, ∑ y, ∑ z, f x y z :=
    (sum_congr rfl fun x _ => sum_comm).trans sum_comm
  have h4 : ∀ x y z, f x y z + f y z x + f z x y ≤
      if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then (1 : ℤ) else 0 := by
    intro x y z
    have e1 := G.adj_comm x y
    have e2 := G.adj_comm x z
    have e3 := G.adj_comm y z
    simp only [hf, inner, cross]
    grind
  have h5 := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) =>
    sum_le_sum fun z (_ : z ∈ univ) => h4 x y z
  rw [ordered] at h5
  simp only [sum_add_distrib] at h5
  rw [h2, h3] at h5
  rw [h1]
  linarith

lemma codeg_ge {u v : V} (h : (inner G s).Adj u v) :
    opp s u ≤ codeg G s u v + (missing G s).degree u + (missing G s).degree v := by
  have h1 := cross_add_missing G s u
  have h2 := cross_add_missing G s v
  have h3 : opp s v = opp s u := by rw [opp, opp, h.2]
  have h4 := card_union_add_card_inter ((cross G s).neighborFinset u) ((cross G s).neighborFinset v)
  have h5 : #((cross G s).neighborFinset u ∪ (cross G s).neighborFinset v) ≤ opp s u := by
    refine card_le_card fun w hw => ?_
    rw [mem_union, mem_neighborFinset, mem_neighborFinset] at hw
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hw with hw | hw
    · exact hw.2
    · rw [h.2]; exact hw.2
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h4
  unfold codeg
  omega

lemma edge_count : 2 * #G.edgeFinset + 2 * #(missing G s).edgeFinset =
    2 * #(inner G s).edgeFinset + ∑ v, opp s v := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges,
    ← sum_degrees_eq_twice_card_edges, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have := inner_add_cross G s v
  have := cross_add_missing G s v
  omega

lemma pay {L W : ℤ} (hL : ∀ v, L ≤ opp s v)
    (hW : ∀ x y, (missing G s).Adj x y →
      ((inner G s).degree x : ℤ) + (inner G s).degree y ≤ W) :
    #(inner G s).edgeFinset * L - #(missing G s).edgeFinset * W ≤ #(G.cliqueFinset 3) := by
  have h1 := codeg_sum G s
  have h2 : ∑ u, ∑ v ∈ (inner G s).neighborFinset u,
      (L - (((missing G s).degree u : ℤ) + (missing G s).degree v)) ≤
      ∑ u, ∑ v ∈ (inner G s).neighborFinset u, (codeg G s u v : ℤ) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
    have := codeg_ge G s ((mem_neighborFinset _ _ _).1 hv)
    have := hL u
    omega
  have h3 := sum_nbr (inner G s) fun u => ((missing G s).degree u : ℤ)
  have h4 := sum_nbr (missing G s) fun u => ((inner G s).degree u : ℤ)
  have h5 : ∑ u, ∑ v ∈ (missing G s).neighborFinset u,
      (((inner G s).degree u : ℤ) + (inner G s).degree v) ≤
      ∑ u, ∑ v ∈ (missing G s).neighborFinset u, W :=
    sum_le_sum fun u _ => sum_le_sum fun v hv => hW u v ((mem_neighborFinset _ _ _).1 hv)
  have h6 : ∑ u, ((inner G s).degree u : ℤ) * (missing G s).degree u =
      ∑ u, ((missing G s).degree u : ℤ) * (inner G s).degree u :=
    sum_congr rfl fun u _ => mul_comm _ _
  have h7 := congrArg (Nat.cast : ℕ → ℤ) (inner G s).sum_degrees_eq_twice_card_edges
  have h8 := congrArg (Nat.cast : ℕ → ℤ) (missing G s).sum_degrees_eq_twice_card_edges
  push_cast at h7 h8
  simp only [sum_sub_distrib, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
    ← sum_mul] at h2 h5
  rw [h7] at h2
  rw [h8] at h5
  linarith

noncomputable def lost (x : V) : Finset (V × V) :=
  {p ∈ (inner G s).neighborFinset x ×ˢ (cross G s).neighborFinset x | ¬ G.Adj p.1 p.2}

lemma star (x : V) :
    ∑ v ∈ (inner G s).neighborFinset x, codeg G s x v + #(lost G s x) =
      (inner G s).degree x * (cross G s).degree x := by
  have h1 := card_filter_add_card_filter_not
    (s := (inner G s).neighborFinset x ×ˢ (cross G s).neighborFinset x)
    (fun p : V × V => G.Adj p.1 p.2)
  rw [card_product, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h1
  rw [← h1, lost]
  congr 1
  rw [card_filter, sum_product]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_neighborFinset] at hv
  rw [codeg, ← card_filter]
  congr 1
  ext w
  rw [mem_inter, mem_filter, mem_neighborFinset, mem_neighborFinset]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.1, h.2, by rw [← hv.2]; exact h.1.2⟩

lemma lost_le {x y : V} (h : (missing G s).Adj x y) :
    #(lost G s x) + ((missing G s).degree x + (missing G s).degree y) ≤
      #(missing G s).edgeFinset + 1 := by
  refine le_trans (Nat.add_le_add_right ?_ _) (outside (missing G s) h.ne)
  have hl : ∀ p ∈ lost G s x, ((inner G s).Adj x p.1 ∧ (cross G s).Adj x p.2) ∧
      ¬ G.Adj p.1 p.2 := by
    intro p hp
    rw [lost, mem_filter, mem_product, mem_neighborFinset, mem_neighborFinset] at hp
    exact hp
  refine card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl p (mem_coe.1 hp)
    rw [mem_coe, mem_sdiff, mem_union, mem_incidenceFinset, mem_incidenceFinset, mem_edgeFinset]
    refine ⟨⟨h3, by rw [← h1.2]; exact h2.2⟩, ?_⟩
    rintro (hc | hc)
    · rcases Sym2.mem_iff.1 hc.2 with h4 | h4
      · exact h1.ne h4
      · exact h2.ne h4
    · rcases Sym2.mem_iff.1 hc.2 with h4 | h4
      · exact h.2 (by rw [h4]; exact h1.2)
      · exact h.1 (by rw [h4]; exact h2.1)
  · intro p hp q hq hpq
    obtain ⟨⟨h1, h2⟩, -⟩ := hl p (mem_coe.1 hp)
    obtain ⟨⟨h3, h4⟩, -⟩ := hl q (mem_coe.1 hq)
    rcases Sym2.eq_iff.1 hpq with h5 | h5
    · exact Prod.ext h5.1 h5.2
    · exact absurd (by rw [← h5.1]; exact h1.2) h4.2

lemma two_stars {x y : V} (h : (missing G s).Adj x y) :
    ∑ v ∈ (inner G s).neighborFinset x, codeg G s x v +
      ∑ v ∈ (inner G s).neighborFinset y, codeg G s y v ≤ #(G.cliqueFinset 3) := by
  obtain ⟨F, hF⟩ : ∃ F : V → V → ℕ, F = fun u v =>
      if (inner G s).Adj u v then codeg G s u v else 0 := ⟨_, rfl⟩
  have hs : ∀ u, ∑ v ∈ (inner G s).neighborFinset u, codeg G s u v = ∑ v, F u v := by
    intro u
    rw [neighborFinset_eq_filter, sum_filter, hF]
  have hc : ∀ u v, F u v = F v u := by
    intro u v
    simp only [hF, codeg, (inner G s).adj_comm u v,
      inter_comm ((cross G s).neighborFinset u)]
  have hd : ∀ u, F u u = 0 := by
    intro u
    simp only [hF, SimpleGraph.irrefl, ite_false]
  have hxy : F x y = 0 := by
    have : ¬ (inner G s).Adj x y := fun h' => h.2 h'.2
    simp only [hF, this, ite_false]
  have hyx : F y x = 0 := by rw [hc, hxy]
  have hne := h.ne
  have h1 : ∀ u v, ((if u = x then F x v else 0) + (if u = y then F y v else 0)) +
      ((if v = x then F x u else 0) + (if v = y then F y u else 0)) ≤ F u v := by
    intro u v
    have e1 := hd x
    have e2 := hd y
    have e3 := hc u v
    grind
  have h2 := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => h1 u v
  have h3 : ∑ u, ∑ v ∈ (inner G s).neighborFinset u, codeg G s u v ≤ 2 * #(G.cliqueFinset 3) := by
    exact_mod_cast codeg_sum G s
  have h4 : ∀ z, ∑ u, ∑ v, (if u = z then F z v else 0) = ∑ v, F z v := by
    intro z
    rw [sum_comm]
    simp
  have h5 : ∀ z, ∑ u, ∑ v, (if v = z then F z u else 0) = ∑ v, F z v := by
    intro z
    simp
  simp only [sum_add_distrib, h4, h5, ← hs] at h2
  omega

lemma ends_count {x y : V} (h : (missing G s).Adj x y) :
    (inner G s).degree x * (cross G s).degree x + (inner G s).degree y * (cross G s).degree y +
      2 * ((missing G s).degree x + (missing G s).degree y) ≤
      #(G.cliqueFinset 3) + 2 * (#(missing G s).edgeFinset + 1) := by
  have h1 := star G s x
  have h2 := star G s y
  have h3 := lost_le G s h
  have h4 := lost_le G s h.symm
  have h5 := two_stars G s h
  omega

lemma flip (x : V) :
    #(inner G (Function.update s x (!s x))).edgeFinset + (inner G s).degree x ≤
      #(inner G s).edgeFinset + (cross G s).degree x := by
  have h1 : (inner G (Function.update s x (!s x))).edgeFinset ⊆
      ((inner G s).edgeFinset \ (inner G s).incidenceFinset x) ∪
        (cross G s).incidenceFinset x := by
    refine fun e => Sym2.ind (fun u w hw => ?_) e
    rw [mem_edgeFinset, mem_edgeSet] at hw
    obtain ⟨hw1, hw2⟩ := hw
    rw [mem_union, mem_sdiff, mem_incidenceFinset, mem_incidenceFinset, mem_edgeFinset]
    by_cases hu : u = x
    · subst hu
      rw [Function.update_self, Function.update_of_ne hw1.ne'] at hw2
      refine Or.inr ⟨⟨hw1, ?_⟩, Sym2.mem_mk_left _ _⟩
      rw [← hw2]
      cases s u <;> decide
    · by_cases hv : w = x
      · subst hv
        rw [Function.update_self, Function.update_of_ne hw1.ne] at hw2
        refine Or.inr ⟨⟨hw1, ?_⟩, Sym2.mem_mk_right _ _⟩
        rw [hw2]
        cases s w <;> decide
      · rw [Function.update_of_ne hu, Function.update_of_ne hv] at hw2
        refine Or.inl ⟨⟨hw1, hw2⟩, fun hc => ?_⟩
        rcases Sym2.mem_iff.1 hc.2 with h4 | h4
        · exact hu h4.symm
        · exact hv h4.symm
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_sdiff_add_card_eq_card ((inner G s).incidenceFinset_subset x)
  rw [card_incidenceFinset_eq_degree] at h2 h3
  omega

lemma average [Nonempty V] : ∃ s : V → Bool,
    (Fintype.card V : ℤ) * #(inner G s).edgeFinset ≤ 6 * #(G.cliqueFinset 3) +
      Fintype.card V * #G.edgeFinset - ∑ v, (G.degree v : ℤ) ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : V → V → ℤ, A = fun u v => if G.Adj u v then 1 else 0 := ⟨_, rfl⟩
  have hd : ∀ u, ∑ w, A u w = G.degree u := by
    intro u
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter, hA]
    push_cast
    rfl
  have hc : ∀ u v, A u v = A v u := by
    intro u v
    simp only [hA, G.adj_comm u v]
  have he : ∑ u, (G.degree u : ℤ) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h1 : ∀ v, (2 * #(inner G fun u => decide (G.Adj v u)).edgeFinset : ℤ) =
      ∑ u, ∑ w, (A u w - A v u * A u w - A v w * A w u + 2 * (A v u * A v w * A u w)) := by
    intro v
    have := congrArg (Nat.cast : ℕ → ℤ)
      (inner G fun u => decide (G.Adj v u)).sum_degrees_eq_twice_card_edges
    push_cast at this
    rw [← this]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    simp only [hA, inner, G.adj_comm w u, decide_eq_decide]
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v u <;> by_cases h3 : G.Adj v w <;>
      simp [h1, h2, h3]
  have h2 : ∑ v, ∑ u, ∑ w, A v u * A u w = ∑ u, (G.degree u : ℤ) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [← mul_sum, hd]
    rw [← sum_mul, sq]
    congr 1
    rw [← hd]
    exact sum_congr rfl fun v _ => hc v u
  have h3 : ∑ v, ∑ u, ∑ w, A v w * A w u = ∑ u, (G.degree u : ℤ) ^ 2 := by
    rw [← h2]
    exact sum_congr rfl fun v _ => sum_comm
  have h4 : ∑ v, ∑ u, ∑ w, A v u * A v w * A u w = 6 * #(G.cliqueFinset 3) := by
    rw [← ordered]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    simp only [hA]
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v u <;> by_cases h3 : G.Adj v w <;>
      simp [h1, h2, h3]
  have h5 : ∑ v, (2 * #(inner G fun u => decide (G.Adj v u)).edgeFinset : ℤ) =
      2 * (6 * #(G.cliqueFinset 3) + Fintype.card V * #G.edgeFinset -
        ∑ v, (G.degree v : ℤ) ^ 2) := by
    simp only [h1, sum_add_distrib, sum_sub_distrib]
    rw [h2, h3]
    simp only [← mul_sum, h4, hd, he, sum_const, card_univ, nsmul_eq_mul]
    ring
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun v => (Fintype.card V : ℤ) *
      (2 * #(inner G fun u => decide (G.Adj v u)).edgeFinset))
    (g := fun _ => 2 * (6 * #(G.cliqueFinset 3) + Fintype.card V * #G.edgeFinset -
        ∑ v, (G.degree v : ℤ) ^ 2)) (by
      rw [← mul_sum, h5, sum_const, card_univ, nsmul_eq_mul])
  exact ⟨fun u => decide (G.Adj v u), by linarith⟩

lemma edge_triangles {u v : V} (h : G.Adj u v) :
    #{T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T} = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  symm
  refine card_bij (fun w _ => {u, v, w}) ?_ ?_ ?_
  · intro w hw
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    exact mem_filter.2 ⟨mem_cliqueFinset_iff.2 (is3Clique_triple_iff.2 ⟨h, hw.1, hw.2⟩),
      by simp, by simp⟩
  · intro w hw z hz hwz
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    have h1 : w ∈ ({u, v, z} : Finset V) := by rw [← hwz]; simp
    simpa [hw.1.ne', hw.2.ne'] using h1
  · intro T hT
    rw [mem_filter, mem_cliqueFinset_iff] at hT
    obtain ⟨hT, hu, hv⟩ := hT
    have hv' : v ∈ T.erase u := mem_erase.2 ⟨h.ne', hv⟩
    have h1 : #((T.erase u).erase v) = 1 := by
      rw [card_erase_of_mem hv', card_erase_of_mem hu, hT.card_eq]
    obtain ⟨w, hw⟩ := card_eq_one.1 h1
    have e : ({u, v, w} : Finset V) = T := by
      rw [← hw, insert_erase hv', insert_erase hu]
    rw [← e] at hT
    have h2 := is3Clique_triple_iff.1 hT
    exact ⟨w, by rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact h2.2, e⟩

lemma large_book (b : ℕ) (hb : b ≤ Fintype.card V / 2) (h2b : Fintype.card V / 2 + 1 ≤ 2 * b)
    (he : Fintype.card V ^ 2 / 4 + 1 ≤ #G.edgeFinset)
    (hbook : ∀ u v, G.Adj u v → #(G.neighborFinset u ∩ G.neighborFinset v) ≤ b) :
    (b : ℤ) * ((Fintype.card V / 2 : ℕ) + 1 - b) ≤ #(G.cliqueFinset 3) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨s₀, hs₀⟩ := average G
  obtain ⟨s, -, hs⟩ := exists_min_image (univ : Finset (V → Bool))
    (fun s => #(inner G s).edgeFinset) univ_nonempty
  obtain ⟨a, ha0, haL, haS⟩ := sizes s
  have hcount := congrArg (Nat.cast : ℕ → ℤ) (edge_count G s)
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => (G.degree v : ℤ))
  have hdeg := congrArg (Nat.cast : ℕ → ℤ) G.sum_degrees_eq_twice_card_edges
  push_cast at hcount hdeg
  rw [hdeg, card_univ] at hcs
  have hmin : ((#(inner G s).edgeFinset : ℕ) : ℤ) ≤ #(inner G s₀).edgeFinset := by
    exact_mod_cast hs s₀ (mem_univ _)
  have hWI : ∀ x y, (missing G s).Adj x y → ((inner G s).degree x : ℤ) + (inner G s).degree y ≤
      #(inner G s).edgeFinset := by
    intro x y hxy
    exact_mod_cast degree_add_le (inner G s) hxy.ne fun h' => hxy.2 h'.2
  have hpayI := pay G s haL hWI
  have hflip : ∀ x, (inner G s).degree x ≤ (cross G s).degree x := by
    intro x
    have h1 := flip G s x
    have h2 := hs (Function.update s x (!s x)) (mem_univ _)
    omega
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = n / 2 := ⟨_, rfl⟩
  have hopp : ∀ x y, s x ≠ s y → opp s x + opp s y = n := by
    rw [hn]; exact fun x y => opp_add_opp s
  rw [← hn] at hb h2b he hs₀ haL haS hcs hpayI ⊢
  rw [← hh] at hb h2b haL hpayI ⊢
  have he' : (n : ℤ) ^ 2 + 3 ≤ 4 * #G.edgeFinset := by
    have : n ^ 2 + 3 ≤ 4 * (n ^ 2 / 4 + 1) := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · have : n ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
        omega
      · have : n ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
        omega
    exact_mod_cast this.trans (Nat.mul_le_mul_left 4 he)
  have hn2 : (n : ℤ) = 2 * h ∨ (n : ℤ) = 2 * h + 1 := by omega
  have hbz : (b : ℤ) ≤ h := by exact_mod_cast hb
  have h2bz : (h : ℤ) + 1 ≤ 2 * b := by exact_mod_cast h2b
  have hez : ((n ^ 2 / 4 : ℕ) : ℤ) + 1 ≤ #G.edgeFinset := by exact_mod_cast he
  have hM : ((#(missing G s).edgeFinset : ℕ) : ℤ) + 1 + a ^ 2 ≤ #(inner G s).edgeFinset := by
    linarith
  have hM0 : (0 : ℤ) ≤ #(missing G s).edgeFinset := by positivity
  have hc : (n : ℤ) ^ 2 * #(inner G s).edgeFinset + 4 * (#G.edgeFinset : ℤ) ^ 2 ≤
      6 * #(G.cliqueFinset 3) * n + n ^ 2 * #G.edgeFinset := by
    have hn0 : (0 : ℤ) ≤ n := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmin (mul_nonneg hn0 hn0)
    have h2 := mul_le_mul_of_nonneg_left hs₀ hn0
    linarith
  have hbL : (h : ℤ) - a - #(missing G s).edgeFinset ≤ b := by
    have h1 : 0 < #(inner G s).edgeFinset := by
      have := sq_nonneg a
      omega
    obtain ⟨e, he⟩ := card_pos.1 h1
    revert he
    refine Sym2.ind (fun u v huv => ?_) e
    rw [mem_edgeFinset, mem_edgeSet] at huv
    have h2 := codeg_ge G s huv
    have h3 := degree_add_le (missing G s) huv.ne fun h' => h'.1 huv.1
    have h4 : codeg G s u v ≤ b := by
      refine le_trans (card_le_card fun w hw => ?_) (hbook u v huv.1)
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw ⊢
      exact ⟨hw.1.1, hw.2.1⟩
    have h5 := haL u
    omega
  by_contra hcon
  have ht : ((#(G.cliqueFinset 3) : ℕ) : ℤ) + 1 ≤ b * (h + 1 - b) := by linarith
  have hI : (b : ℤ) + 1 ≤ #(inner G s).edgeFinset := by
    by_contra hI
    exact hcon (few_inner (by linarith) hM hM0 hbL hpayI)
  have h4 := many_inner hn2 (by linarith) he' hc hI (by linarith)
  obtain ⟨h6, hI4, -⟩ := window (by linarith) h2bz hI h4 ht
  have key : ∀ x y, (missing G s).Adj x y →
      (∀ x' y', (missing G s).Adj x' y' → ((inner G s).degree x' : ℤ) + (inner G s).degree y' ≤
        (inner G s).degree x + (inner G s).degree y) →
      (cross G s).degree x ≤ (cross G s).degree y → False := by
    intro x y hxy hmax hr
    obtain ⟨hbW, h7⟩ := loaded (by linarith) h2bz hbz hI ha0 hM0 hM (by positivity)
      (pay G s haL hmax) h4 ht
    have e1 := ends_count G s hxy
    have e2 := lost_le G s hxy
    have e3 : 0 < (missing G s).degree x :=
      ((missing G s).degree_pos_iff_exists_adj x).2 ⟨y, hxy⟩
    have e4 : 0 < (missing G s).degree y :=
      ((missing G s).degree_pos_iff_exists_adj y).2 ⟨x, hxy.symm⟩
    have e5 := cross_add_missing G s x
    have e6 := cross_add_missing G s y
    have e7 := hopp x y hxy.2
    have e8 := haL x
    have e9 := hflip x
    refine two_ends (i₁ := (inner G s).degree x) (i₂ := (inner G s).degree y)
      (r₁ := (cross G s).degree x) (r₂ := (cross G s).degree y)
      (ρ := #(missing G s).edgeFinset + 1 -
      ((missing G s).degree x + (missing G s).degree y)) h6 h2bz hI4 ha0 hM hbW (hWI x y hxy) h7
      rfl (by positivity) (by positivity) (by exact_mod_cast e9) (by omega) (by omega) (by omega)
      (by omega) (by exact_mod_cast hr) ?_ ht
    have e10 := (Nat.cast_le (α := ℤ)).2 e1
    push_cast at e10
    linarith
  by_cases hm : ∃ p : V × V, (missing G s).Adj p.1 p.2
  · obtain ⟨p, hp⟩ := hm
    obtain ⟨q, hq, hmax⟩ := exists_max_image ({p | (missing G s).Adj p.1 p.2} : Finset (V × V))
      (fun p => (inner G s).degree p.1 + (inner G s).degree p.2) ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    have hq' := (mem_filter.1 hq).2
    have hmax' : ∀ x y, (missing G s).Adj x y → (inner G s).degree x + (inner G s).degree y ≤
        (inner G s).degree q.1 + (inner G s).degree q.2 :=
      fun x y hxy => hmax (x, y) (mem_filter.2 ⟨mem_univ _, hxy⟩)
    rcases le_total ((cross G s).degree q.1) ((cross G s).degree q.2) with hr | hr
    · exact key q.1 q.2 hq' (fun x y hxy => by exact_mod_cast hmax' x y hxy) hr
    · exact key q.2 q.1 hq'.symm
        (fun x y hxy => by rw [add_comm (((inner G s).degree q.2 : ℕ) : ℤ)]
                           exact_mod_cast hmax' x y hxy) hr
  · have h1 := pay G s (W := 0) haL fun x y hxy => absurd ⟨(x, y), hxy⟩ hm
    have h2 := (loaded (by linarith) h2bz hbz hI ha0 hM0 hM le_rfl h1 h4 ht).1
    linarith

lemma lower (b : ℕ) (hb : b ≤ Fintype.card V / 2)
    (he : Fintype.card V ^ 2 / 4 + 1 ≤ #G.edgeFinset)
    (hbook : ∀ u v, G.Adj u v → #(G.neighborFinset u ∩ G.neighborFinset v) ≤ b) :
    b * (Fintype.card V / 2 + 1 - b) ≤ #(G.cliqueFinset 3) := by
  have h1 : ∀ c : ℕ, b ≤ c → c ≤ Fintype.card V / 2 → Fintype.card V / 2 + 1 ≤ 2 * c →
      c * (Fintype.card V / 2 + 1 - c) ≤ #(G.cliqueFinset 3) := by
    intro c hbc hc h2c
    have h2 := large_book G c hc h2c he fun u v huv => (hbook u v huv).trans hbc
    have h3 : ((Fintype.card V / 2 + 1 - c : ℕ) : ℤ) = (Fintype.card V / 2 : ℕ) + 1 - c := by
      omega
    rw [← h3] at h2
    exact_mod_cast h2
  rcases le_or_gt (Fintype.card V / 2 + 1) (2 * b) with h2 | h2
  · exact h1 b le_rfl hb h2
  · rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
    · obtain ⟨c, hc⟩ : ∃ c, c = (Fintype.card V / 2 + 2) / 2 := ⟨_, rfl⟩
      refine le_trans ?_ (h1 c (by omega) (by omega) (by omega))
      obtain ⟨d, hd⟩ : ∃ d, Fintype.card V / 2 + 1 = b + c + d :=
        ⟨Fintype.card V / 2 + 1 - (b + c), by omega⟩
      have e1 : Fintype.card V / 2 + 1 - b = c + d := by omega
      have e2 : Fintype.card V / 2 + 1 - c = b + d := by omega
      have e3 : b * d ≤ c * d := Nat.mul_le_mul_right d (by omega)
      rw [e1, e2, mul_add, mul_add, mul_comm c b]
      omega

end Graph

def wt {p q : ℕ} (b c : ℕ) : Option (Fin p ⊕ Fin q) → Option (Fin p ⊕ Fin q) → ℤ
  | none, some (.inl i) => if (i : ℕ) < b then 1 else 0
  | none, some (.inr j) => if (j : ℕ) < c then 1 else 0
  | some (.inl i), none => if (i : ℕ) < b then 1 else 0
  | some (.inr j), none => if (j : ℕ) < c then 1 else 0
  | some (.inl _), some (.inr _) => 1
  | some (.inr _), some (.inl _) => 1
  | _, _ => 0

lemma count_lt {p b : ℕ} (hb : b ≤ p) :
    ∑ i : Fin p, (if (i : ℕ) < b then (1 : ℤ) else 0) = b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < b then (1 : ℤ) else 0) p, ← sum_filter]
  have : ({i ∈ range p | i < b} : Finset ℕ) = range b := by
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  rw [this]
  simp

lemma wt_book {p q b c : ℕ} (hb : b ≤ p) (hc : c ≤ q) (hcb : c ≤ b) (hb1 : 1 ≤ b)
    (x y : Option (Fin p ⊕ Fin q)) (h : wt b c x y = 1) : ∑ z, wt b c x z * wt b c y z ≤ b := by
  have hcz : (c : ℤ) ≤ b := by exact_mod_cast hcb
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb1
  rcases x with _ | i | i <;> rcases y with _ | j | j <;>
    simp only [wt, zero_ne_one, ite_eq_left_iff, imp_false, not_not] at h <;>
    simp only [Fintype.sum_option, Fintype.sum_sum_type, wt, mul_zero, zero_mul, mul_one, one_mul,
      sum_const_zero, add_zero, zero_add, count_lt hb, count_lt hc] <;>
    first | linarith | (split_ifs <;> linarith)

lemma sharp (n b : ℕ) (hn : 6 ≤ n) (h1 : n / 2 + 1 ≤ 2 * b) (h2 : b ≤ n / 2) :
    ∃ G : SimpleGraph (Fin n), #G.edgeFinset = n ^ 2 / 4 + 1 ∧
      (∀ u v, G.Adj u v → #(G.neighborFinset u ∩ G.neighborFinset v) ≤ b) ∧
      (∃ u v, G.Adj u v ∧ #(G.neighborFinset u ∩ G.neighborFinset v) = b) ∧
      #(G.cliqueFinset 3) = b * (n / 2 + 1 - b) := by
  obtain ⟨p, hp⟩ : ∃ p, p = n / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n - 1 - p := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = p + 1 - b := ⟨_, rfl⟩
  have hbp : b ≤ p := by omega
  have hcq : c ≤ q := by omega
  have e : Fin n ≃ Option (Fin p ⊕ Fin q) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    omega)
  have hsym : ∀ x y : Option (Fin p ⊕ Fin q), wt b c x y = wt b c y x := by
    rintro (_ | i | i) (_ | j | j) <;> rfl
  have hirr : ∀ x : Option (Fin p ⊕ Fin q), wt b c x x = 0 := by
    rintro (_ | i | i) <;> rfl
  have h01 : ∀ x y : Option (Fin p ⊕ Fin q), wt b c x y = 0 ∨ wt b c x y = 1 := by
    rintro (_ | i | i) (_ | j | j) <;> simp only [wt] <;> first | tauto | (split_ifs <;> tauto)
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n), ∀ u v, G.Adj u v ↔ wt b c (e u) (e v) = 1 :=
    ⟨⟨fun u v => wt b c (e u) (e v) = 1, ⟨fun u v h => by rw [hsym]; exact h⟩,
      ⟨fun u h => by rw [hirr] at h; exact zero_ne_one h⟩⟩, fun _ _ => Iff.rfl⟩
  have hA : ∀ u v, (if G.Adj u v then (1 : ℤ) else 0) = wt b c (e u) (e v) := by
    intro u v
    rcases h01 (e u) (e v) with h | h <;> simp [hG, h]
  have hN : ∀ u v, ((#(G.neighborFinset u ∩ G.neighborFinset v) : ℕ) : ℤ) =
      ∑ z, wt b c (e u) z * wt b c (e v) z := by
    intro u v
    rw [← e.sum_comp, neighborFinset_eq_filter, neighborFinset_eq_filter, ← filter_and,
      card_filter]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [← hA, ← hA]
    by_cases h3 : G.Adj u w <;> by_cases h4 : G.Adj v w <;> simp [h3, h4]
  have hE : (2 * #G.edgeFinset : ℤ) = ∑ x : Option (Fin p ⊕ Fin q), ∑ y, wt b c x y := by
    have h3 := congrArg (Nat.cast : ℕ → ℤ) G.sum_degrees_eq_twice_card_edges
    push_cast at h3
    rw [← h3, ← e.sum_comp]
    refine sum_congr rfl fun u _ => ?_
    rw [← e.sum_comp, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    push_cast
    exact sum_congr rfl fun v _ => hA u v
  have hT : (6 * #(G.cliqueFinset 3) : ℤ) =
      ∑ x : Option (Fin p ⊕ Fin q), ∑ y, ∑ z, wt b c x y * (wt b c x z * wt b c y z) := by
    rw [← ordered, ← e.sum_comp]
    refine sum_congr rfl fun u _ => ?_
    rw [← e.sum_comp]
    refine sum_congr rfl fun v _ => ?_
    rw [← e.sum_comp]
    refine sum_congr rfl fun w _ => ?_
    rw [← hA, ← hA, ← hA]
    by_cases h3 : G.Adj u v <;> by_cases h4 : G.Adj u w <;> by_cases h5 : G.Adj v w <;>
      simp [h3, h4, h5]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, wt, mul_zero, zero_mul, mul_one, one_mul,
    sum_const_zero, add_zero, zero_add, sum_add_distrib, ← mul_sum, ← sum_mul, count_lt hbp,
    count_lt hcq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hE hT
  refine ⟨G, ?_, fun u v huv => ?_, ?_, ?_⟩
  · have h3 : n ^ 2 / 4 = p * (q + 1) := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · have h4 : p = k := by omega
        have h5 : q + 1 = k := by omega
        have : n ^ 2 = 4 * (k * k) := by rw [hk]; ring
        rw [h4, h5]
        omega
      · have h4 : p = k := by omega
        have h5 : q = k := by omega
        have : n ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
        rw [h4, h5]
        omega
    have h4 : (b : ℤ) + c = p + 1 := by omega
    rw [h3]
    zify
    linarith
  · have h3 := wt_book hbp hcq (by omega) (by omega) (e u) (e v) ((hG u v).1 huv)
    rw [← hN] at h3
    exact_mod_cast h3
  · refine ⟨e.symm none, e.symm (some (.inr ⟨0, by omega⟩)), ?_, ?_⟩
    · rw [hG, e.apply_symm_apply, e.apply_symm_apply]
      have : 0 < c := by omega
      simp [wt, this]
    · have h3 := hN (e.symm none) (e.symm (some (.inr ⟨0, by omega⟩)))
      rw [e.apply_symm_apply, e.apply_symm_apply] at h3
      simp only [Fintype.sum_option, Fintype.sum_sum_type, wt, mul_zero, zero_mul, mul_one,
        sum_const_zero, add_zero, zero_add, count_lt hbp] at h3
      exact_mod_cast h3
  · rw [← hp, ← hc]
    zify
    linarith

theorem triangles_of_bounded_book (n : ℕ) :
    (∀ (G : SimpleGraph (Fin n)) (b : ℕ), b ≤ n / 2 → n ^ 2 / 4 + 1 ≤ #G.edgeFinset →
      (∀ u v, G.Adj u v → #{T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T} ≤ b) →
        b * (n / 2 + 1 - b) ≤ #(G.cliqueFinset 3)) ∧
    (6 ≤ n → ∀ b : ℕ, n / 2 + 1 ≤ 2 * b → b ≤ n / 2 →
      ∃ G : SimpleGraph (Fin n), #G.edgeFinset = n ^ 2 / 4 + 1 ∧
        (∀ u v, G.Adj u v → #{T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T} ≤ b) ∧
        (∃ u v, G.Adj u v ∧ #{T ∈ G.cliqueFinset 3 | u ∈ T ∧ v ∈ T} = b) ∧
        #(G.cliqueFinset 3) = b * (n / 2 + 1 - b)) := by
  constructor
  · intro G b hb he hbook
    have h1 := lower G b (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
      fun u v huv => by rw [← edge_triangles G huv]; exact hbook u v huv
    rwa [Fintype.card_fin] at h1
  · intro hn b h1 h2
    obtain ⟨G, h3, h4, ⟨u, v, h5, h6⟩, h7⟩ := sharp n b hn h1 h2
    refine ⟨G, h3, fun u v huv => ?_, ⟨u, v, h5, ?_⟩, h7⟩
    · rw [edge_triangles G huv]; exact h4 u v huv
    · rw [edge_triangles G h5]; exact h6

end Erdos905.BoundedBook
