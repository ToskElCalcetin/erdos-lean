import Mathlib

universe u v

namespace Erdos426.HypergraphUpperBound

open Finset Filter

def allEdges (k n : ℕ) : Finset (Finset (Fin n)) := powersetCard k univ

def push {a b : ℕ} (φ : Fin a → Fin b) (G : Finset (Finset (Fin a))) : Finset (Finset (Fin b)) :=
  G.image fun e => e.image φ

def IsCopy {a b : ℕ} (G : Finset (Finset (Fin a))) (W : Finset (Fin b))
    (E : Finset (Finset (Fin b))) : Prop :=
  ∃ φ : Fin a → Fin b, Function.Injective φ ∧ univ.image φ = W ∧ push φ G = E

def UniqueSub {a b : ℕ} (G : Finset (Finset (Fin a))) (H : Finset (Finset (Fin b))) : Prop :=
  ∃! P : Finset (Fin b) × Finset (Finset (Fin b)), P.2 ⊆ H ∧ IsCopy G P.1 P.2

def isoClass {a : ℕ} (G : Finset (Finset (Fin a))) : Finset (Finset (Finset (Fin a))) :=
  univ.image fun σ : Equiv.Perm (Fin a) => push σ G

open Classical in
noncomputable def uniqueClasses (k : ℕ) {n : ℕ} (H : Finset (Finset (Fin n))) (a : ℕ) : ℕ :=
  #(((allEdges k a).powerset.filter fun G => UniqueSub G H).image isoClass)

noncomputable def ratio (k : ℕ) {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  ((∑ a ∈ range (n + 1), uniqueClasses k H a : ℕ) : ℝ) / (2 ^ n.choose k / n.factorial)

noncomputable def maxRatio (k n : ℕ) : ℝ :=
  (allEdges k n).powerset.sup' ⟨∅, empty_mem_powerset _⟩ fun H => ratio k H

open Classical in
noncomputable def uniqueProb (k : ℕ) {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  (#((allEdges k n).powerset.filter fun G => ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) : ℝ) /
    2 ^ n.choose k

noncomputable def bound (m : ℕ) : ℝ :=
  (1 + 1 / √m) / (Real.exp 1 * (1 - Real.exp (-√m)))

section Core

variable {α : Type u} {ι : Type v} [DecidableEq α]

def hits (I : Finset ι) (S : ι → Finset α) (D : Finset α) : ℕ := #{i ∈ I | S i ⊆ D}

lemma single_bound (a : ℝ) (ha : 0 ≤ a) (M : ℕ) :
    (M : ℝ) * a ≤ (1 + a) ^ (M + 1) / Real.exp 1 := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : Real.exp (a / (1 + a)) ≤ 1 + a := by
    have h := Real.add_one_le_exp (-(a / (1 + a)))
    have h3 : -(a / (1 + a)) + 1 = (1 + a)⁻¹ := by field_simp; ring
    rw [h3, Real.exp_neg] at h
    exact (inv_le_inv₀ h1 (Real.exp_pos _)).1 h
  have h4 : (M : ℝ) * (a / (1 + a)) * Real.exp 1 ≤ (1 + a) ^ M := by
    have h := Real.add_one_le_exp ((M : ℝ) * (a / (1 + a)) - 1)
    rw [sub_add_cancel, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Real.exp_nat_mul] at h
    exact h.trans (pow_le_pow_left₀ (Real.exp_pos _).le h2 M)
  rw [le_div_iff₀ (Real.exp_pos _), pow_succ]
  calc (M : ℝ) * a * Real.exp 1 = (M : ℝ) * (a / (1 + a)) * Real.exp 1 * (1 + a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 h1.le

lemma one_round (a : ℝ) (ha : 0 ≤ a) (V : Finset α) :
    ∀ (I : Finset ι) (S : ι → Finset α), (∀ i ∈ I, (S i).Nonempty) →
      ∑ D ∈ V.powerset, (if hits I S D = 1 then a ^ #D else 0) ≤
        (1 + a) ^ (#V + 1) / Real.exp 1 := by
  induction V using Finset.strongInduction with
  | H V ih =>
    intro I S hS
    by_cases hall : ∀ v ∈ V, #{i ∈ I | S i = {v}} = 1
    · have key : ∀ D ∈ V.powerset, (if hits I S D = 1 then a ^ #D else 0) ≤
          if D ∈ V.powersetCard 1 then a else 0 := by
        intro D hD
        have hDV := mem_powerset.1 hD
        split_ifs with h1 h2 h2
        · rw [(mem_powersetCard.1 h2).2, pow_one]
        · refine absurd (mem_powersetCard.2 ⟨hDV, le_antisymm ?_ ?_⟩) h2
          · rw [card_le_one]
            intro x hx y hy
            obtain ⟨i, hi⟩ := card_pos.1 (by rw [hall x (hDV hx)]; exact one_pos)
            obtain ⟨j, hj⟩ := card_pos.1 (by rw [hall y (hDV hy)]; exact one_pos)
            rw [mem_filter] at hi hj
            have hij := card_le_one.1 h1.le i
              (mem_filter.2 ⟨hi.1, by rw [hi.2]; exact singleton_subset_iff.2 hx⟩) j
              (mem_filter.2 ⟨hj.1, by rw [hj.2]; exact singleton_subset_iff.2 hy⟩)
            subst hij
            exact singleton_injective (hi.2.symm.trans hj.2)
          · obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_eq one_pos h1.symm)
            rw [mem_filter] at hi
            exact card_pos.2 ((hS i hi.1).mono hi.2)
        · exact ha
        · exact le_rfl
      refine (sum_le_sum key).trans (le_trans (le_of_eq ?_) (single_bound a ha #V))
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : {D ∈ V.powerset | D ∈ V.powersetCard 1} = V.powersetCard 1 := by
        ext D
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        tauto
      rw [this, card_powersetCard, Nat.choose_one_right]
    · push Not at hall
      obtain ⟨v, hv, hne⟩ := hall
      have hlt := erase_ssubset hv
      have h0 := ih _ hlt I S hS
      have hsplit := sum_powerset_insert (notMem_erase v V)
        (fun D => if hits I S D = 1 then a ^ #D else 0)
      rw [insert_erase hv] at hsplit
      have h1 : ∑ D ∈ (V.erase v).powerset,
          (if hits I S (insert v D) = 1 then a ^ #(insert v D) else 0) ≤
          a * ((1 + a) ^ (#(V.erase v) + 1) / Real.exp 1) := by
        by_cases hz : ∃ i ∈ I, S i = {v}
        · obtain ⟨i, hi, hiv⟩ := hz
          have hpos : 0 < #{i ∈ I | S i = {v}} := card_pos.2 ⟨i, mem_filter.2 ⟨hi, hiv⟩⟩
          refine le_trans (le_of_eq (sum_eq_zero fun D _ => ite_eq_right fun h => ?_)) (by positivity)
          have hle : #{i ∈ I | S i = {v}} ≤ hits I S (insert v D) := by
            refine card_le_card fun j hj => ?_
            rw [mem_filter] at hj ⊢
            exact ⟨hj.1, by rw [hj.2]; exact singleton_subset_iff.2 (mem_insert_self v D)⟩
          omega
        · push Not at hz
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
            (ih _ hlt I (fun i => (S i).erase v) fun i hi => ?_) ha)
          · rw [mul_sum]
            refine sum_congr rfl fun D hD => ?_
            have hvD : v ∉ D := fun h => notMem_erase v V (mem_powerset.1 hD h)
            have he : hits I S (insert v D) = hits I (fun i => (S i).erase v) D := by
              unfold hits
              congr 1
              exact filter_congr fun i _ => subset_insert_iff
            rw [he, card_insert_of_notMem hvD, pow_succ']
            split_ifs <;> simp
          · by_contra h
            rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at h
            exact h.elim (hS i hi).ne_empty (hz i hi)
      rw [hsplit, ← card_erase_add_one hv]
      refine (add_le_add h0 h1).trans (le_of_eq ?_)
      ring

lemma sum_superset (A B : Finset α) (h : A ⊆ B) (g : Finset α → ℝ) :
    ∑ R ∈ B.powerset with A ⊆ R, g R = ∑ D ∈ (B \ A).powerset, g (A ∪ D) := by
  symm
  refine sum_nbij' (fun D => A ∪ D) (fun R => R \ A) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    rw [mem_powerset] at hD
    exact mem_filter.2 ⟨mem_powerset.2 (union_subset h (hD.trans sdiff_subset)), subset_union_left⟩
  · intro R hR
    exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hR).1) le_rfl)
  · intro D hD
    rw [mem_powerset, subset_sdiff] at hD
    exact union_sdiff_cancel_left hD.2.symm
  · intro R hR
    exact union_sdiff_of_subset (mem_filter.1 hR).2
  · intro D _
    rfl

lemma two_rounds (T : Finset α) (I : Finset ι) (S : ι → Finset α) (m : ℕ)
    (hS : ∀ i ∈ I, #(S i) = m) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (#{R ∈ T.powerset | hits I S R = 1} : ℝ) * (1 - θ ^ m) ≤
      2 ^ #T * ((2 - θ) / Real.exp 1) := by
  set g : Finset α → Finset α → ℝ := fun R W => θ ^ #W * (1 - θ) ^ (#R - #W) with hg
  have hg0 : ∀ R W, 0 ≤ g R W := fun R W =>
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have step1 : ∀ R ∈ T.powerset, hits I S R = 1 →
      1 - θ ^ m ≤ ∑ W ∈ R.powerset, if hits I S W = 0 then g R W else 0 := by
    intro R _ hR
    obtain ⟨i, hi⟩ := card_eq_one.1 hR
    have hiR : i ∈ I ∧ S i ⊆ R := by
      have : i ∈ ({i ∈ I | S i ⊆ R} : Finset ι) := by rw [hi]; exact mem_singleton_self i
      exact mem_filter.1 this
    have htot : ∑ W ∈ R.powerset, g R W = 1 := by
      rw [hg, sum_pow_mul_eq_add_pow]
      simp
    have hsup : ∑ W ∈ R.powerset with S i ⊆ W, g R W = θ ^ m := by
      rw [sum_superset _ _ hiR.2]
      have : ∀ D ∈ (R \ S i).powerset, g R (S i ∪ D) =
          θ ^ m * (θ ^ #D * (1 - θ) ^ (#(R \ S i) - #D)) := by
        intro D hD
        have hd := (subset_sdiff.1 (mem_powerset.1 hD)).2
        simp only [hg]
        rw [card_union_of_disjoint hd.symm, hS i hiR.1, card_sdiff_of_subset hiR.2, hS i hiR.1,
          pow_add, Nat.sub_sub, mul_assoc]
      rw [sum_congr rfl this, ← mul_sum, sum_pow_mul_eq_add_pow]
      simp
    have hle : ∑ W ∈ R.powerset, g R W ≤ (∑ W ∈ R.powerset, if hits I S W = 0 then g R W else 0) +
        ∑ W ∈ R.powerset with S i ⊆ W, g R W := by
      rw [sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun W hW => ?_
      by_cases hW0 : hits I S W = 0
      · rw [ite_eq_left hW0]
        split_ifs
        · linarith [hg0 R W]
        · linarith
      · obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero hW0)
        rw [mem_filter] at hj
        have : j ∈ ({i ∈ I | S i ⊆ R} : Finset ι) :=
          mem_filter.2 ⟨hj.1, hj.2.trans (mem_powerset.1 hW)⟩
        rw [hi, mem_singleton] at this
        subst this
        rw [ite_eq_right hW0, ite_eq_left hj.2]
        linarith
    linarith
  have step3 : ∀ W ∈ T.powerset, (∑ R ∈ T.powerset with W ⊆ R,
      if hits I S R = 1 then (if hits I S W = 0 then g R W else 0) else 0) ≤
      θ ^ #W * (2 - θ) ^ (#T - #W) * ((2 - θ) / Real.exp 1) := by
    intro W hW
    have hWT := mem_powerset.1 hW
    have h2 : 0 ≤ 2 - θ := by linarith
    by_cases hW0 : hits I S W = 0
    · rw [sum_superset _ _ hWT]
      have hne : ∀ i ∈ I, (S i \ W).Nonempty := by
        intro i hi
        rw [sdiff_nonempty]
        intro hsub
        have : i ∈ ({i ∈ I | S i ⊆ W} : Finset ι) := mem_filter.2 ⟨hi, hsub⟩
        rw [card_eq_zero.1 hW0] at this
        exact notMem_empty i this
      have h := one_round (1 - θ) (by linarith) (T \ W) I (fun i => S i \ W) hne
      have hc : ∀ D ∈ (T \ W).powerset, (if hits I S (W ∪ D) = 1 then
          (if hits I S W = 0 then g (W ∪ D) W else 0) else 0) =
          θ ^ #W * (if hits I (fun i => S i \ W) D = 1 then (1 - θ) ^ #D else 0) := by
        intro D hD
        have hd := (subset_sdiff.1 (mem_powerset.1 hD)).2
        have he : hits I S (W ∪ D) = hits I (fun i => S i \ W) D := by
          unfold hits
          congr 1
          exact filter_congr fun i _ => sdiff_le_iff.symm
        rw [he, ite_eq_left hW0]
        simp only [hg]
        rw [card_union_of_disjoint hd.symm, Nat.add_sub_cancel_left]
        split_ifs <;> simp
      rw [sum_congr rfl hc, ← mul_sum]
      refine (mul_le_mul_of_nonneg_left h (pow_nonneg h0 _)).trans (le_of_eq ?_)
      rw [card_sdiff_of_subset hWT, pow_succ]
      ring_nf
    · refine le_trans (le_of_eq (sum_eq_zero fun R _ => ?_)) (by positivity)
      simp [hW0]
  calc (#{R ∈ T.powerset | hits I S R = 1} : ℝ) * (1 - θ ^ m)
      = ∑ R ∈ T.powerset with hits I S R = 1, (1 - θ ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ R ∈ T.powerset with hits I S R = 1,
          ∑ W ∈ R.powerset, (if hits I S W = 0 then g R W else 0) :=
        sum_le_sum fun R hR => step1 R (mem_filter.1 hR).1 (mem_filter.1 hR).2
    _ = ∑ R ∈ T.powerset, ∑ W ∈ R.powerset,
          (if hits I S R = 1 then (if hits I S W = 0 then g R W else 0) else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun R _ => ?_
        split_ifs <;> simp
    _ = ∑ W ∈ T.powerset, ∑ R ∈ T.powerset with W ⊆ R,
          (if hits I S R = 1 then (if hits I S W = 0 then g R W else 0) else 0) := by
        refine sum_comm' fun R W => ?_
        simp only [mem_powerset, mem_filter]
        exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => h.1⟩
    _ ≤ ∑ W ∈ T.powerset, θ ^ #W * (2 - θ) ^ (#T - #W) * ((2 - θ) / Real.exp 1) :=
        sum_le_sum step3
    _ = 2 ^ #T * ((2 - θ) / Real.exp 1) := by
        rw [← sum_mul, sum_pow_mul_eq_add_pow]
        norm_num

end Core

section Hypergraphs

variable {n k : ℕ}

lemma push_push {a b c : ℕ} (φ : Fin a → Fin b) (ψ : Fin b → Fin c) (G : Finset (Finset (Fin a))) :
    push ψ (push φ G) = push (ψ ∘ φ) G := by
  unfold push
  rw [image_image]
  exact image_congr fun e _ => image_image

lemma push_mul (σ τ : Equiv.Perm (Fin n)) (G : Finset (Finset (Fin n))) :
    push (σ * τ : Equiv.Perm (Fin n)) G = push σ (push τ G) := by
  rw [push_push]
  rfl

lemma push_one (G : Finset (Finset (Fin n))) : push (1 : Equiv.Perm (Fin n)) G = G := by
  unfold push
  simp

lemma push_inv (σ : Equiv.Perm (Fin n)) (G : Finset (Finset (Fin n))) :
    push (σ⁻¹ : Equiv.Perm (Fin n)) (push σ G) = G := by
  rw [← push_mul, inv_mul_cancel, push_one]

lemma image_mem (σ : Equiv.Perm (Fin n)) {e : Finset (Fin n)} (he : e ∈ allEdges k n) :
    e.image σ ∈ allEdges k n := by
  unfold allEdges at he ⊢
  rw [mem_powersetCard] at he ⊢
  exact ⟨subset_univ _, by rw [card_image_of_injective _ σ.injective, he.2]⟩

lemma push_mono (σ : Equiv.Perm (Fin n)) {G G' : Finset (Finset (Fin n))} (h : G ⊆ G') :
    push σ G ⊆ push σ G' := image_subset_image h

lemma push_all (σ : Equiv.Perm (Fin n)) {G : Finset (Finset (Fin n))} (h : G ⊆ allEdges k n) :
    push σ G ⊆ allEdges k n := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  exact image_mem σ (h he')

lemma mem_push (σ : Equiv.Perm (Fin n)) (G : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    e.image σ ∈ push σ G ↔ e ∈ G := by
  unfold push
  rw [mem_image]
  exact ⟨fun ⟨e', he', h⟩ => image_injective σ.injective h ▸ he', fun h => ⟨e, h, rfl⟩⟩

lemma card_push (σ : Equiv.Perm (Fin n)) (G : Finset (Finset (Fin n))) : #(push σ G) = #G :=
  card_image_of_injective _ (image_injective σ.injective)

lemma subset_iff (σ : Equiv.Perm (Fin n)) {G H : Finset (Finset (Fin n))} (hG : G ⊆ allEdges k n) :
    push σ G ⊆ H ↔ push (σ⁻¹ : Equiv.Perm (Fin n)) (allEdges k n \ H) ⊆ allEdges k n \ G := by
  constructor
  · intro h e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    rw [Finset.mem_sdiff] at he' ⊢
    refine ⟨image_mem _ he'.1, fun hin => he'.2 (h ?_)⟩
    have := (mem_push σ G _).2 hin
    rwa [image_image, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, image_id] at this
  · intro h e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    by_contra hn
    have := h ((mem_push (σ⁻¹) _ _).2 (mem_sdiff.2 ⟨image_mem σ (hG he'), hn⟩))
    rw [image_image, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, image_id] at this
    exact (mem_sdiff.1 this).2 he'

open Classical in
lemma count_eq (H : Finset (Finset (Fin n))) :
    #{G ∈ (allEdges k n).powerset | ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H} =
    #{R ∈ (allEdges k n).powerset | hits univ
      (fun σ : Equiv.Perm (Fin n) => push (σ⁻¹ : Equiv.Perm (Fin n)) (allEdges k n \ H)) R = 1} := by
  have key : ∀ G ⊆ allEdges k n, ((∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) ↔ hits univ
      (fun σ : Equiv.Perm (Fin n) => push (σ⁻¹ : Equiv.Perm (Fin n)) (allEdges k n \ H))
        (allEdges k n \ G) = 1) := by
    intro G hG
    rw [Fintype.existsUnique_iff_card_one]
    unfold hits
    rw [filter_congr fun σ _ => subset_iff σ hG]
  refine card_nbij' (fun G => allEdges k n \ G) (fun R => allEdges k n \ R) ?_ ?_ ?_ ?_
  · intro G hG
    have hG := mem_filter.1 hG
    exact mem_filter.2 ⟨mem_powerset.2 sdiff_subset, (key G (mem_powerset.1 hG.1)).1 hG.2⟩
  · intro R hR
    have hR := mem_filter.1 hR
    refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, (key _ sdiff_subset).2 ?_⟩
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hR.1)]
    exact hR.2
  · intro G hG
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hG).1)
  · intro R hR
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hR).1)

lemma many_edges {G H : Finset (Finset (Fin n))} (hH : H ⊆ allEdges k n)
    (h : ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) : n ≤ #(allEdges k n \ H) * k + 1 := by
  by_contra hlt
  push Not at hlt
  set U := (allEdges k n \ H).biUnion id with hU
  have hUc : #U ≤ #(allEdges k n \ H) * k := card_biUnion_le_card_mul _ _ _ fun e he =>
    (mem_powersetCard.1 (mem_sdiff.1 he).1).2.le
  have hc : 1 < #Uᶜ := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  rw [mem_compl] at hx hy
  set τ := Equiv.swap x y with hτ
  have hfix : push τ H ⊆ H := by
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    by_contra hn
    have hmem : e'.image τ ∈ allEdges k n \ H := mem_sdiff.2 ⟨image_mem τ (hH he'), hn⟩
    have hself : (e'.image τ).image τ = e'.image τ := by
      conv_rhs => rw [← image_id (s := e'.image τ)]
      refine image_congr fun z hz => Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact hx (mem_biUnion.2 ⟨_, hmem, hz⟩)
      · rintro rfl
        exact hy (mem_biUnion.2 ⟨_, hmem, hz⟩)
    rw [image_injective τ.injective hself] at hn
    exact hn he'
  obtain ⟨σ, hσ, huniq⟩ := h
  have h2 : τ * σ = σ := huniq _ (by
    simp only [push_mul]
    exact (push_mono τ hσ).trans hfix)
  have h3 : τ = 1 := mul_eq_right.1 h2
  exact hxy (Equiv.swap_eq_one_iff.1 h3)

theorem finite_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) (H : Finset (Finset (Fin n)))
    (hH : H ⊆ allEdges k n) : uniqueProb k H ≤ bound ⌈((n : ℝ) - 1) / k⌉₊ := by
  classical
  set m := ⌈((n : ℝ) - 1) / k⌉₊ with hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 0 < m := Nat.ceil_pos.2 (div_pos (by linarith) hk0)
  have hs1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hm1)
  have hs0 : 0 < √(m : ℝ) := by linarith
  have hexp : 0 < 1 - Real.exp (-√(m : ℝ)) := by
    have : Real.exp (-√(m : ℝ)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    linarith
  unfold uniqueProb bound
  by_cases hex : ∃ G ∈ (allEdges k n).powerset, ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H
  · obtain ⟨G, _, hG⟩ := hex
    set M := #(allEdges k n \ H) with hM
    have hmM : m ≤ M := by
      refine Nat.ceil_le.2 ((div_le_iff₀ hk0).2 ?_)
      have : (n : ℝ) ≤ M * k + 1 := by exact_mod_cast many_edges hH hG
      linarith
    set θ : ℝ := 1 - 1 / √(m : ℝ) with hθ
    have hinv : 1 / √(m : ℝ) ≤ 1 := (div_le_one hs0).2 hs1
    have hinv0 : 0 < 1 / √(m : ℝ) := by positivity
    have hθ0 : 0 ≤ θ := by linarith
    have hθ1 : θ ≤ 1 := by linarith
    have hpow : θ ^ M ≤ Real.exp (-√(m : ℝ)) := by
      refine (pow_le_pow_of_le_one hθ0 hθ1 hmM).trans ?_
      have h := Real.add_one_le_exp (-(1 / √(m : ℝ)))
      refine (pow_le_pow_left₀ hθ0 (by linarith : θ ≤ Real.exp (-(1 / √(m : ℝ)))) m).trans
        (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      rw [mul_neg, mul_one_div, Real.div_sqrt]
    have h := two_rounds (allEdges k n) univ
      (fun σ : Equiv.Perm (Fin n) => push (σ⁻¹ : Equiv.Perm (Fin n)) (allEdges k n \ H)) M
      (fun σ _ => card_push _ _) θ hθ0 hθ1
    rw [← count_eq] at h
    have hT : #(allEdges k n) = n.choose k := by
      unfold allEdges
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    rw [hT] at h
    have h2 : 2 - θ = 1 + 1 / √(m : ℝ) := by rw [hθ]; ring
    rw [h2] at h
    have h3 := (mul_le_mul_of_nonneg_left (by linarith : 1 - Real.exp (-√(m : ℝ)) ≤ 1 - θ ^ M)
      (Nat.cast_nonneg _)).trans h
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (_ * (1 - Real.exp (-√(m : ℝ)))) * Real.exp 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
      _ = _ := by field_simp
  · have : #((allEdges k n).powerset.filter fun G =>
        ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun G hG h => hex ⟨G, hG, h⟩)
    rw [this, Nat.cast_zero, zero_div]
    positivity

lemma card_allEdges (k n : ℕ) : #(allEdges k n) = n.choose k := by
  unfold allEdges
  rw [card_powersetCard, card_univ, Fintype.card_fin]

open Classical in
lemma fixed_le (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    #{G ∈ (allEdges k n).powerset | push σ G = G} ≤
      2 ^ (n.choose k - (n - 2).choose (k - 1)) := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  set y := σ x with hy
  set P : Finset (Finset (Fin n)) := {e ∈ allEdges k n | x ∈ e ∧ y ∉ e} with hP
  set Q := push σ P with hQ
  have hPc : (n - 2).choose (k - 1) ≤ #P := by
    have h1 : #((univ \ {x, y} : Finset (Fin n)).powersetCard (k - 1)) =
        (n - 2).choose (k - 1) := by
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair hx.symm]
    rw [← h1]
    refine card_le_card_of_injOn (fun e => insert x e) ?_ ?_
    · intro e he
      have he := mem_powersetCard.1 he
      have hxe : x ∉ e := fun h => by simpa using he.1 h
      have hye : y ∉ e := fun h => by simpa using he.1 h
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, mem_insert_self _ _, ?_⟩
      · rw [card_insert_of_notMem hxe, he.2]
        omega
      · rw [mem_insert]
        exact fun h => h.elim hx hye
    · intro e he e' he' h
      have he := mem_powersetCard.1 he
      have he' := mem_powersetCard.1 he'
      have hxe : x ∉ e := fun h => by simpa using he.1 h
      have hxe' : x ∉ e' := fun h => by simpa using he'.1 h
      rw [← erase_insert hxe, ← erase_insert hxe']
      exact congrArg (fun s => s.erase x) h
  have hQP : ∀ e ∈ P, e ∉ Q := by
    intro e he hq
    obtain ⟨e', he', rfl⟩ := mem_image.1 hq
    exact (mem_filter.1 he).2.2 (mem_image.2 ⟨x, (mem_filter.1 he').2.1, rfl⟩)
  have hQT : Q ⊆ allEdges k n := push_all σ (filter_subset _ _)
  have hsub : ∀ G ⊆ allEdges k n, push σ G = G → ∀ G', push σ G' = G' → G \ Q = G' \ Q →
      G ⊆ G' := by
    intro G hG hfix G' hfix' h e he
    by_cases heQ : e ∈ Q
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 heQ
      have hpG : p ∈ G := (mem_push σ G p).1 (hfix.symm ▸ he)
      have hpG' : p ∈ G \ Q := Finset.mem_sdiff.2 ⟨hpG, hQP p hp⟩
      rw [h] at hpG'
      exact hfix' ▸ (mem_push σ G' p).2 (Finset.mem_sdiff.1 hpG').1
    · have : e ∈ G \ Q := Finset.mem_sdiff.2 ⟨he, heQ⟩
      rw [h] at this
      exact (Finset.mem_sdiff.1 this).1
  have h1 : #{G ∈ (allEdges k n).powerset | push σ G = G} ≤ #(allEdges k n \ Q).powerset := by
    refine card_le_card_of_injOn (fun G => G \ Q) ?_ ?_
    · intro G hG
      exact mem_powerset.2 (Finset.sdiff_subset_sdiff
        (mem_powerset.1 (mem_filter.1 hG).1) le_rfl)
    · intro G hG G' hG' h
      have hG := mem_filter.1 hG
      have hG' := mem_filter.1 hG'
      exact Subset.antisymm (hsub G (mem_powerset.1 hG.1) hG.2 G' hG'.2 h)
        (hsub G' (mem_powerset.1 hG'.1) hG'.2 G hG.2 h.symm)
  refine h1.trans ?_
  rw [card_powerset, card_sdiff_of_subset hQT, card_allEdges, hQ, card_push]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
lemma classes_mul (A : Finset (Finset (Finset (Fin n))))
    (hA : ∀ G ∈ A, ∀ σ : Equiv.Perm (Fin n), push σ G ∈ A) :
    #(A.image isoClass) * n.factorial ≤
      ∑ G ∈ A, #{σ : Equiv.Perm (Fin n) | push σ G = G} := by
  rw [← sum_fiberwise_of_maps_to (t := A.image isoClass) (g := isoClass)
    fun G hG => mem_image_of_mem _ hG, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun c hc => ?_
  obtain ⟨G, hG, rfl⟩ := mem_image.1 hc
  have hcls : ∀ τ : Equiv.Perm (Fin n), isoClass (push τ G) = isoClass G := by
    intro τ
    ext E
    simp only [isoClass, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ * τ, push_mul σ τ G⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨σ * τ⁻¹, ?_⟩
      rw [← push_mul, inv_mul_cancel_right]
  have hcard : n.factorial = #(univ : Finset (Equiv.Perm (Fin n))) := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => push σ G)
    (t := {E ∈ A | isoClass E = isoClass G})
    fun σ _ => mem_filter.2 ⟨hA G hG σ, hcls σ⟩]
  refine sum_le_sum fun E hE => ?_
  have hE2 : E ∈ isoClass G := by
    rw [← (mem_filter.1 hE).2]
    exact mem_image.2 ⟨1, mem_univ _, push_one E⟩
  obtain ⟨τ, _, rfl⟩ := mem_image.1 hE2
  refine card_le_card_of_injOn (fun σ => σ * τ⁻¹) ?_ ?_
  · intro σ hσ
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have := (mem_filter.1 hσ).2
    rw [← push_mul, inv_mul_cancel_right]
    exact this
  · intro σ _ σ' _ h
    exact mul_right_cancel h

open Classical in
lemma symmetric_classes (hk : 1 ≤ k) :
    #({G ∈ (allEdges k n).powerset | ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ push σ G = G}.image
      isoClass) ≤ 2 * 2 ^ (n.choose k - (n - 2).choose (k - 1)) := by
  set A : Finset (Finset (Finset (Fin n))) :=
    {G ∈ (allEdges k n).powerset | ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ push σ G = G} with hA
  have h1 := classes_mul A (by
    intro G hG τ
    obtain ⟨h, σ, hσ, hfix⟩ := mem_filter.1 hG
    refine mem_filter.2 ⟨mem_powerset.2 (push_all τ (mem_powerset.1 h)), τ * σ * τ⁻¹, ?_, ?_⟩
    · exact fun h => hσ (conj_eq_one_iff.1 h)
    · rw [← push_mul, inv_mul_cancel_right, push_mul, hfix])
  have h2 : ∀ G ∈ A, #{σ : Equiv.Perm (Fin n) | push σ G = G} ≤
      2 * #((univ.erase (1 : Equiv.Perm (Fin n))).filter fun σ : Equiv.Perm (Fin n) => push σ G = G) := by
    intro G hG
    obtain ⟨_, σ, hσ, hfix⟩ := mem_filter.1 hG
    have h3 : 0 < #((univ.erase (1 : Equiv.Perm (Fin n))).filter fun σ : Equiv.Perm (Fin n) => push σ G = G) :=
      card_pos.2 ⟨σ, mem_filter.2 ⟨mem_erase.2 ⟨hσ, mem_univ _⟩, hfix⟩⟩
    have h4 : #{σ : Equiv.Perm (Fin n) | push σ G = G} ≤
        #((univ.erase (1 : Equiv.Perm (Fin n))).filter fun σ : Equiv.Perm (Fin n) => push σ G = G) + 1 := by
      rw [filter_erase]
      exact tsub_le_iff_right.1 pred_card_le_card_erase
    omega
  have h5 : ∑ G ∈ A, #((univ.erase (1 : Equiv.Perm (Fin n))).filter fun σ : Equiv.Perm (Fin n) => push σ G = G) ≤
      n.factorial * 2 ^ (n.choose k - (n - 2).choose (k - 1)) := by
    calc _ ≤ ∑ G ∈ (allEdges k n).powerset,
          #((univ.erase (1 : Equiv.Perm (Fin n))).filter fun σ : Equiv.Perm (Fin n) => push σ G = G) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin n)),
          #{G ∈ (allEdges k n).powerset | push σ G = G} := by
          simp only [card_filter]
          exact sum_comm
      _ ≤ ∑ _σ ∈ univ.erase (1 : Equiv.Perm (Fin n)),
          2 ^ (n.choose k - (n - 2).choose (k - 1)) :=
          sum_le_sum fun σ hσ => fixed_le hk σ (ne_of_mem_erase hσ)
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((card_erase_le).trans (le_of_eq ?_))
          simp [Fintype.card_perm]
  have h6 := sum_le_sum h2
  rw [← mul_sum] at h6
  have h7 := h1.trans (h6.trans (Nat.mul_le_mul_left 2 h5))
  refine Nat.le_of_mul_le_mul_right (h7.trans (le_of_eq ?_)) n.factorial_pos
  ring

open Classical in
lemma top_classes (hk : 1 ≤ k) (H : Finset (Finset (Fin n))) :
    uniqueClasses k H n * n.factorial ≤
      #((allEdges k n).powerset.filter fun G => ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) +
        2 * n.factorial * 2 ^ (n.choose k - (n - 2).choose (k - 1)) := by
  set A := (allEdges k n).powerset.filter fun G => ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H with hA
  have h1 := classes_mul A (by
    intro G hG τ
    obtain ⟨h, σ, hσ, huniq⟩ := mem_filter.1 hG
    refine mem_filter.2 ⟨mem_powerset.2 (push_all τ (mem_powerset.1 h)), σ * τ⁻¹, ?_, ?_⟩
    · simp only [← push_mul, inv_mul_cancel_right]
      exact hσ
    · intro ρ hρ
      simp only [← push_mul] at hρ
      rw [← huniq _ hρ, mul_inv_cancel_right])
  have h2 : ∀ G ∈ A, #{σ : Equiv.Perm (Fin n) | push σ G = G} = 1 := by
    intro G hG
    obtain ⟨_, σ, hσ, huniq⟩ := mem_filter.1 hG
    refine card_eq_one.2 ⟨1, eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨mem_univ _, push_one G⟩, fun ρ hρ => ?_⟩⟩
    have := huniq (σ * ρ) (by
      simp only [push_mul, (mem_filter.1 hρ).2]
      exact hσ)
    exact mul_eq_left.1 this
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_one] at h1
  have h3 : uniqueClasses k H n ≤ #(A.image isoClass) +
      2 * 2 ^ (n.choose k - (n - 2).choose (k - 1)) := by
    refine le_trans ?_ (Nat.add_le_add_left (symmetric_classes (n := n) hk) _)
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    rw [← image_union]
    refine image_subset_image fun G hG => ?_
    obtain ⟨hGT, P, ⟨hPH, φ, hφ, -, hφP⟩, huniq⟩ := mem_filter.1 hG
    by_cases hs : ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ push σ G = G
    · exact mem_union_right _ (mem_filter.2 ⟨hGT, hs⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨hGT, ?_⟩)
      push Not at hs
      have hcopy : ∀ σ : Equiv.Perm (Fin n), push σ G ⊆ H → (univ, push σ G) = P :=
        fun σ hσ => huniq _ ⟨hσ, σ, σ.injective, image_univ_of_surjective σ.surjective, rfl⟩
      refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ), ?_, ?_⟩
      · change push φ G ⊆ H
        rw [hφP]
        exact hPH
      · intro ρ hρ
        set σ := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ) with hσ
        have h4 : push ρ G = push σ G := by
          have h5 : push ρ G = P.2 := congrArg Prod.snd (hcopy ρ hρ)
          rw [h5, ← hφP]
          rfl
        by_contra hne
        refine hs (σ⁻¹ * ρ) (fun h => hne (inv_mul_eq_one.1 h).symm) ?_
        rw [push_mul, h4, push_inv]
  calc _ ≤ _ := Nat.mul_le_mul_right n.factorial h3
    _ = #(A.image isoClass) * n.factorial +
        2 * n.factorial * 2 ^ (n.choose k - (n - 2).choose (k - 1)) := by ring
    _ ≤ _ := Nat.add_le_add_right h1 _

lemma ratio_le (hk : 1 ≤ k) (hn : 2 ≤ n) (H : Finset (Finset (Fin n))) :
    ratio k H ≤ uniqueProb k H + (n + 2) * n.factorial * (1 / 2) ^ (n - 2).choose (k - 1) := by
  classical
  set C := (n - 2).choose (k - 1) with hC
  have hCP : (n - 1).choose k + C ≤ n.choose k := by
    rw [Nat.choose_eq_choose_pred_add (by omega : 0 < n) (by omega : 0 < k)]
    have := Nat.choose_le_choose (k - 1) (by omega : n - 2 ≤ n - 1)
    omega
  have h1 : ∑ a ∈ range n, uniqueClasses k H a ≤ n * 2 ^ (n.choose k - C) := by
    refine (sum_le_card_nsmul _ _ (2 ^ (n.choose k - C)) fun a ha => ?_).trans
      (le_of_eq (by rw [card_range, smul_eq_mul]))
    refine (card_image_le.trans (card_filter_le _ _)).trans ?_
    rw [card_powerset, card_allEdges]
    have := Nat.choose_le_choose k (Nat.le_pred_of_lt (mem_range.1 ha))
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pred_eq_sub_one] at this; omega)
  have h2 := top_classes hk H
  have h3 : (∑ a ∈ range (n + 1), uniqueClasses k H a) * n.factorial ≤
      #((allEdges k n).powerset.filter fun G => ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) +
        (n + 2) * n.factorial * 2 ^ (n.choose k - C) := by
    rw [sum_range_succ, add_mul]
    refine (add_le_add (Nat.mul_le_mul_right _ h1) h2).trans (le_of_eq ?_)
    ring
  have h4 : ((2 : ℝ) ^ (n.choose k - C)) = 2 ^ n.choose k * (1 / 2) ^ C := by
    have : n.choose k = (n.choose k - C) + C := by omega
    conv_rhs => rw [this]
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  have h5 : ((∑ a ∈ range (n + 1), uniqueClasses k H a : ℕ) : ℝ) * n.factorial ≤
      #((allEdges k n).powerset.filter fun G => ∃! σ : Equiv.Perm (Fin n), push σ G ⊆ H) +
        (n + 2) * n.factorial * (2 ^ n.choose k * (1 / 2) ^ C) := by
    rw [← h4]
    exact_mod_cast h3
  unfold ratio uniqueProb
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  refine h5.trans (le_of_eq ?_)
  ring

end Hypergraphs

lemma error_tendsto (k : ℕ) (hk : 3 ≤ k) : Tendsto (fun n : ℕ =>
    ((n : ℝ) + 2) * n.factorial * (1 / 2) ^ (n - 2).choose (k - 1)) atTop (nhds 0) := by
  set D := (k - 1).factorial with hD
  have hD0 : 0 < D := Nat.factorial_pos _
  set s : ℝ := (1 / 2) ^ (((4 * D : ℕ) : ℝ)⁻¹) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs1 : s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hsD : s ^ (4 * D) = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have ht1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * (1 / 2) ^ n) atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
    have h3 := h1.add h2
    simp only [mul_zero, add_zero] at h3
    exact h3.congr fun n => by ring
  have ht2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * s ^ n < 1 / 2 :=
    (tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).eventually_lt_const (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ht1
  filter_upwards [ht2, eventually_ge_atTop (2 * k)] with n hn hkn
  have h1 : n ^ 2 ≤ 4 * D * (n - 2).choose (k - 1) := by
    have h2 := Nat.pow_le_choose (α := ℝ) (k - 1) (n - 2)
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (n - k) ^ (k - 1) ≤ (n - 2).choose (k - 1) * D := by
      have : n - 2 + 1 - (k - 1) = n - k := by omega
      rw [this] at h2
      exact_mod_cast h2
    have h4 : (n - k) ^ 2 ≤ (n - k) ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : n ≤ 2 * (n - k) := by omega
    nlinarith [Nat.pow_le_pow_left h5 2]
  have h2 : ((1 : ℝ) / 2) ^ (n - 2).choose (k - 1) ≤ (s ^ n) ^ n := by
    rw [← hsD, ← pow_mul, ← pow_mul, ← pow_two]
    exact pow_le_pow_of_le_one hs0.le hs1.le h1
  have h3 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc ((n : ℝ) + 2) * n.factorial * (1 / 2) ^ (n - 2).choose (k - 1)
      ≤ ((n : ℝ) + 2) * (n : ℝ) ^ n * (s ^ n) ^ n := by gcongr
    _ = ((n : ℝ) + 2) * ((n : ℝ) * s ^ n) ^ n := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

lemma bound_tendsto : Tendsto bound atTop (nhds (1 / Real.exp 1)) := by
  have h1 : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => 1 + 1 / √(m : ℝ)) atTop (nhds (1 + 0)) :=
    (h1.const_div_atTop 1).const_add 1
  have h3 : Tendsto (fun m : ℕ => Real.exp 1 * (1 - Real.exp (-√(m : ℝ)))) atTop
      (nhds (Real.exp 1 * (1 - 0))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1).const_mul _
  have h4 := h2.div h3 (by simp)
  rw [add_zero, sub_zero, mul_one] at h4
  exact h4

theorem maxRatio_eventually (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, maxRatio k n ≤ 1 / Real.exp 1 + ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : Tendsto (fun n : ℕ => ⌈((n : ℝ) - 1) / k⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp
      ((tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).atTop_div_const hk0)
  have h2 := (bound_tendsto.comp h1).add (error_tendsto k hk)
  rw [add_zero] at h2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((h2.eventually_lt_const (by linarith : 1 / Real.exp 1 < 1 / Real.exp 1 + ε)).and
      (eventually_ge_atTop 2))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hn₀ n hn
  refine sup'_le _ _ fun H hH => ?_
  refine (ratio_le (by omega) h4 H).trans ?_
  have := finite_bound k n (by omega) h4 H (mem_powerset.1 hH)
  exact (add_le_add this le_rfl).trans h3.le

theorem unique_subhypergraphs :
    (∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ H : Finset (Finset (Fin n)), H ⊆ allEdges k n →
      uniqueProb k H ≤ bound ⌈((n : ℝ) - 1) / k⌉₊) ∧
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      maxRatio k n ≤ 1 / Real.exp 1 + ε :=
  ⟨finite_bound, maxRatio_eventually⟩

theorem limsup_maxRatio_le (k : ℕ) (hk : 3 ≤ k) :
    limsup (maxRatio k) atTop ≤ 1 / Real.exp 1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := maxRatio_eventually k hk ε hε
  refine limsup_le_of_le ?_ (eventually_atTop.2 ⟨n₀, hn₀⟩)
  refine isCoboundedUnder_le_of_le atTop (x := 0) fun n => ?_
  refine le_trans ?_ (le_sup' (fun H => ratio k H) (empty_mem_powerset _))
  unfold ratio
  positivity

end Erdos426.HypergraphUpperBound
