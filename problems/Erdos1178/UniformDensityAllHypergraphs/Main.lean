import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Erdos1178.UniformDensityAllHypergraphs

open Finset

def IsUniformFamily {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

def HasSparseConfiguration {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ F ⊆ H, F.card = k ∧ (F.biUnion id).card ≤ (r - 2) * k + 3

section

variable {V : Type*} [DecidableEq V]

def vs (Y : Finset (Finset V)) : Finset V := Y.biUnion id

def Joined (Y : Finset (Finset V)) (u v : V) : Prop := ∃ g ∈ Y, u ∈ g ∧ v ∈ g

structure ClumpSystem (C : Finset (Finset (Finset V))) (q k : ℕ) : Prop where
  unif : ∀ Y ∈ C, ∀ g ∈ Y, g.card = q + 2
  nonempty : ∀ Y ∈ C, Y.Nonempty
  unique : ∀ Y ∈ C, ∀ Z ∈ C, ∀ u v, u ≠ v → Joined Y u v → Joined Z u v → Y = Z
  extend : ∀ Y ∈ C, ∀ A ⊆ Y, A.Nonempty → A ≠ Y → ∃ g ∈ Y \ A, ∃ a ∈ A, 2 ≤ (g ∩ a).card
  sparse : ∀ F ⊆ C.biUnion id, F.card = k → q * k + 3 < (vs F).card

def wtot (S : Finset (Finset (Finset V))) : ℕ := ∑ Y ∈ S, Y.card

def fv (S : Finset (Finset (Finset V))) : Finset V := S.biUnion vs

def fx (q : ℕ) (S : Finset (Finset (Finset V))) : ℤ := (fv S).card - q * wtot S

def ex (q : ℕ) (Y : Finset (Finset V)) : ℤ := (vs Y).card - q * Y.card

def OkF (C : Finset (Finset (Finset V))) (q k : ℕ) (S : Finset (Finset (Finset V))) : Prop :=
  S ⊆ C ∧ wtot S < k ∧ fx q S ≤ 3

lemma mem_vs {Y : Finset (Finset V)} {v : V} : v ∈ vs Y ↔ ∃ g ∈ Y, v ∈ g := by simp [vs]

lemma mem_fv {S : Finset (Finset (Finset V))} {v : V} : v ∈ fv S ↔ ∃ Y ∈ S, v ∈ vs Y := by
  simp [fv]

lemma vs_insert (g : Finset V) (Y : Finset (Finset V)) : vs (insert g Y) = g ∪ vs Y := by
  simp [vs, biUnion_insert]

lemma fv_insert (Y : Finset (Finset V)) (S : Finset (Finset (Finset V))) :
    fv (insert Y S) = vs Y ∪ fv S := by simp [fv, biUnion_insert]

lemma Joined.symm {Y : Finset (Finset V)} {u v : V} (h : Joined Y u v) : Joined Y v u := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h3, h2⟩

lemma Joined.left {Y : Finset (Finset V)} {u v : V} (h : Joined Y u v) : u ∈ vs Y := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact mem_vs.2 ⟨g, h1, h2⟩

lemma Joined.right {Y : Finset (Finset V)} {u v : V} (h : Joined Y u v) : v ∈ vs Y := h.symm.left

lemma fx_insert (q : ℕ) {Y : Finset (Finset V)} {S : Finset (Finset (Finset V))} (h : Y ∉ S) :
    fx q (insert Y S) = fx q S + ex q Y - (vs Y ∩ fv S).card := by
  have h1 := card_union_add_card_inter (vs Y) (fv S)
  have h2 : ((vs Y ∪ fv S).card : ℤ) + (vs Y ∩ fv S).card = (vs Y).card + (fv S).card := by
    exact_mod_cast h1
  rw [fx, fx, ex, fv_insert, wtot, sum_insert h, ← wtot]
  push_cast
  linarith

lemma build {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) {A : Finset (Finset V)} (hA : A ⊆ Y) (hne : A.Nonempty)
    (P : Finset (Finset V) → Prop) (h0 : P A)
    (hs : ∀ B, A ⊆ B → B ⊆ Y → P B → ∀ g ∈ Y, g ∉ B → ∀ a ∈ B, 2 ≤ (g ∩ a).card → P (insert g B)) :
    P Y := by
  classical
  obtain ⟨B, hB, hmax⟩ := exists_max_image (Y.powerset.filter (fun B => A ⊆ B ∧ P B)) card
    ⟨A, mem_filter.2 ⟨mem_powerset.2 hA, Subset.refl _, h0⟩⟩
  rw [mem_filter, mem_powerset] at hB
  obtain ⟨hBY, hAB, hPB⟩ := hB
  by_cases h : B = Y
  · exact h ▸ hPB
  · obtain ⟨g, hg, a, ha, hga⟩ := hC.extend Y hY B hBY (hne.mono hAB) h
    rw [mem_sdiff] at hg
    have := hmax (insert g B) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hg.1 hBY),
      hAB.trans (subset_insert _ _), hs B hAB hBY hPB g hg.1 hg.2 a ha hga⟩)
    rw [card_insert_of_notMem hg.2] at this
    omega

lemma sdiff_le {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) {B : Finset (Finset V)} {g a : Finset V} (hg : g ∈ Y)
    (ha : a ∈ B) (hga : 2 ≤ (g ∩ a).card) : (g \ vs B).card ≤ q := by
  have h1 := card_sdiff_add_card_inter g (vs B)
  have h2 : (g ∩ a).card ≤ (g ∩ vs B).card :=
    card_le_card (inter_subset_inter_left fun v hv => mem_vs.2 ⟨a, ha, hv⟩)
  have h3 := hC.unif Y hY g hg
  omega

lemma complete_le {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) {A : Finset (Finset V)} (hA : A ⊆ Y) (hne : A.Nonempty) :
    (vs Y \ vs A).card + q * A.card ≤ q * Y.card := by
  refine build hC hY hA hne (fun B => (vs B \ vs A).card + q * A.card ≤ q * B.card) (by simp) ?_
  intro B hAB hBY hB g hg hgB a ha hga
  have h1 := sdiff_le hC hY hg ha hga
  have h2 : vs (insert g B) \ vs A ⊆ (vs B \ vs A) ∪ (g \ vs B) := by
    intro v hv
    rw [vs_insert, mem_sdiff, mem_union] at hv
    simp only [mem_union, mem_sdiff]
    tauto
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_insert_of_notMem hgB, mul_add]
  omega

lemma clumps_disjoint {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y Z : Finset (Finset V)} (hY : Y ∈ C) (hZ : Z ∈ C) (hne : Y ≠ Z) : Disjoint Y Z := by
  rw [disjoint_left]
  intro g h1 h2
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < g.card by rw [hC.unif Y hY g h1]; omega)
  exact hne (hC.unique Y hY Z hZ u v huv ⟨g, h1, hu, hv⟩ ⟨g, h2, hu, hv⟩)

lemma card_edges {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {S : Finset (Finset (Finset V))} (hS : S ⊆ C) : (S.biUnion id).card = wtot S :=
  card_biUnion fun _ hY _ hZ hne => clumps_disjoint hC (hS hY) (hS hZ) hne

lemma vs_edges (S : Finset (Finset (Finset V))) : vs (S.biUnion id) = fv S := by
  ext v
  simp only [mem_vs, mem_fv, mem_biUnion, id]
  exact ⟨fun ⟨g, ⟨Y, h1, h2⟩, h3⟩ => ⟨Y, h1, g, h2, h3⟩,
    fun ⟨Y, h1, g, h2, h3⟩ => ⟨g, ⟨Y, h1, h2⟩, h3⟩⟩

lemma fill {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {S : Finset (Finset (Finset V))} (hS : S ⊆ C) (hw : wtot S < k) {Y : Finset (Finset V)}
    (hY : Y ∈ C) (hYS : Y ∉ S) {g : Finset V} (hg : g ∈ Y) {b : ℤ}
    (hb : fx q S + 2 - (g ∩ fv S).card ≤ b) (hb3 : b ≤ 3) :
    wtot (insert Y S) < k ∧ fx q (insert Y S) ≤ b := by
  have hno : ∀ B ⊆ Y, wtot S + B.card ≤ k → ((fv S ∪ vs B).card : ℤ) ≤ b + q * (wtot S + B.card) →
      wtot S + B.card < k := by
    intro B hB h1 h2
    refine lt_of_le_of_ne h1 fun h3 => ?_
    have hd : Disjoint (S.biUnion id) B := by
      rw [disjoint_biUnion_left]
      exact fun Z hZ => (clumps_disjoint hC (hS hZ) hY
        (fun h => hYS (h ▸ hZ))).mono_right hB
    have h4 := hC.sparse (S.biUnion id ∪ B) (union_subset (biUnion_subset_biUnion_of_subset_left _ hS)
      (hB.trans (subset_biUnion_of_mem id hY))) (by
        rw [card_union_of_disjoint hd, card_edges hC hS, h3])
    have h5 : vs (S.biUnion id ∪ B) = fv S ∪ vs B := by
      rw [← vs_edges]
      ext v
      simp only [mem_vs, mem_union, or_and_right, exists_or]
    rw [h5] at h4
    have h6 : ((q * k + 3 : ℕ) : ℤ) < (fv S ∪ vs B).card := by exact_mod_cast h4
    have h7 : ((wtot S + B.card : ℕ) : ℤ) = k := by exact_mod_cast h3
    push_cast at h6 h7
    rw [h7] at h2
    linarith
  have key := build hC hY (singleton_subset_iff.2 hg) (singleton_nonempty g)
    (fun B => wtot S + B.card < k ∧ ((fv S ∪ vs B).card : ℤ) ≤ b + q * (wtot S + B.card)) (by
      have h1 : ((fv S ∪ vs {g}).card : ℤ) ≤ b + q * (wtot S + ({g} : Finset (Finset V)).card) := by
        have h2 := card_union_add_card_inter g (fv S)
        have h3 : ((g ∪ fv S).card : ℤ) + (g ∩ fv S).card = g.card + (fv S).card := by
          exact_mod_cast h2
        rw [hC.unif Y hY g hg] at h3
        have h4 : fv S ∪ vs {g} = g ∪ fv S := by
          rw [union_comm]
          simp [vs]
        rw [h4, card_singleton]
        rw [fx] at hb
        push_cast at h3 ⊢
        linarith
      exact ⟨hno {g} (singleton_subset_iff.2 hg) (by rw [card_singleton]; omega) h1, h1⟩) (by
      intro B _ hBY hB g' hg' hgB a ha hga
      have h1 := sdiff_le hC hY hg' ha hga
      have h2 : fv S ∪ vs (insert g' B) ⊆ (fv S ∪ vs B) ∪ (g' \ vs B) := by
        intro v hv
        rw [vs_insert] at hv
        simp only [mem_union, mem_sdiff] at hv ⊢
        tauto
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 : ((fv S ∪ vs (insert g' B)).card : ℤ)
          ≤ b + q * (wtot S + (insert g' B).card) := by
        rw [card_insert_of_notMem hgB]
        have : ((fv S ∪ vs (insert g' B)).card : ℤ) ≤ (fv S ∪ vs B).card + q := by
          exact_mod_cast h3.trans (by omega)
        push_cast
        linarith [hB.2]
      refine ⟨hno _ (insert_subset hg' hBY) ?_ h4, h4⟩
      rw [card_insert_of_notMem hgB]
      omega)
  rw [fx, fv_insert, wtot, sum_insert hYS, ← wtot, union_comm]
  refine ⟨by omega, ?_⟩
  push_cast
  linarith [key.2]

lemma ok_two {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {S : Finset (Finset (Finset V))} (hS : OkF C q k S) {Y : Finset (Finset V)} (hY : Y ∈ C)
    {u v : V} (huv : u ≠ v) (hu : u ∈ fv S) (hv : v ∈ fv S) (hJ : Joined Y u v) :
    OkF C q k (insert Y S) ∧ fx q (insert Y S) ≤ fx q S := by
  by_cases hYS : Y ∈ S
  · rw [insert_eq_of_mem hYS]
    exact ⟨hS, le_rfl⟩
  obtain ⟨g, hg, h1, h2⟩ := hJ
  have h3 : 1 < (g ∩ fv S).card :=
    one_lt_card.2 ⟨u, mem_inter.2 ⟨h1, hu⟩, v, mem_inter.2 ⟨h2, hv⟩, huv⟩
  obtain ⟨h4, h5⟩ := fill hC hS.1 hS.2.1 hY hYS hg (b := fx q S) (by omega) hS.2.2
  exact ⟨⟨insert_subset hY hS.1, h4, h5.trans hS.2.2⟩, h5⟩

lemma ok_one {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {S : Finset (Finset (Finset V))} (hS : OkF C q k S) (h2 : fx q S ≤ 2) {Y : Finset (Finset V)}
    (hY : Y ∈ C) {u : V} (hu : u ∈ fv S) (hv : u ∈ vs Y) :
    OkF C q k (insert Y S) ∧ fx q (insert Y S) ≤ fx q S + 1 := by
  by_cases hYS : Y ∈ S
  · rw [insert_eq_of_mem hYS]
    exact ⟨hS, by omega⟩
  obtain ⟨g, hg, h1⟩ := mem_vs.1 hv
  have h3 : 0 < (g ∩ fv S).card := card_pos.2 ⟨u, mem_inter.2 ⟨h1, hu⟩⟩
  obtain ⟨h4, h5⟩ := fill hC hS.1 hS.2.1 hY hYS hg (b := fx q S + 1) (by omega) (by omega)
  exact ⟨⟨insert_subset hY hS.1, h4, h5.trans (by omega)⟩, h5⟩

lemma clump_ok {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 0 < k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) : Y.card < k ∧ ex q Y ≤ 2 := by
  obtain ⟨g, hg⟩ := hC.nonempty Y hY
  have h := fill hC (S := ∅) (empty_subset _) (by simpa [wtot] using hk) hY (by simp) hg
    (b := 2) (by simp [fx, fv, wtot]) (by norm_num)
  simpa [wtot, fx, fv, ex] using h

lemma healthy_sub {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) (h2 : ex q Y = 2) {A : Finset (Finset V)} (hA : A ⊆ Y)
    (hne : A.Nonempty) : q * A.card + 2 ≤ (vs A).card := by
  have h1 := complete_le hC hY hA hne
  have h3 := card_le_card (show vs Y ⊆ (vs Y \ vs A) ∪ vs A from fun v hv => by
    by_cases h : v ∈ vs A <;> simp [h, hv])
  have h4 := h3.trans (card_union_le _ _)
  have h5 : ((vs Y).card : ℤ) = q * Y.card + 2 := by rw [ex] at h2; linarith
  have h6 : (vs Y).card = q * Y.card + 2 := by exact_mod_cast h5
  omega

lemma star_le {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) (h2 : ex q Y = 2) {v : V} (hv : v ∈ vs Y) :
    (vs (Y.filter (fun g => v ∈ g))).card ≤ q * (Y.filter (fun g => v ∈ g)).card + 2 := by
  obtain ⟨g₀, hg₀, -⟩ := mem_vs.1 hv
  have key := build hC hY (singleton_subset_iff.2 hg₀) (singleton_nonempty g₀)
    (fun B => (vs B).card ≤ q * B.card + 2 ∧ ∀ v ∈ vs B,
      (vs (B.filter (fun g => v ∈ g))).card ≤ q * (B.filter (fun g => v ∈ g)).card + 2) (by
      have h1 := hC.unif Y hY g₀ hg₀
      have h3 : (vs {g₀}).card ≤ q * ({g₀} : Finset (Finset V)).card + 2 := by simp [vs, h1]
      refine ⟨h3, fun v hv => ?_⟩
      have h4 : ({g₀} : Finset (Finset V)).filter (fun g => v ∈ g) = {g₀} := by
        rw [filter_eq_self]
        intro g hg
        simpa [vs, mem_singleton.1 hg] using hv
      rw [h4]
      exact h3) (by
      intro B h0 hBY hB g hg hgB a ha hga
      have h1 := sdiff_le hC hY hg ha hga
      have h3 := card_union_add_card_inter g (vs B)
      have h4 := healthy_sub hC hY h2 (insert_subset hg hBY) (insert_nonempty g B)
      have h5 := hC.unif Y hY g hg
      rw [vs_insert, card_insert_of_notMem hgB, mul_add] at h4
      have h6 : g ∩ a ⊆ g ∩ vs B := inter_subset_inter_left fun v hv => mem_vs.2 ⟨a, ha, hv⟩
      have h7 : g ∩ a = g ∩ vs B := eq_of_subset_of_card_le h6 (by omega)
      have h12 := card_le_card h6
      constructor
      · rw [vs_insert, card_insert_of_notMem hgB, mul_add]
        omega
      · intro v hv
        rw [filter_insert]
        by_cases hvg : v ∈ g
        · rw [ite_eq_left hvg, vs_insert,
            card_insert_of_notMem (fun h => hgB (mem_filter.1 h).1), mul_add]
          by_cases hvB : v ∈ vs B
          · have h8 := hB.2 v hvB
            have h9 : v ∈ a := (mem_inter.1 (h7 ▸ mem_inter.2 ⟨hvg, hvB⟩ : v ∈ g ∩ a)).2
            have h10 := sdiff_le hC hY (B := B.filter (fun g => v ∈ g)) hg
              (mem_filter.2 ⟨ha, h9⟩) hga
            have h11 := card_sdiff_add_card g (vs (B.filter (fun g => v ∈ g)))
            omega
          · have h8 : B.filter (fun g => v ∈ g) = ∅ := by
              rw [filter_eq_empty_iff]
              exact fun x hx hvx => hvB (mem_vs.2 ⟨x, hx, hvx⟩)
            rw [h8]
            simp [vs, h5]
        · rw [ite_eq_right hvg]
          rw [vs_insert, mem_union] at hv
          exact hB.2 v (hv.resolve_left hvg))
  exact key.2 v hv

end

section

variable {V : Type*} [DecidableEq V]

def Reg (q : ℕ) (Y Z : Finset (Finset V)) : Prop :=
  Y ≠ Z ∧ ex q Y = 2 ∧ ex q Z = 2 ∧ (vs Y ∩ vs Z).card = 1

def Tri (A B Z : Finset (Finset V)) : Prop :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Joined A x y ∧ Joined B x z ∧ Joined Z y z

def TriClosed (C : Finset (Finset (Finset V))) (q : ℕ)
    (K : Finset (Finset (Finset V) × Finset (Finset V))) : Prop :=
  ∀ A B, (A, B) ∈ K → (B, A) ∈ K ∧ ∀ Z ∈ C, Tri A B Z → Reg q A Z → (A, Z) ∈ K

structure IsBlock (C : Finset (Finset (Finset V))) (q : ℕ)
    (K : Finset (Finset (Finset V) × Finset (Finset V))) : Prop where
  reg : ∀ A B, (A, B) ∈ K → A ∈ C ∧ B ∈ C ∧ Reg q A B
  closed : TriClosed C q K
  minimal : ∀ K₁ ⊆ K, K₁.Nonempty → TriClosed C q K₁ → K₁ = K

def dom (K : Finset (Finset (Finset V) × Finset (Finset V))) : Finset (Finset (Finset V)) :=
  K.image Prod.fst

def hs (X Y : Finset (Finset V)) : Finset V :=
  vs (Y.filter (fun h => (h ∩ vs X).Nonempty)) \ vs X

def dg (X Y : Finset (Finset V)) : ℕ := (Y.filter (fun h => (h ∩ vs X).Nonempty)).card

lemma mem_hs {X Y : Finset (Finset V)} {t : V} :
    t ∈ hs X Y ↔ t ∉ vs X ∧ ∃ v ∈ vs X, Joined Y v t := by
  rw [hs, mem_sdiff, mem_vs, and_comm]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨g, hg, hgt⟩
    obtain ⟨hgY, v, hv⟩ := mem_filter.1 hg
    rw [mem_inter] at hv
    exact ⟨v, hv.2, g, hgY, hv.1, hgt⟩
  · rintro ⟨v, hv, g, hgY, hvg, hgt⟩
    exact ⟨g, mem_filter.2 ⟨hgY, v, mem_inter.2 ⟨hvg, hv⟩⟩, hgt⟩

lemma Reg.symm {q : ℕ} {Y Z : Finset (Finset V)} (h : Reg q Y Z) : Reg q Z Y :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [inter_comm]; exact h.2.2.2⟩

lemma Reg.common {q : ℕ} {Y Z : Finset (Finset V)} (h : Reg q Y Z) :
    ∃ v, v ∈ vs Y ∧ v ∈ vs Z ∧ ∀ u, u ∈ vs Y → u ∈ vs Z → u = v := by
  obtain ⟨v, hv⟩ := card_eq_one.1 h.2.2.2
  have h1 : v ∈ vs Y ∩ vs Z := by simp [hv]
  rw [mem_inter] at h1
  refine ⟨v, h1.1, h1.2, fun u h2 h3 => ?_⟩
  have h4 : u ∈ vs Y ∩ vs Z := mem_inter.2 ⟨h2, h3⟩
  simpa [hv] using h4

lemma mem_dom {K : Finset (Finset (Finset V) × Finset (Finset V))} {A : Finset (Finset V)} :
    A ∈ dom K ↔ ∃ B, (A, B) ∈ K := by simp [dom]

lemma vs_single (g : Finset V) : vs {g} = g := by simp [vs]

lemma fv_mono {S T : Finset (Finset (Finset V))} (h : S ⊆ T) : fv S ⊆ fv T :=
  biUnion_subset_biUnion_of_subset_left _ h

lemma vs_sub_fv {S : Finset (Finset (Finset V))} {Y : Finset (Finset V)} (h : Y ∈ S) :
    vs Y ⊆ fv S := fun _ hv => mem_fv.2 ⟨Y, h, hv⟩

lemma fv_union (S T : Finset (Finset (Finset V))) : fv (S ∪ T) = fv S ∪ fv T := by
  ext v
  simp only [mem_fv, mem_union, or_and_right, exists_or]

lemma IsBlock.dom_mem {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {A : Finset (Finset V)} (hA : A ∈ dom K) : A ∈ C ∧ ex q A = 2 := by
  obtain ⟨B, hB⟩ := mem_dom.1 hA
  obtain ⟨h1, h2, h3⟩ := hK.reg _ _ hB
  exact ⟨h1, h3.2.1⟩

lemma IsBlock.snd_mem {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {A B : Finset (Finset V)} (h : (A, B) ∈ K) : B ∈ dom K :=
  mem_dom.2 ⟨A, (hK.closed _ _ h).1⟩

lemma grow_block {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {A B : Finset (Finset V)} (hAB : (A, B) ∈ K) (P : Finset (Finset (Finset V)) → Prop)
    (h0 : P {A, B})
    (hs : ∀ S ⊆ dom K, A ∈ S → B ∈ S → P S → ∀ Z ∈ dom K, Z ∉ S →
      ∀ y z, y ≠ z → y ∈ fv S → z ∈ fv S → Joined Z y z → P (insert Z S)) : P (dom K) := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image
    ((dom K).powerset.filter (fun S => A ∈ S ∧ B ∈ S ∧ P S)) card
    ⟨{A, B}, mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_dom.2 ⟨B, hAB⟩)
      (singleton_subset_iff.2 (hK.snd_mem hAB))), by simp, by simp, h0⟩⟩
  rw [mem_filter, mem_powerset] at hS
  obtain ⟨hSD, hAS, hBS, hPS⟩ := hS
  by_cases h : S = dom K
  · exact h ▸ hPS
  exfalso
  have hex : ∃ A' B' Z, (A', B') ∈ K ∧ A' ∈ S ∧ B' ∈ S ∧ Z ∉ S ∧ Tri A' B' Z ∧ (A', Z) ∈ K := by
    by_contra hno
    have h1 := hK.minimal (K.filter fun p => p.1 ∈ S ∧ p.2 ∈ S) (filter_subset _ _)
      ⟨(A, B), mem_filter.2 ⟨hAB, hAS, hBS⟩⟩ (by
        intro A' B' h
        simp only [mem_filter] at h ⊢
        obtain ⟨h, h1, h2⟩ := h
        refine ⟨⟨(hK.closed _ _ h).1, h2, h1⟩, fun Z hZ ht hr =>
          ⟨(hK.closed _ _ h).2 Z hZ ht hr, h1, ?_⟩⟩
        by_contra hZS
        exact hno ⟨A', B', Z, h, h1, h2, hZS, ht, (hK.closed _ _ h).2 Z hZ ht hr⟩)
    refine h (subset_antisymm hSD fun Y hY => ?_)
    obtain ⟨Z, hZ⟩ := mem_dom.1 hY
    rw [← h1] at hZ
    exact (mem_filter.1 hZ).2.1
  obtain ⟨A', B', Z, h1, h2, h3, h4, ⟨x, y, z, -, -, hyz, j1, j2, j3⟩, h5⟩ := hex
  have hZ := hK.snd_mem h5
  have := hmax (insert Z S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hZ hSD),
    mem_insert_of_mem hAS, mem_insert_of_mem hBS, hs S hSD hAS hBS hPS Z hZ h4 y z hyz
      (vs_sub_fv h2 j1.right) (vs_sub_fv h3 j2.right) j3⟩)
  rw [card_insert_of_notMem h4] at this
  omega

lemma absorb {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K) {g : Finset V}
    {B : Finset (Finset V)} (hgB : ({g}, B) ∈ K) {F : Finset (Finset (Finset V))}
    (hF : OkF C q k F) (hF2 : fx q F ≤ 2) (hgF : {g} ∈ F) :
    OkF C q k (dom K ∪ F) ∧ (fx q (dom K ∪ F) ≤ fx q F ∨
      (fx q (dom K ∪ F) ≤ fx q F + 1 ∧ fv (dom K) ∩ fv F ⊆ g)) := by
  refine grow_block hK hgB (fun S => OkF C q k (S ∪ F) ∧ (fx q (S ∪ F) ≤ fx q F ∨
      (fx q (S ∪ F) ≤ fx q F + 1 ∧ fv S ∩ fv F ⊆ g))) ?_ ?_
  · obtain ⟨-, hB, hr⟩ := hK.reg _ _ hgB
    obtain ⟨u, hu1, hu2, -⟩ := hr.common
    rw [vs_single] at hu1
    have huF : u ∈ fv F := vs_sub_fv hgF (by rwa [vs_single])
    have h1 : ({{g}, B} : Finset (Finset (Finset V))) ∪ F = insert B F := by
      ext Y
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ((rfl | rfl) | h)
        exacts [Or.inr hgF, Or.inl rfl, Or.inr h]
      · rintro (rfl | h)
        exacts [Or.inl (Or.inr rfl), Or.inr h]
    rw [h1]
    obtain ⟨h2, h3⟩ := ok_one hC hF hF2 hB huF hu2
    refine ⟨h2, ?_⟩
    by_cases hBF : B ∈ F
    · rw [insert_eq_of_mem hBF]
      exact Or.inl le_rfl
    by_cases h4 : (vs B ∩ fv F).card ≤ 1
    · refine Or.inr ⟨h3, fun v hv => ?_⟩
      rw [fv_insert, vs_single, mem_inter, mem_union] at hv
      rcases hv.1 with h5 | h5
      · exact h5
      · have h6 : fv {B} = vs B := by simp [fv]
        rw [h6] at h5
        rw [card_le_one.1 h4 v (mem_inter.2 ⟨h5, hv.2⟩) u (mem_inter.2 ⟨hu2, huF⟩)]
        exact hu1
    · left
      rw [fx_insert q hBF, hr.2.2.1]
      omega
  · intro S hSD hgS hBS ⟨hok, halt⟩ Z hZ hZS y z hyz hy hz hJ
    obtain ⟨hZC, hZ2⟩ := hK.dom_mem hZ
    rw [insert_union]
    have hsub : fv S ⊆ fv (S ∪ F) := fv_mono subset_union_left
    obtain ⟨h1, h2⟩ := ok_two hC hok hZC hyz (hsub hy) (hsub hz) hJ
    refine ⟨h1, ?_⟩
    rcases halt with h3 | ⟨h3, h4⟩
    · exact Or.inl (h2.trans h3)
    by_cases hZF : Z ∈ F
    · exfalso
      have hy' : y ∈ g := h4 (mem_inter.2 ⟨hy, vs_sub_fv hZF hJ.left⟩)
      have hz' : z ∈ g := h4 (mem_inter.2 ⟨hz, vs_sub_fv hZF hJ.right⟩)
      exact hZS (hC.unique Z hZC {g} (hok.1 (mem_union_left _ hgS)) y z hyz hJ
        ⟨g, mem_singleton_self g, hy', hz'⟩ ▸ hgS)
    · have hnot : Z ∉ S ∪ F := by simp [hZS, hZF]
      have hpair : ({y, z} : Finset V) ⊆ vs Z ∩ fv (S ∪ F) := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        exacts [mem_inter.2 ⟨hJ.left, hsub hy⟩, mem_inter.2 ⟨hJ.right, hsub hz⟩]
      by_cases h5 : (vs Z ∩ fv (S ∪ F)).card ≤ 2
      · refine Or.inr ⟨h2.trans h3, fun v hv => ?_⟩
        rw [fv_insert, mem_inter, mem_union] at hv
        refine h4 (mem_inter.2 ⟨?_, hv.2⟩)
        rcases hv.1 with h6 | h6
        · have h7 := eq_of_subset_of_card_le hpair (by rw [card_pair hyz]; exact h5)
          have h8 : v ∈ ({y, z} : Finset V) := by
            rw [h7]
            exact mem_inter.2 ⟨h6, fv_mono subset_union_right hv.2⟩
          simp only [mem_insert, mem_singleton] at h8
          rcases h8 with rfl | rfl
          exacts [hy, hz]
        · exact h6
      · left
        rw [fx_insert q hnot, hZ2]
        omega

lemma eq_single {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {g : Finset V} (hg : {g} ∈ C) {Y : Finset (Finset V)} (hY : Y ∈ C) (h : vs Y ⊆ g) :
    Y = {g} := by
  obtain ⟨e, he⟩ := hC.nonempty Y hY
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1
    (show 1 < e.card by rw [hC.unif Y hY e he]; omega)
  exact hC.unique Y hY {g} hg u v huv ⟨e, he, hu, hv⟩
    ⟨g, mem_singleton_self g, h (mem_vs.2 ⟨e, he, hu⟩), h (mem_vs.2 ⟨e, he, hv⟩)⟩

lemma single_card {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {g : Finset V} (hg : {g} ∈ C) : g.card = q + 2 := hC.unif _ hg g (mem_singleton_self g)

lemma fx_single {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {g : Finset V} (hg : {g} ∈ C) : fx q {{g}} = 2 := by
  have h : fv {{g}} = g := by simp [fv, vs]
  rw [fx, h, single_card hC hg, wtot, sum_singleton, card_singleton]
  push_cast
  ring

lemma ok_single {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {g : Finset V} (hg : {g} ∈ C) : OkF C q k {{g}} :=
  ⟨singleton_subset_iff.2 hg, by simpa [wtot] using hk, by rw [fx_single hC hg]; norm_num⟩

lemma dom_ok {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K) {g : Finset V}
    (hg : {g} ∈ dom K) : OkF C q k (dom K) := by
  obtain ⟨B, hB⟩ := mem_dom.1 hg
  have hgC := (hK.dom_mem hg).1
  have h := (absorb hC hK hB (ok_single hC hk hgC) (fx_single hC hgC).le (by simp)).1
  rwa [union_eq_left.2 (singleton_subset_iff.2 hg)] at h

lemma wtot_mono {S T : Finset (Finset (Finset V))} (h : S ⊆ T) : wtot S ≤ wtot T :=
  sum_le_sum_of_subset h

lemma dense_step {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K) {g : Finset V}
    (hg : {g} ∈ dom K) (hD : fx q (dom K) ≤ 2) {F : Finset (Finset (Finset V))}
    (hF : OkF C q k F) (hF2 : fx q F ≤ 2) (hgF : {g} ∈ F) :
    OkF C q k (dom K ∪ F) ∧ fx q (dom K ∪ F) ≤ fx q F := by
  obtain ⟨B, hB⟩ := mem_dom.1 hg
  have hgC := (hK.dom_mem hg).1
  obtain ⟨h1, h2 | ⟨-, h2⟩⟩ := absorb hC hK hB hF hF2 hgF
  · exact ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have h3 : fv (dom K) ∩ fv F = g := by
    refine subset_antisymm h2 fun v hv => mem_inter.2 ⟨vs_sub_fv hg ?_, vs_sub_fv hgF ?_⟩ <;>
      rwa [vs_single]
  have h4 : dom K ∩ F = {{g}} := by
    refine subset_antisymm (fun Y hY => ?_) (singleton_subset_iff.2 (mem_inter.2 ⟨hg, hgF⟩))
    rw [mem_inter] at hY
    refine mem_singleton.2 (eq_single hC hgC (hF.1 hY.2) fun v hv => h2 ?_)
    exact mem_inter.2 ⟨vs_sub_fv hY.1 hv, vs_sub_fv hY.2 hv⟩
  have h5 := card_union_add_card_inter (fv (dom K)) (fv F)
  rw [h3, single_card hC hgC, ← fv_union] at h5
  have h6 : wtot (dom K ∪ F) + wtot (dom K ∩ F) = wtot (dom K) + wtot F := sum_union_inter
  have h7 : wtot (dom K ∩ F) = 1 := by rw [h4]; simp [wtot]
  rw [h7] at h6
  have h8 : ((fv (dom K ∪ F)).card : ℤ) + (q + 2) = (fv (dom K)).card + (fv F).card := by
    exact_mod_cast h5
  have h9 : (wtot (dom K ∪ F) : ℤ) = wtot (dom K) + wtot F - 1 := by
    have : (wtot (dom K ∪ F) : ℤ) + 1 = wtot (dom K) + wtot F := by exact_mod_cast h6
    linarith
  rw [fx] at hD ⊢
  rw [fx, h9]
  linarith

lemma good_ge {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {F : Finset (Finset (Finset V))} (hF : F ⊆ dom K) {g : Finset V}
    (hg : {g} ∈ F) {Y : Finset (Finset V)} (hY : Y ∈ F) (hne : Y ≠ {g}) : 3 ≤ fx q F := by
  by_contra hlt
  obtain ⟨B, hB⟩ := mem_dom.1 (hF hg)
  have hgC := (hK.dom_mem (hF hg)).1
  have hdom := dom_ok hC hk hK (hF hg)
  have hok : OkF C q k F := ⟨hF.trans hdom.1, (wtot_mono hF).trans_lt hdom.2.1, by omega⟩
  have h := (absorb hC hK hB hok (by omega) hg).2
  rw [union_eq_left.2 hF] at h
  rcases h with h | ⟨-, h⟩
  · omega
  · exact hne (eq_single hC hgC (hok.1 hY) fun v hv =>
      h (mem_inter.2 ⟨vs_sub_fv (hF hY) hv, vs_sub_fv hY hv⟩))

lemma corners {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) {g : Finset V}
    {Y Z : Finset (Finset V)} (hY : Y ∈ C) (hZ : Z ∈ C) (hne : Y ≠ Z)
    {t : V} (h1 : t ∈ hs {g} Y) (h2 : t ∈ hs {g} Z) :
    ∃ v u, v ≠ u ∧ v ≠ t ∧ u ≠ t ∧ v ∈ g ∧ u ∈ g ∧ Joined Y v t ∧ Joined Z u t := by
  rw [mem_hs, vs_single] at h1 h2
  obtain ⟨ht, v, hv, h1⟩ := h1
  obtain ⟨-, u, hu, h2⟩ := h2
  have hvt : v ≠ t := fun h => ht (h ▸ hv)
  refine ⟨v, u, fun h => ?_, hvt, fun h => ht (h ▸ hu), hv, hu, h1, h2⟩
  subst h
  exact hne (hC.unique Y hY Z hZ v t hvt h1 h2)

lemma pair_fst {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : TriClosed C q K) {g : Finset V}
    {Y Z : Finset (Finset V)} (hY : Y ∈ C) (hZ : Z ∈ C) (hYK : ({g}, Y) ∈ K)
    (hr : Reg q {g} Z) (hne : Y ≠ Z) {t : V} (h1 : t ∈ hs {g} Y) (h2 : t ∈ hs {g} Z) :
    ({g}, Z) ∈ K := by
  obtain ⟨v, u, a1, a2, a3, a4, a5, a6, a7⟩ := corners hC hY hZ hne h1 h2
  exact (hK _ _ hYK).2 Z hZ
    ⟨v, u, t, a1, a2, a3, ⟨g, mem_singleton_self g, a4, a5⟩, a6, a7⟩ hr

lemma pair_mem {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {g : Finset V} {Y Z : Finset (Finset V)} (hYK : ({g}, Y) ∈ K)
    (hZK : ({g}, Z) ∈ K) (hne : Y ≠ Z) {t : V} (h1 : t ∈ hs {g} Y) (h2 : t ∈ hs {g} Z) :
    (Y, Z) ∈ K ∧ ∀ w, w ∈ vs Y → w ∈ vs Z → w = t := by
  obtain ⟨hgC, hY, hrY⟩ := hK.reg _ _ hYK
  obtain ⟨-, hZ, hrZ⟩ := hK.reg _ _ hZK
  obtain ⟨v, u, a1, a2, a3, a4, a5, a6, a7⟩ := corners hC hY hZ hne h1 h2
  have hgY : {g} ≠ Y := hrY.1
  have hgZ : {g} ≠ Z := hrZ.1
  have h3 := good_ge hC hk hK hD (F := insert Z (insert Y {{g}}))
    (insert_subset (hK.snd_mem hZK) (insert_subset (hK.snd_mem hYK)
      (singleton_subset_iff.2 (mem_dom.2 ⟨Y, hYK⟩)))) (g := g) (by simp) (Y := Y) (by simp) hgY.symm
  have h4 : fv {{g}} = g := by simp [fv, vs]
  have h5 : (vs Y ∩ g).card = 1 := by
    have := hrY.2.2.2
    rwa [vs_single, inter_comm] at this
  rw [fx_insert q (by simp [hne.symm, hgZ.symm]), fx_insert q (by simp [hgY.symm]),
    fx_single hC hgC, hrY.2.2.1, hrZ.2.2.1, fv_insert, h4, h5] at h3
  obtain ⟨p, -, -, hp⟩ := hrY.common
  rw [vs_single] at hp
  have h6 : ({u, t} : Finset V) ⊆ vs Z ∩ (vs Y ∪ g) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [mem_inter.2 ⟨a7.left, mem_union_right _ a5⟩,
      mem_inter.2 ⟨a7.right, mem_union_left _ a6.right⟩]
  have h7 := eq_of_subset_of_card_le h6 (by rw [card_pair a3]; omega)
  have h8 : ∀ w, w ∈ vs Y → w ∈ vs Z → w = t := by
    intro w w1 w2
    have h9 : w ∈ ({u, t} : Finset V) := by
      rw [h7]
      exact mem_inter.2 ⟨w2, mem_union_left _ w1⟩
    simp only [mem_insert, mem_singleton] at h9
    rcases h9 with rfl | h9
    · exact absurd ((hp v a4 a6.left).trans (hp w a5 w1).symm) a1
    · exact h9
  refine ⟨?_, h8⟩
  have hr : Reg q Y Z := by
    refine ⟨hne, hrY.2.2.1, hrZ.2.2.1, card_eq_one.2 ⟨t, ?_⟩⟩
    refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨a6.right, a7.right⟩, fun w hw => ?_⟩
    exact h8 w (mem_inter.1 hw).1 (mem_inter.1 hw).2
  exact (hK.closed _ _ (hK.closed _ _ hYK).1).2 Z hZ
    ⟨v, t, u, a2, a1, a3.symm, a6, ⟨g, mem_singleton_self g, a4, a5⟩, a7.symm⟩ hr

end

section

variable {V : Type*} [DecidableEq V]

def nb (K : Finset (Finset (Finset V) × Finset (Finset V))) (S : Finset (Finset (Finset V)))
    (X : Finset (Finset V)) : Finset (Finset (Finset V)) := S.filter (fun Y => (X, Y) ∈ K)

def dl (K : Finset (Finset (Finset V) × Finset (Finset V))) (S : Finset (Finset (Finset V)))
    (X : Finset (Finset V)) (t : V) : ℕ := ((nb K S X).filter (fun Y => t ∈ hs X Y)).card

def wt (d : ℕ) : ℤ := if d = 0 then 0 else ((d : ℤ) - 1) * (d - 2) + 4

def cf (q : ℕ) (X Y : Finset (Finset V)) : ℤ :=
  -4 * q * dg X Y - (if Y.card = 1 then 1 else 0)
    + (if 2 ≤ Y.card ∧ ¬ (q = 1 ∧ Y.card = 2) then 2 * (q : ℤ) * dg X Y - 2 else 0)

def root [Fintype V] (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (S : Finset (Finset (Finset V))) (X : Finset (Finset V)) : ℤ :=
  ∑ t, wt (dl K S X t) + ∑ Y ∈ nb K S X, cf q X Y

def pot [Fintype V] (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (S : Finset (Finset (Finset V))) : ℤ := ∑ X ∈ S.filter (fun X => X.card = 1), root q K S X

def nq (K : Finset (Finset (Finset V) × Finset (Finset V))) (S : Finset (Finset (Finset V)))
    (Z X : Finset (Finset V)) : ℕ := ((hs Z X).filter (fun t => 2 ≤ dl K S Z t)).card

def BadAt (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (S : Finset (Finset (Finset V))) (x W : Finset (Finset V)) (t : V) : Prop :=
  x.card = 1 ∧ (x, W) ∈ K ∧ q = 1 ∧ W.card = 2 ∧ t ∈ vs x ∧ t ∉ vs W ∧
    ∀ w ∈ vs W, w ∉ vs x → w ∈ hs x W ∧ ∃ Y ∈ S, (x, Y) ∈ K ∧ Joined Y t w

open Classical in
noncomputable def bad [Fintype V] (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (S : Finset (Finset (Finset V))) : Finset (Finset (Finset V) × V) :=
  (S ×ˢ univ).filter (fun p => ∃ x ∈ S, BadAt q K S x p.1 p.2)

lemma wt_step (d : ℕ) : wt d ≤ wt (d + 1) ∧ wt d + (2 * d - 2) ≤ wt (d + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · norm_num [wt]
  · have h1 : (1 : ℤ) ≤ d := by exact_mod_cast h
    rw [wt, wt, ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast
    constructor <;> nlinarith

lemma hs_vs {X Y : Finset (Finset V)} {t : V} (h : t ∈ hs X Y) : t ∈ vs Y ∧ t ∉ vs X := by
  rw [mem_hs] at h
  obtain ⟨h1, v, -, h2⟩ := h
  exact ⟨h2.right, h1⟩

lemma dg_le (X Y : Finset (Finset V)) : dg X Y ≤ Y.card := card_filter_le _ _

lemma hs_card {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {X Y : Finset (Finset V)} (hY : Y ∈ C) (hr : Reg q X Y) :
    (hs X Y).card = q * dg X Y + 1 ∧ 1 ≤ dg X Y := by
  obtain ⟨v, h1, h2, h3⟩ := hr.common
  have h4 : Y.filter (fun h => (h ∩ vs X).Nonempty) = Y.filter (fun h => v ∈ h) := by
    refine filter_congr fun h hh => ⟨?_, fun h5 => ⟨v, mem_inter.2 ⟨h5, h1⟩⟩⟩
    rintro ⟨u, hu⟩
    rw [mem_inter] at hu
    exact h3 u hu.2 (mem_vs.2 ⟨h, hh, hu.1⟩) ▸ hu.1
  obtain ⟨g, hg, hvg⟩ := mem_vs.1 h2
  have h5 : g ∈ Y.filter (fun h => v ∈ h) := mem_filter.2 ⟨hg, hvg⟩
  have h6 := healthy_sub hC hY hr.2.2.1 (filter_subset (fun h => v ∈ h) Y) ⟨g, h5⟩
  have h7 := star_le hC hY hr.2.2.1 h2
  have h8 : vs (Y.filter (fun h => v ∈ h)) ∩ vs X = {v} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨mem_vs.2 ⟨g, h5, hvg⟩, h1⟩, ?_⟩
    intro u hu
    rw [mem_inter, mem_vs] at hu
    obtain ⟨⟨h, hh, huh⟩, hu⟩ := hu
    exact h3 u hu (mem_vs.2 ⟨h, (mem_filter.1 hh).1, huh⟩)
  have h9 := card_sdiff_add_card_inter (vs (Y.filter (fun h => v ∈ h))) (vs X)
  rw [h8, card_singleton] at h9
  rw [hs, dg, h4]
  exact ⟨by omega, card_pos.2 ⟨g, h5⟩⟩

lemma dg_one {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {X Y : Finset (Finset V)} (hY : Y ∈ C) (hr : Reg q X Y) (h1 : Y.card = 1) : dg X Y = 1 :=
  le_antisymm (h1 ▸ dg_le X Y) (hs_card hC hY hr).2

lemma dl_insert {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {S : Finset (Finset (Finset V))} {X Z : Finset (Finset V)} (hZ : Z ∉ S) (hXZ : (X, Z) ∈ K)
    (t : V) : dl K (insert Z S) X t = dl K S X t + if t ∈ hs X Z then 1 else 0 := by
  rw [dl, dl, nb, filter_insert, ite_eq_left hXZ, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => hZ (mem_filter.1 (mem_filter.1 h').1).1)]
    rfl
  · rfl

lemma root_old [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {S : Finset (Finset (Finset V))} {X Z : Finset (Finset V)} (hX : X ∈ S) (hZ : Z ∉ S)
    (hXZ : (X, Z) ∈ K) (h2 : (vs Z ∩ fv S).card ≤ 2) {T : Finset V}
    (hT : T ⊆ hs X Z ∩ fv S) :
    root q K S X + (4 * q * dg X Z + cf q X Z) + ∑ t ∈ T, (2 * (dl K S X t : ℤ) - 2)
      ≤ root q K (insert Z S) X := by
  obtain ⟨-, hZC, hr⟩ := hK.reg _ _ hXZ
  obtain ⟨hc, -⟩ := hs_card hC hZC hr
  obtain ⟨a, ha1, ha2, -⟩ := hr.common
  have h3 : (hs X Z ∩ fv S).card ≤ 1 := by
    have h4 : hs X Z ∩ fv S ⊆ (vs Z ∩ fv S).erase a := by
      intro t ht
      rw [mem_inter] at ht
      obtain ⟨h5, h6⟩ := hs_vs ht.1
      exact mem_erase.2 ⟨fun h => h6 (h ▸ ha1), mem_inter.2 ⟨h5, ht.2⟩⟩
    have h5 := card_le_card h4
    rw [card_erase_of_mem (mem_inter.2 ⟨ha2, vs_sub_fv hX ha1⟩)] at h5
    omega
  have h4 := card_sdiff_add_card_inter (hs X Z) (fv S)
  have h5 : (q : ℤ) * dg X Z ≤ (hs X Z \ fv S).card := by exact_mod_cast (by omega)
  have h6 : ∀ t, wt (dl K S X t) + (if t ∈ hs X Z \ fv S then 4 else 0)
      + (if t ∈ T then 2 * (dl K S X t : ℤ) - 2 else 0) ≤ wt (dl K (insert Z S) X t) := by
    intro t
    rw [dl_insert hZ hXZ]
    by_cases ht : t ∈ hs X Z
    · rw [ite_eq_left ht]
      by_cases htS : t ∈ fv S
      · rw [ite_eq_right (fun h => (mem_sdiff.1 h).2 htS)]
        have := wt_step (dl K S X t)
        split_ifs <;> linarith [this.1, this.2]
      · rw [ite_eq_left (mem_sdiff.2 ⟨ht, htS⟩),
          ite_eq_right (fun h => htS (mem_inter.1 (hT h)).2)]
        have h7 : dl K S X t = 0 := by
          rw [dl, card_eq_zero, filter_eq_empty_iff]
          intro Y hY hY'
          exact htS (mem_fv.2 ⟨Y, (mem_filter.1 hY).1, (hs_vs hY').1⟩)
        rw [h7]
        norm_num [wt]
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht (mem_sdiff.1 h).1),
        ite_eq_right (fun h => ht (mem_inter.1 (hT h)).1)]
      simp
  have h7 := sum_le_sum (s := univ) fun t _ => h6 t
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter,
    sum_const, nsmul_eq_mul] at h7
  have h8 : ∑ Y ∈ nb K (insert Z S) X, cf q X Y = cf q X Z + ∑ Y ∈ nb K S X, cf q X Y := by
    rw [nb, filter_insert, ite_eq_left hXZ, sum_insert (fun h => hZ (mem_filter.1 h).1)]
    rfl
  rw [root, root, h8]
  linarith

lemma nb_self {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (S : Finset (Finset (Finset V))) (Z : Finset (Finset V)) :
    nb K (insert Z S) Z = nb K S Z := by
  rw [nb, filter_insert, ite_eq_right (fun h => (hK.reg _ _ h).2.2.1 rfl)]
  rfl

lemma dl_le_two {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {S : Finset (Finset (Finset V))} (hS : S ⊆ C) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (Z : Finset (Finset V)) (t : V) : dl K S Z t ≤ (vs Z ∩ fv S).card := by
  refine card_le_card_of_forall_subsingleton (fun Y v => v ∈ vs Z ∧ v ≠ t ∧ Joined Y v t) ?_ ?_
  · intro Y hY
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    obtain ⟨h3, v, h4, h5⟩ := mem_hs.1 h2
    exact ⟨v, mem_inter.2 ⟨h4, vs_sub_fv (mem_filter.1 h1).1 h5.left⟩, h4,
      fun h => h3 (h ▸ h4), h5⟩
  · intro v _ Y hY Y' hY'
    simp only [Set.mem_ofPred_eq, mem_filter, nb] at hY hY'
    exact hC.unique Y (hS hY.1.1.1) Y' (hS hY'.1.1.1) v t hY.2.2.1 hY.2.2.2 hY'.2.2.2

lemma sum_dl [Fintype V] (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (S : Finset (Finset (Finset V))) (Z : Finset (Finset V)) (φ : V → ℤ) :
    ∑ t, (dl K S Z t : ℤ) * φ t = ∑ Y ∈ nb K S Z, ∑ t ∈ hs Z Y, φ t := by
  simp_rw [dl, card_filter, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  simp

lemma root_new [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {S : Finset (Finset (Finset V))} (hS : S ⊆ C) {Z : Finset (Finset V)}
    (h2 : (vs Z ∩ fv S).card ≤ 2) :
    ∑ Y ∈ nb K S Z, (4 * ((hs Z Y).card : ℤ) - 2 * nq K S Z Y + cf q Z Y)
      = root q K (insert Z S) Z := by
  have h1 : ∀ t, wt (dl K S Z t) = (dl K S Z t : ℤ) * (4 - 2 * if 2 ≤ dl K S Z t then 1 else 0) := by
    intro t
    have h3 := (dl_le_two hC hS K Z t).trans h2
    generalize dl K S Z t = d at h3
    interval_cases d <;> norm_num [wt]
  have h4 : ∀ t, dl K (insert Z S) Z t = dl K S Z t := fun t => by rw [dl, nb_self hK, dl]
  rw [root, nb_self hK]
  simp_rw [h4, h1]
  rw [sum_dl K S Z (fun t => 4 - 2 * if 2 ≤ dl K S Z t then 1 else 0), ← sum_add_distrib]
  refine sum_congr rfl fun Y _ => ?_
  rw [sum_sub_distrib, sum_const, ← mul_sum, nq, card_filter]
  push_cast
  rw [nsmul_eq_mul]
  ring

lemma other {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K) {z : Finset V}
    {X : Finset (Finset V)} (hX : ({z}, X) ∈ K) {S : Finset (Finset (Finset V))} {t : V}
    (ht : t ∈ hs {z} X) (h2 : 2 ≤ dl K S {z} t) :
    ∃ Y ∈ S, Y ≠ X ∧ ({z}, Y) ∈ K ∧ t ∈ hs {z} Y ∧ ∃ u ∈ z, u ∉ vs X ∧ Joined Y u t := by
  obtain ⟨Y, hY, hne⟩ := exists_mem_ne (show 1 < _ from h2) X
  simp only [nb, mem_filter] at hY
  obtain ⟨-, hXC, hr⟩ := hK.reg _ _ hX
  obtain ⟨-, hYC, -⟩ := hK.reg _ _ hY.1.2
  obtain ⟨v, u, a1, a2, a3, a4, a5, a6, a7⟩ := corners hC hXC hYC hne.symm ht hY.2
  obtain ⟨p, -, -, hp⟩ := hr.common
  rw [vs_single] at hp
  exact ⟨Y, hY.1.1, hne, hY.1.2, hY.2, u, a5,
    fun h => a1 ((hp v a4 a6.left).trans (hp u a5 h).symm), a7⟩

lemma nq_le {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {S : Finset (Finset (Finset V))} {z : Finset V}
    {X : Finset (Finset V)} (hXS : X ∈ S) (hX : ({z}, X) ∈ K)
    (h2 : (vs {z} ∩ fv S).card ≤ 2) :
    nq K S {z} X = 0 ∨ ∃ b ∈ hs X {z} ∩ fv S, nq K S {z} X ≤ dl K S X b := by
  obtain ⟨-, hXC, hr⟩ := hK.reg _ _ hX
  obtain ⟨a, ha1, ha2, ha3⟩ := hr.common
  rw [vs_single] at ha1 ha3 h2
  have haS : a ∈ z ∩ fv S := mem_inter.2 ⟨ha1, vs_sub_fv hXS ha2⟩
  rcases eq_empty_or_nonempty ((hs {z} X).filter (fun t => 2 ≤ dl K S {z} t)) with h | ⟨t₀, ht₀⟩
  · left
    rw [nq, h, card_empty]
  right
  rw [mem_filter] at ht₀
  obtain ⟨Y₀, b1, b2, b3, b4, b, b5, b6, b7⟩ := other hC hK hX ht₀.1 ht₀.2
  have hab : a ≠ b := fun h => b6 (h ▸ ha2)
  have hbS : b ∈ z ∩ fv S := mem_inter.2 ⟨b5, vs_sub_fv b1 b7.left⟩
  have hpair := eq_of_subset_of_card_le (insert_subset haS (singleton_subset_iff.2 hbS))
    (by rw [card_pair hab]; exact h2)
  refine ⟨b, mem_inter.2 ⟨mem_hs.2 ⟨b6, a, ha2, z, mem_singleton_self z, ha1, b5⟩,
    (mem_inter.1 hbS).2⟩, ?_⟩
  refine card_le_card_of_forall_subsingleton
    (fun t Y => t ∈ vs X ∧ t ∈ vs Y ∧ (X, Y) ∈ K) ?_ ?_
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨Y, c1, c2, c3, c4, u, c5, c6, c7⟩ := other hC hK hX ht.1 ht.2
    have hu : u = b := by
      have h3 : u ∈ ({a, b} : Finset V) := by
        rw [hpair]
        exact mem_inter.2 ⟨c5, vs_sub_fv c1 c7.left⟩
      simp only [mem_insert, mem_singleton] at h3
      exact h3.resolve_left fun h => c6 (h ▸ ha2)
    subst hu
    have h4 := (pair_mem hC hk hK hD hX c3 c2.symm ht.1 c4).1
    refine ⟨Y, mem_filter.2 ⟨mem_filter.2 ⟨c1, h4⟩, ?_⟩, (hs_vs ht.1).1, c7.right, h4⟩
    exact mem_hs.2 ⟨b6, t, (hs_vs ht.1).1, c7.symm⟩
  · intro Y _ t ht t' ht'
    obtain ⟨p, -, -, hp⟩ := (hK.reg _ _ ht.2.2.2).2.2.common
    exact (hp t ht.2.1 ht.2.2.1).trans (hp t' ht'.2.1 ht'.2.2.1).symm

lemma BadAt.mono {q : ℕ} {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {S T : Finset (Finset (Finset V))} (h : S ⊆ T) {x W : Finset (Finset V)} {t : V}
    (hb : BadAt q K S x W t) : BadAt q K T x W t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  refine ⟨h1, h2, h3, h4, h5, h6, fun w hw hwx => ⟨(h7 w hw hwx).1, ?_⟩⟩
  obtain ⟨Y, hY, h8⟩ := (h7 w hw hwx).2
  exact ⟨Y, h hY, h8⟩

lemma mem_bad [Fintype V] {q : ℕ} {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {S : Finset (Finset (Finset V))} {W : Finset (Finset V)} {t : V} :
    (W, t) ∈ bad q K S ↔ W ∈ S ∧ ∃ x ∈ S, BadAt q K S x W t := by
  simp [bad]

lemma bad_mono [Fintype V] {q : ℕ} {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {S T : Finset (Finset (Finset V))} (h : S ⊆ T) : bad q K S ⊆ bad q K T := by
  rintro ⟨W, t⟩ hp
  rw [mem_bad] at hp ⊢
  obtain ⟨h1, x, h2, h3⟩ := hp
  exact ⟨h h1, x, h h2, h3.mono h⟩

lemma new_bad {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {S : Finset (Finset (Finset V))} {z : Finset V} {W : Finset (Finset V)} (hWS : W ∈ S)
    (hW : ({z}, W) ∈ K) (h2 : (vs {z} ∩ fv S).card ≤ 2) (hq : q = 1) (hW2 : W.card = 2)
    (h3 : 3 ≤ nq K S {z} W) : ∃ t, BadAt q K S {z} W t := by
  obtain ⟨-, hWC, hr⟩ := hK.reg _ _ hW
  obtain ⟨a, ha1, ha2, ha3⟩ := hr.common
  have hc := (hs_card hC hWC hr).1
  have hd := dg_le {z} W
  have h4 : (hs {z} W).filter (fun t => 2 ≤ dl K S {z} t) = hs {z} W := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [nq] at h3
    rw [hc, hq]
    omega
  have h5 : hs {z} W = vs W \ vs {z} := by
    refine eq_of_subset_of_card_le (fun t ht => mem_sdiff.2 (hs_vs ht)) ?_
    have h6 := card_sdiff_add_card_inter (vs W) (vs {z})
    have h7 := hr.2.2.2
    have h8 : ((vs W).card : ℤ) = q * W.card + 2 := by
      have := hr.2.2.1
      rw [ex] at this
      linarith
    have h9 : (vs W).card = q * W.card + 2 := by exact_mod_cast h8
    rw [inter_comm, h7, h9, hq, hW2] at h6
    rw [nq, h4] at h3
    omega
  have h6 : ∀ w ∈ vs W, w ∉ vs {z} → w ∈ hs {z} W ∧
      ∃ Y ∈ S, ({z}, Y) ∈ K ∧ ∃ u ∈ z, u ∉ vs W ∧ Joined Y u w := by
    intro w h7 h8
    have h9 : w ∈ hs {z} W := by
      rw [h5]
      exact mem_sdiff.2 ⟨h7, h8⟩
    obtain ⟨Y, c1, -, c3, -, u, c5, c6, c7⟩ := other hC hK hW h9 (by
      rw [← h4] at h9
      exact (mem_filter.1 h9).2)
    exact ⟨h9, Y, c1, c3, u, c5, c6, c7⟩
  obtain ⟨w₀, hw₀⟩ : (hs {z} W).Nonempty := card_pos.1 (by omega)
  obtain ⟨-, Y₀, d1, d2, t, d3, d4, d5⟩ := h6 w₀ (hs_vs hw₀).1 (hs_vs hw₀).2
  rw [vs_single] at ha1 h2
  have haS : a ∈ z ∩ fv S := mem_inter.2 ⟨ha1, vs_sub_fv hWS ha2⟩
  have htS : t ∈ z ∩ fv S := mem_inter.2 ⟨d3, vs_sub_fv d1 d5.left⟩
  have hat : a ≠ t := fun h => d4 (h ▸ ha2)
  have hpair := eq_of_subset_of_card_le (insert_subset haS (singleton_subset_iff.2 htS))
    (by rw [card_pair hat]; exact h2)
  refine ⟨t, by simp, hW, hq, hW2, by rwa [vs_single], d4, fun w e1 e2 => ?_⟩
  obtain ⟨e3, Y, e4, e5, u, e6, e7, e8⟩ := h6 w e1 e2
  refine ⟨e3, Y, e4, e5, ?_⟩
  have hu : u ∈ ({a, t} : Finset V) := by
    rw [hpair]
    exact mem_inter.2 ⟨e6, vs_sub_fv e4 e8.left⟩
  simp only [mem_insert, mem_singleton] at hu
  exact hu.resolve_left (fun h => e7 (h ▸ ha2)) ▸ e8

lemma bad_grow [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    {S : Finset (Finset (Finset V))} (hS : S ⊆ C) {z : Finset V} (hz : {z} ∈ C) (hzS : {z} ∉ S)
    (h2 : (vs {z} ∩ fv S).card ≤ 2) :
    (bad q K S).card + ((nb K S {z}).filter
      (fun Y => q = 1 ∧ Y.card = 2 ∧ 3 ≤ nq K S {z} Y)).card ≤ (bad q K (insert {z} S)).card := by
  classical
  have h1 : ∀ W : (nb K S {z}).filter (fun Y => q = 1 ∧ Y.card = 2 ∧ 3 ≤ nq K S {z} Y),
      ∃ t, BadAt q K S {z} W.1 t := by
    rintro ⟨W, hW⟩
    simp only [nb, mem_filter] at hW
    exact new_bad hC hK hW.1.1 hW.1.2 h2 hW.2.1 hW.2.2.1 hW.2.2.2
  choose f hf using h1
  rw [← card_attach (s := (nb K S {z}).filter _),
    ← card_image_of_injective (attach _) (f := fun W => (W.1, f W)) (fun W W' h =>
      Subtype.ext (Prod.ext_iff.1 h).1), ← card_union_of_disjoint]
  · refine card_le_card (union_subset (bad_mono (subset_insert _ _)) fun p hp => ?_)
    obtain ⟨W, -, rfl⟩ := mem_image.1 hp
    have hW := W.2
    simp only [nb, mem_filter] at hW
    exact mem_bad.2 ⟨mem_insert_of_mem hW.1.1, {z}, mem_insert_self _ _,
      (hf W).mono (subset_insert _ _)⟩
  · rw [disjoint_right]
    intro p hp hp'
    obtain ⟨W, -, rfl⟩ := mem_image.1 hp
    obtain ⟨-, x, hx, b1, b2, b3, b4, b5, b6, b7⟩ := mem_bad.1 hp'
    obtain ⟨-, a2, -, -, a5, a6, -⟩ := hf W
    obtain ⟨p, p1, p2, -⟩ := (hK.reg _ _ a2).2.2.common
    rw [vs_single] at a5 p1
    have hpt : f W ≠ p := fun h => a6 (h ▸ p2)
    have hJ : Joined {z} (f W) p := ⟨z, mem_singleton_self z, a5, p1⟩
    by_cases hpx : p ∈ vs x
    · obtain ⟨e, rfl⟩ := card_eq_one.1 b1
      rw [vs_single] at b5 hpx
      exact hzS (hC.unique {e} (hS hx) {z} hz (f W) p hpt
        ⟨e, mem_singleton_self e, b5, hpx⟩ hJ ▸ hx)
    · obtain ⟨-, Y, hY, -, hJ'⟩ := b7 p p2 hpx
      exact hzS (hC.unique Y (hS hY) {z} hz (f W) p hpt hJ' hJ ▸ hY)

lemma pot_step [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))}
    (hK : IsBlock C q K) (hD : 2 < fx q (dom K)) {S : Finset (Finset (Finset V))} (hS : S ⊆ C)
    {Z : Finset (Finset V)} (hZ : Z ∈ C) (hZS : Z ∉ S) (h2 : (vs Z ∩ fv S).card ≤ 2) :
    pot q K S + 2 * (bad q K S).card
      ≤ pot q K (insert Z S) + 2 * (bad q K (insert Z S)).card := by
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hnot : ∀ X, (X, Z) ∉ K → root q K (insert Z S) X = root q K S X := by
    intro X hX
    have h : nb K (insert Z S) X = nb K S X := by
      rw [nb, filter_insert, ite_eq_right hX]
      rfl
    simp only [root, dl, h]
  by_cases h1 : Z.card = 1
  · obtain ⟨z, rfl⟩ := card_eq_one.1 h1
    have hb := bad_grow hC hK hS hZ hZS h2
    have hold : ∀ X ∈ S.filter (fun X => X.card = 1), root q K S X
        + (if ({z}, X) ∈ K then 2 * (nq K S {z} X : ℤ) - 3 else 0) ≤ root q K (insert {z} S) X := by
      intro X hX
      obtain ⟨hXS, hX1⟩ := mem_filter.1 hX
      by_cases hXZ : ({z}, X) ∈ K
      · rw [ite_eq_left hXZ]
        have hZX := (hK.closed _ _ hXZ).1
        have hr := hK.reg _ _ hZX
        have h3 : 4 * (q : ℤ) * dg X {z} + cf q X {z} = -1 := by
          rw [cf, dg_one hC hZ hr.2.2 h1]
          simp
          ring
        rcases nq_le hC hk hK hD hXS hXZ h2 with h4 | ⟨b, hb, h4⟩
        · have h5 := root_old hC hK hXS hZS hZX h2 (T := ∅) (empty_subset _)
          rw [h3, sum_empty] at h5
          rw [h4]
          push_cast
          linarith
        · have h5 := root_old hC hK hXS hZS hZX h2 (T := {b}) (singleton_subset_iff.2 hb)
          rw [h3, sum_singleton] at h5
          have h6 : (nq K S {z} X : ℤ) ≤ dl K S X b := by exact_mod_cast h4
          linarith
      · rw [ite_eq_right hXZ, hnot X (fun h => hXZ (hK.closed _ _ h).1), add_zero]
    have hold' := sum_le_sum hold
    rw [sum_add_distrib, ← sum_filter, filter_filter] at hold'
    have hnew : ∑ Y ∈ nb K S {z}, ((if Y.card = 1 then 3 - 2 * (nq K S {z} Y : ℤ) else 0)
        - 2 * (if q = 1 ∧ Y.card = 2 ∧ 3 ≤ nq K S {z} Y then 1 else 0))
        ≤ root q K (insert {z} S) {z} := by
      rw [← root_new hC hK hS h2]
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨hYS, hYK⟩ := mem_filter.1 hY
      obtain ⟨-, hYC, hr⟩ := hK.reg _ _ hYK
      obtain ⟨hc, hd⟩ := hs_card hC hYC hr
      have hpos := card_pos.2 (hC.nonempty Y hYC)
      have hn : nq K S {z} Y ≤ q * dg {z} Y + 1 := hc ▸ card_filter_le _ _
      have hn' : (nq K S {z} Y : ℤ) ≤ q * dg {z} Y + 1 := by exact_mod_cast hn
      have hdle := dg_le {z} Y
      rw [hc, cf]
      push_cast
      by_cases c1 : Y.card = 1
      · rw [ite_eq_left c1, ite_eq_left c1, ite_eq_right (by omega), ite_eq_right (by omega)]
        linarith
      · rw [ite_eq_right c1, ite_eq_right c1]
        by_cases c2 : q = 1 ∧ Y.card = 2
        · rw [ite_eq_right (show ¬ (2 ≤ Y.card ∧ ¬ (q = 1 ∧ Y.card = 2)) from fun h => h.2 c2)]
          obtain ⟨rfl, c2⟩ := c2
          split_ifs <;> omega
        · rw [ite_eq_left (show 2 ≤ Y.card ∧ ¬ (q = 1 ∧ Y.card = 2) from ⟨by omega, c2⟩),
            ite_eq_right (fun h => c2 ⟨h.1, h.2.1⟩)]
          linarith
    rw [sum_sub_distrib, ← sum_filter, ← mul_sum] at hnew
    have h7 : (nb K S {z}).filter (fun Y => Y.card = 1)
        = S.filter (fun Y => Y.card = 1 ∧ ({z}, Y) ∈ K) := by
      rw [nb, filter_filter]
      exact filter_congr fun _ _ => and_comm
    have h8 : ∑ Y ∈ nb K S {z}, (if q = 1 ∧ Y.card = 2 ∧ 3 ≤ nq K S {z} Y then (1 : ℤ) else 0)
        = ((nb K S {z}).filter (fun Y => q = 1 ∧ Y.card = 2 ∧ 3 ≤ nq K S {z} Y)).card := by
      rw [card_filter]
      push_cast
      rfl
    have h9 : ∑ Y ∈ S.filter (fun Y => Y.card = 1 ∧ ({z}, Y) ∈ K), (3 - 2 * (nq K S {z} Y : ℤ))
        + ∑ Y ∈ S.filter (fun Y => Y.card = 1 ∧ ({z}, Y) ∈ K), (2 * (nq K S {z} Y : ℤ) - 3) = 0 := by
      rw [← sum_add_distrib]
      exact sum_eq_zero fun _ _ => by ring
    rw [h7, h8] at hnew
    have h10 : ((bad q K S).card : ℤ) + ((nb K S {z}).filter
      (fun Y => q = 1 ∧ Y.card = 2 ∧ 3 ≤ nq K S {z} Y)).card ≤ (bad q K (insert {z} S)).card := by
      exact_mod_cast hb
    rw [pot, pot, filter_insert, ite_eq_left h1, sum_insert (fun h => hZS (mem_filter.1 h).1)]
    linarith
  · have hb : ((bad q K S).card : ℤ) ≤ (bad q K (insert Z S)).card := by
      exact_mod_cast card_le_card (bad_mono (subset_insert Z S))
    rw [pot, pot, filter_insert, ite_eq_right h1]
    have h3 : ∑ X ∈ S.filter (fun X => X.card = 1), root q K S X
        ≤ ∑ X ∈ S.filter (fun X => X.card = 1), root q K (insert Z S) X := by
      refine sum_le_sum fun X hX => ?_
      by_cases hXZ : (X, Z) ∈ K
      · have h5 := root_old hC hK (mem_filter.1 hX).1 hZS hXZ h2 (T := ∅) (empty_subset _)
        have h6 := (hs_card hC hZ (hK.reg _ _ hXZ).2.2).2
        have h7 : (1 : ℤ) ≤ dg X Z := by exact_mod_cast h6
        rw [sum_empty, cf, ite_eq_right h1] at h5
        split_ifs at h5
        · nlinarith
        · linarith
      · rw [hnot X hXZ]
    linarith

lemma pot_nonneg [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))}
    (hK : IsBlock C q K) (hD : 2 < fx q (dom K)) {g : Finset V} (hg : {g} ∈ dom K) :
    0 ≤ pot q K (dom K) + 2 * (bad q K (dom K)).card := by
  obtain ⟨B, hB⟩ := mem_dom.1 hg
  obtain ⟨hgC, hBC, hr⟩ := hK.reg _ _ hB
  have hfg : fv {{g}} = vs {g} := by simp [fv]
  refine (grow_block hK hB
    (fun S => fx q S ≤ 3 ∧ 0 ≤ pot q K S + 2 * ((bad q K S).card : ℤ)) ?_ ?_).2
  · have h1 : B ∉ ({{g}} : Finset (Finset (Finset V))) := by simpa using hr.1.symm
    have h2 : (vs B ∩ fv {{g}}).card = 1 := by rw [hfg, inter_comm, hr.2.2.2]
    rw [pair_comm]
    constructor
    · rw [fx_insert q h1, fx_single hC hgC, hr.2.2.1, h2]
      norm_num
    · refine le_trans ?_ (pot_step hC hq hk hK hD (singleton_subset_iff.2 hgC) hBC h1 (by omega))
      have h3 : nb K {{g}} {g} = ∅ := by
        rw [nb, filter_eq_empty_iff]
        intro Y hY h
        rw [mem_singleton.1 hY] at h
        exact (hK.reg _ _ h).2.2.1 rfl
      have h4 : pot q K {{g}} = 0 := by
        rw [pot, filter_singleton, ite_eq_left (card_singleton g), sum_singleton, root]
        simp [dl, h3, wt]
      rw [h4]
      positivity
  · intro S hSD hgS hBS ⟨h1, h2⟩ Z hZ hZS y z hyz hy hz hJ
    obtain ⟨hZC, hZ2⟩ := hK.dom_mem hZ
    have h3 := good_ge hC hk hK hD (insert_subset hZ hSD) (mem_insert_of_mem hgS)
      (mem_insert_self Z S) (fun h => hZS (h ▸ hgS))
    have h4 := fx_insert q hZS
    have h5 : 1 < (vs Z ∩ fv S).card := one_lt_card.2
      ⟨y, mem_inter.2 ⟨hJ.left, hy⟩, z, mem_inter.2 ⟨hJ.right, hz⟩, hyz⟩
    refine ⟨by omega, h2.trans ?_⟩
    exact pot_step hC hq hk hK hD (fun Y hY => (hK.dom_mem (hSD hY)).1) hZC hZS (by omega)

end

section

variable {V : Type*} [DecidableEq V]

def NeedAt (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (D : Finset (Finset (Finset V))) (t : V) (Y : Finset (Finset V)) : Prop :=
  (∃ e ∈ D, e.card = 1 ∧ 3 ≤ dl K D e t ∧ (e, Y) ∈ K ∧ t ∈ hs e Y) ∨
    (∃ W ∈ D, BadAt q K D Y W t) ∨
    ∃ x ∈ D, ∃ W ∈ D, BadAt q K D x W t ∧ (x, Y) ∈ K ∧ ∃ w ∈ vs W, w ∉ vs x ∧ Joined Y t w

open Classical in
noncomputable def need (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (D : Finset (Finset (Finset V))) (t : V) : Finset (Finset (Finset V)) :=
  D.filter (NeedAt q K D t)

open Classical in
noncomputable def diam (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (D : Finset (Finset (Finset V))) (t : V) : Finset (Finset (Finset V)) :=
  D.filter (fun W => ∃ x ∈ D, BadAt q K D x W t)

def heavy (K : Finset (Finset (Finset V) × Finset (Finset V))) (D : Finset (Finset (Finset V)))
    (t : V) : Finset (Finset (Finset V)) := D.filter (fun e => e.card = 1 ∧ 3 ≤ dl K D e t)

lemma mem_need {q : ℕ} {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {D : Finset (Finset (Finset V))} {t : V} {Y : Finset (Finset V)} :
    Y ∈ need q K D t ↔ Y ∈ D ∧ NeedAt q K D t Y := by simp [need]

lemma mem_diam {q : ℕ} {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {D : Finset (Finset (Finset V))} {t : V} {W : Finset (Finset V)} :
    W ∈ diam q K D t ↔ W ∈ D ∧ ∃ x ∈ D, BadAt q K D x W t := by simp [diam]

lemma need_vs {q : ℕ} {K : Finset (Finset (Finset V) × Finset (Finset V))}
    {D : Finset (Finset (Finset V))} {t : V} {Y : Finset (Finset V)} (h : Y ∈ need q K D t) :
    t ∈ vs Y := by
  rcases (mem_need.1 h).2 with ⟨e, -, -, -, -, h1⟩ | ⟨W, -, h1⟩ | ⟨x, -, W, -, -, -, w, -, -, h1⟩
  exacts [(hs_vs h1).1, h1.2.2.2.2.1, h1.left]

lemma star_fx {q : ℕ} {t : V} {S : Finset (Finset (Finset V))} (hne : S.Nonempty)
    (h2 : ∀ Y ∈ S, ex q Y = 2) (ht : ∀ Y ∈ S, t ∈ vs Y) : fx q S ≤ 1 + S.card := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton Y =>
    have := h2 Y (mem_singleton_self Y)
    rw [ex] at this
    simp only [fx, fv, wtot, singleton_biUnion, sum_singleton, card_singleton]
    push_cast
    linarith
  | cons Y S hY hS ih =>
    rw [cons_eq_insert] at h2 ht ⊢
    have h3 := ih (fun Z hZ => h2 Z (mem_insert_of_mem hZ)) (fun Z hZ => ht Z (mem_insert_of_mem hZ))
    obtain ⟨Z, hZ⟩ := hS
    have h4 : 0 < (vs Y ∩ fv S).card := card_pos.2 ⟨t, mem_inter.2 ⟨ht Y (mem_insert_self _ _),
      vs_sub_fv hZ (ht Z (mem_insert_of_mem hZ))⟩⟩
    rw [fx_insert q hY, card_insert_of_notMem hY, h2 Y (mem_insert_self _ _)]
    push_cast
    omega

lemma add_fx {q : ℕ} {S : Finset (Finset (Finset V))} (f : Finset (Finset V) → ℤ)
    (A : Finset (Finset (Finset V))) : (∀ Y ∈ A, Y ∉ S ∧ ex q Y = 2 ∧ f Y ≤ (vs Y ∩ fv S).card) →
    fx q (A ∪ S) ≤ fx q S + ∑ Y ∈ A, (2 - f Y) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert Y A hY ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h Y (mem_insert_self _ _)
    have h4 := ih fun Z hZ => h Z (mem_insert_of_mem hZ)
    have h5 : ((vs Y ∩ fv S).card : ℤ) ≤ (vs Y ∩ fv (A ∪ S)).card := by
      exact_mod_cast card_le_card (inter_subset_inter_left (fv_mono subset_union_right))
    rw [insert_union, fx_insert q (by simp [hY, h1]), sum_insert hY, h2]
    linarith

lemma need_card {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) (t : V) :
    ∑ e ∈ heavy K (dom K) t, ((dl K (dom K) e t : ℤ) - 2) + 2 * (diam q K (dom K) t).card
      ≤ if (need q K (dom K) t).Nonempty then ((need q K (dom K) t).card : ℤ) - 2 else 0 := by
  set D := dom K with hDdef
  set R := need q K D t with hR
  have hRD : R ⊆ D := fun Y hY => (mem_need.1 hY).1
  have hsingle : ∀ x, x.card = 1 → t ∈ vs x ∨ t ∉ vs x := fun x _ => em _
  have hE : ∀ e ∈ heavy K D t, e ∈ D ∧ e.card = 1 ∧ 3 ≤ dl K D e t ∧ t ∉ vs e ∧
      ∃ Y ∈ R, (e, Y) ∈ K := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    obtain ⟨Y, hY⟩ := card_pos.1 (show 0 < dl K D e t by omega)
    simp only [nb, mem_filter] at hY
    exact ⟨h1, h2, h3, (hs_vs hY.2).2, Y,
      mem_need.2 ⟨hY.1.1, Or.inl ⟨e, h1, h2, h3, hY.1.2, hY.2⟩⟩, hY.1.2⟩
  have hW : ∀ W ∈ diam q K D t, W ∈ D ∧ q = 1 ∧ W.card = 2 ∧ t ∉ vs W ∧ vs W ⊆ fv R ∧
      ∃ x ∈ R, x.card = 1 := by
    intro W hW
    obtain ⟨h1, x, hx, hb⟩ := mem_diam.1 hW
    have hxR : x ∈ R := mem_need.2 ⟨hx, Or.inr (Or.inl ⟨W, h1, hb⟩)⟩
    refine ⟨h1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.1, fun w hw => ?_, x, hxR, hb.1⟩
    by_cases hwx : w ∈ vs x
    · exact vs_sub_fv hxR hwx
    · obtain ⟨-, Y, hY, h2, h3⟩ := hb.2.2.2.2.2.2 w hw hwx
      exact vs_sub_fv (mem_need.2 ⟨hY, Or.inr (Or.inr ⟨x, hx, W, h1, hb, h2, w, hw, hwx, h3⟩)⟩)
        h3.right
  by_cases hne : R.Nonempty
  · rw [ite_eq_left hne]
    have h1 := star_fx hne (fun Y hY => (hK.dom_mem (hRD hY)).2) (fun Y hY => need_vs hY)
    have h2 := add_fx (q := q) (S := R) (fun e => (dl K D e t : ℤ)) (heavy K D t) (by
      intro e he
      obtain ⟨e1, e2, e3, e4, -⟩ := hE e he
      refine ⟨fun h => e4 (need_vs h), (hK.dom_mem e1).2, ?_⟩
      have h3 : dl K D e t ≤ dl K R e t := by
        refine card_le_card fun Y hY => ?_
        simp only [nb, mem_filter] at hY ⊢
        exact ⟨⟨mem_need.2 ⟨hY.1.1, Or.inl ⟨e, e1, e2, e3, hY.1.2, hY.2⟩⟩, hY.1.2⟩, hY.2⟩
      exact_mod_cast h3.trans (dl_le_two hC (hRD.trans fun Y hY => (hK.dom_mem hY).1) K e t))
    have h3 := add_fx (q := q) (S := heavy K D t ∪ R) (fun _ => 4) (diam q K D t) (by
      intro W hW'
      obtain ⟨w1, w2, w3, w4, w5, -⟩ := hW W hW'
      have h4 := (hK.dom_mem w1).2
      refine ⟨fun h => ?_, h4, ?_⟩
      · rcases mem_union.1 h with h | h
        · have := (hE W h).2.1
          omega
        · exact w4 (need_vs h)
      · rw [inter_eq_left.2 (w5.trans (fv_mono subset_union_right))]
        rw [ex, w2, w3] at h4
        push_cast at h4 ⊢
        linarith)
    have h4 : 3 ≤ fx q (diam q K D t ∪ (heavy K D t ∪ R)) := by
      have hsub : diam q K D t ∪ (heavy K D t ∪ R) ⊆ D :=
        union_subset (fun W h => (hW W h).1) (union_subset (fun e h => (hE e h).1) hRD)
      have h5 : (∃ e, e ∈ heavy K D t) ∨ ∃ W, W ∈ diam q K D t := by
        obtain ⟨Y, hY⟩ := hne
        rcases (mem_need.1 hY).2 with ⟨e, e1, e2, e3, -⟩ | ⟨W, w1, w2⟩ | ⟨x, x1, W, w1, w2, -⟩
        · exact Or.inl ⟨e, mem_filter.2 ⟨e1, e2, e3⟩⟩
        · exact Or.inr ⟨W, mem_diam.2 ⟨w1, Y, hRD hY, w2⟩⟩
        · exact Or.inr ⟨W, mem_diam.2 ⟨w1, x, x1, w2⟩⟩
      rcases h5 with ⟨e, he⟩ | ⟨W, hW'⟩
      · obtain ⟨-, e2, -, e4, Y, hY, -⟩ := hE e he
        obtain ⟨g, rfl⟩ := card_eq_one.1 e2
        exact good_ge hC hk hK hD hsub (g := g) (by simp [he]) (Y := Y) (by simp [hY])
          (fun h => e4 (h ▸ need_vs hY))
      · obtain ⟨-, -, w3, -, -, x, hx, x1⟩ := hW W hW'
        obtain ⟨g, rfl⟩ := card_eq_one.1 x1
        exact good_ge hC hk hK hD hsub (g := g) (by simp [hx]) (Y := W) (by simp [hW'])
          (fun h => by rw [h] at w3; omega)
    have h6 : ∑ e ∈ heavy K D t, ((dl K D e t : ℤ) - 2)
        + ∑ e ∈ heavy K D t, (2 - (dl K D e t : ℤ)) = 0 := by
      rw [← sum_add_distrib]
      exact sum_eq_zero fun _ _ => by ring
    rw [sum_const, nsmul_eq_mul] at h3
    linarith
  · rw [ite_eq_right hne]
    have h1 : heavy K D t = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨Y, hY, -⟩ := (hE e he).2.2.2.2
      exact hne ⟨Y, hY⟩
    have h2 : diam q K D t = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro W h
      obtain ⟨x, hx, -⟩ := (hW W h).2.2.2.2.2
      exact hne ⟨x, hx⟩
    rw [h1, h2]
    simp

noncomputable def rho [Fintype V] (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (D : Finset (Finset (Finset V))) (X : Finset (Finset V)) : ℕ :=
  (univ.filter (fun t => X ∈ need q K D t)).card

noncomputable def mm [Fintype V] (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (D : Finset (Finset (Finset V))) (X : Finset (Finset V)) : ℕ :=
  if X.card = 1 then 2 else min 2 (rho q K D X)

lemma sum_need [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {g : Finset V} (hg : {g} ∈ dom K) :
    ∑ t, (if (need q K (dom K) t).Nonempty then ((need q K (dom K) t).card : ℤ) - 2 else 0)
      ≤ ∑ X ∈ dom K, (mm q K (dom K) X : ℤ) := by
  classical
  set D := dom K with hDdef
  set D' := D.filter (fun X => X.card = 1 ∨ 2 ≤ rho q K D X) with hD'
  have hsub : D' ⊆ D := filter_subset _ _
  have hgD' : {g} ∈ D' := mem_filter.2 ⟨hg, Or.inl (card_singleton g)⟩
  have h1 : 0 ≤ fx q D' := by
    by_cases h : ∃ Y ∈ D', Y ≠ {g}
    · obtain ⟨Y, hY, hne⟩ := h
      have := good_ge hC hk hK hD hsub hgD' hY hne
      omega
    · push Not at h
      have h2 : D' = {{g}} := subset_antisymm (fun Y hY => mem_singleton.2 (h Y hY))
        (singleton_subset_iff.2 hgD')
      rw [h2, fx_single hC (hK.dom_mem hg).1]
      norm_num
  have h2 : ∀ t, (if (need q K D t).Nonempty then ((need q K D t).card : ℤ) - 2 else 0)
      ≤ (∑ Y ∈ D', if t ∈ vs Y then (1 : ℤ) else 0) - (if t ∈ fv D' then 1 else 0)
        + ∑ X ∈ D \ D', if X ∈ need q K D t then (1 : ℤ) else 0 := by
    intro t
    have a1 : ((need q K D t).card : ℤ)
        = (need q K D t ∩ D').card + (need q K D t \ D').card := by
      exact_mod_cast (card_inter_add_card_sdiff _ _).symm
    have a2 : ((need q K D t ∩ D').card : ℤ) ≤ ∑ Y ∈ D', if t ∈ vs Y then (1 : ℤ) else 0 := by
      rw [← Nat.cast_one, ← Nat.cast_zero]
      simp_rw [← Nat.cast_ite]
      rw [← Nat.cast_sum, ← card_filter]
      exact_mod_cast card_le_card fun Y hY =>
        mem_filter.2 ⟨(mem_inter.1 hY).2, need_vs (mem_inter.1 hY).1⟩
    have a3 : ((need q K D t \ D').card : ℤ)
        ≤ ∑ X ∈ D \ D', if X ∈ need q K D t then (1 : ℤ) else 0 := by
      rw [← Nat.cast_one, ← Nat.cast_zero]
      simp_rw [← Nat.cast_ite]
      rw [← Nat.cast_sum, ← card_filter]
      exact_mod_cast card_le_card fun Y hY => mem_filter.2 ⟨mem_sdiff.2
        ⟨(mem_need.1 (mem_sdiff.1 hY).1).1, (mem_sdiff.1 hY).2⟩, (mem_sdiff.1 hY).1⟩
    have a4 : (if t ∈ fv D' then (1 : ℤ) else 0) ≤ ∑ Y ∈ D', if t ∈ vs Y then (1 : ℤ) else 0 := by
      split_ifs with h
      · obtain ⟨Y, hY, ht⟩ := mem_fv.1 h
        refine le_trans ?_ (single_le_sum (f := fun Y => if t ∈ vs Y then (1 : ℤ) else 0)
          (fun Y _ => by split_ifs <;> norm_num) hY)
        simp [ht]
      · exact sum_nonneg fun Y _ => by split_ifs <;> norm_num
    have a5 : (0 : ℤ) ≤ ∑ X ∈ D \ D', if X ∈ need q K D t then (1 : ℤ) else 0 :=
      sum_nonneg fun Y _ => by split_ifs <;> norm_num
    split_ifs at a4 ⊢ <;> linarith
  refine (sum_le_sum fun t _ => h2 t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_comm, sum_comm (s := univ) (t := D \ D')]
  have h3 : ∀ Y ∈ D', ∑ t, (if t ∈ vs Y then (1 : ℤ) else 0) = q * Y.card + 2 := by
    intro Y hY
    have h4 := (hK.dom_mem (hsub hY)).2
    rw [ex] at h4
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have h4 : ∑ t, (if t ∈ fv D' then (1 : ℤ) else 0) = (fv D').card := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h5 : ∑ X ∈ D \ D', ∑ t, (if X ∈ need q K D t then (1 : ℤ) else 0)
      = ∑ X ∈ D \ D', (mm q K D X : ℤ) := by
    refine sum_congr rfl fun X hX => ?_
    rw [mem_sdiff, hD', mem_filter, not_and, not_or] at hX
    obtain ⟨c1, c2⟩ := hX.2 hX.1
    rw [mm, ite_eq_right c1, min_eq_right (by omega), rho, card_filter]
    push_cast
    rfl
  have h6 : ∑ X ∈ D', (mm q K D X : ℤ) = 2 * D'.card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun X hX => ?_
    rcases (mem_filter.1 hX).2 with h | h
    · rw [mm, ite_eq_left h]
      rfl
    · rw [mm, min_eq_left h]
      split_ifs <;> rfl
  rw [sum_congr rfl h3, h4, h5, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    ← sum_sdiff hsub, h6]
  rw [fx, wtot] at h1
  push_cast at h1
  linarith

def link [Fintype V] (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (X : Finset (Finset V)) : Finset V := univ.filter (fun t => 1 ≤ dl K (dom K) X t)

lemma link_ge [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {g : Finset V} (hg : {g} ∈ dom K) :
    q * ∑ Y ∈ nb K (dom K) {g}, dg {g} Y + 1 ≤ (link K {g}).card := by
  classical
  set N := nb K (dom K) {g} with hN
  have hmem : ∀ Y ∈ N, Y ∈ dom K ∧ Y ∈ C ∧ Reg q {g} Y ∧ ({g}, Y) ∈ K := by
    intro Y hY
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    exact ⟨h1, (hK.reg _ _ h2).2.1, (hK.reg _ _ h2).2.2, h2⟩
  have hgN : {g} ∉ N := fun h => (hmem _ h).2.2.1.1 rfl
  obtain ⟨B, hB⟩ := mem_dom.1 hg
  have hBN : B ∈ N := mem_filter.2 ⟨hK.snd_mem hB, hB⟩
  have h1 := good_ge hC hk hK hD (F := insert {g} N) (insert_subset hg (filter_subset _ _))
    (mem_insert_self _ _) (mem_insert_of_mem hBN) (hmem B hBN).2.2.1.1.symm
  have h2 : fv (insert {g} N) ⊆ g ∪ link K {g} ∪
      N.biUnion (fun Y => vs Y \ vs (Y.filter (fun h => (h ∩ vs {g}).Nonempty))) := by
    intro v hv
    rw [fv_insert, vs_single, mem_union, mem_fv] at hv
    by_cases hvg : v ∈ g
    · exact mem_union_left _ (mem_union_left _ hvg)
    obtain ⟨Y, hY, hvY⟩ := hv.resolve_left hvg
    by_cases hv2 : v ∈ vs (Y.filter (fun h => (h ∩ vs {g}).Nonempty))
    · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, card_pos.2 ⟨Y, ?_⟩⟩))
      exact mem_filter.2 ⟨hY, mem_sdiff.2 ⟨hv2, by rwa [vs_single]⟩⟩
    · exact mem_union_right _ (mem_biUnion.2 ⟨Y, hY, mem_sdiff.2 ⟨hvY, hv2⟩⟩)
  have h3 : ∀ Y ∈ N, (vs Y \ vs (Y.filter (fun h => (h ∩ vs {g}).Nonempty))).card
      + q * dg {g} Y ≤ q * Y.card := by
    intro Y hY
    obtain ⟨-, m2, m3, -⟩ := hmem Y hY
    exact complete_le hC m2 (filter_subset _ _) (card_pos.1 (hs_card hC m2 m3).2)
  have h4 := sum_le_sum h3
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h4
  have h5 := (card_le_card h2).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) card_biUnion_le))
  rw [single_card hC (hK.dom_mem hg).1] at h5
  rw [fx, wtot, sum_insert hgN, card_singleton] at h1
  have h6 : ((3 + q * (1 + ∑ Y ∈ N, Y.card) : ℕ) : ℤ) ≤ (fv (insert {g} N)).card := by
    push_cast
    push_cast at h1
    linarith
  have h7 : 3 + q * (1 + ∑ Y ∈ N, Y.card) ≤ (fv (insert {g} N)).card := by exact_mod_cast h6
  rw [mul_add] at h7
  omega

lemma need_single {q : ℕ} {C : Finset (Finset (Finset V))}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K) {t : V}
    {Z : Finset (Finset V)} (hZ : Z ∈ need q K (dom K) t) (h1 : Z.card ≠ 1) :
    ∃ e ∈ nb K (dom K) Z, e.card = 1 := by
  rcases (mem_need.1 hZ).2 with ⟨e, e1, e2, -, e4, -⟩ | ⟨W, -, w2⟩ | ⟨x, x1, W, -, w2, x3, -⟩
  · exact ⟨e, mem_filter.2 ⟨e1, (hK.closed _ _ e4).1⟩, e2⟩
  · exact absurd w2.1 h1
  · exact ⟨x, mem_filter.2 ⟨x1, (hK.closed _ _ x3).1⟩, w2.1⟩

lemma need_diamond {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {t : V} {Z : Finset (Finset V)} (hZ : Z ∈ need q K (dom K) t)
    (h1 : Z.card ≠ 1) : 2 ≤ ((nb K (dom K) Z).filter (fun Y => t ∈ vs Y)).card := by
  rcases (mem_need.1 hZ).2 with ⟨e, e1, e2, e3, e4, e5⟩ | ⟨W, -, w2⟩ | ⟨x, x1, W, w1, w2, x3, w, y1, y2, y3⟩
  · obtain ⟨g, rfl⟩ := card_eq_one.1 e2
    have h2 := pred_card_le_card_erase
      (s := (nb K (dom K) {g}).filter (fun Y => t ∈ hs {g} Y)) (a := Z)
    have h3 : 2 ≤ (((nb K (dom K) {g}).filter (fun Y => t ∈ hs {g} Y)).erase Z).card := by
      rw [dl] at e3
      omega
    refine h3.trans (card_le_card fun Y hY => ?_)
    simp only [nb, mem_erase, mem_filter] at hY ⊢
    obtain ⟨hne, ⟨h4, h5⟩, h6⟩ := hY
    exact ⟨⟨h4, (pair_mem hC hk hK hD e4 h5 hne.symm e5 h6).1⟩, (hs_vs h6).1⟩
  · exact absurd w2.1 h1
  · obtain ⟨g, rfl⟩ := card_eq_one.1 w2.1
    obtain ⟨-, b2, hq, -, b5, b6, b7⟩ := w2
    obtain ⟨hgC, hWC, hrW⟩ := hK.reg _ _ b2
    obtain ⟨-, hZC, hrZ⟩ := hK.reg _ _ x3
    obtain ⟨p, p1, p2, p3⟩ := hrW.common
    obtain ⟨-, p', q1, h, hh, q2, q3⟩ := mem_hs.1 (b7 w y1 y2).1
    have hp' : p' = p := p3 p' q1 (mem_vs.2 ⟨h, hh, q2⟩)
    subst hp'
    have hpw : p' ≠ w := fun h' => y2 (h' ▸ q1)
    obtain ⟨w₂, r1, r2⟩ : ∃ w₂ ∈ h, w₂ ∉ ({p', w} : Finset V) := by
      by_contra hno
      push Not at hno
      have h3 := card_le_card (show h ⊆ {p', w} from hno)
      rw [card_pair hpw, hC.unif W hWC h hh] at h3
      omega
    simp only [mem_insert, mem_singleton, not_or] at r2
    have hw₂ : w₂ ∈ vs W := mem_vs.2 ⟨h, hh, r1⟩
    have hw₂g : w₂ ∉ vs {g} := fun h' => r2.1 (p3 w₂ h' hw₂)
    obtain ⟨-, Y, hYD, s1, s2⟩ := b7 w₂ hw₂ hw₂g
    obtain ⟨-, hYC, hrY⟩ := hK.reg _ _ s1
    have hWZ : W ≠ Z := fun h' => b6 (h' ▸ y3.left)
    have hWY : W ≠ Y := fun h' => b6 (h' ▸ s2.left)
    obtain ⟨hWZK, hcom⟩ := pair_mem hC hk hK hD b2 x3 hWZ (b7 w y1 y2).1
      (mem_hs.2 ⟨y2, t, b5, y3⟩)
    have hw₂Z : w₂ ∉ vs Z := fun h' => r2.2 (hcom w₂ hw₂ h')
    have hYZ : Y ≠ Z := fun h' => hw₂Z (h' ▸ s2.right)
    have htw : t ≠ w := fun h' => y2 (h' ▸ b5)
    have htw₂ : t ≠ w₂ := fun h' => hw₂g (h' ▸ b5)
    have hF := good_ge hC hk hK hD (F := insert Y (insert Z (insert W {{g}})))
      (insert_subset hYD (insert_subset (hK.snd_mem x3) (insert_subset w1
        (singleton_subset_iff.2 x1)))) (g := g) (by simp) (Y := W) (by simp) hrW.1.symm
    have hfg : fv {{g}} = vs {g} := by simp [fv]
    have hc1 : (vs W ∩ fv {{g}}).card = 1 := by rw [hfg, inter_comm, hrW.2.2.2]
    have hc2 : 1 < (vs Z ∩ fv (insert W {{g}})).card := by
      refine one_lt_card.2 ⟨t, mem_inter.2 ⟨y3.left, ?_⟩, w, mem_inter.2 ⟨y3.right, ?_⟩, htw⟩
      · rw [fv_insert, hfg]
        exact mem_union_right _ b5
      · rw [fv_insert]
        exact mem_union_left _ y1
    rw [fx_insert q (by simp [hYZ, hWY.symm, hrY.1.symm]), fx_insert q (by
      simp [hWZ.symm, hrZ.1.symm]), fx_insert q (by simp [hrW.1.symm]), fx_single hC hgC,
      hrW.2.2.1, hrZ.2.2.1, hrY.2.2.1, hc1] at hF
    have hsub : ({t, w₂} : Finset V) ⊆ vs Y ∩ fv (insert Z (insert W {{g}})) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_inter.2 ⟨s2.left, vs_sub_fv (mem_insert_self _ _) y3.left⟩
      · exact mem_inter.2 ⟨s2.right, vs_sub_fv (mem_insert_of_mem (mem_insert_self _ _)) hw₂⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [card_pair htw₂]; omega)
    have hr : Reg q Z Y := by
      refine ⟨hYZ.symm, hrZ.2.2.1, hrY.2.2.1, card_eq_one.2 ⟨t, ?_⟩⟩
      refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨y3.left, s2.left⟩, fun v hv => ?_⟩
      rw [mem_inter] at hv
      have h3 : v ∈ ({t, w₂} : Finset V) := by
        rw [heq]
        exact mem_inter.2 ⟨hv.2, vs_sub_fv (mem_insert_self _ _) hv.1⟩
      simp only [mem_insert, mem_singleton] at h3
      exact h3.resolve_right fun h' => hw₂Z (h' ▸ hv.1)
    have hZY : (Z, Y) ∈ K := (hK.closed _ _ (hK.closed _ _ hWZK).1).2 Y hYC
      ⟨w, t, w₂, htw.symm, Ne.symm r2.2, htw₂, y3.symm, ⟨h, hh, q3, r1⟩, s2⟩ hr
    refine one_lt_card.2 ⟨{g}, mem_filter.2 ⟨mem_filter.2 ⟨x1, (hK.closed _ _ x3).1⟩, b5⟩, Y,
      mem_filter.2 ⟨mem_filter.2 ⟨hYD, hZY⟩, s2.left⟩, hrY.1⟩

end

section

variable {V : Type*} [DecidableEq V]

def py (q : ℕ) (Y Z : Finset (Finset V)) : ℤ :=
  if Z.card = 1 then (if Y.card = 1 then -1 else 0)
  else if q = 1 ∧ Z.card = 2 then 1
  else if Y.card = 1 then 2 * (q : ℤ) * dg Y Z + 2 * q else 0

def cg (q : ℕ) (Y Z : Finset (Finset V)) : ℤ :=
  (if 2 ≤ Z.card ∧ ¬ (q = 1 ∧ Z.card = 2) then 2 * (q : ℤ) * dg Y Z - 2 else 0)
    - (if Z.card = 1 then 1 else 0)

lemma wt_le {q d : ℕ} (h : d ≤ q + 2) :
    wt d ≤ 4 * (if 1 ≤ d then 1 else 0) + (q + 1) * (if 3 ≤ d then (d : ℤ) - 2 else 0) := by
  have h' : (d : ℤ) ≤ q + 2 := by exact_mod_cast h
  rw [wt]
  rcases Nat.lt_or_ge d 3 with h1 | h1
  · interval_cases d <;> norm_num
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]
    have h2 : (3 : ℤ) ≤ d := by exact_mod_cast h1
    nlinarith

lemma bad_card [Fintype V] (q : ℕ) (K : Finset (Finset (Finset V) × Finset (Finset V)))
    (D : Finset (Finset (Finset V))) : (bad q K D).card = ∑ t, (diam q K D t).card := by
  classical
  rw [bad, card_filter, sum_product_right]
  refine sum_congr rfl fun t _ => ?_
  rw [diam, card_filter]

lemma diamond_deg [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {Z : Finset (Finset V)} (h1 : Z.card ≠ 1) :
    2 * rho q K (dom K) Z ≤ (nb K (dom K) Z).card := by
  classical
  have h2 : ∑ t ∈ univ.filter (fun t => Z ∈ need q K (dom K) t), 2
      ≤ ∑ t ∈ univ.filter (fun t => Z ∈ need q K (dom K) t),
        ((nb K (dom K) Z).filter (fun Y => t ∈ vs Y)).card :=
    sum_le_sum fun t ht => need_diamond hC hk hK hD (mem_filter.1 ht).2 h1
  rw [sum_const, smul_eq_mul, mul_comm, ← rho, ← card_biUnion] at h2
  · exact h2.trans (card_le_card (biUnion_subset.2 fun t _ => filter_subset _ _))
  · intro t ht t' ht' hne
    rw [Function.onFun, disjoint_left]
    intro Y hY hY'
    obtain ⟨a1, a2⟩ := mem_filter.1 hY
    obtain ⟨p, -, -, hp⟩ := (hK.reg _ _ (mem_filter.1 a1).2).2.2.common
    exact hne ((hp t (need_vs (mem_filter.1 ht).2) a2).trans
      (hp t' (need_vs (mem_filter.1 ht').2) (mem_filter.1 hY').2).symm)

lemma pay_clump [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hD : 2 < fx q (dom K)) {Z : Finset (Finset V)} (hZ : Z ∈ dom K) :
    ∑ Y ∈ (nb K (dom K) Z).filter (fun Y => Y.card = 1), cg q Y Z
      + ((q : ℤ) + 1) * (if Z.card = 1 then (0 : ℤ) else mm q K (dom K) Z)
      ≤ ∑ Y ∈ nb K (dom K) Z, py q Y Z := by
  have hpos := card_pos.2 (hC.nonempty Z (hK.dom_mem hZ).1)
  by_cases h1 : Z.card = 1
  · rw [ite_eq_left h1, mul_zero, add_zero, sum_filter]
    refine le_of_eq (sum_congr rfl fun Y _ => ?_)
    have h2 : ¬ (2 ≤ Z.card ∧ ¬ (q = 1 ∧ Z.card = 2)) := fun h => by omega
    rw [py, cg, ite_eq_left h1, ite_eq_left h1, ite_eq_right h2]
    norm_num
  rw [ite_eq_right h1, mm, ite_eq_right h1]
  by_cases h2 : q = 1 ∧ Z.card = 2
  · have h3 : ∀ Y, cg q Y Z = 0 := fun Y => by
      rw [cg, ite_eq_right (fun h => h.2 h2), ite_eq_right h1, sub_zero]
    have h4 : ∀ Y, py q Y Z = 1 := fun Y => by rw [py, ite_eq_right h1, ite_eq_left h2]
    simp_rw [h3, h4]
    rw [sum_const_zero, sum_const, nsmul_eq_mul, mul_one, h2.1]
    have h5 := diamond_deg hC hk hK hD h1
    rw [h2.1] at h5
    have h6 : 2 * min 2 (rho 1 K (dom K) Z) ≤ (nb K (dom K) Z).card :=
      (Nat.mul_le_mul_left 2 (min_le_right _ _)).trans h5
    have h7 : (2 : ℤ) * (min 2 (rho 1 K (dom K) Z) : ℕ) ≤ (nb K (dom K) Z).card := by
      exact_mod_cast h6
    push_cast at h7 ⊢
    linarith
  · have h3 : ∀ Y, cg q Y Z = 2 * (q : ℤ) * dg Y Z - 2 := fun Y => by
      rw [cg, ite_eq_left (show 2 ≤ Z.card ∧ ¬ (q = 1 ∧ Z.card = 2) from ⟨by omega, h2⟩),
        ite_eq_right h1, sub_zero]
    have h4 : ∀ Y, py q Y Z = if Y.card = 1 then 2 * (q : ℤ) * dg Y Z + 2 * q else 0 :=
      fun Y => by rw [py, ite_eq_right h1, ite_eq_right h2]
    simp_rw [h3, h4]
    rw [← sum_filter]
    have h5 : ∑ Y ∈ (nb K (dom K) Z).filter (fun Y => Y.card = 1), (2 * (q : ℤ) * dg Y Z + 2 * q)
        = ∑ Y ∈ (nb K (dom K) Z).filter (fun Y => Y.card = 1), (2 * (q : ℤ) * dg Y Z - 2)
          + ((nb K (dom K) Z).filter (fun Y => Y.card = 1)).card * (2 * q + 2) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h5]
    have h6 : min 2 (rho q K (dom K) Z)
        ≤ 2 * ((nb K (dom K) Z).filter (fun Y => Y.card = 1)).card := by
      rcases Nat.eq_zero_or_pos (rho q K (dom K) Z) with h | h
      · rw [h]
        simp
      · obtain ⟨t, ht⟩ := card_pos.1 h
        obtain ⟨e, he, he1⟩ := need_single hK (mem_filter.1 ht).2 h1
        have : 0 < ((nb K (dom K) Z).filter (fun Y => Y.card = 1)).card :=
          card_pos.2 ⟨e, mem_filter.2 ⟨he, he1⟩⟩
        omega
    have h7 : ((min 2 (rho q K (dom K) Z) : ℕ) : ℤ)
        ≤ 2 * ((nb K (dom K) Z).filter (fun Y => Y.card = 1)).card := by exact_mod_cast h6
    have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℤ) ≤ q + 1 by positivity)
    linarith

lemma pay_block [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))}
    (hK : IsBlock C q K) (hD : 2 < fx q (dom K)) {g : Finset V} (hg : {g} ∈ dom K) :
    0 ≤ (2 * (q : ℤ) + 6) * ∑ e ∈ (dom K).filter (fun e => e.card = 1),
        (((link K e).card : ℤ) - q * ∑ Y ∈ nb K (dom K) e, (dg e Y : ℤ))
      + ∑ Z ∈ dom K, ∑ Y ∈ nb K (dom K) Z, py q Y Z := by
  have h0 := pot_nonneg hC hq hk hK hD hg
  set D := dom K with hDdef
  set E := D.filter (fun e => e.card = 1) with hE
  have h1 : ∀ e ∈ E, root q K D e ≤ 4 * (link K e).card
      + ((q : ℤ) + 1) * ∑ t, (if 3 ≤ dl K D e t then (dl K D e t : ℤ) - 2 else 0)
      + ∑ Y ∈ nb K D e, cf q e Y := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    obtain ⟨z, rfl⟩ := card_eq_one.1 he2
    have h2 : ∀ t, dl K D {z} t ≤ q + 2 := fun t =>
      (dl_le_two hC (fun Y hY => (hK.dom_mem hY).1) K {z} t).trans
        ((card_le_card inter_subset_left).trans
          (by rw [vs_single, single_card hC (hK.dom_mem he1).1]))
    have h3 := sum_le_sum (s := univ) fun t _ => wt_le (h2 t)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
    have h4 : ∑ t, (if 1 ≤ dl K D {z} t then (1 : ℤ) else 0) = (link K {z}).card := by
      rw [link, card_filter]
      push_cast
      rfl
    rw [h4] at h3
    rw [root]
    linarith
  have h2 := sum_le_sum h1
  rw [← pot, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  have h3 : ∑ e ∈ E, ∑ t, (if 3 ≤ dl K D e t then (dl K D e t : ℤ) - 2 else 0)
      = ∑ t, ∑ e ∈ heavy K D t, ((dl K D e t : ℤ) - 2) := by
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter, hE, filter_filter, heavy]
  have h4 := (sum_le_sum (s := univ) fun t _ => need_card hC hk hK hD t).trans
    (sum_need hC hk hK hD hg)
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← bad_card] at h4
  rw [← hDdef] at h4
  have h5 : ∑ X ∈ D, (mm q K D X : ℤ)
      = 2 * E.card + ∑ X ∈ D, (if X.card = 1 then (0 : ℤ) else mm q K D X) := by
    rw [hE, card_filter]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : X.card = 1
    · rw [ite_eq_left h, ite_eq_left h, mm, ite_eq_left h]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
      norm_num
  have h6 := sum_le_sum (s := D) fun Z hZ => pay_clump hC hk hK hD hZ
  rw [sum_add_distrib, ← mul_sum, ← hDdef] at h6
  have h7 : ∑ e ∈ E, ∑ Y ∈ nb K D e, cf q e Y
      = ∑ e ∈ E, (-4 * (q : ℤ) * ∑ Y ∈ nb K D e, (dg e Y : ℤ))
        + ∑ Z ∈ D, ∑ Y ∈ (nb K D Z).filter (fun Y => Y.card = 1), cg q Y Z := by
    have h8 : ∑ Z ∈ D, ∑ Y ∈ (nb K D Z).filter (fun Y => Y.card = 1), cg q Y Z
        = ∑ e ∈ E, ∑ Y ∈ nb K D e, cg q e Y := by
      simp_rw [hE, nb, filter_filter, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : e.card = 1
      · rw [ite_eq_left h]
        refine sum_congr rfl fun Y _ => ?_
        have h9 : (Y, e) ∈ K ↔ (e, Y) ∈ K :=
          ⟨fun h => (hK.closed _ _ h).1, fun h => (hK.closed _ _ h).1⟩
        simp only [h9, h, and_true]
      · rw [ite_eq_right h]
        exact sum_eq_zero fun Y _ => ite_eq_right fun h' => h h'.2
    rw [h8, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    rw [cf, cg]
    ring
  have h8 : ∀ e ∈ E, (1 : ℤ) ≤ (link K e).card - q * ∑ Y ∈ nb K D e, (dg e Y : ℤ) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    obtain ⟨z, rfl⟩ := card_eq_one.1 he2
    have h9 := link_ge hC hk hK hD he1
    have h10 : ((q * ∑ Y ∈ nb K D {z}, dg {z} Y + 1 : ℕ) : ℤ) ≤ (link K {z}).card := by
      exact_mod_cast h9
    push_cast at h10
    linarith
  have h9 := sum_le_sum h8
  rw [sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib, ← mul_sum] at h9
  rw [sum_sub_distrib, ← mul_sum]
  rw [← mul_sum] at h7
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have h10 := mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ q + 1 by positivity)
  have h11 : (0 : ℤ) ≤ ((q : ℤ) - 1) * (2 * (bad q K D).card) := by
    apply mul_nonneg <;> [linarith; positivity]
  have h12 := mul_le_mul_of_nonneg_left h9 (show (0 : ℤ) ≤ 2 * (q + 1) by positivity)
  rw [h3] at h2
  rw [h5] at h10
  generalize ∑ t, ∑ e ∈ heavy K D t, ((dl K D e t : ℤ) - 2) = x1 at *
  generalize ∑ X ∈ D, (if X.card = 1 then (0 : ℤ) else mm q K D X) = x2 at *
  generalize ∑ e ∈ E, ∑ Y ∈ nb K D e, (dg e Y : ℤ) = x3 at *
  generalize ∑ e ∈ E, ((link K e).card : ℤ) = x4 at *
  generalize ∑ Z ∈ D, ∑ Y ∈ nb K D Z, py q Y Z = x5 at *
  generalize ∑ Z ∈ D, ∑ Y ∈ (nb K D Z).filter (fun Y => Y.card = 1), cg q Y Z = x6 at *
  nlinarith

end

section

variable {V : Type*} [DecidableEq V]

noncomputable def cc (q : ℕ) (Y : Finset (Finset V)) : ℝ :=
  if Y.card = 1 ∨ ex q Y ≠ 2 then 0 else if q = 1 ∧ Y.card = 2 then 1 / 2 else 7 / 8

noncomputable def ws (q : ℕ) (Y : Finset (Finset V)) (d : ℕ) : ℝ :=
  d + cc q Y * ((Y.card - d) / (Y.card - 1))

noncomputable def bb (q : ℕ) (Y : Finset (Finset V)) : ℝ :=
  Y.card + 2 * (cc q Y * q * Y.card) / (q + 2)

end

def Kind (q a d B w : ℝ) : Prop :=
  (a = 1 ∧ d = 1 ∧ B = 1 ∧ w = 1) ∨
    (q = 1 ∧ a = 2 ∧ B = 8 / 3 ∧ ((d = 1 ∧ w = 3 / 2) ∨ (d = 2 ∧ w = 2))) ∨
    (((q = 1 ∧ 3 ≤ a) ∨ (2 ≤ q ∧ 2 ≤ a)) ∧ 4 * (q + 2) * B = a * (11 * q + 8) ∧
      ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ d = a - s * (a - 1) ∧ w = d + 7 * s / 8)

lemma kind_of {V : Type*} [DecidableEq V] (q : ℕ) (hq : 1 ≤ q) {Y : Finset (Finset V)}
    (h2 : ex q Y = 2) {d : ℕ} (h1 : 1 ≤ d) (hd : d ≤ Y.card) :
    Kind q Y.card d (bb q Y) (ws q Y d) := by
  rw [Kind, ws, bb, cc]
  by_cases a1 : Y.card = 1
  · left
    have : d = 1 := by omega
    rw [a1, this]
    simp
  · right
    rw [ite_eq_right (by simp [a1, h2])]
    by_cases a2 : q = 1 ∧ Y.card = 2
    · left
      obtain ⟨rfl, a2⟩ := a2
      rw [ite_eq_left ⟨rfl, a2⟩, a2]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl
      · left
        norm_num
      · right
        norm_num
    · right
      rw [ite_eq_right a2]
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have h3 : (2 : ℝ) ≤ Y.card := by exact_mod_cast (by omega : 2 ≤ Y.card)
      have h4 : (1 : ℝ) ≤ d := by exact_mod_cast h1
      have h5 : (d : ℝ) ≤ Y.card := by exact_mod_cast hd
      have h6 : (0 : ℝ) < Y.card - 1 := by linarith
      refine ⟨?_, ?_, ((Y.card : ℝ) - d) / (Y.card - 1), ?_, ?_, ?_, ?_⟩
      · by_cases h7 : q = 1
        · left
          subst h7
          exact ⟨by norm_num, by exact_mod_cast (by omega : 3 ≤ Y.card)⟩
        · exact Or.inr ⟨by exact_mod_cast (by omega : 2 ≤ q), h3⟩
      · field_simp
        ring
      · exact div_nonneg (by linarith) h6.le
      · rw [div_le_one h6]
        linarith
      · field_simp
        ring
      · ring

def val (q dY dZ BY BZ wY wZ : ℝ) : ℝ :=
  2 * q * (q + 3) * (dY * BZ + dZ * BY) - 2 * (2 * q ^ 2 + 6 * q + 1) * wY * wZ

lemma val_symm (q dY dZ BY BZ wY wZ : ℝ) : val q dY dZ BY BZ wY wZ = val q dZ dY BZ BY wZ wY := by
  rw [val, val]
  ring

lemma val_big {q a d B w : ℝ} (hqa : (q = 1 ∧ 3 ≤ a) ∨ (2 ≤ q ∧ 2 ≤ a))
    (hB : 4 * (q + 2) * B = a * (11 * q + 8))
    (hs : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ d = a - s * (a - 1) ∧ w = d + 7 * s / 8) :
    2 * q * d + 2 * q ≤ val q 1 d 1 B 1 w := by
  obtain ⟨s, h0, h1, rfl, rfl⟩ := hs
  have hq : 1 ≤ q := by rcases hqa with h | h <;> linarith [h.1]
  have e0 : 0 ≤ 2 * q * (q + 3) * (B + a) - 2 * (2 * q ^ 2 + 6 * q + 1) * a - 2 * q * a - 2 * q := by
    have h2 : 0 ≤ (4 * (q + 2)) * (2 * q * (q + 3) * (B + a) - 2 * (2 * q ^ 2 + 6 * q + 1) * a
        - 2 * q * a - 2 * q) := by
      have h3 : (4 * (q + 2)) * (2 * q * (q + 3) * (B + a) - 2 * (2 * q ^ 2 + 6 * q + 1) * a
        - 2 * q * a - 2 * q) = (14 * q ^ 3 + 34 * q ^ 2 - 24 * q - 16) * a - 8 * q ^ 2 - 16 * q := by
        linear_combination (2 * q * (q + 3)) * hB
      rw [h3]
      rcases hqa with ⟨rfl, h⟩ | ⟨h, h'⟩
      · linarith
      · have h4 : 0 ≤ 14 * q ^ 3 + 34 * q ^ 2 - 24 * q - 16 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg q)]
        have h5 := mul_le_mul_of_nonneg_left h' h4
        nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg q)]
    exact nonneg_of_mul_nonneg_right h2 (by linarith)
  have e1 : 0 ≤ 2 * q * (q + 3) * (B + 1) - 2 * (2 * q ^ 2 + 6 * q + 1) * (15 / 8) - 4 * q := by
    have h2 : 0 ≤ (4 * (q + 2)) * (2 * q * (q + 3) * (B + 1)
        - 2 * (2 * q ^ 2 + 6 * q + 1) * (15 / 8) - 4 * q) := by
      have h3 : (4 * (q + 2)) * (2 * q * (q + 3) * (B + 1)
        - 2 * (2 * q ^ 2 + 6 * q + 1) * (15 / 8) - 4 * q)
          = 2 * q * (q + 3) * (11 * q + 8) * a + 4 * (q + 2) * (2 * q * (q + 3)
            - 2 * (2 * q ^ 2 + 6 * q + 1) * (15 / 8) - 4 * q) := by
        linear_combination (2 * q * (q + 3)) * hB
      rw [h3]
      rcases hqa with ⟨rfl, h⟩ | ⟨h, h'⟩
      · linarith
      · have h4 : 0 ≤ 2 * q * (q + 3) * (11 * q + 8) := by positivity
        have h5 := mul_le_mul_of_nonneg_left h' h4
        nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg q)]
    exact nonneg_of_mul_nonneg_right h2 (by linarith)
  have h2 := add_nonneg (mul_nonneg (sub_nonneg.2 h1) e0) (mul_nonneg h0 e1)
  rw [val]
  linarith

lemma sq_big {q a d B w : ℝ} (hqa : (q = 1 ∧ 3 ≤ a) ∨ (2 ≤ q ∧ 2 ≤ a))
    (hB : 4 * (q + 2) * B = a * (11 * q + 8))
    (hs : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ d = a - s * (a - 1) ∧ w = d + 7 * s / 8) :
    (2 * q ^ 2 + 6 * q + 1) * w ^ 2 ≤ 2 * q * (q + 3) * B * d ∧ 0 ≤ B ∧ 0 ≤ d ∧ 0 ≤ w := by
  obtain ⟨s, h0, h1, rfl, rfl⟩ := hs
  have hq : 1 ≤ q := by rcases hqa with h | h <;> linarith [h.1]
  have ha : 2 ≤ a := by rcases hqa with h | h <;> linarith [h.2]
  have hB0 : 0 ≤ B := by
    refine nonneg_of_mul_nonneg_right (a := 4 * (q + 2)) ?_ (by linarith)
    rw [hB]
    positivity
  have hd : 0 ≤ a - s * (a - 1) := by nlinarith
  refine ⟨?_, hB0, hd, by positivity⟩
  have e0 : 0 ≤ 2 * q * (q + 3) * B * a - (2 * q ^ 2 + 6 * q + 1) * a ^ 2 := by
    have h3 : (4 * (q + 2)) * (2 * q * (q + 3) * B * a - (2 * q ^ 2 + 6 * q + 1) * a ^ 2)
        = (14 * q ^ 3 + 42 * q ^ 2 - 4 * q - 8) * a ^ 2 := by
      linear_combination (2 * q * (q + 3) * a) * hB
    refine nonneg_of_mul_nonneg_right (a := 4 * (q + 2)) ?_ (by linarith)
    rw [h3]
    have : 0 ≤ 14 * q ^ 3 + 42 * q ^ 2 - 4 * q - 8 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg q)]
    positivity
  have e1 : 0 ≤ 2 * q * (q + 3) * B - (2 * q ^ 2 + 6 * q + 1) * (15 / 8) ^ 2 := by
    have h3 : (4 * (q + 2)) * (2 * q * (q + 3) * B - (2 * q ^ 2 + 6 * q + 1) * (15 / 8) ^ 2)
        = 2 * q * (q + 3) * (11 * q + 8) * a
          - 4 * (q + 2) * (2 * q ^ 2 + 6 * q + 1) * (15 / 8) ^ 2 := by
      linear_combination (2 * q * (q + 3)) * hB
    refine nonneg_of_mul_nonneg_right (a := 4 * (q + 2)) ?_ (by linarith)
    rw [h3]
    rcases hqa with ⟨rfl, h⟩ | ⟨h, h'⟩
    · linarith
    · have h4 : 0 ≤ 2 * q * (q + 3) * (11 * q + 8) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h' h4
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by ring⟩
      have hp : 0 ≤ p := by linarith
      have h6 : 0 ≤ p ^ 3 := by positivity
      have h7 : 0 ≤ p ^ 2 := by positivity
      nlinarith
  have h2 := add_nonneg (mul_nonneg (sub_nonneg.2 h1) e0) (mul_nonneg h0 e1)
  have h3 : 0 ≤ (2 * q ^ 2 + 6 * q + 1) * (s * (1 - s)) * (a - 15 / 8) ^ 2 := by
    have := sub_nonneg.2 h1
    positivity
  nlinarith

lemma val_ge {q a b d e B B' w w' : ℝ} (h : Kind q a d B w) (h' : Kind q b e B' w')
    (hq : 1 ≤ q) :
    (if b = 1 then (if a = 1 then (-1 : ℝ) else 0) else if q = 1 ∧ b = 2 then 1
        else if a = 1 then 2 * q * e + 2 * q else 0)
      + (if a = 1 then (if b = 1 then (-1 : ℝ) else 0) else if q = 1 ∧ a = 2 then 1
        else if b = 1 then 2 * q * d + 2 * q else 0) ≤ val q d e B B' w w' := by
  have big : ∀ {x : ℝ}, (q = 1 ∧ 3 ≤ x) ∨ (2 ≤ q ∧ 2 ≤ x) → x ≠ 1 ∧ ¬ (q = 1 ∧ x = 2) := by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, fun h => by linarith [h.2]⟩
    · exact ⟨by linarith, fun h => by linarith [h.1]⟩
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨h1, h2, h3⟩ <;>
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h1', rfl, rfl, h'⟩ | ⟨h1', h2', h3'⟩
  · norm_num [val]
    nlinarith
  · subst h1'
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [val]
  · obtain ⟨g1, g2⟩ := big h1'
    simp only [g1, g2, ite_true, ite_false, add_zero]
    exact val_big h1' h2' h3'
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [val]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [val]
  · obtain ⟨g1, g2⟩ := big h1'
    have hb : 3 ≤ b := by rcases h1' with h | h <;> linarith [h.1, h.2]
    have g3 : (2 : ℝ) ≠ 1 := by norm_num
    have g4 : b ≠ 2 := by linarith
    simp only [g1, g3, g4, ite_true, ite_false, zero_add, and_self, and_false]
    obtain ⟨s, s0, s1, rfl, rfl⟩ := h3'
    rw [val]
    have h4 := mul_nonneg s0 (show 0 ≤ b - 3 by linarith)
    have h5 := mul_nonneg (sub_nonneg.2 s1) (show 0 ≤ b - 3 by linarith)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  · obtain ⟨g1, g2⟩ := big h1
    simp only [g1, g2, ite_true, ite_false, zero_add]
    rw [val_symm]
    exact val_big h1 h2 h3
  · subst h1'
    obtain ⟨g1, g2⟩ := big h1
    have hb : 3 ≤ a := by rcases h1 with h | h <;> linarith [h.1, h.2]
    have g3 : (2 : ℝ) ≠ 1 := by norm_num
    have g4 : a ≠ 2 := by linarith
    simp only [g1, g3, g4, ite_true, ite_false, add_zero, and_self, and_false]
    obtain ⟨s, s0, s1, rfl, rfl⟩ := h3
    rw [val]
    have h4 := mul_nonneg s0 (show 0 ≤ a - 3 by linarith)
    have h5 := mul_nonneg (sub_nonneg.2 s1) (show 0 ≤ a - 3 by linarith)
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  · obtain ⟨g1, g2⟩ := big h1
    obtain ⟨g1', g2'⟩ := big h1'
    simp only [g1, g2, g1', g2', ite_false, add_zero]
    obtain ⟨a1, a2, a3, a4⟩ := sq_big h1 h2 h3
    obtain ⟨b1, b2, b3, b4⟩ := sq_big h1' h2' h3'
    rw [val]
    set M := 2 * q ^ 2 + 6 * q + 1 with hM
    have hM0 : 0 ≤ M := by positivity
    have hT : 0 ≤ M * w * w' := by positivity
    have hP : 0 ≤ 2 * q * (q + 3) * (d * B') := by positivity
    have hQ : 0 ≤ 2 * q * (q + 3) * (e * B) := by positivity
    have hPQ : (M * w * w') ^ 2 ≤ 2 * q * (q + 3) * (d * B') * (2 * q * (q + 3) * (e * B)) := by
      have := mul_le_mul a1 b1 (by positivity) (by positivity)
      calc (M * w * w') ^ 2 = M * w ^ 2 * (M * w' ^ 2) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hS : (2 * (M * w * w')) ^ 2
        ≤ (2 * q * (q + 3) * (d * B') + 2 * q * (q + 3) * (e * B)) ^ 2 := by
      nlinarith [sq_nonneg (2 * q * (q + 3) * (d * B') - 2 * q * (q + 3) * (e * B))]
    have := (sq_le_sq₀ (by positivity) (by positivity)).1 hS
    linarith

section

variable {V : Type*} [DecidableEq V]

noncomputable def ww (q : ℕ) (Y : Finset (Finset V)) (v : V) : ℝ :=
  if v ∈ vs Y then ws q Y (Y.filter (fun h => v ∈ h)).card else 0

noncomputable def ss [Fintype V] (q : ℕ) (X Y : Finset (Finset V)) : ℝ :=
  ∑ v, ww q X v * ww q Y v

lemma dg_deg {q : ℕ} {X Y : Finset (Finset V)} (hr : Reg q X Y) {v : V} (h1 : v ∈ vs X)
    (h2 : v ∈ vs Y) : dg X Y = (Y.filter (fun h => v ∈ h)).card := by
  obtain ⟨p, p1, p2, p3⟩ := hr.common
  rw [dg]
  refine congrArg card (filter_congr fun h hh => ⟨?_, fun h5 => ⟨v, mem_inter.2 ⟨h5, h1⟩⟩⟩)
  rintro ⟨u, hu⟩
  rw [mem_inter] at hu
  exact ((p3 u hu.2 (mem_vs.2 ⟨h, hh, hu.1⟩)).trans (p3 v h1 h2).symm) ▸ hu.1

lemma ss_reg [Fintype V] {q : ℕ} {X Y : Finset (Finset V)} (hr : Reg q X Y) :
    ss q X Y = ws q X (dg Y X) * ws q Y (dg X Y) := by
  obtain ⟨p, p1, p2, p3⟩ := hr.common
  rw [ss, sum_eq_single p]
  · rw [ww, ww, ite_eq_left p1, ite_eq_left p2, dg_deg hr p1 p2, dg_deg hr.symm p2 p1]
  · intro v _ hv
    by_cases h1 : v ∈ vs X
    · by_cases h2 : v ∈ vs Y
      · exact absurd (p3 v h1 h2) hv
      · rw [ww, ww, ite_eq_right h2, mul_zero]
    · rw [ww, ite_eq_right h1, zero_mul]
  · exact fun h => absurd (mem_univ p) h

lemma ss_symm [Fintype V] (q : ℕ) (X Y : Finset (Finset V)) : ss q X Y = ss q Y X :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma pair_val [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) {X Y : Finset (Finset V)} (hX : X ∈ C) (hY : Y ∈ C) (hr : Reg q X Y) :
    (py q X Y : ℝ) + py q Y X + 2 * (2 * (q : ℝ) ^ 2 + 6 * q + 1) * ss q X Y
      ≤ 2 * (q : ℝ) * (q + 3) * (dg Y X * bb q Y) + 2 * (q : ℝ) * (q + 3) * (dg X Y * bb q X) := by
  have h1 := kind_of q hq hr.2.1 (hs_card hC hX hr.symm).2 (dg_le Y X)
  have h2 := kind_of q hq hr.2.2.1 (hs_card hC hY hr).2 (dg_le X Y)
  have h3 := val_ge h1 h2 (by exact_mod_cast hq)
  have e : ∀ A B : Finset (Finset V), ((py q A B : ℤ) : ℝ) = (if (B.card : ℝ) = 1 then
      (if (A.card : ℝ) = 1 then (-1 : ℝ) else 0) else if (q : ℝ) = 1 ∧ (B.card : ℝ) = 2 then 1
        else if (A.card : ℝ) = 1 then 2 * (q : ℝ) * dg A B + 2 * q else 0) := by
    intro A B
    have a1 : ((A.card : ℝ) = 1) ↔ A.card = 1 := by norm_cast
    have a2 : ((B.card : ℝ) = 1) ↔ B.card = 1 := by norm_cast
    have a3 : ((B.card : ℝ) = 2) ↔ B.card = 2 := by norm_cast
    have a4 : ((q : ℝ) = 1) ↔ q = 1 := by norm_cast
    simp only [a1, a2, a3, a4, py]
    split_ifs <;> push_cast <;> rfl
  rw [← e, ← e, val] at h3
  rw [ss_reg hr]
  linarith

lemma sum_swap {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : TriClosed C q K)
    (p : Finset (Finset V) → Finset (Finset V) → Prop) [∀ A B, Decidable (p A B)]
    (hp : ∀ A B, p A B → p B A) (f : Finset (Finset V) → Finset (Finset V) → ℝ) :
    ∑ x ∈ K.filter (fun x => p x.1 x.2), f x.1 x.2
      = ∑ x ∈ K.filter (fun x => p x.1 x.2), f x.2 x.1 := by
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    rw [mem_filter] at h ⊢
    exact ⟨(hK _ _ h.1).1, hp _ _ h.2⟩
  · rintro ⟨A, B⟩ h
    rw [mem_filter] at h ⊢
    exact ⟨(hK _ _ h.1).1, hp _ _ h.2⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

lemma sum_val [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (p : Finset (Finset V) → Finset (Finset V) → Prop) [∀ A B, Decidable (p A B)]
    (hp : ∀ A B, p A B → p B A) :
    ∑ x ∈ K.filter (fun x => p x.1 x.2), (py q x.2 x.1 : ℝ)
      + (2 * (q : ℝ) ^ 2 + 6 * q + 1) * ∑ x ∈ K.filter (fun x => p x.1 x.2), ss q x.1 x.2
      ≤ 2 * (q : ℝ) * (q + 3) * ∑ x ∈ K.filter (fun x => p x.1 x.2), dg x.1 x.2 * bb q x.1 := by
  have h1 := sum_le_sum (s := K.filter (fun x => p x.1 x.2)) fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hK.reg _ _ (mem_filter.1 hx).1
    exact pair_val hC hq h1 h2 h3
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_swap hK.closed p hp (fun A B => (py q A B : ℝ)),
    sum_swap hK.closed p hp (fun A B => (dg B A : ℝ) * bb q B)] at h1
  linarith

lemma sum_dom {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (f : Finset (Finset V) → Finset (Finset V) → ℝ) :
    ∑ x ∈ K, f x.1 x.2 = ∑ X ∈ dom K, ∑ Y ∈ nb K (dom K) X, f X Y := by
  have h : K = (dom K ×ˢ dom K).filter (fun x => x ∈ K) := by
    ext ⟨A, B⟩
    rw [mem_filter, mem_product]
    exact ⟨fun h => ⟨⟨mem_dom.2 ⟨B, h⟩, hK.snd_mem h⟩, h⟩, fun h => h.2⟩
  conv_lhs => rw [h]
  rw [sum_filter, sum_product]
  exact sum_congr rfl fun X _ => by rw [nb, sum_filter]

lemma bb_single {q : ℕ} {Y : Finset (Finset V)} (h : Y.card = 1) : bb q Y = 1 := by
  rw [bb, cc, ite_eq_left (Or.inl h), h]
  norm_num

lemma block_good [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))}
    (hK : IsBlock C q K) (hD : 2 < fx q (dom K)) {g : Finset V} (hg : {g} ∈ dom K) :
    (2 * (q : ℝ) ^ 2 + 6 * q + 1) * ∑ x ∈ K, ss q x.1 x.2
      ≤ (2 * (q : ℝ) + 6) * ∑ e ∈ (dom K).filter (fun e => e.card = 1), ((link K e).card : ℝ)
        + 2 * (q : ℝ) * (q + 3) * ∑ x ∈ K.filter (fun x => x.1.card ≠ 1),
          dg x.1 x.2 * bb q x.1 := by
  have h1 := sum_val hC hq hK (fun _ _ => True) (fun _ _ _ => trivial)
  simp only [filter_true] at h1
  have h2 := pay_block hC hq hk hK hD hg
  have h3 : (0 : ℝ) ≤ (2 * (q : ℝ) + 6) * ∑ e ∈ (dom K).filter (fun e => e.card = 1),
        (((link K e).card : ℝ) - q * ∑ Y ∈ nb K (dom K) e, (dg e Y : ℝ))
      + ∑ Z ∈ dom K, ∑ Y ∈ nb K (dom K) Z, (py q Y Z : ℝ) := by exact_mod_cast h2
  rw [← sum_dom hK (fun A B => (py q B A : ℝ)), sum_sub_distrib, ← mul_sum] at h3
  have h4 := sum_filter_add_sum_filter_not K (fun x => x.1.card = 1)
    (fun x => (dg x.1 x.2 : ℝ) * bb q x.1)
  have h5 : ∑ x ∈ K.filter (fun x => x.1.card = 1), (dg x.1 x.2 : ℝ) * bb q x.1
      = ∑ e ∈ (dom K).filter (fun e => e.card = 1), ∑ Y ∈ nb K (dom K) e, (dg e Y : ℝ) := by
    rw [sum_filter, sum_dom hK (fun A B => if A.card = 1 then (dg A B : ℝ) * bb q A else 0),
      sum_filter]
    refine sum_congr rfl fun X _ => ?_
    split_ifs with h
    · exact sum_congr rfl fun Y _ => by rw [bb_single h, mul_one]
    · exact sum_const_zero
  rw [← h4, h5] at h1
  linarith

lemma block_big [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) {K : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K) :
    (2 * (q : ℝ) ^ 2 + 6 * q + 1) *
        ∑ x ∈ K.filter (fun x => x.1.card ≠ 1 ∧ x.2.card ≠ 1), ss q x.1 x.2
      ≤ 2 * (q : ℝ) * (q + 3) * ∑ x ∈ K.filter (fun x => x.1.card ≠ 1 ∧ x.2.card ≠ 1),
          dg x.1 x.2 * bb q x.1 := by
  have h1 := sum_val hC hq hK (fun A B => A.card ≠ 1 ∧ B.card ≠ 1) (fun _ _ h => ⟨h.2, h.1⟩)
  have h2 : (0 : ℝ) ≤ ∑ x ∈ K.filter (fun x => x.1.card ≠ 1 ∧ x.2.card ≠ 1),
      (py q x.2 x.1 : ℝ) := by
    refine sum_nonneg fun x hx => ?_
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
    rw [py, ite_eq_right h3]
    split_ifs <;> norm_num
  linarith

lemma cc_bound (q : ℕ) (Y : Finset (Finset V)) : 0 ≤ cc q Y ∧ cc q Y ≤ 1 := by
  rw [cc]
  split_ifs <;> norm_num

lemma ws_bound (q : ℕ) {Y : Finset (Finset V)} {d : ℕ} (hd : d ≤ Y.card) :
    0 ≤ ws q Y d ∧ ws q Y d ≤ Y.card := by
  obtain ⟨c0, c1⟩ := cc_bound q Y
  have h1 : (d : ℝ) ≤ Y.card := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [ws]
  rcases Nat.lt_or_ge Y.card 2 with h | h
  · have h3 : ((Y.card : ℝ) - d) / (Y.card - 1) = 0 := by
      rw [div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
      rcases Nat.lt_or_ge Y.card 1 with h' | h'
      · left
        exact_mod_cast (by omega : Y.card = d)
      · right
        exact_mod_cast (by omega : Y.card = 1)
    rw [h3, mul_zero, add_zero]
    exact ⟨h0, h1⟩
  · have h2 : (2 : ℝ) ≤ Y.card := by exact_mod_cast h
    have h3 : 0 ≤ ((Y.card : ℝ) - d) / (Y.card - 1) := div_nonneg (by linarith) (by linarith)
    have h4 : ((Y.card : ℝ) - d) / (Y.card - 1) ≤ Y.card - d :=
      div_le_self (by linarith) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right c1 h3
    have h6 := mul_nonneg c0 h3
    constructor <;> linarith

lemma ww_bound (q : ℕ) (Y : Finset (Finset V)) (v : V) : 0 ≤ ww q Y v ∧ ww q Y v ≤ Y.card := by
  rw [ww]
  split_ifs
  · exact ws_bound q (card_filter_le _ _)
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

lemma ww_sum [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) :
    ∑ v, ww q Y v = ((q : ℝ) + 2) * Y.card + cc q Y * q * Y.card := by
  have h1 : ∑ v ∈ vs Y, ((Y.filter (fun h => v ∈ h)).card : ℝ) = ((q : ℝ) + 2) * Y.card := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm]
    have h2 : ∀ h ∈ Y, ∑ v ∈ vs Y, (((if v ∈ h then 1 else 0 : ℕ)) : ℝ) = (q : ℝ) + 2 := by
      intro h hh
      rw [← Nat.cast_sum, ← card_filter, filter_mem_eq_inter,
        inter_eq_right.2 (fun v hv => mem_vs.2 ⟨h, hh, hv⟩), hC.unif Y hY h hh]
      push_cast
      ring
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
    ring
  simp_rw [ww]
  rw [sum_ite_mem, univ_inter]
  simp_rw [ws]
  rw [sum_add_distrib, h1, ← mul_sum, ← sum_div, sum_sub_distrib, h1, sum_const, nsmul_eq_mul]
  by_cases h2 : Y.card = 1 ∨ ex q Y ≠ 2
  · rw [cc, ite_eq_left h2]
    ring
  · push Not at h2
    obtain ⟨h2, h3⟩ := h2
    have h4 := card_pos.2 (hC.nonempty Y hY)
    have h5 : (2 : ℝ) ≤ Y.card := by exact_mod_cast (by omega : 2 ≤ Y.card)
    have h6 : ((vs Y).card : ℝ) = q * Y.card + 2 := by
      have : ((vs Y).card : ℤ) = q * Y.card + 2 := by rw [ex] at h3; linarith
      exact_mod_cast this
    have h7 : ((Y.card : ℝ) - 1) ≠ 0 := by linarith
    rw [h6]
    field_simp
    ring

lemma ss_nonneg [Fintype V] (q : ℕ) (X Y : Finset (Finset V)) : 0 ≤ ss q X Y :=
  sum_nonneg fun v _ => mul_nonneg (ww_bound q X v).1 (ww_bound q Y v).1

lemma ss_le [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (X : Finset (Finset V)) {Y : Finset (Finset V)} (hY : Y ∈ C) :
    ss q X Y ≤ X.card * (2 * ((q : ℝ) + 2) * Y.card) := by
  have h1 : ss q X Y ≤ ∑ v, (X.card : ℝ) * ww q Y v :=
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ww_bound q X v).2 (ww_bound q Y v).1
  rw [← mul_sum, ww_sum hC hY] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h2 := mul_le_mul_of_nonneg_right (cc_bound q Y).2 (show (0 : ℝ) ≤ q * Y.card by positivity)
  have h3 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  linarith

lemma ss_single [Fintype V] {q : ℕ} {X Y : Finset (Finset V)} (hr : Reg q X Y)
    (h1 : X.card = 1) : ss q X Y ≤ Y.card := by
  rw [ss_reg hr]
  have h2 := ws_bound q (dg_le X Y)
  have h3 := ws_bound q (dg_le Y X)
  rw [h1, Nat.cast_one] at h3
  have h4 := mul_le_mul_of_nonneg_right h3.2 h2.1
  linarith [h2.2]

lemma bb_bound (q : ℕ) (Y : Finset (Finset V)) : 0 ≤ bb q Y ∧ bb q Y ≤ 3 * Y.card := by
  obtain ⟨c0, c1⟩ := cc_bound q Y
  have h0 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  rw [bb]
  constructor
  · positivity
  · have h1 : 2 * (cc q Y * q * Y.card) / ((q : ℝ) + 2) ≤ 2 * Y.card := by
      rw [div_le_iff₀ (by linarith)]
      have h2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg hq h0)
      nlinarith
    linarith

end

lemma last_count {n m D q k S : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hD : 0 ≤ D) (hq : 1 ≤ q)
    (hk : 3 ≤ k) (h1 : ((q + 2) * m + D) ^ 2 ≤ n * S)
    (h2 : (2 * q ^ 2 + 6 * q + 1) * S ≤ (2 * q + 6) * n * (m + 2 * D / (q + 2))
      + (2 * q ^ 2 + 6 * q + 1) * (10 * (q + 2) * k ^ 2 * m)) :
    (q + 2) ^ 2 * m ≤ (2 * q + 6) / (2 * q ^ 2 + 6 * q + 1) * n ^ 2 + 10 * (q + 2) * k ^ 2 * n := by
  have hA : 0 < 2 * q ^ 2 + 6 * q + 1 := by positivity
  have hr : 0 < q + 2 := by linarith
  have ht : 0 < 2 * q + 6 := by linarith
  have hc : 0 ≤ 10 * (q + 2) * k ^ 2 := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = D / (q + 2) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ div_nonneg hD hr.le
  have hDx : D = (q + 2) * x := by rw [hx]; field_simp
  have h2x : 2 * D / (q + 2) = 2 * x := by rw [hx]; ring
  rw [h2x] at h2
  rw [hDx] at h1
  generalize 2 * q ^ 2 + 6 * q + 1 = A at *
  generalize 10 * (q + 2) * k ^ 2 = c at *
  generalize 2 * q + 6 = t at *
  generalize q + 2 = r at *
  have goal : A * (r ^ 2 * m) ≤ t * n ^ 2 + A * (c * n) := by
    by_cases hs : A * (r ^ 2 * m) ≤ t * n ^ 2
    · have : 0 ≤ A * (c * n) := by positivity
      linarith
    · push Not at hs
      have hm0 : 0 < m := by
        rcases hm.lt_or_eq with h | h
        · exact h
        · rw [← h] at hs
          have : 0 ≤ t * n ^ 2 := by positivity
          linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hA.le
      have h4 := mul_le_mul_of_nonneg_left h2 hn
      have h5 := mul_le_mul_of_nonneg_left hs.le hx0
      have h6 : 0 ≤ A * (r * x) ^ 2 := by positivity
      have h7 : m * (A * (r ^ 2 * m)) ≤ m * (t * n ^ 2 + A * (c * n)) := by
        linarith
      exact le_of_mul_le_mul_left h7 hm0
  have h8 : t / A * n ^ 2 + c * n = (t * n ^ 2 + A * (c * n)) / A := by
    field_simp
  rw [h8, le_div_iff₀ hA]
  linarith

section

variable {V : Type*} [DecidableEq V]

def clumps_link (H : Finset (Finset V)) (e f : Finset V) : Prop :=
  e ∈ H ∧ f ∈ H ∧ 2 ≤ (e ∩ f).card

lemma clumps_link_symm {H : Finset (Finset V)} {e f : Finset V}
    (h : Relation.ReflTransGen (clumps_link H) e f) :
    Relation.ReflTransGen (clumps_link H) f e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h1 h2 =>
    exact Relation.ReflTransGen.head ⟨h1.2.1, h1.1, by rw [inter_comm]; exact h1.2.2⟩ h2

lemma exists_clumps (H : Finset (Finset V)) {q k : ℕ} (hH : ∀ e ∈ H, e.card = q + 2)
    (hs : ∀ F ⊆ H, F.card = k → q * k + 3 < (vs F).card) :
    ∃ C, ClumpSystem C q k ∧ C.biUnion id = H := by
  classical
  let cl : Finset V → Finset (Finset V) :=
    fun e => H.filter (fun f => Relation.ReflTransGen (clumps_link H) e f)
  have hcl : ∀ e f, f ∈ cl e ↔ f ∈ H ∧ Relation.ReflTransGen (clumps_link H) e f :=
    fun e f => mem_filter
  have heq : ∀ e f, Relation.ReflTransGen (clumps_link H) e f → cl e = cl f := by
    intro e f h
    ext g
    rw [hcl, hcl]
    exact and_congr_right fun _ => ⟨fun h1 => (clumps_link_symm h).trans h1, fun h1 => h.trans h1⟩
  have hun : (H.image cl).biUnion id = H := by
    ext g
    simp only [mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨Y, ⟨e, -, rfl⟩, hg⟩
      exact ((hcl e g).1 hg).1
    · exact fun hg => ⟨cl g, ⟨g, hg, rfl⟩, (hcl g g).2 ⟨hg, Relation.ReflTransGen.refl⟩⟩
  refine ⟨H.image cl, ⟨?_, ?_, ?_, ?_, ?_⟩, hun⟩
  · intro Y hY g hg
    obtain ⟨e, -, rfl⟩ := mem_image.1 hY
    exact hH g ((hcl e g).1 hg).1
  · intro Y hY
    obtain ⟨e, he, rfl⟩ := mem_image.1 hY
    exact ⟨e, (hcl e e).2 ⟨he, Relation.ReflTransGen.refl⟩⟩
  · rintro Y hY Z hZ u v huv ⟨g, hg, hug, hvg⟩ ⟨g', hg', hug', hvg'⟩
    obtain ⟨e, -, rfl⟩ := mem_image.1 hY
    obtain ⟨f, -, rfl⟩ := mem_image.1 hZ
    rw [hcl] at hg hg'
    have h1 : clumps_link H g g' := ⟨hg.1, hg'.1, one_lt_card.2
      ⟨u, mem_inter.2 ⟨hug, hug'⟩, v, mem_inter.2 ⟨hvg, hvg'⟩, huv⟩⟩
    rw [heq e g hg.2, heq f g' hg'.2]
    exact heq g g' (Relation.ReflTransGen.single h1)
  · intro Y hY A hA hne hAY
    obtain ⟨e, -, rfl⟩ := mem_image.1 hY
    by_contra hno
    push Not at hno
    obtain ⟨a, ha⟩ := hne
    have hae := (hcl e a).1 (hA ha)
    refine hAY (Subset.antisymm hA fun g hg => ?_)
    rw [heq e a hae.2, hcl] at hg
    have hall : ∀ g, Relation.ReflTransGen (clumps_link H) a g → g ∈ A := by
      intro g h
      induction h with
      | refl => exact ha
      | @tail b c h1 h2 ih =>
        by_contra hc
        have h3 := hno c (mem_sdiff.2 ⟨(hcl e c).2 ⟨h2.2.1, hae.2.trans (h1.tail h2)⟩, hc⟩) b ih
        have h4 := h2.2.2
        rw [inter_comm] at h4
        omega
    exact hall g hg.2
  · rw [hun]
    exact hs

end

section

variable {V : Type*} [DecidableEq V]

lemma near_grow {ι : Type*} [DecidableEq ι] (f : ι → Finset V) (q : ℕ) (T : Finset ι)
    (h1 : ∀ i ∈ T, (f i).card ≤ q + 1) (hT : (T.biUnion f).card < q * T.card)
    (hmin : ∀ B ⊂ T, q * B.card ≤ (B.biUnion f).card) (i : ℕ) :
    i ≤ T.card → ∃ A ⊆ T, A.card = i ∧ (A.biUnion f).card ≤ q * i + 1 := by
  induction i with
  | zero => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
  | succ i hi =>
    intro hiT
    obtain ⟨A, hAT, hAc, hA⟩ := hi (by omega)
    have hsd := card_sdiff_add_card_eq_card hAT
    obtain ⟨j, hj, hjc⟩ : ∃ j ∈ T \ A, (f j ∪ A.biUnion f).card ≤ q * i + 1 + q := by
      by_cases hm : ∃ j ∈ T \ A, (f j ∩ A.biUnion f).Nonempty
      · obtain ⟨j, hj, hne⟩ := hm
        refine ⟨j, hj, ?_⟩
        have a1 := card_union_add_card_inter (f j) (A.biUnion f)
        have a2 := hne.card_pos
        have a3 := h1 j (mem_sdiff.1 hj).1
        omega
      · have hlow : (A.biUnion f).card ≤ q * i := by
          by_contra hbig
          have hAne : A.Nonempty := by
            rw [nonempty_iff_ne_empty]
            rintro rfl
            simp at hbig
          have hd : Disjoint ((T \ A).biUnion f) (A.biUnion f) := by
            rw [disjoint_biUnion_left]
            intro j hj
            rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
            exact fun h => hm ⟨j, hj, h⟩
          have hun := card_le_card (union_subset
            (biUnion_subset_biUnion_of_subset_left f (sdiff_subset (s := T) (t := A)))
            (biUnion_subset_biUnion_of_subset_left f hAT))
          rw [card_union_of_disjoint hd] at hun
          have h2 := hmin (T \ A) (sdiff_ssubset hAT hAne)
          rw [← hsd, mul_add, hAc] at hT
          omega
        obtain ⟨j, hj⟩ : (T \ A).Nonempty := card_pos.1 (by omega)
        have a1 := card_union_le (f j) (A.biUnion f)
        have a3 := h1 j (mem_sdiff.1 hj).1
        exact ⟨j, hj, by omega⟩
    rw [mem_sdiff] at hj
    refine ⟨insert j A, insert_subset hj.1 hAT, by rw [card_insert_of_notMem hj.2, hAc], ?_⟩
    rw [biUnion_insert, mul_add]
    omega

lemma near_union (U A : Finset (Finset V)) :
    (vs (U ∪ A)).card = (vs U).card + (A.biUnion (fun f => f \ vs U)).card := by
  have h : vs (U ∪ A) = vs U ∪ A.biUnion (fun f => f \ vs U) := by
    ext v
    simp only [mem_vs, mem_union, mem_biUnion, mem_sdiff]
    constructor
    · rintro ⟨g, hg | hg, hv⟩
      · exact Or.inl ⟨g, hg, hv⟩
      · by_cases h : ∃ g ∈ U, v ∈ g
        · exact Or.inl h
        · exact Or.inr ⟨g, hg, hv, h⟩
    · rintro (⟨g, hg, hv⟩ | ⟨g, hg, hv, -⟩)
      · exact ⟨g, Or.inl hg, hv⟩
      · exact ⟨g, Or.inr hg, hv⟩
  rw [h, card_union_of_disjoint]
  rw [disjoint_biUnion_right]
  exact fun g _ => disjoint_sdiff

lemma near_le [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 0 < k) {X : Finset (Finset V)} (hX : X ∈ C) :
    q * ((C.biUnion id).filter (fun f => (f ∩ vs X).Nonempty)).card ≤ Fintype.card V + q * k := by
  set E := C.biUnion id with hE
  have hunif : ∀ f ∈ E, f.card = q + 2 := by
    intro f hf
    obtain ⟨Y, hY, hfY⟩ := mem_biUnion.1 hf
    exact hC.unif Y hY f hfY
  have hXE : X ⊆ E := subset_biUnion_of_mem id hX
  obtain ⟨hXk, hX2⟩ := clump_ok hC hk hX
  have hX3 : (vs X).card ≤ q * X.card + 2 := by
    rw [ex] at hX2
    have : ((vs X).card : ℤ) ≤ q * X.card + 2 := by linarith
    exact_mod_cast this
  obtain ⟨U, hU, hmax⟩ := exists_max_image (E.powerset.filter
    (fun U => X ⊆ U ∧ U.card < k ∧ (vs U).card ≤ q * U.card + 2)) card
    ⟨X, mem_filter.2 ⟨mem_powerset.2 hXE, Subset.refl _, hXk, hX3⟩⟩
  simp only [mem_filter, mem_powerset] at hU hmax
  obtain ⟨hUE, hXU, hUk, hU2⟩ := hU
  set E' := (E.filter (fun f => (f ∩ vs X).Nonempty)) \ U with hE'
  have hE1 : ∀ f ∈ E', f ∈ E ∧ f ∉ U ∧ (f \ vs U).card ≤ q + 1 := by
    intro f hf
    rw [hE', mem_sdiff, mem_filter] at hf
    obtain ⟨⟨h1, v, hv⟩, h2⟩ := hf
    rw [mem_inter] at hv
    obtain ⟨g, hg, hvg⟩ := mem_vs.1 hv.2
    have h3 : 0 < (f ∩ vs U).card :=
      card_pos.2 ⟨v, mem_inter.2 ⟨hv.1, mem_vs.2 ⟨g, hXU hg, hvg⟩⟩⟩
    have h4 := card_sdiff_add_card_inter f (vs U)
    have h5 := hunif f h1
    exact ⟨h1, h2, by omega⟩
  have key : q * E'.card ≤ (E'.biUnion (fun f => f \ vs U)).card := by
    by_contra hbad
    obtain ⟨T, hT, hTmin⟩ := exists_min_image (E'.powerset.filter
      (fun T => (T.biUnion (fun f => f \ vs U)).card < q * T.card)) card
      ⟨E', mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), not_le.1 hbad⟩⟩
    simp only [mem_filter, mem_powerset] at hT hTmin
    obtain ⟨hTE, hTlt⟩ := hT
    have hTne : 0 < T.card := by
      rcases Nat.eq_zero_or_pos T.card with h | h
      · rw [h] at hTlt
        omega
      · exact h
    have hdisj : ∀ A ⊆ T, Disjoint U A := by
      intro A hA
      rw [disjoint_right]
      exact fun f hf => (hE1 f (hTE (hA hf))).2.1
    have hsub : ∀ A ⊆ T, U ∪ A ⊆ E := fun A hA =>
      union_subset hUE fun f hf => (hE1 f (hTE (hA hf))).1
    have hgrow := near_grow (fun f => f \ vs U) q T (fun f hf => (hE1 f (hTE hf)).2.2) hTlt (by
      intro B hB
      by_contra h
      have h2 := hTmin B ⟨hB.subset.trans hTE, not_le.1 h⟩
      have h3 := card_lt_card hB
      omega)
    rcases Nat.lt_or_ge (U.card + T.card) k with h | h
    · have h2 := hmax (U ∪ T) ⟨hsub T (Subset.refl _), hXU.trans subset_union_left, by
        rw [card_union_of_disjoint (hdisj T (Subset.refl _))]
        exact h, by
        rw [near_union, card_union_of_disjoint (hdisj T (Subset.refl _)), mul_add]
        omega⟩
      rw [card_union_of_disjoint (hdisj T (Subset.refl _))] at h2
      omega
    · obtain ⟨A, hAT, hAc, hA⟩ := hgrow (k - U.card) (by omega)
      have h2 : (U ∪ A).card = k := by
        rw [card_union_of_disjoint (hdisj A hAT)]
        omega
      have h3 := hC.sparse (U ∪ A) (hsub A hAT) h2
      have h4 : q * k = q * U.card + q * (k - U.card) := by
        rw [← mul_add]
        congr 1
        omega
      rw [near_union] at h3
      omega
  have h1 : (E.filter (fun f => (f ∩ vs X).Nonempty)).card ≤ E'.card + U.card := by
    have h2 := card_sdiff_add_card (E.filter (fun f => (f ∩ vs X).Nonempty)) U
    have h3 := card_le_card (subset_union_left
      (s₁ := E.filter (fun f => (f ∩ vs X).Nonempty)) (s₂ := U))
    rw [hE']
    omega
  have h2 := Nat.mul_le_mul_left q h1
  have h3 := Nat.mul_le_mul_left q hUk.le
  have h4 := card_le_univ (E'.biUnion (fun f => f \ vs U))
  rw [mul_add] at h2
  omega

end

section

variable {V : Type*} [DecidableEq V]

lemma irr_le {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {Y : Finset (Finset V)} (hY : Y ∈ C) (T : Finset (Finset (Finset V))) (hT : T ⊆ C)
    (h : ∀ Z ∈ T, Z ≠ Y ∧ (vs Y ∩ vs Z).Nonempty ∧ (ex q Z ≤ 1 ∨ 2 ≤ (vs Y ∩ vs Z).card)) :
    wtot T < k := by
  have key : OkF C q k (insert Y T) ∧ fx q (insert Y T) ≤ 2 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨h1, h2⟩ := clump_ok hC (by omega) hY
      have h3 : fx q (insert Y (∅ : Finset (Finset (Finset V)))) = ex q Y := by
        simp [fx, fv, ex, wtot]
      rw [h3]
      exact ⟨⟨by simpa using hY, by simpa [wtot] using h1, by rw [h3]; omega⟩, h2⟩
    | insert Z T hZT ih =>
      obtain ⟨h1, h2⟩ := ih (fun A hA => hT (mem_insert_of_mem hA))
        (fun A hA => h A (mem_insert_of_mem hA))
      obtain ⟨hne, ⟨v, hv⟩, h3⟩ := h Z (mem_insert_self Z T)
      have hZ := hT (mem_insert_self Z T)
      have hnot : Z ∉ insert Y T := by
        rw [mem_insert]
        exact fun h => h.elim hne hZT
      have hsub : vs Y ∩ vs Z ⊆ vs Z ∩ fv (insert Y T) := fun u hu =>
        mem_inter.2 ⟨(mem_inter.1 hu).2, vs_sub_fv (mem_insert_self Y T) (mem_inter.1 hu).1⟩
      have h4 := card_le_card hsub
      have h5 : 0 < (vs Y ∩ vs Z).card := card_pos.2 ⟨v, hv⟩
      have h6 := (clump_ok hC (by omega) hZ).2
      have h7 := (ok_one hC h1 h2 hZ (mem_inter.1 (hsub hv)).2 (mem_inter.1 hv).2).1
      rw [insert_comm]
      refine ⟨h7, ?_⟩
      rw [fx_insert q hnot]
      omega
  exact (wtot_mono (subset_insert Y T)).trans_lt key.1.2.1

lemma dense_le {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k) (hk : 1 < k)
    {g : Finset V} (hg : {g} ∈ C) (B : Finset (Finset (Finset (Finset V) × Finset (Finset V))))
    (hB : ∀ K ∈ B, IsBlock C q K ∧ {g} ∈ dom K ∧ fx q (dom K) ≤ 2) :
    wtot (insert {g} (B.biUnion dom)) < k := by
  have key : OkF C q k (insert {g} (B.biUnion dom)) ∧ fx q (insert {g} (B.biUnion dom)) ≤ 2 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨ok_single hC hk hg, (fx_single hC hg).le⟩
    | insert K B hKB ih =>
      obtain ⟨h1, h2⟩ := ih (fun A hA => hB A (mem_insert_of_mem hA))
      obtain ⟨h3, h4, h5⟩ := hB K (mem_insert_self K B)
      rw [biUnion_insert, ← union_insert]
      obtain ⟨h6, h7⟩ := dense_step hC h3 h4 h5 h1 h2 (mem_insert_self _ _)
      exact ⟨h6, h7.trans h2⟩
  exact key.1.2.1

end

section

variable {V : Type*} [DecidableEq V]

open Classical in
noncomputable def pairs (C : Finset (Finset (Finset V))) (q : ℕ) :
    Finset (Finset (Finset V) × Finset (Finset V)) := (C ×ˢ C).filter (fun x => Reg q x.1 x.2)

open Classical in
noncomputable def blocks (C : Finset (Finset (Finset V))) (q : ℕ) :
    Finset (Finset (Finset (Finset V) × Finset (Finset V))) :=
  (pairs C q).powerset.filter (fun K => IsBlock C q K)

lemma mem_pairs {C : Finset (Finset (Finset V))} {q : ℕ} {A B : Finset (Finset V)} :
    (A, B) ∈ pairs C q ↔ (A ∈ C ∧ B ∈ C) ∧ Reg q A B := by simp [pairs]

lemma mem_blocks {C : Finset (Finset (Finset V))} {q : ℕ}
    {K : Finset (Finset (Finset V) × Finset (Finset V))} : K ∈ blocks C q ↔ IsBlock C q K := by
  classical
  rw [blocks, mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro ⟨A, B⟩ hx
  obtain ⟨h1, h2, h3⟩ := h.reg _ _ hx
  exact mem_pairs.2 ⟨⟨h1, h2⟩, h3⟩

lemma block_eq {C : Finset (Finset (Finset V))} {q : ℕ}
    {K L : Finset (Finset (Finset V) × Finset (Finset V))} (hK : IsBlock C q K)
    (hL : IsBlock C q L) {A B : Finset (Finset V)} (h1 : (A, B) ∈ K) (h2 : (A, B) ∈ L) : K = L := by
  classical
  have hc : TriClosed C q (K ∩ L) := by
    intro A B h
    rw [mem_inter] at h
    exact ⟨mem_inter.2 ⟨(hK.closed _ _ h.1).1, (hL.closed _ _ h.2).1⟩, fun Z hZ ht hr =>
      mem_inter.2 ⟨(hK.closed _ _ h.1).2 Z hZ ht hr, (hL.closed _ _ h.2).2 Z hZ ht hr⟩⟩
  have hne : (K ∩ L).Nonempty := ⟨(A, B), mem_inter.2 ⟨h1, h2⟩⟩
  exact (hK.minimal _ inter_subset_left hne hc).symm.trans (hL.minimal _ inter_subset_right hne hc)

lemma block_exists {C : Finset (Finset (Finset V))} {q : ℕ} {A B : Finset (Finset V)}
    (h : (A, B) ∈ pairs C q) : ∃ K, IsBlock C q K ∧ (A, B) ∈ K := by
  classical
  have h0 : TriClosed C q (pairs C q) := by
    intro A B h
    rw [mem_pairs] at h
    exact ⟨mem_pairs.2 ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩, fun Z hZ _ hr => mem_pairs.2 ⟨⟨h.1.1, hZ⟩, hr⟩⟩
  obtain ⟨K, hK, hmin⟩ := exists_min_image
    ((pairs C q).powerset.filter (fun K => TriClosed C q K ∧ (A, B) ∈ K)) card
    ⟨pairs C q, mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), h0, h⟩⟩
  rw [mem_filter, mem_powerset] at hK
  obtain ⟨hKP, hKc, hAB⟩ := hK
  have hreg : ∀ A B, (A, B) ∈ K → A ∈ C ∧ B ∈ C ∧ Reg q A B := fun A B h => by
    have := mem_pairs.1 (hKP h)
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨K, ⟨hreg, hKc, fun K₁ h1 hne hc => ?_⟩, hAB⟩
  by_cases hp : (A, B) ∈ K₁
  · exact eq_of_subset_of_card_le h1
      (hmin K₁ (mem_filter.2 ⟨mem_powerset.2 (h1.trans hKP), hc, hp⟩))
  · exfalso
    have hc' : TriClosed C q (K \ K₁) := by
      intro X Y hXY
      rw [mem_sdiff] at hXY
      refine ⟨mem_sdiff.2 ⟨(hKc _ _ hXY.1).1, fun h' => hXY.2 (hc _ _ h').1⟩, fun Z hZ ht hr =>
        mem_sdiff.2 ⟨(hKc _ _ hXY.1).2 Z hZ ht hr, fun h' => hXY.2 ?_⟩⟩
      obtain ⟨x, y, z, a1, a2, a3, a4, a5, a6⟩ := ht
      obtain ⟨-, hY, hr'⟩ := hreg _ _ hXY.1
      exact (hc _ _ h').2 Y hY ⟨y, x, z, a1.symm, a3, a2, a4.symm, a6, a5⟩ hr'
    have h2 := hmin (K \ K₁) (mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hKP), hc',
      mem_sdiff.2 ⟨hAB, hp⟩⟩)
    have h3 := card_sdiff_add_card_eq_card h1
    have h4 := hne.card_pos
    omega

lemma sum_blocks (C : Finset (Finset (Finset V))) (q : ℕ)
    (f : Finset (Finset V) × Finset (Finset V) → ℝ) :
    ∑ x ∈ pairs C q, f x = ∑ K ∈ blocks C q, ∑ x ∈ K, f x := by
  classical
  have h : pairs C q = (blocks C q).biUnion id := by
    ext ⟨A, B⟩
    rw [mem_biUnion]
    constructor
    · intro h
      obtain ⟨K, hK, h1⟩ := block_exists h
      exact ⟨K, mem_blocks.2 hK, h1⟩
    · rintro ⟨K, hK, h1⟩
      obtain ⟨a, b, c⟩ := (mem_blocks.1 hK).reg _ _ h1
      exact mem_pairs.2 ⟨⟨a, b⟩, c⟩
  rw [h, sum_biUnion]
  · rfl
  · intro K hK L hL hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨A, B⟩ h1 h2
    exact hne (block_eq (mem_blocks.1 hK) (mem_blocks.1 hL) h1 h2)

lemma sum_link [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (e : Finset (Finset V)) (he : e.card = 1) :
    ∑ K ∈ blocks C q, ((link K e).card : ℝ) ≤ Fintype.card V := by
  classical
  obtain ⟨g, rfl⟩ := card_eq_one.1 he
  rw [← Nat.cast_sum, ← card_biUnion]
  · exact_mod_cast card_le_univ _
  · intro K hK L hL hne
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    obtain ⟨Y, hY⟩ := card_pos.1 (mem_filter.1 h1).2
    obtain ⟨Z, hZ⟩ := card_pos.1 (mem_filter.1 h2).2
    simp only [nb, mem_filter] at hY hZ
    have hK' := mem_blocks.1 hK
    have hL' := mem_blocks.1 hL
    obtain ⟨-, hYC, -⟩ := hK'.reg _ _ hY.1.2
    obtain ⟨-, hZC, hrZ⟩ := hL'.reg _ _ hZ.1.2
    by_cases hYZ : Y = Z
    · subst hYZ
      exact hne (block_eq hK' hL' hY.1.2 hZ.1.2)
    · exact hne (block_eq hK' hL'
        (pair_fst hC hK'.closed hYC hZC hY.1.2 hrZ hYZ hY.2 hZ.2) hZ.1.2)

lemma sum_dense [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) {g : Finset V} (hg : {g} ∈ C) :
    ∑ K ∈ (blocks C q).filter (fun K => ¬ 2 < fx q (dom K)),
      ∑ Y ∈ nb K (dom K) {g}, ss q {g} Y ≤ k := by
  classical
  set B := (blocks C q).filter (fun K => ¬ 2 < fx q (dom K) ∧ {g} ∈ dom K) with hB
  have h1 : ∑ K ∈ (blocks C q).filter (fun K => ¬ 2 < fx q (dom K)),
      ∑ Y ∈ nb K (dom K) {g}, ss q {g} Y = ∑ K ∈ B, ∑ Y ∈ nb K (dom K) {g}, ss q {g} Y := by
    symm
    refine sum_subset (fun K hK => ?_) fun K hK hK' => ?_
    · rw [mem_filter] at hK ⊢
      exact ⟨hK.1, hK.2.1⟩
    · rw [mem_filter] at hK
      have h2 : nb K (dom K) {g} = ∅ := by
        rw [nb, filter_eq_empty_iff]
        exact fun Y _ h => hK' (mem_filter.2 ⟨hK.1, hK.2, mem_dom.2 ⟨Y, h⟩⟩)
      rw [h2, sum_empty]
  have h2 : ∀ K ∈ B, IsBlock C q K ∧ {g} ∈ dom K ∧ fx q (dom K) ≤ 2 := by
    intro K hK
    obtain ⟨a, b, c⟩ := mem_filter.1 hK
    exact ⟨mem_blocks.1 a, c, not_lt.1 b⟩
  have h3 := dense_le hC hk hg B h2
  have h4 : ∑ K ∈ B, ∑ Y ∈ nb K (dom K) {g}, Y.card ≤ wtot (insert {g} (B.biUnion dom)) := by
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset ?_
      refine biUnion_subset.2 fun K hK => (filter_subset _ _).trans ?_
      exact (subset_biUnion_of_mem dom hK).trans (subset_insert _ _)
    · intro K hK L hL hne
      rw [Function.onFun, disjoint_left]
      intro Y h5 h6
      exact hne (block_eq (h2 K hK).1 (h2 L hL).1 (mem_filter.1 h5).2 (mem_filter.1 h6).2)
  rw [h1]
  have h5 : ∑ K ∈ B, ∑ Y ∈ nb K (dom K) {g}, ss q {g} Y
      ≤ ∑ K ∈ B, ∑ Y ∈ nb K (dom K) {g}, (Y.card : ℝ) := by
    refine sum_le_sum fun K hK => sum_le_sum fun Y hY => ?_
    exact ss_single ((h2 K hK).1.reg _ _ (mem_filter.1 hY).2).2.2 (card_singleton g)
  refine h5.trans ?_
  exact_mod_cast h4.trans h3.le

lemma block_all [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 1 < k) {K : Finset (Finset (Finset V) × Finset (Finset V))}
    (hK : IsBlock C q K) :
    (2 * (q : ℝ) ^ 2 + 6 * q + 1) * ∑ x ∈ K, ss q x.1 x.2
      ≤ (2 * (q : ℝ) + 6) * ∑ e ∈ C.filter (fun e => e.card = 1), ((link K e).card : ℝ)
        + 2 * (q : ℝ) * (q + 3) * ∑ x ∈ K, (if x.1.card = 1 then 0 else dg x.1 x.2 * bb q x.1)
        + (2 * (q : ℝ) ^ 2 + 6 * q + 1) * (if 2 < fx q (dom K) then 0 else
          2 * ∑ e ∈ C.filter (fun e => e.card = 1), ∑ Y ∈ nb K (dom K) e, ss q e Y) := by
  have hM : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2 + 6 * q + 1 := by positivity
  have hA : ∑ x ∈ K.filter (fun x => x.1.card ≠ 1), (dg x.1 x.2 : ℝ) * bb q x.1
      = ∑ x ∈ K, (if x.1.card = 1 then 0 else (dg x.1 x.2 : ℝ) * bb q x.1) := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
  have hL0 : (0 : ℝ) ≤ ∑ e ∈ C.filter (fun e => e.card = 1), ((link K e).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hE : ∑ x ∈ K.filter (fun x => x.1.card = 1), ss q x.1 x.2
      = ∑ e ∈ (dom K).filter (fun e => e.card = 1), ∑ Y ∈ nb K (dom K) e, ss q e Y := by
    rw [sum_filter, sum_dom hK (fun A B => if A.card = 1 then ss q A B else 0), sum_filter]
    refine sum_congr rfl fun X _ => ?_
    split_ifs
    · rfl
    · exact sum_const_zero
  have hdC : (dom K).filter (fun e => e.card = 1) ⊆ C.filter (fun e => e.card = 1) :=
    filter_subset_filter _ fun X hX => (hK.dom_mem hX).1
  by_cases hs : 2 < fx q (dom K) ∧ ∃ g, {g} ∈ dom K
  · obtain ⟨hD, g, hg⟩ := hs
    have h1 := block_good hC hq hk hK hD hg
    have h2 : ∑ e ∈ (dom K).filter (fun e => e.card = 1), ((link K e).card : ℝ)
        ≤ ∑ e ∈ C.filter (fun e => e.card = 1), ((link K e).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hdC fun _ _ _ => Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (q : ℝ) + 6 by positivity)
    rw [ite_eq_left hD, mul_zero, add_zero, ← hA]
    linarith
  have h1 := block_big hC hq hK
  have h2 : ∑ x ∈ K.filter (fun x => x.1.card ≠ 1 ∧ x.2.card ≠ 1), (dg x.1 x.2 : ℝ) * bb q x.1
      ≤ ∑ x ∈ K.filter (fun x => x.1.card ≠ 1), (dg x.1 x.2 : ℝ) * bb q x.1 := by
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (bb_bound q _).1
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (q : ℝ) * (q + 3) by positivity)
  have h4 : ∑ x ∈ K, ss q x.1 x.2 ≤ ∑ x ∈ K.filter (fun x => x.1.card ≠ 1 ∧ x.2.card ≠ 1),
      ss q x.1 x.2 + 2 * ∑ x ∈ K.filter (fun x => x.1.card = 1), ss q x.1 x.2 := by
    have h5 : ∑ x ∈ K, (if x.2.card = 1 then ss q x.1 x.2 else 0)
        = ∑ x ∈ K, (if x.1.card = 1 then ss q x.1 x.2 else 0) := by
      have h6 := sum_swap hK.closed (fun _ _ => True) (fun _ _ _ => trivial)
        (fun A B => if B.card = 1 then ss q A B else 0)
      simp only [filter_true] at h6
      rw [h6]
      exact sum_congr rfl fun x _ => by rw [ss_symm]
    rw [sum_filter, sum_filter, two_mul]
    nth_rewrite 2 [← h5]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := ss_nonneg q x.1 x.2
    by_cases c1 : x.1.card = 1 <;> by_cases c2 : x.2.card = 1 <;>
      simp only [c1, c2, ite_true, ite_false, not_true, not_false_iff, ne_eq, and_self,
        and_false, false_and] <;> linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hM
  have h6 : (2 * (q : ℝ) ^ 2 + 6 * q + 1) * (2 * ∑ x ∈ K.filter (fun x => x.1.card = 1),
      ss q x.1 x.2) ≤ (2 * (q : ℝ) ^ 2 + 6 * q + 1) * (if 2 < fx q (dom K) then 0 else
          2 * ∑ e ∈ C.filter (fun e => e.card = 1), ∑ Y ∈ nb K (dom K) e, ss q e Y) := by
    refine mul_le_mul_of_nonneg_left ?_ hM
    split_ifs with hD
    · have h7 : K.filter (fun x => x.1.card = 1) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ⟨A, B⟩ hx hA'
        obtain ⟨g, hg⟩ := card_eq_one.1 hA'
        exact hs ⟨hD, g, hg ▸ mem_dom.2 ⟨B, hx⟩⟩
      rw [h7, sum_empty, mul_zero]
    · rw [hE]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hdC fun _ _ _ =>
        sum_nonneg fun _ _ => ss_nonneg _ _ _
  rw [← hA]
  have h7 := mul_nonneg (show (0 : ℝ) ≤ 2 * (q : ℝ) + 6 by positivity) hL0
  rw [mul_add] at h5
  linarith

lemma near_sum [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) {X : Finset (Finset V)} (hX : X ∈ C) (T : Finset (Finset (Finset V))) (hT : T ⊆ C) :
    (q : ℝ) * ∑ Y ∈ T, (dg X Y : ℝ) ≤ Fintype.card V + q * k := by
  classical
  have h1 := near_le hC (by omega) hX
  have h2 : ∑ Y ∈ T, dg X Y ≤ ((C.biUnion id).filter (fun f => (f ∩ vs X).Nonempty)).card := by
    unfold dg
    rw [← card_biUnion]
    · refine card_le_card (biUnion_subset.2 fun Y hY h hh => ?_)
      rw [mem_filter] at hh ⊢
      exact ⟨mem_biUnion.2 ⟨Y, hT hY, hh.1⟩, hh.2⟩
    · intro Y hY Z hZ hne
      exact disjoint_filter_filter (clumps_disjoint hC (hT hY) (hT hZ) hne)
  exact_mod_cast (Nat.mul_le_mul_left q h2).trans h1

lemma sum_regular [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 1 < k) :
    (2 * (q : ℝ) ^ 2 + 6 * q + 1) * ∑ x ∈ pairs C q, ss q x.1 x.2
      ≤ (2 * (q : ℝ) + 6) * Fintype.card V * ∑ X ∈ C, bb q X
        + (2 * (q : ℝ) ^ 2 + 6 * q + 1) * (5 * k * wtot C) := by
  classical
  have hM : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2 + 6 * q + 1 := by positivity
  have hcard : ∀ X ∈ C, (1 : ℝ) ≤ X.card := fun X hX => by
    exact_mod_cast card_pos.2 (hC.nonempty X hX)
  have h1 := sum_le_sum (s := blocks C q) fun K hK => block_all hC hq hk (mem_blocks.1 hK)
  rw [← mul_sum, ← sum_blocks C q (fun x => ss q x.1 x.2), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum,
    ← sum_blocks C q (fun x => if x.1.card = 1 then 0 else (dg x.1 x.2 : ℝ) * bb q x.1)] at h1
  have h2 : ∑ K ∈ blocks C q, ∑ e ∈ C.filter (fun e => e.card = 1), ((link K e).card : ℝ)
      ≤ ∑ e ∈ C.filter (fun e => e.card = 1), (Fintype.card V : ℝ) := by
    rw [sum_comm]
    exact sum_le_sum fun e he => sum_link hC e (mem_filter.1 he).2
  have h3 : ∑ K ∈ blocks C q, (if 2 < fx q (dom K) then (0 : ℝ) else
      2 * ∑ e ∈ C.filter (fun e => e.card = 1), ∑ Y ∈ nb K (dom K) e, ss q e Y)
      ≤ 2 * k * wtot C := by
    have h4 : ∑ K ∈ blocks C q, (if 2 < fx q (dom K) then (0 : ℝ) else
        2 * ∑ e ∈ C.filter (fun e => e.card = 1), ∑ Y ∈ nb K (dom K) e, ss q e Y)
        = 2 * ∑ e ∈ C.filter (fun e => e.card = 1),
          ∑ K ∈ (blocks C q).filter (fun K => ¬ 2 < fx q (dom K)),
            ∑ Y ∈ nb K (dom K) e, ss q e Y := by
      rw [sum_comm, mul_sum, sum_filter]
      exact sum_congr rfl fun K _ => by split_ifs <;> rfl
    have h5 : ∑ e ∈ C.filter (fun e => e.card = 1),
          ∑ K ∈ (blocks C q).filter (fun K => ¬ 2 < fx q (dom K)),
            ∑ Y ∈ nb K (dom K) e, ss q e Y ≤ ∑ e ∈ C, (k : ℝ) * e.card := by
      refine le_trans (sum_le_sum fun e he => ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun e => e.card = 1) C) fun _ _ _ => by positivity)
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      obtain ⟨g, rfl⟩ := card_eq_one.1 he2
      rw [card_singleton, Nat.cast_one, mul_one]
      exact sum_dense hC hk he1
    rw [h4]
    rw [← mul_sum, ← Nat.cast_sum, ← wtot] at h5
    linarith
  have h4 : 2 * (q : ℝ) * (q + 3) * ∑ x ∈ pairs C q,
      (if x.1.card = 1 then 0 else (dg x.1 x.2 : ℝ) * bb q x.1)
      ≤ (2 * (q : ℝ) + 6) * ∑ X ∈ C.filter (fun X => X.card ≠ 1),
        bb q X * (Fintype.card V + q * k) := by
    have h5 : ∑ x ∈ pairs C q, (if x.1.card = 1 then 0 else (dg x.1 x.2 : ℝ) * bb q x.1)
        = ∑ X ∈ C.filter (fun X => X.card ≠ 1),
          bb q X * ∑ Y ∈ C.filter (fun Y => Reg q X Y), (dg X Y : ℝ) := by
      rw [pairs, sum_filter, sum_product, sum_filter]
      refine sum_congr rfl fun X _ => ?_
      by_cases c : X.card = 1
      · simp [c]
      · rw [ite_eq_left c, sum_filter, mul_sum]
        refine sum_congr rfl fun Y _ => ?_
        simp only [c, ite_false]
        split_ifs <;> ring
    rw [h5, show 2 * (q : ℝ) * (q + 3) = (2 * q + 6) * q by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun X hX => ?_
    have h6 := near_sum hC hk (mem_filter.1 hX).1 (C.filter (fun Y => Reg q X Y))
      (filter_subset _ _)
    have h7 := mul_le_mul_of_nonneg_left h6 (bb_bound q X).1
    linarith
  have h5 : ∑ X ∈ C.filter (fun X => X.card ≠ 1), bb q X ≤ 3 * wtot C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ =>
      (bb_bound q X).1) ?_
    rw [wtot, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun X _ => (bb_bound q X).2
  have h6 : ∑ e ∈ C.filter (fun e => e.card = 1), (Fintype.card V : ℝ)
      + ∑ X ∈ C.filter (fun X => X.card ≠ 1), bb q X * Fintype.card V
      = Fintype.card V * ∑ X ∈ C, bb q X := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not C (fun e => e.card = 1)]
    congr 1
    · exact sum_congr rfl fun X hX => by rw [bb_single (mem_filter.1 hX).2, mul_one]
    · exact sum_congr rfl fun X _ => mul_comm _ _
  have h7 : ∑ X ∈ C.filter (fun X => X.card ≠ 1), bb q X * (Fintype.card V + q * k)
      = ∑ X ∈ C.filter (fun X => X.card ≠ 1), bb q X * Fintype.card V
        + q * k * ∑ X ∈ C.filter (fun X => X.card ≠ 1), bb q X := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h7] at h4
  have h8 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (q : ℝ) + 6 by positivity)
  have h9 := mul_le_mul_of_nonneg_left h3 hM
  have h10 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ (2 * (q : ℝ) + 6) * (q * k) by positivity)
  have h11 : (0 : ℝ) ≤ k * wtot C := by positivity
  have h12 := congrArg (fun x => (2 * (q : ℝ) + 6) * x) h6
  nlinarith

lemma sum_all [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hk : 1 < k) :
    ∑ v, (∑ X ∈ C, ww q X v) ^ 2 ≤ ∑ x ∈ pairs C q, ss q x.1 x.2
      + (2 * ((q : ℝ) + 2) * k * wtot C + 4 * ((q : ℝ) + 2) * k ^ 2 * wtot C) := by
  classical
  let T : Finset (Finset V) → Finset (Finset (Finset V)) := fun Y => C.filter (fun Z =>
    Z ≠ Y ∧ (vs Y ∩ vs Z).Nonempty ∧ (ex q Z ≤ 1 ∨ 2 ≤ (vs Y ∩ vs Z).card))
  have h1 : ∑ v, (∑ X ∈ C, ww q X v) ^ 2 = ∑ X ∈ C, ∑ Y ∈ C, ss q X Y := by
    simp_rw [sq, sum_mul_sum, ss]
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_comm
  have hc : ∀ X ∈ C, (X.card : ℝ) ≤ k ∧ (1 : ℝ) ≤ X.card := fun X hX => by
    constructor
    · exact_mod_cast (clump_ok hC (by omega) hX).1.le
    · exact_mod_cast card_pos.2 (hC.nonempty X hX)
  have h2 : ∀ X ∈ C, ∀ Y ∈ C, ss q X Y ≤ (if X = Y then ss q X Y else 0)
      + (if Reg q X Y then ss q X Y else 0) + (if Y ∈ T X then ss q X Y else 0)
      + (if X ∈ T Y then ss q X Y else 0) := by
    intro X hX Y hY
    have h0 := ss_nonneg q X Y
    by_cases c1 : X = Y
    · rw [ite_eq_left c1]
      split_ifs <;> linarith
    by_cases c2 : Reg q X Y
    · rw [ite_eq_left c2]
      split_ifs <;> linarith
    by_cases c3 : (vs X ∩ vs Y).Nonempty
    · have c4 : (vs Y ∩ vs X).Nonempty := by rwa [inter_comm]
      have e1 := (clump_ok hC (by omega) hX).2
      have e2 := (clump_ok hC (by omega) hY).2
      have c5 : Y ∈ T X ∨ X ∈ T Y := by
        by_contra hno
        push Not at hno
        have n1 : ¬ (ex q Y ≤ 1 ∨ 2 ≤ (vs X ∩ vs Y).card) := fun h =>
          hno.1 (mem_filter.2 ⟨hY, Ne.symm c1, c3, h⟩)
        have n2 : ¬ (ex q X ≤ 1 ∨ 2 ≤ (vs Y ∩ vs X).card) := fun h =>
          hno.2 (mem_filter.2 ⟨hX, c1, c4, h⟩)
        have n3 := card_pos.2 c3
        exact c2 ⟨c1, by omega, by omega, by omega⟩
      rcases c5 with c5 | c5 <;> rw [ite_eq_left c5] <;> split_ifs <;> linarith
    · have h3 : ss q X Y = 0 := by
        refine sum_eq_zero fun v _ => ?_
        by_cases d1 : v ∈ vs X
        · have d2 : v ∉ vs Y := fun h => c3 ⟨v, mem_inter.2 ⟨d1, h⟩⟩
          rw [ww, ww, ite_eq_right d2, mul_zero]
        · rw [ww, ite_eq_right d1, zero_mul]
      simp [h3]
  have h3 := sum_le_sum (s := C) fun X hX => sum_le_sum (s := C) fun Y hY => h2 X hX Y hY
  simp only [sum_add_distrib] at h3
  have h4 : ∑ X ∈ C, ∑ Y ∈ C, (if X = Y then ss q X Y else 0) ≤ 2 * ((q : ℝ) + 2) * k * wtot C := by
    rw [wtot, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun X hX => ?_
    rw [sum_ite_eq, ite_eq_left hX]
    refine (ss_le hC X hX).trans ?_
    have := mul_le_mul_of_nonneg_right (hc X hX).1
      (show (0 : ℝ) ≤ 2 * ((q : ℝ) + 2) * X.card by positivity)
    linarith
  have h5 : ∑ X ∈ C, ∑ Y ∈ C, (if Reg q X Y then ss q X Y else 0)
      = ∑ x ∈ pairs C q, ss q x.1 x.2 := by
    rw [pairs, sum_filter, sum_product]
  have h6 : ∑ X ∈ C, ∑ Y ∈ C, (if Y ∈ T X then ss q X Y else 0)
      ≤ 2 * ((q : ℝ) + 2) * k ^ 2 * wtot C := by
    rw [wtot, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun X hX => ?_
    rw [← sum_filter]
    have e1 : C.filter (fun Y => Y ∈ T X) = T X := by
      ext Y
      simp only [T, mem_filter]
      tauto
    rw [e1]
    have e2 : ∑ Y ∈ T X, ss q X Y ≤ ∑ Y ∈ T X, (k : ℝ) * (2 * ((q : ℝ) + 2)) * Y.card := by
      refine sum_le_sum fun Y hY => (ss_le hC X (mem_filter.1 hY).1).trans ?_
      have := mul_le_mul_of_nonneg_right (hc X hX).1
        (show (0 : ℝ) ≤ 2 * ((q : ℝ) + 2) * Y.card by positivity)
      linarith
    have e3 : (wtot (T X) : ℝ) ≤ k := by
      exact_mod_cast (irr_le hC hk hX (T X) (filter_subset _ _)
        (fun Z hZ => (mem_filter.1 hZ).2)).le
    rw [← mul_sum, ← Nat.cast_sum, ← wtot] at e2
    have e4 := mul_le_mul_of_nonneg_left e3 (show (0 : ℝ) ≤ k * (2 * ((q : ℝ) + 2)) by positivity)
    have e5 := mul_le_mul_of_nonneg_left (hc X hX).2
      (show (0 : ℝ) ≤ 2 * ((q : ℝ) + 2) * k ^ 2 by positivity)
    linarith
  have h7 : ∑ X ∈ C, ∑ Y ∈ C, (if X ∈ T Y then ss q X Y else 0)
      = ∑ X ∈ C, ∑ Y ∈ C, (if Y ∈ T X then ss q X Y else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by rw [ss_symm]
  rw [h1]
  linarith

lemma main_bound [Fintype V] {C : Finset (Finset (Finset V))} {q k : ℕ} (hC : ClumpSystem C q k)
    (hq : 1 ≤ q) (hk : 3 ≤ k) :
    ((q : ℝ) + 2) ^ 2 * wtot C ≤ (2 * (q : ℝ) + 6) / (2 * (q : ℝ) ^ 2 + 6 * q + 1)
      * (Fintype.card V : ℝ) ^ 2 + 10 * ((q : ℝ) + 2) * (k : ℝ) ^ 2 * Fintype.card V := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (0 : ℝ) ≤ wtot C := Nat.cast_nonneg _
  have h1 : ∑ v, ∑ X ∈ C, ww q X v = ((q : ℝ) + 2) * wtot C + ∑ X ∈ C, cc q X * q * X.card := by
    rw [sum_comm, sum_congr rfl fun X hX => ww_sum hC hX, sum_add_distrib, ← mul_sum, wtot,
      Nat.cast_sum]
  have h2 : ∑ X ∈ C, bb q X
      = wtot C + 2 * (∑ X ∈ C, cc q X * q * X.card) / ((q : ℝ) + 2) := by
    simp_rw [bb]
    rw [sum_add_distrib, wtot, Nat.cast_sum, ← sum_div, ← mul_sum]
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => ∑ X ∈ C, ww q X v)
  rw [h1, card_univ] at h3
  refine last_count (D := ∑ X ∈ C, cc q X * q * X.card) (Nat.cast_nonneg _) hm
    (sum_nonneg fun X _ => mul_nonneg (mul_nonneg (cc_bound q X).1 (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) hq' hk' h3 ?_
  have h4 := sum_all (q := q) hC (by omega)
  have h5 := sum_regular hC hq (by omega)
  rw [← h2]
  have hM : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2 + 6 * q + 1 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 hM
  have h7 : 2 * ((q : ℝ) + 2) * k * wtot C + 4 * ((q : ℝ) + 2) * k ^ 2 * wtot C + 5 * k * wtot C
      ≤ 10 * ((q : ℝ) + 2) * (k : ℝ) ^ 2 * wtot C := by
    have h8 : 2 * ((q : ℝ) + 2) * k + 4 * ((q : ℝ) + 2) * k ^ 2 + 5 * k
        ≤ 10 * ((q : ℝ) + 2) * (k : ℝ) ^ 2 := by
      have a1 : (3 : ℝ) * k ≤ k ^ 2 := by nlinarith
      have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ (q : ℝ) + 2 by positivity)
      have a3 : (k : ℝ) * 3 ≤ k * (q + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right h8 hm
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hM
  linarith

end

theorem card_le_of_not_hasSparseConfiguration {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (r k : ℕ) (hr : 3 ≤ r) (hk : 3 ≤ k)
    (hH : IsUniformFamily H r) (hfree : ¬ HasSparseConfiguration H r k) :
    (r : ℝ) ^ 2 * (H.card : ℝ) ≤
      (2 * (r : ℝ) + 2) / (2 * (r : ℝ) ^ 2 - 2 * (r : ℝ) - 3) * (Fintype.card V : ℝ) ^ 2
        + 10 * (r : ℝ) * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨C, hC, hCH⟩ := exists_clumps H (q := q) (k := k) hH (fun F hF hFk => by
    by_contra h
    exact hfree ⟨F, hF, hFk, by simpa [vs] using h⟩)
  have h1 := main_bound hC (by omega) hk
  rw [← card_edges hC (Subset.refl C), hCH] at h1
  have h2 : (2 * ((q + 2 : ℕ) : ℝ) + 2) = 2 * (q : ℝ) + 6 := by
    push_cast
    ring
  have h3 : 2 * ((q + 2 : ℕ) : ℝ) ^ 2 - 2 * ((q + 2 : ℕ) : ℝ) - 3 = 2 * (q : ℝ) ^ 2 + 6 * q + 1 := by
    push_cast
    ring
  rw [h2, h3]
  push_cast
  exact h1

theorem choose_mul_card_le_of_all_exponents {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (s j k : ℕ) (hs : 3 ≤ s) (hk : 3 ≤ k)
    (hH : IsUniformFamily H (s + j))
    (hfree : ¬ ∃ F ⊆ H, F.card = k ∧ (F.biUnion id).card ≤ (s - 2) * k + j + 3) :
    (s : ℝ) ^ 2 * (((s + j).choose j : ℝ) * (H.card : ℝ)) ≤
      ((Fintype.card V).choose j : ℝ) *
        ((2 * (s : ℝ) + 2) / (2 * (s : ℝ) ^ 2 - 2 * (s : ℝ) - 3) * (Fintype.card V : ℝ) ^ 2
          + 10 * (s : ℝ) * (k : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  have h1 : ∀ A ∈ powersetCard j (univ : Finset V),
      (s : ℝ) ^ 2 * ((H.filter (fun e => A ⊆ e)).card : ℝ) ≤
        (2 * (s : ℝ) + 2) / (2 * (s : ℝ) ^ 2 - 2 * (s : ℝ) - 3) * (Fintype.card V : ℝ) ^ 2
          + 10 * (s : ℝ) * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
    intro A hA
    have hAj := (mem_powersetCard.1 hA).2
    have h2 : ((H.filter (fun e => A ⊆ e)).image (fun e => e \ A)).card
        = (H.filter (fun e => A ⊆ e)).card := by
      refine card_image_of_injOn fun e he f hf hef => ?_
      have a1 := (mem_filter.1 he).2
      have a2 := (mem_filter.1 hf).2
      rw [← sdiff_union_of_subset a1, ← sdiff_union_of_subset a2]
      exact congrArg (fun x => x ∪ A) hef
    rw [← h2]
    refine card_le_of_not_hasSparseConfiguration _ s k hs hk ?_ ?_
    · intro f hf
      obtain ⟨e, he, rfl⟩ := mem_image.1 hf
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      rw [card_sdiff_of_subset he2, hH e he1, hAj]
      omega
    · rintro ⟨F, hF, hFk, hFc⟩
      have h3 : ∀ f ∈ F, f ∪ A ∈ H ∧ Disjoint f A := by
        intro f hf
        obtain ⟨e, he, rfl⟩ := mem_image.1 (hF hf)
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        rw [sdiff_union_of_subset he2]
        exact ⟨he1, sdiff_disjoint⟩
      refine hfree ⟨F.image (fun f => f ∪ A), ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨f, hf, rfl⟩ := mem_image.1 he
        exact (h3 f hf).1
      · rw [card_image_of_injOn, hFk]
        intro f hf g hg hfg
        have a1 := union_sdiff_cancel_right (h3 f hf).2
        have a2 := union_sdiff_cancel_right (h3 g hg).2
        rw [← a1, ← a2]
        exact congrArg (fun x => x \ A) hfg
      · have h4 : (F.image (fun f => f ∪ A)).biUnion id ⊆ F.biUnion id ∪ A := by
          intro v hv
          obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
          obtain ⟨f, hf, rfl⟩ := mem_image.1 he
          rcases mem_union.1 hve with h | h
          · exact mem_union_left _ (mem_biUnion.2 ⟨f, hf, h⟩)
          · exact mem_union_right _ h
        have h5 := (card_le_card h4).trans (card_union_le _ _)
        omega
  have h2 : ∑ A ∈ powersetCard j (univ : Finset V), (H.filter (fun e => A ⊆ e)).card
      = (s + j).choose j * H.card := by
    simp_rw [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [← card_filter, ← hH e he, ← card_powersetCard]
    congr 1
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact and_comm
  have h3 := sum_le_sum h1
  rw [← mul_sum, ← Nat.cast_sum, h2, sum_const, card_powersetCard, card_univ, nsmul_eq_mul] at h3
  push_cast at h3
  exact h3

end Erdos1178.UniformDensityAllHypergraphs
