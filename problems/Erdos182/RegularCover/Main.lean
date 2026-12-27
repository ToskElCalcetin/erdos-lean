import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

namespace Erdos182.RegularCover

universe u

open Finset

def IsReg {V : Type u} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard = d

def IsRegSub {V : Type u} {G : SimpleGraph V} (H : G.Subgraph) (k : ℕ) : Prop :=
  ∀ v ∈ H.verts, (H.neighborSet v).ncard = k

def Vanishes (k d : ℕ) : Prop :=
  ∀ M : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V), IsReg G d ∧
    ∀ H : G.Subgraph, IsRegSub H k → M * H.verts.ncard ≤ Fintype.card V

section Lower

lemma ncard_sum {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p] :
    {v | p v}.ncard = ∑ v, if p v then 1 else 0 := by
  rw [← card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

abbrev LeafV (m : ℕ) : Type := Option Bool ⊕ Fin m × Bool

def leafAdj (m : ℕ) : LeafV m → LeafV m → Prop
  | .inl none, .inl _ => False
  | .inl (some _), .inl none => False
  | .inl (some x), .inl (some y) => x ≠ y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr p, .inr q => p.1 ≠ q.1

lemma leaf_symm (m : ℕ) : ∀ y z, leafAdj m y z → leafAdj m z y := by
  rintro ((_ | x) | p) ((_ | y) | q) h <;> simp_all [leafAdj, eq_comm]

lemma leaf_irrefl (m : ℕ) : ∀ y, ¬ leafAdj m y y := by
  rintro ((_ | x) | p) <;> simp [leafAdj]

lemma leaf_deg (m : ℕ) (y : LeafV m) :
    {z | leafAdj m y z}.ncard + (if y = .inl none then 1 else 0) = 2 * m + 1 := by
  classical
  rw [ncard_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  rcases y with (_ | x) | ⟨i, x⟩
  · simp [leafAdj, mul_comm]
  · cases x <;> simp [leafAdj, mul_comm] <;> ring
  · have h1 : ∑ j : Fin m, (if i ≠ j then 1 else 0) + 1 = m := by
      rw [← card_filter, filter_ne, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have := i.pos
      omega
    have h2 : ∀ z, (if leafAdj m (.inr (i, x)) (.inl z) then 1 else 0) = 1 := fun z =>
      ite_eq_left trivial
    have h3 : ∀ j y, (if leafAdj m (.inr (i, x)) (.inr (j, y)) then 1 else 0) =
        if i ≠ j then 1 else 0 := fun j y => by
      by_cases h : i = j <;> simp [leafAdj, h]
    simp only [h2, h3, Fintype.sum_bool, sum_add_distrib, reduceCtorEq, ite_false]
    omega

variable {W : Type}

abbrev HangV (W : Type) (δ : W → ℕ) (m : ℕ) : Type := W ⊕ ((Σ v : W, Fin (δ v)) × LeafV m)

def hangAdj (D : SimpleGraph W) (δ : W → ℕ) (m : ℕ) : HangV W δ m → HangV W δ m → Prop
  | .inl u, .inl v => D.Adj u v
  | .inl u, .inr q => q.1.1 = u ∧ q.2 = .inl none
  | .inr p, .inl v => p.1.1 = v ∧ p.2 = .inl none
  | .inr p, .inr q => p.1 = q.1 ∧ leafAdj m p.2 q.2

def hang (D : SimpleGraph W) (δ : W → ℕ) (m : ℕ) : SimpleGraph (HangV W δ m) where
  Adj := hangAdj D δ m
  symm := ⟨by
    rintro (u | p) (v | q) h
    · exact D.adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, leaf_symm m _ _ h.2⟩⟩
  loopless := ⟨by
    rintro (u | p) h
    · exact D.loopless.irrefl u h
    · exact leaf_irrefl m _ h.2⟩

lemma hang_reg [Fintype W] (D : SimpleGraph W) (δ : W → ℕ) (m : ℕ)
    (hD : ∀ v, (D.neighborSet v).ncard + δ v = 2 * m + 1) :
    IsReg (hang D δ m) (2 * m + 1) := by
  classical
  rintro (u | ⟨p, y⟩)
  · change {z | hangAdj D δ m (.inl u) z}.ncard = _
    rw [ncard_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma, ← hD u]
    congr 1
    · exact (ncard_sum fun v => D.Adj u v).symm
    · have h1 : ∀ v : W, ∀ i : Fin (δ v), ∑ y : LeafV m,
          (if hangAdj D δ m (.inl u) (.inr (⟨v, i⟩, y)) then 1 else 0) =
            if v = u then 1 else 0 := by
        intro v i
        by_cases h : v = u <;> simp [hangAdj, h]
      simp only [h1]
      simp
  · change {z | hangAdj D δ m (.inr (p, y)) z}.ncard = _
    rw [ncard_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, ← leaf_deg m y, add_comm]
    congr 1
    · have h1 : ∀ q : (Σ v : W, Fin (δ v)), ∑ z : LeafV m,
          (if hangAdj D δ m (.inr (p, y)) (.inr (q, z)) then 1 else 0) =
            if p = q then {z | leafAdj m y z}.ncard else 0 := by
        intro q
        rw [ncard_sum]
        by_cases h : p = q <;> simp [hangAdj, h]
      simp only [h1]
      simp
    · by_cases h : y = .inl none <;> simp [hangAdj, h]

lemma hang_card [Fintype W] (δ : W → ℕ) (m : ℕ) :
    Fintype.card (HangV W δ m) = Fintype.card W + (2 * m + 3) * ∑ v, δ v := by
  simp only [HangV, LeafV, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  ring

lemma no_cut [Fintype W] (D : SimpleGraph W) (δ : W → ℕ) (m k : ℕ) (hk : Even k)
    (H : (hang D δ m).Subgraph) (hH : IsRegSub H k) (u : W)
    (q : (Σ v : W, Fin (δ v)) × LeafV m) : ¬ H.Adj (.inl u) (.inr q) := by
  classical
  intro h
  obtain ⟨p, y⟩ := q
  obtain ⟨rfl, rfl⟩ : p.1 = u ∧ y = .inl none := H.adj_sub h
  let K : SimpleGraph (LeafV m) := H.spanningCoe.comap fun z => .inr (p, z)
  have h1 := K.sum_degrees_eq_twice_card_edges
  have h2 : ∀ z, K.degree z + (if z = .inl none then 1 else 0) =
      (H.neighborSet (.inr (p, z))).ncard := by
    intro z
    have h3 : K.degree z = ∑ y, if H.Adj (.inr (p, z)) (.inr (p, y)) then 1 else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter]
      congr 1
      ext y
      simp [K]
    change _ = {x | H.Adj (.inr (p, z)) x}.ncard
    rw [ncard_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, h3, add_comm]
    congr 1
    · rw [sum_eq_single p.1]
      · by_cases hz : z = .inl none
        · subst hz
          simp [h.symm]
        · have h4 : ¬ H.Adj (.inr (p, z)) (.inl p.1) := fun h4 => hz (H.adj_sub h4).2
          simp [hz, h4]
      · intro v _ hv
        have h4 : ¬ H.Adj (.inr (p, z)) (.inl v) := fun h4 => hv (H.adj_sub h4).1.symm
        simp [h4]
      · simp
    · rw [sum_eq_single p]
      · intro q _ hq
        refine sum_eq_zero fun y _ => ?_
        have h4 : ¬ H.Adj (.inr (p, z)) (.inr (q, y)) := fun h4 => hq (H.adj_sub h4).1.symm
        simp [h4]
      · simp
  have h3 : ∀ z, Even (H.neighborSet (.inr (p, z))).ncard := by
    intro z
    by_cases hz : (.inr (p, z)) ∈ H.verts
    · rw [hH _ hz]
      exact hk
    · have h4 : H.neighborSet (.inr (p, z)) = ∅ := by
        ext x
        simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        exact fun h5 => hz (H.edge_vert h5)
      rw [h4]
      simp
  have h4 : Even (∑ z, (H.neighborSet (.inr (p, z))).ncard) := Finset.even_sum _ fun z _ => h3 z
  simp only [← h2, sum_add_distrib, h1] at h4
  rw [sum_ite_eq' univ (Sum.inl none : LeafV m)] at h4
  simp only [mem_univ, ite_true] at h4
  rw [Nat.even_iff] at h4
  omega

lemma hang_miss [Fintype W] (D : SimpleGraph W) (δ : W → ℕ) (m k : ℕ) (hk : Even k)
    (rk : W → ℕ) (hrk : ∀ v, {w | D.Adj v w ∧ rk v ≤ rk w}.ncard < k)
    (H : (hang D δ m).Subgraph) (hH : IsRegSub H k) (v : W) : .inl v ∉ H.verts := by
  intro hv
  obtain ⟨v₀, h0, hmin⟩ := Set.exists_min_image {v : W | .inl v ∈ H.verts} rk
    (Set.toFinite _) ⟨v, hv⟩
  have h1 : H.neighborSet (.inl v₀) ⊆ Sum.inl '' {w | D.Adj v₀ w ∧ rk v₀ ≤ rk w} := by
    rintro (w | q) hw
    · exact ⟨w, ⟨H.adj_sub hw, hmin w (H.edge_vert hw.symm)⟩, rfl⟩
    · exact absurd hw (no_cut D δ m k hk H hH v₀ q)
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [hH _ h0, Set.ncard_image_of_injective _ Sum.inl_injective] at h2
  exact absurd (hrk v₀) (not_lt.2 h2)

lemma hang_count [Fintype W] (D : SimpleGraph W) (δ : W → ℕ) (m : ℕ)
    (H : (hang D δ m).Subgraph) (h : ∀ v, .inl v ∉ H.verts) :
    Fintype.card W + H.verts.ncard ≤ Fintype.card (HangV W δ m) := by
  classical
  have h1 : Disjoint (Set.range (Sum.inl : W → HangV W δ m)) H.verts := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩
    exact h v
  have h2 := Set.ncard_union_eq h1 (Set.toFinite _) (Set.toFinite _)
  have h3 : (Set.range (Sum.inl : W → HangV W δ m)).ncard = Fintype.card W := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  rw [h3] at h2
  rw [← h2, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

def coreAdj (N s t : ℕ) (p q : Fin N × Bool) : Prop :=
  (p.2 = q.2 ∧ (p.1 : ℕ) ≠ q.1 ∧ (p.1 : ℕ) ≤ q.1 + s ∧ (q.1 : ℕ) ≤ p.1 + s) ∨
    (t = 1 ∧ p.2 ≠ q.2 ∧ (p.1 : ℕ) = q.1)

def core (N s t : ℕ) : SimpleGraph (Fin N × Bool) where
  Adj := coreAdj N s t
  symm := ⟨fun p q h => by
    unfold coreAdj at *
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h4, h3⟩
    · exact Or.inr ⟨h1, h2.symm, h3.symm⟩⟩
  loopless := ⟨fun p h => by
    unfold coreAdj at h
    tauto⟩

lemma core_sum (N s t : ℕ) (ht : t ≤ 1) (p : Fin N × Bool) (P : ℕ → Prop) [DecidablePred P]
    (hP : P p.1) :
    {q | coreAdj N s t p q ∧ P q.1}.ncard =
      #{j ∈ range N | ((p.1 : ℕ) ≠ j ∧ (p.1 : ℕ) ≤ j + s ∧ j ≤ p.1 + s) ∧ P j} + t := by
  classical
  obtain ⟨i, x⟩ := p
  have h1 : ∀ j : Fin N, ∑ y : Bool, (if coreAdj N s t (i, x) (j, y) ∧ P j then 1 else 0) =
      (if ((i : ℕ) ≠ j ∧ (i : ℕ) ≤ j + s ∧ (j : ℕ) ≤ i + s) ∧ P j then 1 else 0) +
        (if i = j then t else 0) := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hij : i = j
    · subst hij
      have h2 : t = 0 ∨ t = 1 := by omega
      rcases h2 with rfl | rfl <;> cases x <;> simp [coreAdj, hP]
    · have h3 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      cases x <;> simp [coreAdj, hij, h3]
  rw [ncard_sum, Fintype.sum_prod_type]
  simp only [h1, sum_add_distrib]
  rw [sum_ite_eq univ i, card_filter, ← Fin.sum_univ_eq_sum_range
    (fun j => if ((i : ℕ) ≠ j ∧ (i : ℕ) ≤ j + s ∧ j ≤ i + s) ∧ P j then 1 else 0) N]
  simp

lemma core_deg (N s t : ℕ) (ht : t ≤ 1) (p : Fin N × Bool) :
    ((core N s t).neighborSet p).ncard + ((s - p.1) + (s - (N - 1 - p.1))) = 2 * s + t := by
  have h1 := core_sum N s t ht p (fun _ => True) trivial
  simp only [and_true] at h1
  have h2 : (core N s t).neighborSet p = {q | coreAdj N s t p q} := rfl
  have hp := p.1.2
  have h3 : ({j ∈ range N | (p.1 : ℕ) ≠ j ∧ (p.1 : ℕ) ≤ j + s ∧ j ≤ p.1 + s} : Finset ℕ) =
      (Icc ((p.1 : ℕ) - s) (min (p.1 + s) (N - 1))).erase p.1 := by
    ext j
    simp only [mem_filter, mem_range, mem_erase, mem_Icc]
    omega
  have h4 : (p.1 : ℕ) ∈ Icc ((p.1 : ℕ) - s) (min (p.1 + s) (N - 1)) := by
    rw [mem_Icc]
    omega
  rw [h2, h1, h3, card_erase_of_mem h4, Nat.card_Icc]
  omega

lemma core_forward (N s t : ℕ) (ht : t ≤ 1) (p : Fin N × Bool) :
    {q | (core N s t).Adj p q ∧ (p.1 : ℕ) ≤ q.1}.ncard ≤ s + t := by
  have h1 := core_sum N s t ht p (fun j => (p.1 : ℕ) ≤ j) le_rfl
  have h2 : ({j ∈ range N | ((p.1 : ℕ) ≠ j ∧ (p.1 : ℕ) ≤ j + s ∧ j ≤ p.1 + s) ∧ (p.1 : ℕ) ≤ j} :
      Finset ℕ) ⊆ Ioc (p.1 : ℕ) (p.1 + s) := by
    intro j
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have h3 := card_le_card h2
  rw [Nat.card_Ioc] at h3
  change {q | coreAdj N s t p q ∧ (p.1 : ℕ) ≤ q.1}.ncard ≤ s + t
  rw [h1]
  omega

lemma ramp (s N : ℕ) (h : s ≤ N) : 2 * ∑ i ∈ range N, (s - i) = s * (s + 1) := by
  induction N, h using Nat.le_induction with
  | base =>
    have h1 := sum_range_reflect (fun i => i + 1) s
    have h2 : ∑ i ∈ range s, (s - i) = ∑ i ∈ range s, (i + 1) := by
      rw [← h1]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      omega
    rw [h2, sum_add_distrib, mul_add, mul_comm 2, sum_range_id_mul_two, sum_const, card_range]
    rcases s with _ | s
    · rfl
    · simp
      ring
  | succ n hn ih =>
    rw [sum_range_succ, mul_add, ih]
    have : s - n = 0 := by omega
    rw [this]
    rfl

lemma lower (s t c k N m : ℕ) (ht : t ≤ 1) (hk : Even k) (hst : s + t < k) (hN : s ≤ N)
    (hm : 2 * s + t + c = 2 * m + 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsReg G (2 * m + 1) ∧
      Fintype.card V = 2 * N + (2 * m + 3) * (2 * (N * c) + 2 * (s * (s + 1))) ∧
      ∀ H : G.Subgraph, IsRegSub H k → 2 * N + H.verts.ncard ≤ Fintype.card V := by
  let δ : Fin N × Bool → ℕ := fun p => c + ((s - p.1) + (s - (N - 1 - p.1)))
  have hW : Fintype.card (Fin N × Bool) = 2 * N := by
    simp [mul_comm]
  have hδ : ∑ p, δ p = 2 * (N * c) + 2 * (s * (s + 1)) := by
    have h1 := Fin.sum_univ_eq_sum_range (fun i => s - i) N
    have h2 := Fin.sum_univ_eq_sum_range (fun i => s - (N - 1 - i)) N
    have h3 := sum_range_reflect (fun i => s - i) N
    have h4 := ramp s N hN
    rw [Fintype.sum_prod_type]
    simp only [δ, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul, ← mul_sum]
    rw [h1, h2, h3]
    linarith
  refine ⟨HangV (Fin N × Bool) δ m, inferInstance, hang (core N s t) δ m, ?_, ?_, ?_⟩
  · refine hang_reg _ δ m fun p => ?_
    have h1 := core_deg N s t ht p
    simp only [δ]
    omega
  · rw [hang_card, hW, hδ]
  · intro H hH
    rw [← hW]
    refine hang_count _ δ m H fun p => ?_
    exact hang_miss _ δ m k hk (fun q => (q.1 : ℕ))
      (fun q => (core_forward N s t ht q).trans_lt hst) H hH p

end Lower

section Edges

variable {E V : Type*} [DecidableEq V]

def dg (a b : E → V) (F : Finset E) (v : V) : ℕ :=
  #{e ∈ F | a e = v} + #{e ∈ F | b e = v}

lemma sum_fiber (t : E → V) (A : Finset E) (B : Finset V) :
    ∑ v ∈ B, #{e ∈ A | t e = v} = #{e ∈ A | t e ∈ B} := by
  simp only [card_filter]
  rw [sum_comm]
  simp

lemma dg_sum [Fintype V] (a b : E → V) (F : Finset E) : ∑ v, dg a b F v = 2 * #F := by
  simp only [dg, sum_add_distrib, sum_fiber]
  simp [two_mul]

lemma dg_union [DecidableEq E] (a b : E → V) {F K : Finset E} (h : Disjoint F K) (v : V) :
    dg a b (F ∪ K) v = dg a b F v + dg a b K v := by
  simp only [dg, filter_union]
  rw [card_union_of_disjoint (disjoint_filter_filter h),
    card_union_of_disjoint (disjoint_filter_filter h)]
  ring

lemma dg_mono (a b : E → V) {F K : Finset E} (h : F ⊆ K) (v : V) :
    dg a b F v ≤ dg a b K v :=
  Nat.add_le_add (card_le_card (filter_subset_filter _ h))
    (card_le_card (filter_subset_filter _ h))

lemma dg_pos (a b : E → V) {F : Finset E} {e : E} (he : e ∈ F) {v : V}
    (h : a e = v ∨ b e = v) : 1 ≤ dg a b F v := by
  rcases h with h | h
  · exact le_add_right (card_pos.2 ⟨e, by simp [he, h]⟩)
  · exact le_add_left (card_pos.2 ⟨e, by simp [he, h]⟩)

lemma dg_exists (a b : E → V) {F : Finset E} {v : V} (h : 0 < dg a b F v) :
    ∃ e ∈ F, a e = v ∨ b e = v := by
  by_contra hn
  push Not at hn
  rw [dg, filter_false_of_mem fun e he => (hn e he).1,
    filter_false_of_mem fun e he => (hn e he).2] at h
  simp at h

lemma dg_swap {a b t h : E → V}
    (ho : ∀ e, (t e = a e ∧ h e = b e) ∨ (t e = b e ∧ h e = a e)) (F : Finset E) (v : V) :
    #{e ∈ F | t e = v} + #{e ∈ F | h e = v} = dg a b F v := by
  simp only [dg, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases ho e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

lemma count_fiber {t : E → V} {A : Finset E} {q : ℕ} (h : ∀ v, #{e ∈ A | t e = v} = q)
    (B : Finset V) : #{e ∈ A | t e ∈ B} = #B * q := by
  rw [← sum_fiber, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun v _ => h v

lemma orient [DecidableEq E] [Fintype E] [Fintype V] (a b : E → V) (s : ℕ) (hr : ∀ v, dg a b univ v = 2 * s) :
    ∃ t h : E → V, (∀ e, (t e = a e ∧ h e = b e) ∨ (t e = b e ∧ h e = a e)) ∧
      ∀ v, #{e | t e = v} = s ∧ #{e | h e = v} = s := by
  have hall : ∀ A : Finset E,
      #A ≤ #(A.biUnion fun e => ({a e, b e} : Finset V) ×ˢ (univ : Finset (Fin s))) := by
    intro A
    set N : Finset V := A.biUnion fun e => {a e, b e} with hN
    have hsub : N ×ˢ (univ : Finset (Fin s)) ⊆
        A.biUnion fun e => ({a e, b e} : Finset V) ×ˢ (univ : Finset (Fin s)) := by
      rintro ⟨v, i⟩ hv
      simp only [hN, mem_product, mem_biUnion, mem_univ, and_true] at hv ⊢
      exact hv
    have h1 : ∑ v ∈ N, dg a b A v = ∑ v, dg a b A v := by
      refine sum_subset (subset_univ _) fun v _ hv => ?_
      by_contra h0
      obtain ⟨e, he, h2⟩ := dg_exists a b (Nat.pos_of_ne_zero h0)
      refine hv (mem_biUnion.2 ⟨e, he, ?_⟩)
      rcases h2 with h2 | h2 <;> simp [h2]
    have h2 : ∑ v ∈ N, dg a b A v ≤ ∑ _v ∈ N, 2 * s :=
      sum_le_sum fun v _ => (dg_mono a b (subset_univ A) v).trans (hr v).le
    rw [h1, dg_sum, sum_const, smul_eq_mul] at h2
    have h3 := card_le_card hsub
    rw [card_product, card_univ, Fintype.card_fin] at h3
    nlinarith
  obtain ⟨f, hf, hfm⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hcard : Fintype.card E = Fintype.card (V × Fin s) := by
    have h := dg_sum a b (univ : Finset E)
    simp only [hr, sum_const, card_univ, smul_eq_mul] at h
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  have ht : ∀ e, (f e).1 = a e ∨ (f e).1 = b e := fun e => by
    simpa using hfm e
  have hts : ∀ v, #{e | (f e).1 = v} = s := by
    intro v
    have h1 : #{e | (f e).1 = v} = #{p : V × Fin s | p.1 = v} :=
      card_bijective f hbij (by simp)
    have h2 : ({p : V × Fin s | p.1 = v} : Finset (V × Fin s)) = {v} ×ˢ univ := by
      ext p
      rw [mem_filter, mem_product, mem_singleton]
      simp
    rw [h1, h2, card_product]
    simp
  have ho : ∀ e, ((f e).1 = a e ∧ (if (f e).1 = a e then b e else a e) = b e) ∨
      ((f e).1 = b e ∧ (if (f e).1 = a e then b e else a e) = a e) := by
    intro e
    by_cases h : (f e).1 = a e
    · exact Or.inl ⟨h, by rw [ite_eq_left h]⟩
    · exact Or.inr ⟨(ht e).resolve_left h, by rw [ite_eq_right h]⟩
  refine ⟨fun e => (f e).1, fun e => if (f e).1 = a e then b e else a e, ho, fun v => ⟨hts v, ?_⟩⟩
  have h1 := dg_swap ho univ v
  rw [hr v, hts v] at h1
  exact Nat.add_left_cancel (h1.trans (two_mul s))

lemma factor [DecidableEq E] [Fintype E] [Fintype V] (t h : E → V) (s : ℕ)
    (hr : ∀ v, #{e | t e = v} = s ∧ #{e | h e = v} = s) (j : ℕ) (hj : j ≤ s) :
    ∃ F : Finset E, ∀ v, #{e ∈ F | t e = v} = j ∧ #{e ∈ F | h e = v} = j := by
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j ih =>
    obtain ⟨F, hF⟩ := ih (by omega)
    have hc : ∀ f : E → V, (∀ v, #{e | f e = v} = s) → (∀ v, #{e ∈ F | f e = v} = j) →
        ∀ v, #{e ∈ Fᶜ | f e = v} = s - j := by
      intro f h1 h2 v
      have h3 := card_union_of_disjoint
        (disjoint_filter_filter (p := fun e => f e = v) (q := fun e => f e = v)
          (disjoint_compl_right (a := F)))
      rw [← filter_union, union_compl, h1, h2] at h3
      omega
    have htc := hc t (fun v => (hr v).1) (fun v => (hF v).1)
    have hhc := hc h (fun v => (hr v).2) (fun v => (hF v).2)
    have hall : ∀ B : Finset V, #B ≤ #(B.biUnion fun v => {e ∈ Fᶜ | t e = v}.image h) := by
      intro B
      have h1 := count_fiber htc B
      have h2 := count_fiber hhc (B.biUnion fun v => {e ∈ Fᶜ | t e = v}.image h)
      have h3 : #{e ∈ Fᶜ | t e ∈ B} ≤
          #{e ∈ Fᶜ | h e ∈ B.biUnion fun v => {e ∈ Fᶜ | t e = v}.image h} := by
        refine card_le_card fun e he => ?_
        obtain ⟨h4, h5⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨h4, mem_biUnion.2 ⟨t e, h5,
          mem_image.2 ⟨e, mem_filter.2 ⟨h4, rfl⟩, rfl⟩⟩⟩
      rw [h1, h2] at h3
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    obtain ⟨g, hg, hgm⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
    have hx : ∀ v, ∃ e, e ∉ F ∧ t e = v ∧ h e = g v := by
      intro v
      obtain ⟨e, he, h1⟩ := mem_image.1 (hgm v)
      simp only [mem_filter, mem_compl] at he
      exact ⟨e, he.1, he.2, h1⟩
    choose x hxF hxt hxh using hx
    have key : ∀ (f : E → V) (y : V → E), (∀ v, y v ∉ F) → (∀ v, f (y v) = v) →
        univ.image x = univ.image y → (∀ v, #{e ∈ F | f e = v} = j) →
        ∀ v, #{e ∈ F ∪ univ.image x | f e = v} = j + 1 := by
      intro f y h1 h2 h3 h4 v
      have h5 : ({e ∈ F ∪ univ.image x | f e = v} : Finset E) =
          insert (y v) {e ∈ F | f e = v} := by
        rw [h3]
        ext e
        simp only [mem_filter, mem_union, mem_image, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨h6 | ⟨w, rfl⟩, h7⟩
          · exact Or.inr ⟨h6, h7⟩
          · rw [h2] at h7
            exact Or.inl (by rw [h7])
        · rintro (rfl | ⟨h6, h7⟩)
          · exact ⟨Or.inr ⟨v, rfl⟩, h2 v⟩
          · exact ⟨Or.inl h6, h7⟩
      rw [h5, card_insert_of_notMem (by simp [h1]), h4]
    have hgb : Function.Bijective g := Finite.injective_iff_bijective.1 hg
    obtain ⟨g', hg₁, hg'⟩ := Function.bijective_iff_has_inverse.1 hgb
    refine ⟨F ∪ univ.image x, fun v => ⟨key t x hxF hxt rfl (fun v => (hF v).1) v,
      key h (x ∘ g') (fun v => hxF _) (fun v => (hxh _).trans (hg' v))
        (by rw [← image_image, image_univ_of_surjective hg₁.surjective]) (fun v => (hF v).2) v⟩⟩

lemma trim [DecidableEq E] [Fintype E] [Fintype V] (a b : E → V) (s j : ℕ) (hj : j ≤ s)
    (hr : ∀ v, dg a b univ v ≤ 2 * s) :
    ∃ F : Finset E, (∀ v, dg a b F v ≤ 2 * j) ∧
      Fintype.card E ≤ #F + (s - j) * Fintype.card V := by
  let a' : (E × Bool) ⊕ (Σ v : V, Fin (2 * s - dg a b univ v)) → V × Bool :=
    Sum.elim (fun p => (a p.1, p.2)) (fun p => (p.1, false))
  let b' : (E × Bool) ⊕ (Σ v : V, Fin (2 * s - dg a b univ v)) → V × Bool :=
    Sum.elim (fun p => (b p.1, p.2)) (fun p => (p.1, true))
  have hr' : ∀ p, dg a' b' univ p = 2 * s := by
    rintro ⟨v, i⟩
    have h1 : ∀ f : E → V, ∑ e, ∑ x : Bool, (if (f e, x) = (v, i) then 1 else 0) =
        #{e | f e = v} := by
      intro f
      rw [card_filter]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_bool]
      by_cases h : f e = v <;> cases i <;> simp [h]
    have h2 : ∀ x : Bool, ∑ p : (Σ v : V, Fin (2 * s - dg a b univ v)),
        (if (p.1, x) = (v, i) then 1 else 0) = if x = i then 2 * s - dg a b univ v else 0 := by
      intro x
      rw [Fintype.sum_sigma]
      by_cases hx : x = i <;> simp [hx, Prod.ext_iff]
    have h3 : dg a' b' univ (v, i) = (#{e | a e = v} + if false = i then 2 * s - dg a b univ v else 0)
        + (#{e | b e = v} + if true = i then 2 * s - dg a b univ v else 0) := by
      rw [← h1 a, ← h1 b, ← h2, ← h2, dg, card_filter, card_filter, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rfl
    have h4 := hr v
    have h5 : #{e | a e = v} + #{e | b e = v} = dg a b univ v := rfl
    rw [h3]
    generalize #{e | a e = v} = x at h5 ⊢
    generalize #{e | b e = v} = y at h5 ⊢
    generalize dg a b univ v = z at h4 h5 ⊢
    cases i <;> simp <;> omega
  obtain ⟨t, h, ho, hth⟩ := orient a' b' s hr'
  obtain ⟨K, hK⟩ := factor t h s hth j hj
  have hKd : ∀ p, dg a' b' K p = 2 * j := by
    intro p
    rw [← dg_swap ho, (hK p).1, (hK p).2]
    ring
  let F : Bool → Finset E := fun i => {e | Sum.inl (e, i) ∈ K}
  have hFd : ∀ i v, dg a b (F i) v ≤ 2 * j := by
    intro i v
    rw [← hKd (v, i)]
    have h1 : ∀ (f : E → V) (f' : (E × Bool) ⊕ (Σ v : V, Fin (2 * s - dg a b univ v)) → V × Bool),
        (∀ e i, f' (Sum.inl (e, i)) = (f e, i)) →
        #{e ∈ F i | f e = v} ≤ #{e ∈ K | f' e = (v, i)} := by
      intro f f' hf
      refine card_le_card_of_injOn (fun e => Sum.inl (e, i)) ?_ ?_
      · intro e he
        have h2 : Sum.inl (e, i) ∈ K ∧ f e = v := by simpa [F] using he
        simp [hf, h2.1, h2.2]
      · intro x _ y _ hxy
        simpa using hxy
    exact Nat.add_le_add (h1 a a' fun _ _ => rfl) (h1 b b' fun _ _ => rfl)
  have hKc : #Kᶜ = 2 * ((s - j) * Fintype.card V) := by
    have h1 := dg_sum a' b' univ
    have h2 := dg_sum a' b' K
    simp only [hr', hKd, sum_const, card_univ, smul_eq_mul, Fintype.card_prod,
      Fintype.card_bool] at h1 h2
    rw [card_compl]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have hsum : #(F false)ᶜ + #(F true)ᶜ ≤ #Kᶜ := by
    have h1 : ∀ i, #(F i)ᶜ = #((F i)ᶜ.image fun e =>
        (Sum.inl (e, i) : (E × Bool) ⊕ (Σ v : V, Fin (2 * s - dg a b univ v)))) := fun i =>
      (card_image_of_injective _ fun x y hxy => by simpa using hxy).symm
    rw [h1, h1, ← card_union_of_disjoint]
    · refine card_le_card fun p hp => ?_
      simp only [F, mem_union, mem_image, mem_compl, mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;> exact he
    · rw [disjoint_left]
      intro p hp hq
      simp only [mem_image] at hp hq
      obtain ⟨e, _, rfl⟩ := hp
      obtain ⟨e', _, h2⟩ := hq
      simp at h2
  obtain ⟨i, hi⟩ : ∃ i, #(F i)ᶜ ≤ (s - j) * Fintype.card V := by
    by_contra hne
    push Not at hne
    have h1 := hne false
    have h2 := hne true
    omega
  refine ⟨F i, hFd i, ?_⟩
  rw [card_compl] at hi
  omega

lemma sub_dg (a b : E → V) (A : Finset E) (F : Finset A) (v : V) :
    dg (fun e : A => a e) (fun e : A => b e) F v =
      dg a b (F.map (Function.Embedding.subtype _)) v := by
  simp only [dg, filter_map, card_map]
  rfl

lemma sub_map (A : Finset E) (F : Finset A) : F.map (Function.Embedding.subtype _) ⊆ A := by
  intro e he
  obtain ⟨x, _, rfl⟩ := mem_map.1 he
  exact x.2

lemma trim_sub [DecidableEq E] [Fintype V] (a b : E → V) (s j : ℕ) (hj : j ≤ s) (A : Finset E)
    (hr : ∀ v, dg a b A v ≤ 2 * s) :
    ∃ R ⊆ A, (∀ v, dg a b R v ≤ 2 * j) ∧ #A ≤ #R + (s - j) * Fintype.card V := by
  obtain ⟨F, h1, h2⟩ := trim (fun e : A => a e) (fun e : A => b e) s j hj fun v => by
    rw [sub_dg]
    exact (dg_mono a b (sub_map A _) v).trans (hr v)
  refine ⟨_, sub_map A F, fun v => ?_, ?_⟩
  · rw [← sub_dg]
    exact h1 v
  · rw [card_map]
    simpa using h2

lemma pow_dvd_of_choose (r : ℕ) : ∀ n : ℕ, (∀ i < r, 2 ∣ n.choose (2 ^ i)) → 2 ^ r ∣ n := by
  induction r with
  | zero => exact fun n _ => by simp
  | succ r ih =>
    intro n h
    have h0 : 2 ∣ n := by simpa using h 0 (by omega)
    obtain ⟨m, rfl⟩ := h0
    have h1 : 2 ^ r ∣ m := by
      refine ih m fun i hi => ?_
      have h2 := h (i + 1) (by omega)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h3 := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := 2 * m) (k := 2 ^ (i + 1)) (p := 2)
      rw [pow_succ] at h2 h3
      rw [Nat.mul_mod_left, Nat.mul_div_cancel _ two_pos, Nat.choose_zero_right, one_mul,
        Nat.mul_div_cancel_left _ two_pos] at h3
      exact (h3.dvd_iff dvd_rfl).1 h2
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 2 h1

lemma bit_eq : ∀ y : ZMod 2, y = if y ≠ 0 then 1 else 0 := by
  decide

omit [DecidableEq V] in
lemma divisible {S : Type*} [Fintype S] [DecidableEq S] (star : V → Finset S) (U : Finset V)
    (r : ℕ) (h : (2 ^ r - 1) * #U < Fintype.card S) :
    ∃ F : Finset S, F.Nonempty ∧ ∀ v ∈ U, 2 ^ r ∣ #(star v ∩ F) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : V × ℕ → MvPolynomial S (ZMod 2) := fun p =>
    ∑ T ∈ (star p.1).powersetCard (2 ^ p.2), ∏ e ∈ T, MvPolynomial.X e
  have hdeg : ∀ p, (f p).totalDegree ≤ 2 ^ p.2 := by
    intro p
    refine MvPolynomial.totalDegree_finsetSum_le fun T hT => ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X, (mem_powersetCard.1 hT).2]
  have hgeom : ∑ i ∈ range r, 2 ^ i = 2 ^ r - 1 := by
    simpa using Nat.geomSum_eq le_rfl r
  have hsum : ∑ p ∈ U ×ˢ range r, (f p).totalDegree < Fintype.card S := by
    refine lt_of_le_of_lt (sum_le_sum fun p _ => hdeg p) ?_
    rw [sum_product]
    simp only [hgeom, sum_const, smul_eq_mul]
    rwa [mul_comm]
  have h2 := char_dvd_card_solutions_of_sum_lt 2 hsum
  have h0 : ∀ p ∈ U ×ˢ range r, MvPolynomial.eval (0 : S → ZMod 2) (f p) = 0 := by
    intro p _
    simp only [f, map_sum, map_prod, MvPolynomial.eval_X]
    refine sum_eq_zero fun T hT => ?_
    obtain ⟨e, he⟩ := card_pos.1 ((Nat.two_pow_pos _).trans_eq (mem_powersetCard.1 hT).2.symm)
    exact prod_eq_zero he rfl
  have h1 : 1 < Fintype.card
      {x : S → ZMod 2 // ∀ p ∈ U ×ˢ range r, MvPolynomial.eval x (f p) = 0} := by
    have h3 := Fintype.card_pos_iff.2 ⟨(⟨0, h0⟩ :
      {x : S → ZMod 2 // ∀ p ∈ U ×ˢ range r, MvPolynomial.eval x (f p) = 0})⟩
    exact lt_of_lt_of_le one_lt_two (Nat.le_of_dvd h3 h2)
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card h1 ⟨0, h0⟩
  refine ⟨({e | x e ≠ 0} : Finset S), ?_, fun v hv => pow_dvd_of_choose r _ fun i hi => ?_⟩
  · by_contra hF
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hF
    refine hne (Subtype.ext (funext fun e => ?_))
    simpa using hF (mem_univ e)
  · have h3 := hx (v, i) (mem_product.2 ⟨hv, mem_range.2 hi⟩)
    have h4 : MvPolynomial.eval x (f (v, i)) =
        ((#(star v ∩ ({e | x e ≠ 0} : Finset S))).choose (2 ^ i) : ZMod 2) := by
      simp only [f, map_sum, map_prod, MvPolynomial.eval_X]
      rw [← card_powersetCard, sum_congr rfl fun T _ => prod_congr rfl fun e _ => bit_eq (x e)]
      simp only [prod_ite_zero, prod_const_one, sum_boole]
      congr 2
      ext T
      simp only [mem_filter, mem_powersetCard, subset_iff, mem_inter, mem_univ, true_and]
      exact ⟨fun h => ⟨fun y hy => ⟨h.1.1 hy, h.2 y hy⟩, h.1.2⟩,
        fun h => ⟨⟨fun y hy => (h.1 hy).1, h.2⟩, fun y hy => (h.1 hy).2⟩⟩
    rw [h4] at h3
    exact (ZMod.natCast_eq_zero_iff _ _).1 h3

lemma divisible_dg [DecidableEq E] (a b : E → V) (hab : ∀ e, a e ≠ b e) (A : Finset E)
    (U : Finset V) (r : ℕ) (h : (2 ^ r - 1) * #U < #A) :
    ∃ F ⊆ A, F.Nonempty ∧ ∀ v ∈ U, 2 ^ r ∣ dg a b F v := by
  obtain ⟨F, hF, hd⟩ := divisible (S := A) (fun v => {e : A | a e = v ∨ b e = v}) U r
    (by simpa using h)
  refine ⟨_, sub_map A F, hF.map, fun v hv => ?_⟩
  have h1 := hd v hv
  have h2 : #(({e : A | a e = v ∨ b e = v} : Finset A) ∩ F) =
      dg (fun e : A => a e) (fun e : A => b e) F v := by
    have h3 : Disjoint ({e ∈ F | a (e : E) = v} : Finset A) {e ∈ F | b (e : E) = v} :=
      disjoint_filter.2 fun e _ h3 h4 => hab e (h3.trans h4.symm)
    rw [dg, ← card_union_of_disjoint h3, ← filter_or]
    congr 1
    ext e
    simp [and_comm]
  rw [← sub_dg, ← h2]
  exact h1

lemma matching [DecidableEq E] [Fintype E] [Fintype V] (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (d : ℕ) (hr : ∀ v, dg a b univ v = d) :
    ∃ M : Finset E, (∀ v, dg a b M v ≤ 1) ∧
      2 * (d * #{v | dg a b M v = 0}) + Fintype.card V ≤
        d * Fintype.card V + #{v | dg a b M v = 0} := by
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    (univ.filter fun M : Finset E => ∀ v, dg a b M v ≤ 1) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun v => by simp [dg]⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hM hmax
  refine ⟨M, hM, ?_⟩
  set I : Finset V := {v | dg a b M v = 0} with hI
  have hmem : ∀ v, v ∈ I ↔ dg a b M v = 0 := fun v => by simp [hI]
  have h1 : ∀ e, a e ∈ I → b e ∉ I := by
    intro e h2 h3
    rw [hmem] at h2 h3
    have he : e ∉ M := fun he => by
      have := dg_pos a b he (v := a e) (Or.inl rfl)
      omega
    have hd : Disjoint M {e} := disjoint_singleton_right.2 he
    have h4 := hmax (M ∪ {e}) fun v => by
      have h5 := hM v
      rw [dg_union a b hd]
      simp only [dg, filter_singleton, apply_ite card, card_singleton, card_empty] at h2 h3 h5 ⊢
      split_ifs with h6 h7 h7
      · exact absurd (h6.trans h7.symm) (hab e)
      · rw [← h6, h2]
      · rw [← h7, h3]
      · omega
    rw [card_union_of_disjoint hd, card_singleton] at h4
    omega
  have h5 : #I * d = #{e | a e ∈ I} + #{e | b e ∈ I} := by
    rw [← sum_fiber, ← sum_fiber, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v _ => (hr v).symm
  have h6 : #{e | a e ∈ I} + #{e | b e ∈ I} ≤ #Mᶜ := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ => h1 e)]
    refine card_le_card fun e he => ?_
    rw [mem_compl]
    intro h7
    simp only [mem_union, mem_filter, mem_univ, true_and, hmem] at he
    have h8 := dg_pos a b h7 (v := a e) (Or.inl rfl)
    have h9 := dg_pos a b h7 (v := b e) (Or.inr rfl)
    omega
  have h7 := dg_sum a b (univ : Finset E)
  have h8 := dg_sum a b M
  have h9 : ∑ v, dg a b M v + #I = Fintype.card V := by
    rw [hI, card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun v _ => ?_
    have := hM v
    split_ifs <;> omega
  simp only [hr, sum_const, card_univ, smul_eq_mul] at h7
  have h10 : #M ≤ Fintype.card E := card_le_univ M
  rw [card_compl] at h6
  rw [mul_comm d #I, mul_comm d (Fintype.card V)]
  omega

lemma upper_edges [DecidableEq E] [Fintype E] [Fintype V] (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (s r : ℕ) (hs : 2 ^ r ≤ s + 1) (hr : ∀ v, dg a b univ v = 2 * s + 1) :
    ∃ F : Finset E, (∀ v, dg a b F v = 0 ∨ dg a b F v = 2 ^ r) ∧
      Fintype.card V ≤ 4 * (2 * s + 1) * 2 ^ r * #{v | dg a b F v = 2 ^ r} := by
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ r = j + 1 :=
    ⟨2 ^ r - 1, by have := Nat.one_le_two_pow (n := r); omega⟩
  obtain ⟨M, hM, hMI⟩ := matching a b hab _ hr
  have hpick : ∀ v, ∃ e, a e = v ∨ b e = v := fun v => by
    obtain ⟨e, _, he⟩ := dg_exists a b (F := univ) (v := v) (by rw [hr]; omega)
    exact ⟨e, he⟩
  choose z hz using hpick
  set I : Finset V := {v | dg a b M v = 0} with hI
  have hA : ∀ v, dg a b (M ∪ I.image z)ᶜ v ≤ 2 * s := by
    intro v
    have h1 := dg_union a b (disjoint_compl_right (a := M ∪ I.image z)) v
    rw [union_compl, hr] at h1
    have h2 : 1 ≤ dg a b (M ∪ I.image z) v := by
      by_cases h3 : dg a b M v = 0
      · exact dg_pos a b (mem_union_right _ (mem_image_of_mem z (by simp [hI, h3]))) (hz v)
      · exact (Nat.one_le_iff_ne_zero.2 h3).trans (dg_mono a b subset_union_left v)
    omega
  obtain ⟨R, hRA, hRd, hRc⟩ := trim_sub a b s j (by omega) _ hA
  have hRM : Disjoint R M := by
    rw [disjoint_left]
    intro e h1 h2
    exact (mem_compl.1 (hRA h1)) (mem_union_left _ h2)
  have hLd : ∀ v, dg a b (R ∪ M) v ≤ 2 * j + 1 := fun v => by
    rw [dg_union a b hRM]
    exact Nat.add_le_add (hRd v) (hM v)
  have hLc : 2 * (j * Fintype.card V) + Fintype.card V ≤ 2 * #(R ∪ M) + 2 * #I := by
    have h1 := dg_sum a b (univ : Finset E)
    simp only [hr, sum_const, card_univ, smul_eq_mul] at h1
    have h2 : #(M ∪ I.image z) ≤ #M + #I :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h3 : #(M ∪ I.image z) ≤ Fintype.card E := card_le_univ _
    rw [card_compl] at hRc
    rw [card_union_of_disjoint hRM]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ s by omega)
    rw [Nat.add_sub_cancel_left] at hRc
    have h4 : Fintype.card V * (2 * (j + q) + 1) =
      2 * (j * Fintype.card V) + 2 * (q * Fintype.card V) + Fintype.card V := by ring
    omega
  obtain ⟨F, hF, hmax⟩ := exists_max_image
    ((R ∪ M).powerset.filter fun F => ∀ v, dg a b F v = 0 ∨ dg a b F v = 2 ^ r)
    (fun F => #{v | dg a b F v = 2 ^ r}) ⟨∅, by simp [dg]⟩
  simp only [mem_filter, mem_powerset] at hF hmax
  refine ⟨F, hF.2, ?_⟩
  set S : Finset V := {v | dg a b F v = 2 ^ r} with hS
  have hSm : ∀ v, v ∈ S ↔ dg a b F v = 2 ^ r := fun v => by simp [hS]
  have hF0 : ∀ v, v ∉ S → dg a b F v = 0 := fun v hv =>
    (hF.2 v).resolve_right fun h => hv ((hSm v).2 h)
  have h1 : #{e ∈ R ∪ M | a e ∉ S ∧ b e ∉ S} ≤ j * #Sᶜ := by
    refine not_lt.1 fun hlt => ?_
    obtain ⟨K, hK, ⟨e, he⟩, hdvd⟩ := divisible_dg a b hab _ Sᶜ r
      (by rwa [hj, Nat.add_sub_cancel])
    have hKS : ∀ e ∈ K, a e ∉ S ∧ b e ∉ S := fun e he => (mem_filter.1 (hK he)).2
    have hKL : K ⊆ R ∪ M := fun e he => (mem_filter.1 (hK he)).1
    have hFK : Disjoint F K := by
      rw [disjoint_left]
      intro e h2 h3
      have h4 := dg_pos a b h2 (v := a e) (Or.inl rfl)
      rw [hF0 _ (hKS e h3).1] at h4
      omega
    have hK0 : ∀ v ∈ S, dg a b K v = 0 := by
      intro v hv
      by_contra h2
      obtain ⟨e, h3, h4⟩ := dg_exists a b (Nat.pos_of_ne_zero h2)
      rcases h4 with rfl | rfl
      · exact (hKS e h3).1 hv
      · exact (hKS e h3).2 hv
    have hK1 : ∀ v, v ∉ S → dg a b K v = 0 ∨ dg a b K v = 2 ^ r := by
      intro v hv
      obtain ⟨c, hc⟩ := hdvd v (mem_compl.2 hv)
      have h2 := (dg_mono a b hKL v).trans (hLd v)
      have h3 : c < 2 := by
        by_contra h4
        have h5 : 2 ^ r * 2 ≤ 2 ^ r * c := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases c
      · exact Or.inl (by simpa using hc)
      · exact Or.inr (by simpa using hc)
    have h2 := hmax (F ∪ K) ⟨union_subset hF.1 hKL, fun v => by
      rw [dg_union a b hFK]
      by_cases hv : v ∈ S
      · rw [hK0 v hv]
        exact Or.inr ((hSm v).1 hv)
      · rw [hF0 v hv, zero_add]
        exact hK1 v hv⟩
    refine absurd h2 (not_le.2 (card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩))
    · rw [mem_filter, dg_union a b hFK, hK0 v hv]
      exact ⟨mem_univ v, (hSm v).1 hv⟩
    · have h3 := (hKS e he).1
      refine h3 (hsub ?_)
      rw [mem_filter, dg_union a b hFK, hF0 _ h3, zero_add]
      refine ⟨mem_univ _, (hK1 _ h3).resolve_left ?_⟩
      have := dg_pos a b he (v := a e) (Or.inl rfl)
      omega
  have h2 : #{e ∈ R ∪ M | ¬(a e ∉ S ∧ b e ∉ S)} ≤ #S * (2 * j + 1) := by
    have h3 : #{e ∈ R ∪ M | a e ∈ S} + #{e ∈ R ∪ M | b e ∈ S} ≤ #S * (2 * j + 1) := by
      rw [← sum_fiber, ← sum_fiber, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hLd v
    refine le_trans (le_trans (card_le_card fun e he => ?_) (card_union_le _ _)) h3
    simp only [mem_filter, mem_union] at he ⊢
    tauto
  have h3 := card_filter_add_card_filter_not (s := R ∪ M) (fun e => a e ∉ S ∧ b e ∉ S)
  have h4 : #S + #Sᶜ = Fintype.card V := card_add_card_compl S
  have h5 : Fintype.card V ≤ 2 * ((j + 1) * #S) + 2 * #I := by
    rw [← h4] at hLc ⊢
    nlinarith
  have h6 : 2 * #I ≤ Fintype.card V := by nlinarith
  rw [hj]
  nlinarith

end Edges

lemma nbr_card {V : Type u} [DecidableEq V] {G : SimpleGraph V} (a b : G.edgeSet → V)
    (hs : ∀ e, s(a e, b e) = e.1) (hab : ∀ e, a e ≠ b e) (F : Finset G.edgeSet) (v : V) :
    {w | ∃ e ∈ F, e.1 = s(v, w)}.ncard = dg a b F v := by
  have h1 : (fun w => s(v, w)) '' {w | ∃ e ∈ F, e.1 = s(v, w)} =
      Subtype.val '' (({e ∈ F | a e = v ∨ b e = v} : Finset G.edgeSet) : Set G.edgeSet) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, coe_filter]
    constructor
    · rintro ⟨w, ⟨e, he, h1⟩, rfl⟩
      refine ⟨e, ⟨he, ?_⟩, h1⟩
      rw [← hs e, Sym2.eq_iff] at h1
      tauto
    · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
      · exact ⟨b e, ⟨e, he, by rw [← hs e, h1]⟩, by rw [← hs e, h1]⟩
      · exact ⟨a e, ⟨e, he, by rw [← hs e, h1, Sym2.eq_swap]⟩, by rw [← hs e, h1, Sym2.eq_swap]⟩
  have h2 : Function.Injective fun w => s(v, w) := fun x y h => Sym2.congr_right.1 h
  rw [← Set.ncard_image_of_injective _ h2, h1, Set.ncard_image_of_injective _
    Subtype.val_injective, Set.ncard_coe_finset, filter_or, card_union_of_disjoint]
  · rfl
  · exact disjoint_filter.2 fun e _ h3 h4 => hab e (h3.trans h4.symm)

lemma upper {V : Type u} [Fintype V] (G : SimpleGraph V) (d r : ℕ) (hd : Odd d)
    (hG : IsReg G d) (hk : 2 * 2 ^ r ≤ d + 1) :
    ∃ H : G.Subgraph, IsRegSub H (2 ^ r) ∧
      Fintype.card V ≤ 4 * d * 2 ^ r * H.verts.ncard := by
  classical
  obtain ⟨s, rfl⟩ := hd
  let a : G.edgeSet → V := fun e => (Quot.out e.1).1
  let b : G.edgeSet → V := fun e => (Quot.out e.1).2
  have hs : ∀ e : G.edgeSet, s(a e, b e) = e.1 := fun e => Quot.out_eq e.1
  have hadj : ∀ e : G.edgeSet, G.Adj (a e) (b e) := fun e => by
    rw [← SimpleGraph.mem_edgeSet, hs]
    exact e.2
  have hab : ∀ e, a e ≠ b e := fun e => (hadj e).ne
  have hr : ∀ v, dg a b univ v = 2 * s + 1 := fun v => by
    rw [← hG v, ← nbr_card a b hs hab]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨e, he⟩ => by simpa [he] using e.2, fun h => ⟨⟨s(v, w), h⟩, rfl⟩⟩
  obtain ⟨F, hF, hcard⟩ := upper_edges a b hab s r (by omega) hr
  let H : G.Subgraph :=
    { verts := {v | dg a b F v = 2 ^ r}
      Adj := fun v w => ∃ e ∈ F, e.1 = s(v, w)
      adj_sub := fun {v w} ⟨e, _, he⟩ => by simpa [he] using e.2
      edge_vert := fun {v w} ⟨e, he, h1⟩ => by
        refine (hF v).resolve_left fun h0 => ?_
        have h2 := dg_pos a b he (v := v) (by
          rw [← hs e, Sym2.eq_iff] at h1
          tauto)
        omega
      symm := ⟨fun v w ⟨e, he, h1⟩ => ⟨e, he, h1.trans Sym2.eq_swap⟩⟩ }
  refine ⟨H, fun v hv => ?_, ?_⟩
  · exact (nbr_card a b hs hab F v).trans hv
  · have h1 : H.verts.ncard = #{v | dg a b F v = 2 ^ r} := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [H]
    rw [h1]
    exact hcard

lemma small_degree (d k N : ℕ) (hd : Odd d) (hk : Even k) (hkd : d + 3 ≤ 2 * k)
    (hN : d ≤ 2 * N + 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsReg G d ∧
      Fintype.card V = 2 * N + (d + 2) * ((d ^ 2 - 1) / 2) ∧
      ∀ H : G.Subgraph, IsRegSub H k → 2 * N + H.verts.ncard ≤ Fintype.card V := by
  obtain ⟨s, rfl⟩ := hd
  have h1 : ((2 * s + 1) ^ 2 - 1) / 2 = 2 * (N * 0) + 2 * (s * (s + 1)) := by
    have h2 : (2 * s + 1) ^ 2 = 2 * (2 * (s * (s + 1))) + 1 := by ring
    omega
  rw [h1]
  exact lower s 1 0 k N s le_rfl hk (by omega) (by omega) (by omega)

lemma vanishes_iff (d r : ℕ) (hd : Odd d) : Vanishes (2 ^ r) d ↔ d + 3 ≤ 2 * 2 ^ r := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨m, hm⟩ := hd
    obtain ⟨V, _, _, G, hG, hM⟩ := h (4 * d * 2 ^ r + 1)
    obtain ⟨H, hH, h1⟩ := upper G d r ⟨m, hm⟩ hG (by omega)
    have h2 := hM H hH
    have h3 := Fintype.card_pos (α := V)
    rw [add_mul, one_mul] at h2
    have h4 : H.verts.ncard = 0 := by omega
    rw [h4, mul_zero] at h1
    omega
  · intro h M
    have hr : Even (2 ^ r) := Nat.even_pow.2 ⟨even_two, by rintro rfl; omega⟩
    obtain ⟨V, i, G, hG, h1, h2⟩ := small_degree d (2 ^ r)
      (d + M * ((d + 2) * ((d ^ 2 - 1) / 2))) hd hr h (by omega)
    have hpos : 0 < Fintype.card V := by
      obtain ⟨m, hm⟩ := hd
      omega
    refine ⟨V, i, Fintype.card_pos_iff.1 hpos, G, hG, fun H hH => ?_⟩
    have h3 := h2 H hH
    have h4 : H.verts.ncard ≤ (d + 2) * ((d ^ 2 - 1) / 2) := by omega
    have h5 := Nat.mul_le_mul_left M h4
    omega

theorem regular_cover (d : ℕ) (hd : Odd d) :
    (∀ r : ℕ, Vanishes (2 ^ r) d ↔ d + 3 ≤ 2 * 2 ^ r) ∧
    (∀ r : ℕ, 2 * 2 ^ r ≤ d + 1 → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), IsReg G d →
      ∃ H : G.Subgraph, IsRegSub H (2 ^ r) ∧
        Fintype.card V ≤ 4 * d * 2 ^ r * H.verts.ncard) ∧
    (∀ k N : ℕ, Even k → d + 3 ≤ 2 * k → d ≤ 2 * N + 1 →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsReg G d ∧
        Fintype.card V = 2 * N + (d + 2) * ((d ^ 2 - 1) / 2) ∧
        ∀ H : G.Subgraph, IsRegSub H k → 2 * N + H.verts.ncard ≤ Fintype.card V) ∧
    (∀ k N : ℕ, Even k → 0 < k → 2 * k ≤ d + 1 → k ≤ N + 1 →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsReg G d ∧
        Fintype.card V =
          2 * N * ((d + 2) * (d + 2 - 2 * k) + 1) + 2 * (d + 2) * (k * (k - 1)) ∧
        ∀ H : G.Subgraph, IsRegSub H k → 2 * N + H.verts.ncard ≤ Fintype.card V) := by
  refine ⟨fun r => vanishes_iff d r hd, fun r hr _ _ G hG => upper G d r hd hG hr,
    fun k N hk hkd hN => small_degree d k N hd hk hkd hN, fun k N hk hk0 hkd hN => ?_⟩
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨V, i, G, h1, h2, h3⟩ := lower j 0 (2 * m + 1 + 2 - 2 * (j + 1)) (j + 1) N m
    (by omega) hk (by omega) (by omega) (by omega)
  refine ⟨V, i, G, h1, ?_, h3⟩
  rw [h2, Nat.add_sub_cancel]
  ring

end Erdos182.RegularCover
