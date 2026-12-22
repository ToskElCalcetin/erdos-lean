import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

section

open Finset

namespace Erdos1017

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsCliquePartition (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ K ∈ P, G.IsClique K ∧ 2 ≤ #K) ∧ ∀ x y, G.Adj x y → ∃! K, K ∈ P ∧ x ∈ K ∧ y ∈ K

noncomputable def cp (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ P : Finset (Finset V), IsCliquePartition G P ∧ #P = m}

end Defs

noncomputable def maxCliquePartition (n k : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ cp G = m}

noncomputable def e (n u D : ℝ) : ℝ := n ^ 2 / 4 + n * u / 2 - u ^ 2 / 4 - u / 2 - D ^ 2 / 4

noncomputable def j (u D : ℝ) : ℝ := u ^ 2 / 18 - u / 3 - (D - 2 * u / 3) ^ 2 / 2

def Admissible (n u D : ℕ) : Prop := 100 * u ≤ n ∧ 100 * D ≤ n ∧ D ≡ n - u [MOD 2]

noncomputable def W (n k : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / 2 - k +
    sSup {x : ℝ | ∃ u D : ℕ, Admissible n u D ∧ x = j u D - max (e n u D - k) 0 / 3}

def KirkmanTripleSystems : Prop :=
  ∀ N : ℕ, N % 6 = 3 → ∃ 𝒞 : Fin ((N - 1) / 2) → Finset (Finset (Fin N)),
    (∀ i, ∀ T ∈ 𝒞 i, #T = 3) ∧
    (∀ i x, ∃! T, T ∈ 𝒞 i ∧ x ∈ T) ∧
    (∀ x y, x ≠ y → ∃! p : Fin ((N - 1) / 2) × Finset (Fin N), p.2 ∈ 𝒞 p.1 ∧ x ∈ p.2 ∧ y ∈ p.2)

section Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

structure IsPacking (G : SimpleGraph V) (𝒬 : Finset (Finset V)) : Prop where
  clique : ∀ K ∈ 𝒬, G.IsClique K
  two_le : ∀ K ∈ 𝒬, 2 ≤ #K
  inter : ∀ K ∈ 𝒬, ∀ K' ∈ 𝒬, K ≠ K' → #(K ∩ K') ≤ 1

def Used (𝒬 : Finset (Finset V)) (x y : V) : Prop := ∃ K ∈ 𝒬, x ∈ K ∧ y ∈ K

instance (𝒬 : Finset (Finset V)) (x y : V) : Decidable (Used 𝒬 x y) := by
  unfold Used; infer_instance

def mult (𝒬 : Finset (Finset V)) (v : V) : ℕ := #{K ∈ 𝒬 | v ∈ K}

def gain (𝒬 : Finset (Finset V)) : ℕ := ∑ K ∈ 𝒬, (#K - 1)

def sav (𝒬 : Finset (Finset V)) : ℕ := ∑ K ∈ 𝒬, ((#K).choose 2 - 1)

def dg (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) : ℕ := #{x ∈ X | G.Adj v x}

def ndg (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) : ℕ :=
  #{x ∈ X | ¬ G.Adj v x}

def pairs (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset (Finset V) :=
  {p ∈ X.powersetCard 2 | ∀ x ∈ p, ∀ y ∈ p, x ≠ y → G.Adj x y}

theorem Used.symm {𝒬 : Finset (Finset V)} {x y : V} (h : Used 𝒬 x y) : Used 𝒬 y x := by
  obtain ⟨K, h1, h2, h3⟩ := h
  exact ⟨K, h1, h3, h2⟩

theorem used_comm {𝒬 : Finset (Finset V)} {x y : V} : Used 𝒬 x y ↔ Used 𝒬 y x :=
  ⟨Used.symm, Used.symm⟩

variable {G : SimpleGraph V}

theorem IsPacking.empty : IsPacking G ∅ := ⟨by simp, by simp, by simp⟩

theorem IsPacking.subset {𝒬 𝒬' : Finset (Finset V)} (h : IsPacking G 𝒬) (hs : 𝒬' ⊆ 𝒬) :
    IsPacking G 𝒬' :=
  ⟨fun K hK => h.clique K (hs hK), fun K hK => h.two_le K (hs hK),
    fun K hK K' hK' => h.inter K (hs hK) K' (hs hK')⟩

theorem IsPacking.eq_of_mem {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) {K K' : Finset V}
    (hK : K ∈ 𝒬) (hK' : K' ∈ 𝒬) {x y : V} (hxy : x ≠ y) (hx : x ∈ K) (hy : y ∈ K)
    (hx' : x ∈ K') (hy' : y ∈ K') : K = K' := by
  by_contra hne
  have h1 := h.inter K hK K' hK' hne
  have h2 : ({x, y} : Finset V) ⊆ K ∩ K' := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have := card_le_card h2
  rw [card_pair hxy] at this
  omega

theorem card_inter_le_one_iff {K K' : Finset V} :
    #(K ∩ K') ≤ 1 ↔ ∀ x ∈ K, ∀ y ∈ K, x ∈ K' → y ∈ K' → x = y := by
  rw [card_le_one]
  simp only [mem_inter]
  constructor
  · intro h x hx y hy hx' hy'
    exact h x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  · intro h x hx y hy
    exact h x hx.1 y hy.1 hx.2 hy.2

theorem IsPacking.adj_of_used {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) {x y : V}
    (hu : Used 𝒬 x y) (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨K, hK, hx, hy⟩ := hu
  exact h.clique K hK hx hy hxy

theorem notMem_of_not_used {𝒬 : Finset (Finset V)} {K : Finset V} (h2 : 2 ≤ #K)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Used 𝒬 x y) : K ∉ 𝒬 := by
  intro hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
  exact hK x hx y hy hxy ⟨K, hmem, hx, hy⟩

theorem IsPacking.insert {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) {K : Finset V}
    (hc : G.IsClique K) (h2 : 2 ≤ #K) (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Used 𝒬 x y) :
    IsPacking G (insert K 𝒬) := by
  have key : ∀ K' ∈ 𝒬, #(K ∩ K') ≤ 1 := by
    intro K' hK'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hK x hx y hy hxy ⟨K', hK', hx', hy'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    rcases mem_insert.1 hL with rfl | hL
    exacts [hc, h.clique L hL]
  · intro L hL
    rcases mem_insert.1 hL with rfl | hL
    exacts [h2, h.two_le L hL]
  · intro L hL L' hL' hne
    rcases mem_insert.1 hL with h1 | h1 <;> rcases mem_insert.1 hL' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact key L' h2
    · rw [h2, inter_comm]; exact key L h1
    · exact h.inter L h1 L' h2 hne

theorem used_insert {𝒬 : Finset (Finset V)} {K : Finset V} {x y : V} :
    Used (insert K 𝒬) x y ↔ (x ∈ K ∧ y ∈ K) ∨ Used 𝒬 x y := by
  simp [Used]

theorem used_union {𝒬 𝒬' : Finset (Finset V)} {x y : V} :
    Used (𝒬 ∪ 𝒬') x y ↔ Used 𝒬 x y ∨ Used 𝒬' x y := by
  simp [Used, or_and_right, exists_or]

theorem IsPacking.union {𝒬 𝒬' : Finset (Finset V)} (h : IsPacking G 𝒬) (h' : IsPacking G 𝒬')
    (hd : ∀ x y, x ≠ y → Used 𝒬 x y → ¬ Used 𝒬' x y) :
    IsPacking G (𝒬 ∪ 𝒬') ∧ Disjoint 𝒬 𝒬' := by
  have key : ∀ K ∈ 𝒬, ∀ K' ∈ 𝒬', #(K ∩ K') ≤ 1 := by
    intro K hK K' hK'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hd x y hxy ⟨K, hK, hx, hy⟩ ⟨K', hK', hx', hy'⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro L hL
    rcases mem_union.1 hL with hL | hL
    exacts [h.clique L hL, h'.clique L hL]
  · intro L hL
    rcases mem_union.1 hL with hL | hL
    exacts [h.two_le L hL, h'.two_le L hL]
  · intro L hL L' hL' hne
    rcases mem_union.1 hL with hL | hL <;> rcases mem_union.1 hL' with hL' | hL'
    · exact h.inter L hL L' hL' hne
    · exact key L hL L' hL'
    · rw [inter_comm]; exact key L' hL' L hL
    · exact h'.inter L hL L' hL' hne
  · rw [disjoint_left]
    intro K hK hK'
    have h1 := key K hK K hK'
    have h2 := h.two_le K hK
    rw [inter_self] at h1
    omega

theorem mult_insert {𝒬 : Finset (Finset V)} {K : Finset V} (hK : K ∉ 𝒬) (v : V) :
    mult (insert K 𝒬) v = mult 𝒬 v + if v ∈ K then 1 else 0 := by
  unfold mult
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hK])]
  · rfl

theorem mult_union {𝒬 𝒬' : Finset (Finset V)} (hd : Disjoint 𝒬 𝒬') (v : V) :
    mult (𝒬 ∪ 𝒬') v = mult 𝒬 v + mult 𝒬' v := by
  unfold mult
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

theorem gain_union {𝒬 𝒬' : Finset (Finset V)} (hd : Disjoint 𝒬 𝒬') :
    gain (𝒬 ∪ 𝒬') = gain 𝒬 + gain 𝒬' := sum_union hd

theorem sav_union {𝒬 𝒬' : Finset (Finset V)} (hd : Disjoint 𝒬 𝒬') :
    sav (𝒬 ∪ 𝒬') = sav 𝒬 + sav 𝒬' := sum_union hd

theorem gain_insert {𝒬 : Finset (Finset V)} {K : Finset V} (hK : K ∉ 𝒬) :
    gain (insert K 𝒬) = gain 𝒬 + (#K - 1) := by
  unfold gain; rw [sum_insert hK, add_comm]

theorem sav_insert {𝒬 : Finset (Finset V)} {K : Finset V} (hK : K ∉ 𝒬) :
    sav (insert K 𝒬) = sav 𝒬 + ((#K).choose 2 - 1) := by
  unfold sav; rw [sum_insert hK, add_comm]

theorem sum_mult (𝒬 : Finset (Finset V)) : ∑ v, mult 𝒬 v = ∑ K ∈ 𝒬, #K := by
  simp only [mult, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  simp

variable [DecidableRel G.Adj]

theorem dg_add_ndg (X : Finset V) (v : V) : dg G X v + ndg G X v = #X := by
  unfold dg ndg
  exact card_filter_add_card_filter_not _

theorem mem_pairs {X p : Finset V} :
    p ∈ pairs G X ↔ p ⊆ X ∧ #p = 2 ∧ G.IsClique p := by
  simp only [pairs, mem_filter, mem_powersetCard, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x hx y hy hxy
    exact h x hx y hy hxy
  · intro h x hx y hy hxy
    exact h hx hy hxy

theorem pair_mem_pairs {X : Finset V} {x y : V} :
    {x, y} ∈ pairs G X ↔ x ∈ X ∧ y ∈ X ∧ G.Adj x y := by
  rw [mem_pairs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hxy : x ≠ y := by
      rintro rfl
      simp at h2
    exact ⟨h1 (by simp), h1 (by simp), h3 (by simp) (by simp) hxy⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨by intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption,
      card_pair h.ne, ?_⟩
    simp [SimpleGraph.isClique_iff, h, h.symm]

theorem exists_of_mem_pairs {X p : Finset V} (hp : p ∈ pairs G X) :
    ∃ x y, p = {x, y} ∧ x ∈ X ∧ y ∈ X ∧ G.Adj x y := by
  obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
  exact ⟨x, y, rfl, pair_mem_pairs.1 hp⟩

theorem mult_pairs {X : Finset V} {v : V} (hv : v ∈ X) : mult (pairs G X) v = dg G X v := by
  unfold mult dg
  symm
  refine card_bij (fun y _ => {v, y}) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter] at hy
    simp [pair_mem_pairs, hv, hy]
  · intro y hy z hz h
    simp only [mem_filter] at hy hz
    have : y ∈ ({v, z} : Finset V) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1
    · exact absurd h1.symm hy.2.ne
    · exact h1
  · intro p hp
    simp only [mem_filter] at hp
    obtain ⟨x, y, rfl, hx, hy, h⟩ := exists_of_mem_pairs hp.1
    have := hp.2
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨y, by simp [hy, h], rfl⟩
    · exact ⟨x, by simp [hx, h.symm], pair_comm _ _⟩

theorem mult_pairs_of_notMem {X : Finset V} {v : V} (hv : v ∉ X) : mult (pairs G X) v = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp hvp
  exact hv ((mem_pairs.1 hp).1 hvp)

theorem two_mul_card_pairs (X : Finset V) : 2 * #(pairs G X) = ∑ x ∈ X, dg G X x := by
  have h := sum_mult (pairs G X)
  have h1 : ∑ K ∈ pairs G X, #K = 2 * #(pairs G X) := by
    rw [sum_congr rfl fun K hK => (mem_pairs.1 hK).2.1]
    simp [mul_comm]
  rw [← h1, ← h, ← sum_subset (subset_univ X)]
  · exact sum_congr rfl fun x hx => mult_pairs hx
  · intro x _ hx
    exact mult_pairs_of_notMem hx

theorem card_edgeFinset_eq : #G.edgeFinset = #(pairs G univ) := by
  have h1 := two_mul_card_pairs (G := G) univ
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : ∀ x, G.degree x = dg G univ x := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold dg
    congr 1
    ext y
    simp
  simp only [h3] at h2
  omega

theorem isPacking_pairs (X : Finset V) : IsPacking G (pairs G X) := by
  refine ⟨fun K hK => (mem_pairs.1 hK).2.2, fun K hK => (mem_pairs.1 hK).2.1.ge, ?_⟩
  intro K hK K' hK' hne
  by_contra h
  have h1 := (mem_pairs.1 hK).2.1
  have h2 := (mem_pairs.1 hK').2.1
  have h3 : K ∩ K' = K := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h4 : K ∩ K' = K' := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (h3.symm.trans h4)

theorem used_pairs {X : Finset V} {x y : V} (hxy : x ≠ y) :
    Used (pairs G X) x y ↔ x ∈ X ∧ y ∈ X ∧ G.Adj x y := by
  constructor
  · rintro ⟨K, hK, hx, hy⟩
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hK
    exact ⟨h1 hx, h1 hy, h3 hx hy hxy⟩
  · intro h
    exact ⟨{x, y}, pair_mem_pairs.2 h, by simp, by simp⟩

theorem card_pairs_of_clique {K : Finset V} (h : G.IsClique K) : #(pairs G K) = (#K).choose 2 := by
  rw [← card_powersetCard, pairs, filter_true_of_mem]
  intro p hp x hx y hy hxy
  exact h ((mem_powersetCard.1 hp).1 hx) ((mem_powersetCard.1 hp).1 hy) hxy

theorem cp_le_of_partition {P : Finset (Finset V)} (h : IsCliquePartition G P) : cp G ≤ #P :=
  Nat.sInf_le ⟨P, h, rfl⟩

theorem IsPacking.card_used_pairs {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) (X : Finset V)
    (hX : ∀ K ∈ 𝒬, K ⊆ X) :
    #{p ∈ pairs G X | ∃ K ∈ 𝒬, p ⊆ K} = ∑ K ∈ 𝒬, (#K).choose 2 := by
  have h1 : {p ∈ pairs G X | ∃ K ∈ 𝒬, p ⊆ K} = 𝒬.biUnion fun K => pairs G K := by
    ext p
    simp only [mem_filter, mem_biUnion, mem_pairs]
    constructor
    · rintro ⟨⟨_, h2, h3⟩, K, hK, h4⟩
      exact ⟨K, hK, h4, h2, h3⟩
    · rintro ⟨K, hK, h4, h2, h3⟩
      exact ⟨⟨h4.trans (hX K hK), h2, h3⟩, K, hK, h4⟩
  rw [h1, card_biUnion]
  · exact sum_congr rfl fun K hK => card_pairs_of_clique (h.clique K hK)
  · intro K hK K' hK' hne
    change Disjoint (pairs G K) (pairs G K')
    rw [disjoint_left]
    intro p hp hp'
    have h2 := card_le_card (subset_inter (mem_pairs.1 hp).1 (mem_pairs.1 hp').1)
    have h3 := h.inter K hK K' hK' hne
    have h4 := (mem_pairs.1 hp).2.1
    omega

theorem cp_add_sav_le {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) :
    cp G + sav 𝒬 ≤ #G.edgeFinset := by
  classical
  set R := {p ∈ pairs G univ | ¬ ∃ K ∈ 𝒬, p ⊆ K} with hR
  have hd : Disjoint 𝒬 R := by
    rw [disjoint_left]
    intro K hK hK'
    exact (mem_filter.1 hK').2 ⟨K, hK, Subset.rfl⟩
  have hP : IsCliquePartition G (𝒬 ∪ R) := by
    constructor
    · intro K hK
      rcases mem_union.1 hK with hK | hK
      · exact ⟨h.clique K hK, h.two_le K hK⟩
      · have := mem_pairs.1 (mem_filter.1 hK).1
        exact ⟨this.2.2, this.2.1.ge⟩
    · intro x y hxy
      by_cases hu : Used 𝒬 x y
      · obtain ⟨K, hK, hx, hy⟩ := hu
        refine ⟨K, ⟨mem_union_left _ hK, hx, hy⟩, ?_⟩
        rintro K' ⟨hK', hx', hy'⟩
        rcases mem_union.1 hK' with hK' | hK'
        · exact h.eq_of_mem hK' hK hxy.ne hx' hy' hx hy
        · exfalso
          have h1 := mem_filter.1 hK'
          have h2 : K' = {x, y} := by
            symm
            apply eq_of_subset_of_card_le
            · intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
            · rw [(mem_pairs.1 h1.1).2.1, card_pair hxy.ne]
          refine h1.2 ⟨K, hK, ?_⟩
          rw [h2]
          intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
      · refine ⟨{x, y}, ⟨mem_union_right _ ?_, by simp, by simp⟩, ?_⟩
        · refine mem_filter.2 ⟨pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, hxy⟩, ?_⟩
          rintro ⟨K, hK, h1⟩
          exact hu ⟨K, hK, h1 (by simp), h1 (by simp)⟩
        · rintro K' ⟨hK', hx', hy'⟩
          rcases mem_union.1 hK' with hK' | hK'
          · exact absurd ⟨K', hK', hx', hy'⟩ hu
          · symm
            apply eq_of_subset_of_card_le
            · intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
            · rw [(mem_pairs.1 (mem_filter.1 hK').1).2.1, card_pair hxy.ne]
  have h1 := cp_le_of_partition hP
  rw [card_union_of_disjoint hd] at h1
  have h2 := h.card_used_pairs univ (fun K _ => subset_univ K)
  have h3 := card_filter_add_card_filter_not (s := pairs G univ) (fun p => ∃ K ∈ 𝒬, p ⊆ K)
  rw [← hR, h2] at h3
  have h4 : ∑ K ∈ 𝒬, (#K).choose 2 = sav 𝒬 + #𝒬 := by
    unfold sav
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun K hK => ?_
    have := Nat.choose_le_choose 2 (h.two_le K hK)
    simp at this
    omega
  rw [card_edgeFinset_eq]
  omega

theorem cp_le_card : cp G ≤ #G.edgeFinset := by
  have := cp_add_sav_le (G := G) IsPacking.empty
  simpa [sav] using this

theorem exists_partition (G : SimpleGraph V) : ∃ P, IsCliquePartition G P ∧ #P = cp G := by
  classical
  have : {m | ∃ P : Finset (Finset V), IsCliquePartition G P ∧ #P = m}.Nonempty := by
    refine ⟨_, pairs G univ, ⟨?_, ?_⟩, rfl⟩
    · intro K hK
      have := mem_pairs.1 hK
      exact ⟨this.2.2, this.2.1.ge⟩
    · intro x y hxy
      refine ⟨{x, y}, ⟨pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, hxy⟩, by simp, by simp⟩, ?_⟩
      rintro K' ⟨hK', hx', hy'⟩
      symm
      apply eq_of_subset_of_card_le
      · intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
      · rw [(mem_pairs.1 hK').2.1, card_pair hxy.ne]
  exact Nat.sInf_mem this

theorem sum_weight_le_cp (w : V → V → ℝ)
    (hw : ∀ K : Finset V, G.IsClique K → 2 ≤ #K → ∑ x ∈ K, ∑ y ∈ K, (if x = y then 0 else w x y) ≤ 2) :
    ∑ x, ∑ y, (if G.Adj x y then w x y else 0) ≤ 2 * cp G := by
  classical
  obtain ⟨P, hP, hc⟩ := exists_partition G
  have key : ∀ x y, (if G.Adj x y then w x y else 0) =
      ∑ K ∈ P, if x ∈ K ∧ y ∈ K then (if x = y then 0 else w x y) else 0 := by
    intro x y
    by_cases hxy : G.Adj x y
    · obtain ⟨K, ⟨hK, hx, hy⟩, hu⟩ := hP.2 x y hxy
      rw [ite_eq_left hxy, sum_eq_single K]
      · simp [hx, hy, hxy.ne]
      · intro K' hK' hne
        rw [ite_eq_right]
        intro h
        exact hne (hu K' ⟨hK', h⟩)
      · intro h; exact absurd hK h
    · rw [ite_eq_right hxy]
      symm
      apply sum_eq_zero
      intro K hK
      split_ifs with h1 h2
      · rfl
      · exact absurd ((hP.1 K hK).1 h1.1 h1.2 h2) hxy
      · rfl
  simp only [key]
  have h1 : ∑ x, ∑ y, ∑ K ∈ P, (if x ∈ K ∧ y ∈ K then (if x = y then 0 else w x y) else 0) =
      ∑ K ∈ P, ∑ x ∈ K, ∑ y ∈ K, (if x = y then 0 else w x y) := by
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [← sum_subset (subset_univ K)]
    · refine sum_congr rfl fun x hx => ?_
      rw [← sum_subset (subset_univ K)]
      · exact sum_congr rfl fun y hy => by simp [hx, hy]
      · intro y _ hy; simp [hy]
    · intro x _ hx; simp [hx]
  rw [h1, ← hc]
  calc _ ≤ ∑ K ∈ P, (2 : ℝ) := sum_le_sum fun K hK => hw K (hP.1 K hK).1 (hP.1 K hK).2
    _ = _ := by simp [mul_comm]

end Packing

end Erdos1017

end

section

open Finset

namespace Erdos1017

noncomputable def density {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)

def commonNbhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Finset (Fin n) :=
  univ.filter (fun w => ∀ x ∈ S, G.Adj x w)

def IsCHTypical {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (h : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ h →
    |((commonNbhd G S).card : ℝ) - density G ^ S.card * n| ≤
      S.card * c * (density G ^ S.card * n)

def cover {V : Type*} [DecidableEq V] (M : Finset (Finset V)) (e : Finset V) : ℕ :=
  (M.filter (fun t => e ⊆ t)).card

def KeevashTriangleDecomposition : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      (∀ v, Even (G.degree v)) → 3 ∣ G.edgeFinset.card →
      IsCHTypical G c 2 →
      (n : ℝ) ^ (-(1 / 10 ^ 7 : ℝ)) < density G →
      c ≤ c₀ * density G ^ (10 ^ 6) →
      ∃ D : Finset (Finset (Fin n)), (∀ T ∈ D, T ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0

end Erdos1017

end

section

open Finset

namespace Erdos1017

section W

theorem W_set_finite (n k : ℕ) :
    {x : ℝ | ∃ u D : ℕ, Admissible n u D ∧ x = j u D - max (e n u D - k) 0 / 3}.Finite := by
  refine ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image
    fun p : ℕ × ℕ => j p.1 p.2 - max (e n p.1 p.2 - k) 0 / 3).finite_toSet.subset ?_
  rintro x ⟨u, D, ⟨h1, h2, -⟩, rfl⟩
  simp only [coe_image, Set.mem_image, mem_coe, mem_product, mem_range, Prod.exists]
  exact ⟨u, D, ⟨by omega, by omega⟩, rfl⟩

theorem le_W {n k u D : ℕ} (h : Admissible n u D) :
    (n : ℝ) ^ 2 / 2 - k + (j u D - max (e n u D - k) 0 / 3) ≤ W n k := by
  unfold W
  gcongr
  exact le_csSup (W_set_finite n k).bddAbove ⟨u, D, h, rfl⟩

theorem admissible_zero {n : ℕ} (hn : 100 ≤ n) : Admissible n 0 (n % 2) := by
  refine ⟨by omega, by omega, ?_⟩
  simp [Nat.ModEq]

theorem W_ge {n k : ℕ} (hn : 100 ≤ n) (hk : (n : ℝ) ^ 2 / 4 ≤ k) :
    (n : ℝ) ^ 2 / 2 - k - 1 / 2 ≤ W n k := by
  refine le_trans ?_ (le_W (k := k) (admissible_zero hn))
  have h1 : ((n % 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases n % 2 <;> norm_num
  have h2 : max (e n (0 : ℕ) (n % 2 : ℕ) - k) 0 = 0 := by
    apply max_eq_right
    unfold e
    push_cast
    nlinarith [sq_nonneg ((n % 2 : ℕ) : ℝ)]
  rw [h2]
  unfold j
  push_cast at *
  nlinarith

theorem exists_W_eq {n : ℕ} (hn : 100 ≤ n) (k : ℕ) : ∃ u D : ℕ, Admissible n u D ∧
    W n k = (n : ℝ) ^ 2 / 2 - k + (j u D - max (e n u D - k) 0 / 3) := by
  have h : {x : ℝ | ∃ u D : ℕ, Admissible n u D ∧ x = j u D - max (e n u D - k) 0 / 3}.Nonempty :=
    ⟨_, 0, n % 2, admissible_zero hn, rfl⟩
  obtain ⟨u, D, h1, h2⟩ := h.csSup_mem (W_set_finite n k)
  exact ⟨u, D, h1, by unfold W; rw [h2]⟩

end W

section Setup

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Prop where
  disjAB : Disjoint A B
  disjAS : Disjoint A S
  disjBS : Disjoint B S
  cover : A ∪ B ∪ S = univ
  le : #B ≤ #A
  small : 100000 * (#S + (#A - #B)) ≤ Fintype.card V
  nearA : ∀ x ∈ A, 100 * dg G A x ≤ Fintype.card V ∧ 100 * ndg G B x ≤ Fintype.card V
  nearB : ∀ y ∈ B, 100 * dg G B y ≤ Fintype.card V ∧ 100 * ndg G A y ≤ Fintype.card V
  few : 1000000 * (#(pairs G A) + #(pairs G B)) ≤ Fintype.card V ^ 2
  few' : 1000000 * ∑ x ∈ A, ndg G B x ≤ Fintype.card V ^ 2
  alt : ∀ v ∈ S,
    (12 * (#S + (#A - #B)) ≤ ndg G A v ∧ 12 * (#S + (#A - #B)) ≤ ndg G B v) ∨
    (Fintype.card V ≤ 100 * (dg G A v + #S) ∧ Fintype.card V ≤ 100 * (dg G B v + #S))

end Setup

noncomputable def defect {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] : ℝ :=
  (∑ v, ((Fintype.card U : ℝ) - 1 - H.degree v)) / 2

end Erdos1017

end

section

open Finset

namespace Erdos1017

namespace Inferior

def rp : Fin 4 → Fin 4 → Bool :=
  ![![true, true, true, true], ![true, false, true, true], ![true, true, false, true],
    ![true, true, true, false]]

def r0 : Fin 4 → Fin 4 → Bool :=
  ![![true, true, true, true], ![true, false, true, true], ![true, true, false, false],
    ![true, true, false, false]]

def rm : Fin 4 → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, true, true], ![false, true, false, false],
    ![false, true, false, false]]

noncomputable def wt : Fin 4 → Fin 4 → ℝ :=
  ![![-1 / 3, 2 / 3, -2 / 3, -2 / 3], ![2 / 3, 0, 1, 1], ![-2 / 3, 1, -1, -1],
    ![-2 / 3, 1, -1, -1]]

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

def gr (l : V → Fin 4) (r : Fin 4 → Fin 4 → Bool) (hr : ∀ a b, r a b = r b a) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ r (l x) (l y) = true
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [hr]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem rp_symm : ∀ a b, rp a b = rp b a := by decide

theorem r0_symm : ∀ a b, r0 a b = r0 b a := by decide

theorem rm_symm : ∀ a b, rm a b = rm b a := by decide

theorem r0_le_rp : ∀ a b, r0 a b = true → rp a b = true := by decide

theorem rm_le_r0 : ∀ a b, rm a b = true → r0 a b = true := by decide

theorem sum_four {M : Type*} [AddCommMonoid M] (h : Fin 4 → M) :
    ∑ a, h a = h 0 + h 1 + h 2 + h 3 := by
  have h1 : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h1, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    add_assoc, add_assoc]

theorem sum_fiber (K : Finset V) (l : V → Fin 4) (h : Fin 4 → ℝ) :
    ∑ x ∈ K, h (l x) = ∑ a, (#{x ∈ K | l x = a} : ℝ) * h a := by
  have h1 : ∀ x ∈ K, h (l x) = ∑ a, if l x = a then h a else 0 := by
    intro x _
    simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem sum_offdiag (K : Finset V) (l : V → Fin 4) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ x ∈ K, ∑ y ∈ K, (if x = y then 0 else g (l x) (l y)) =
      ∑ a, (#{x ∈ K | l x = a} : ℝ) * ((∑ b, (#{x ∈ K | l x = b} : ℝ) * g a b) - g a a) := by
  rw [← sum_fiber K l (fun a => (∑ b, (#{x ∈ K | l x = b} : ℝ) * g a b) - g a a)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_fiber K l (g (l x))]
  have h1 : ∀ y ∈ K, (if x = y then 0 else g (l x) (l y)) =
      g (l x) (l y) - if x = y then g (l x) (l y) else 0 := by
    intro y _
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_sub_distrib, sum_ite_eq K x, ite_eq_left hx]

theorem weight_clique (l : V → Fin 4) (G : SimpleGraph V) (hG : G ≤ gr l rp rp_symm)
    (K : Finset V) (hK : G.IsClique K) :
    ∑ x ∈ K, ∑ y ∈ K, (if x = y then 0 else wt (l x) (l y)) ≤ 2 := by
  have h1 : ∀ a, rp a a = false → #{x ∈ K | l x = a} ≤ 1 := by
    intro a ha
    rw [card_le_one]
    intro x hx y hy
    rw [mem_filter] at hx hy
    by_contra hxy
    have h2 := (hG (hK hx.1 hy.1 hxy)).2
    rw [hx.2, hy.2, ha] at h2
    exact Bool.false_ne_true h2
  rw [sum_offdiag]
  have a1 := h1 1 rfl
  have a2 := h1 2 rfl
  have a3 := h1 3 rfl
  simp only [sum_four]
  generalize #{x ∈ K | l x = 0} = t at *
  generalize #{x ∈ K | l x = 1} = p at *
  generalize #{x ∈ K | l x = 2} = q at *
  generalize #{x ∈ K | l x = 3} = s at *
  have b1 : (0 : ℝ) ≤ ((t : ℝ) - 2) * ((t : ℝ) - 3) := by
    rcases Nat.lt_or_ge t 3 with h | h
    · interval_cases t <;> norm_num
    · have : (3 : ℝ) ≤ t := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have b2 : (0 : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ t := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have b3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  simp only [wt, Matrix.cons_val]
  interval_cases p <;> interval_cases q <;> interval_cases s <;> push_cast <;> nlinarith

theorem two_ncard (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeSet.ncard : ℝ) = ∑ x, ∑ y, if G.Adj x y then (1 : ℝ) else 0 := by
  have h1 := two_mul_card_pairs (G := G) univ
  rw [← card_edgeFinset_eq] at h1
  have h2 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h2]
  have h3 : (2 * #G.edgeFinset : ℝ) = ((2 * #G.edgeFinset : ℕ) : ℝ) := by push_cast; ring
  rw [h3, h1]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  unfold dg
  rw [card_filter]
  push_cast
  rfl

theorem sum_gr (l : V → Fin 4) (r : Fin 4 → Fin 4 → Bool) (hr : ∀ a b, r a b = r b a)
    [DecidableRel (gr l r hr).Adj] (g : Fin 4 → Fin 4 → ℝ) :
    ∑ x, ∑ y, (if (gr l r hr).Adj x y then g (l x) (l y) else 0) =
      ∑ a, (#{x | l x = a} : ℝ) *
        ((∑ b, (#{x | l x = b} : ℝ) * (if r a b = true then g a b else 0)) -
          if r a a = true then g a a else 0) := by
  rw [← sum_offdiag univ l fun a b => if r a b = true then g a b else 0]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · simp [gr, h]
  · by_cases h' : r (l x) (l y) = true
    · rw [ite_eq_left (show (gr l r hr).Adj x y from ⟨h, h'⟩), ite_eq_right h, ite_eq_left h']
    · rw [ite_eq_right (fun h2 : (gr l r hr).Adj x y => h' h2.2), ite_eq_right h, ite_eq_right h']

theorem exists_between (H₁ H₂ : SimpleGraph V) (h : H₁ ≤ H₂) {k : ℕ}
    (h1 : H₁.edgeSet.ncard ≤ k) (h2 : k ≤ H₂.edgeSet.ncard) :
    ∃ G : SimpleGraph V, H₁ ≤ G ∧ G ≤ H₂ ∧ G.edgeSet.ncard = k := by
  obtain ⟨X, hX1, hX2, hX3⟩ :=
    Set.exists_subsuperset_card_eq (SimpleGraph.edgeSet_mono h) h1 h2
  have h3 : (SimpleGraph.fromEdgeSet X).edgeSet = X := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, SimpleGraph.not_isDiag_of_mem_edgeSet H₂ (hX2 hz)⟩⟩
  refine ⟨SimpleGraph.fromEdgeSet X, ?_, ?_, by rw [h3, hX3]⟩
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, h3]; exact hX1
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, h3]; exact hX2

theorem exists_label {n : ℕ} (N : Fin 4 → ℕ) (hN : ∑ a, N a = n) :
    ∃ l : Fin n → Fin 4, ∀ a, #{x | l x = a} = N a := by
  have h1 : Fintype.card (Fin n) = Fintype.card (Σ a : Fin 4, Fin (N a)) := by
    simp [Fintype.card_sigma, hN]
  let E := Fintype.equivOfCardEq h1
  refine ⟨fun x => (E x).1, fun a => ?_⟩
  rw [card_filter, E.sum_comp fun p : (Σ a : Fin 4, Fin (N a)) => if p.1 = a then 1 else 0,
    Fintype.sum_sigma, sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end General

theorem case_ge {n : ℕ} (l : Fin n → Fin 4) (G : SimpleGraph (Fin n)) {k : ℕ}
    (h1 : gr l r0 r0_symm ≤ G) (h2 : G ≤ gr l rp rp_symm) (hk : G.edgeSet.ncard = k)
    {u a p q : ℝ} (hu : (#{x | l x = 0} : ℝ) = u) (ha : (#{x | l x = 1} : ℝ) = a)
    (hp : (#{x | l x = 2} : ℝ) = p) (hq : (#{x | l x = 3} : ℝ) = q) :
    a * (p + q) * 2 + a * u * (5 / 3) + (p + q) * u * (1 / 3) + u * (u - 1) / 3 - k ≤ cp G := by
  classical
  have h3 := sum_weight_le_cp (G := G) (fun x y => wt (l x) (l y))
    fun K hK _ => weight_clique l G h2 K hK
  have h4 := two_ncard G
  have h5 := sum_gr l r0 r0_symm fun a b => wt a b + 1
  have h6 : ∑ x, ∑ y, (if G.Adj x y then wt (l x) (l y) else 0) =
      (∑ x, ∑ y, (if (gr l r0 r0_symm).Adj x y then wt (l x) (l y) + 1 else 0)) -
        ∑ x, ∑ y, if G.Adj x y then (1 : ℝ) else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases c1 : (gr l r0 r0_symm).Adj x y
    · rw [ite_eq_left c1, ite_eq_left (h1 c1), ite_eq_left (h1 c1)]; ring
    · by_cases c2 : G.Adj x y
      · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left c2]
        have c3 := h2 c2
        have c4 : ¬ r0 (l x) (l y) = true := fun h => c1 ⟨c3.1, h⟩
        have c5 : ∀ a b, rp a b = true → ¬ r0 a b = true → wt a b = -1 := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [rp, r0, wt]
        rw [c5 _ _ c3.2 c4]; ring
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c2]; ring
  rw [h6, h5, ← h4, hk] at h3
  simp only [sum_four, hu, ha, hp, hq, wt, r0, Matrix.cons_val] at h3
  norm_num at h3
  linarith

theorem case_lt {n : ℕ} (l : Fin n → Fin 4) (G : SimpleGraph (Fin n)) {k : ℕ}
    (h1 : gr l rm rm_symm ≤ G) (h2 : G ≤ gr l r0 r0_symm) (hk : G.edgeSet.ncard = k)
    {u a p q : ℝ} (hu : (#{x | l x = 0} : ℝ) = u) (ha : (#{x | l x = 1} : ℝ) = a)
    (hp : (#{x | l x = 2} : ℝ) = p) (hq : (#{x | l x = 3} : ℝ) = q) :
    a * (p + q) * (5 / 3) + a * u * (4 / 3) + u * (u - 1) / 6 - 2 / 3 * k ≤ cp G := by
  classical
  have h2' : G ≤ gr l rp rp_symm := fun x y h => ⟨(h2 h).1, r0_le_rp _ _ (h2 h).2⟩
  have h3 := sum_weight_le_cp (G := G) (fun x y => wt (l x) (l y))
    fun K hK _ => weight_clique l G h2' K hK
  have h4 := two_ncard G
  have h5 := sum_gr l r0 r0_symm fun a b => wt a b + 2 / 3
  have h6 : ∑ x, ∑ y, (if G.Adj x y then wt (l x) (l y) else 0) =
      (∑ x, ∑ y, (if (gr l r0 r0_symm).Adj x y then wt (l x) (l y) + 2 / 3 else 0)) -
        2 / 3 * ∑ x, ∑ y, if G.Adj x y then (1 : ℝ) else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases c1 : G.Adj x y
    · rw [ite_eq_left c1, ite_eq_left (h2 c1), ite_eq_left c1]; ring
    · by_cases c2 : (gr l r0 r0_symm).Adj x y
      · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c1]
        have c4 : ¬ rm (l x) (l y) = true := fun h => c1 (h1 ⟨c2.1, h⟩)
        have c5 : ∀ a b, r0 a b = true → ¬ rm a b = true → wt a b = -(2 / 3) := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [rm, r0, wt] <;> norm_num
        rw [c5 _ _ c2.2 c4]; ring
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c1]; ring
  rw [h6, h5, ← h4, hk] at h3
  simp only [sum_four, hu, ha, hp, hq, wt, r0, Matrix.cons_val] at h3
  norm_num at h3
  linarith

theorem ncard_gr {n : ℕ} (l : Fin n → Fin 4) (r : Fin 4 → Fin 4 → Bool)
    (hr : ∀ a b, r a b = r b a) :
    2 * ((gr l r hr).edgeSet.ncard : ℝ) = ∑ a, (#{x | l x = a} : ℝ) *
        ((∑ b, (#{x | l x = b} : ℝ) * (if r a b = true then 1 else 0)) -
          if r a a = true then 1 else 0) := by
  classical
  rw [two_ncard, ← sum_gr l r hr fun _ _ => 1]

theorem ncard_r0 {n : ℕ} (l : Fin n → Fin 4)
    {u a p q : ℝ} (hu : (#{x | l x = 0} : ℝ) = u) (ha : (#{x | l x = 1} : ℝ) = a)
    (hp : (#{x | l x = 2} : ℝ) = p) (hq : (#{x | l x = 3} : ℝ) = q) :
    ((gr l r0 r0_symm).edgeSet.ncard : ℝ) =
      a * (p + q) + a * u + (p + q) * u + u * (u - 1) / 2 := by
  have h := ncard_gr l r0 r0_symm
  generalize (gr l r0 r0_symm).edgeSet.ncard = m at h ⊢
  simp only [sum_four, hu, ha, hp, hq, r0, Matrix.cons_val] at h
  norm_num at h
  linarith

theorem ncard_rp {n : ℕ} (l : Fin n → Fin 4)
    {u a p q : ℝ} (hu : (#{x | l x = 0} : ℝ) = u) (ha : (#{x | l x = 1} : ℝ) = a)
    (hp : (#{x | l x = 2} : ℝ) = p) (hq : (#{x | l x = 3} : ℝ) = q) :
    ((gr l rp rp_symm).edgeSet.ncard : ℝ) =
      a * (p + q) + a * u + (p + q) * u + u * (u - 1) / 2 + p * q := by
  have h := ncard_gr l rp rp_symm
  generalize (gr l rp rp_symm).edgeSet.ncard = m at h ⊢
  simp only [sum_four, hu, ha, hp, hq, rp, Matrix.cons_val] at h
  norm_num at h
  linarith

theorem ncard_rm {n : ℕ} (l : Fin n → Fin 4)
    {u a p q : ℝ} (hu : (#{x | l x = 0} : ℝ) = u) (ha : (#{x | l x = 1} : ℝ) = a)
    (hp : (#{x | l x = 2} : ℝ) = p) (hq : (#{x | l x = 3} : ℝ) = q) :
    ((gr l rm rm_symm).edgeSet.ncard : ℝ) = a * (p + q) + a * u + u * (u - 1) / 2 := by
  have h := ncard_gr l rm rm_symm
  generalize (gr l rm rm_symm).edgeSet.ncard = m at h ⊢
  simp only [sum_four, hu, ha, hp, hq, rm, Matrix.cons_val] at h
  norm_num at h
  linarith

theorem cp_le_f {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : G.edgeSet.ncard = k) :
    cp G ≤ maxCliquePartition n k := by
  classical
  refine le_csSup ⟨k, ?_⟩ ⟨G, hk, rfl⟩
  rintro m ⟨H, h1, rfl⟩
  have h2 := cp_le_card (G := H)
  rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, h1] at h2

theorem room_ge {n u D b p q k : ℝ} (hn : 10000 ≤ n) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (h1 : 100 * u ≤ n) (h2 : 100 * D ≤ n) (hb : n = 2 * b + u + D) (hpq : p + q = b)
    (hd : (p - q) ^ 2 ≤ 1) (hk : k ≤ (1 / 4 + 1 / 1000) * n ^ 2) : k ≤ e n u D + p * q := by
  have a1 : u ^ 2 ≤ n * u / 100 := by nlinarith
  have a2 : D ^ 2 ≤ n ^ 2 / 10000 := by nlinarith
  have a3 : 10000 * u ≤ n * u := by nlinarith
  have a4 : 49 / 100 * n ≤ b := by linarith
  have a5 : (49 / 100 * n) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) a4 2
  have a6 : 4 * (p * q) = b ^ 2 - (p - q) ^ 2 := by rw [← hpq]; ring
  have a7 : (10000 : ℝ) * 10000 ≤ n ^ 2 := by nlinarith
  unfold e
  linarith

theorem room_lt {n b k : ℝ} {u : ℕ} {D : ℝ} (hn : 10000 ≤ n) (hD : 0 ≤ D)
    (h1 : 100 * (u : ℝ) ≤ n) (h2 : 100 * D ≤ n) (hb : n = 2 * b + u + D)
    (hk : n ^ 2 / 4 ≤ k) (hlt : k < e n u D)
    (hv : -(1 / 2) ≤ j u D - (e n u D - k) / 3) : e n u D - b * u ≤ k := by
  by_contra hc
  rw [not_le] at hc
  have a4 : 49 / 100 * n ≤ b := by linarith
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h
    unfold e at hlt
    push_cast at hlt
    nlinarith [sq_nonneg D]
  · have b1 : (1 : ℝ) ≤ u := by exact_mod_cast h
    have b2 : (u : ℝ) ^ 2 ≤ n * u / 100 := by nlinarith
    have b3 : 49 / 100 * (n * u) ≤ b * u := by nlinarith
    have b4 : 10000 ≤ n * u := by nlinarith
    have b5 : j u D ≤ (u : ℝ) ^ 2 / 18 := by
      unfold j
      nlinarith [sq_nonneg (D - 2 * (u : ℝ) / 3)]
    linarith

theorem ident_ge {n u D b k : ℝ} (hb : n = 2 * b + u + D) :
    (b + D) * b * 2 + (b + D) * u * (5 / 3) + b * u * (1 / 3) + u * (u - 1) / 3 - k =
      n ^ 2 / 2 - k + j u D := by
  subst hb
  unfold j
  ring

theorem ident_lt {n u D b k : ℝ} (hb : n = 2 * b + u + D) :
    (b + D) * b * (5 / 3) + (b + D) * u * (4 / 3) + u * (u - 1) / 6 - 2 / 3 * k =
      n ^ 2 / 2 - k + (j u D - (e n u D - k) / 3) := by
  subst hb
  unfold j e
  ring

theorem ident_e {n u D b : ℝ} (hb : n = 2 * b + u + D) :
    (b + D) * b + (b + D) * u + b * u + u * (u - 1) / 2 = e n u D := by
  subst hb
  unfold e
  ring

end Inferior

open Inferior

theorem lower_bound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, (n : ℝ) ^ 2 / 4 ≤ k →
    (k : ℝ) ≤ (1 / 4 + 1 / 1000) * n ^ 2 → W n k ≤ maxCliquePartition n k := by
  refine ⟨10000, fun n hn k hk1 hk2 => ?_⟩
  obtain ⟨u, D, ⟨hu, hD, hm⟩, hW⟩ := exists_W_eq (n := n) (by omega) k
  have hge := W_ge (n := n) (k := k) (by omega) hk1
  obtain ⟨b, hb⟩ : ∃ b, n = 2 * b + u + D := by
    unfold Nat.ModEq at hm
    exact ⟨(n - u - D) / 2, by omega⟩
  obtain ⟨p, q, hpq, hd⟩ : ∃ p q : ℕ, p + q = b ∧ ((p : ℝ) - q) ^ 2 ≤ 1 := by
    rcases Nat.even_or_odd' b with ⟨c, h | h⟩
    · exact ⟨c, c, by omega, by norm_num⟩
    · exact ⟨c, c + 1, by omega, by push_cast; ring_nf; norm_num⟩
  obtain ⟨l, hl⟩ := exists_label (n := n) ![u, b + D, p, q] (by
    simp only [sum_four, Matrix.cons_val]
    omega)
  have l0 : (#{x | l x = 0} : ℝ) = u := by rw [hl 0]; rfl
  have l1 : (#{x | l x = 1} : ℝ) = b + D := by rw [hl 1]; simp
  have l2 : (#{x | l x = 2} : ℝ) = p := by rw [hl 2]; rfl
  have l3 : (#{x | l x = 3} : ℝ) = q := by rw [hl 3]; rfl
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hu' : 100 * (u : ℝ) ≤ n := by exact_mod_cast hu
  have hD' : 100 * (D : ℝ) ≤ n := by exact_mod_cast hD
  have hb' : (n : ℝ) = 2 * b + u + D := by exact_mod_cast hb
  have hpq' : (p : ℝ) + q = b := by exact_mod_cast hpq
  have m0 := ncard_r0 l l0 l1 l2 l3
  have mp := ncard_rp l l0 l1 l2 l3
  have mm := ncard_rm l l0 l1 l2 l3
  have he := ident_e hb'
  rw [hpq'] at m0 mp mm
  have i0 : gr l r0 r0_symm ≤ gr l rp rp_symm := fun x y h => ⟨h.1, r0_le_rp _ _ h.2⟩
  have i1 : gr l rm rm_symm ≤ gr l r0 r0_symm := fun x y h => ⟨h.1, rm_le_r0 _ _ h.2⟩
  have fin : ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k → (cp G : ℝ) ≤ maxCliquePartition n k :=
    fun G hG => by exact_mod_cast cp_le_f G hG
  rcases le_or_gt (e n u D) k with hc | hc
  · have h1 := room_ge hn' (Nat.cast_nonneg u) (Nat.cast_nonneg D) hu' hD' hb' hpq' hd hk2
    obtain ⟨G, g1, g2, g3⟩ := exists_between _ _ i0 (k := k)
      (by exact_mod_cast (m0.trans he).le.trans hc)
      (by
        have : (k : ℝ) ≤ ((gr l rp rp_symm).edgeSet.ncard : ℝ) := by linarith
        exact_mod_cast this)
    have h2 := case_ge l G g1 g2 g3 l0 l1 l2 l3
    rw [hpq', ident_ge hb'] at h2
    rw [hW, max_eq_right (by linarith)]
    have h3 := fin G g3
    linarith
  · rw [max_eq_left (by linarith)] at hW
    have h1 := room_lt (k := k) hn' (Nat.cast_nonneg D) hu' hD' hb' hk1 hc (by linarith)
    obtain ⟨G, g1, g2, g3⟩ := exists_between _ _ i1 (k := k)
      (by
        have : ((gr l rm rm_symm).edgeSet.ncard : ℝ) ≤ k := by linarith
        exact_mod_cast this)
      (by exact_mod_cast hc.le.trans (m0.trans he).ge)
    have h2 := case_lt l G g1 g2 g3 l0 l1 l2 l3
    rw [hpq', ident_lt hb'] at h2
    rw [hW]
    have h3 := fin G g3
    linarith

end Erdos1017

end

section

open Finset

namespace Erdos1017.Prescrito

section Weight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

noncomputable def wt (p : ℝ) (E : Finset ι) : ℝ := (∏ _i ∈ E, p) * ∏ _i ∈ Eᶜ, (1 - p)

theorem wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset ι) : 0 ≤ wt p E :=
  mul_nonneg (prod_nonneg fun _ _ => h0) (prod_nonneg fun _ _ => by linarith)

theorem sum_wt_superset (p : ℝ) (S : Finset ι) :
    ∑ E : Finset ι, wt p E * (if S ⊆ E then 1 else 0) = p ^ #S := by
  have h1 := Fintype.prod_add (fun _ : ι => p) (fun i => if i ∈ S then 0 else 1 - p)
  have h2 : ∏ i, (p + if i ∈ S then 0 else 1 - p) = p ^ #S := by
    rw [← prod_const, ← prod_subset (subset_univ S)]
    · exact prod_congr rfl fun i hi => by simp [hi]
    · intro i _ hi
      simp [hi]
  rw [← h2, h1]
  refine sum_congr rfl fun E _ => ?_
  unfold wt
  by_cases h : S ⊆ E
  · rw [ite_eq_left h, mul_one]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [ite_eq_right]
    intro hS
    exact (mem_compl.1 hi) (h hS)
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨i, hi, hiE⟩ := not_subset.1 h
    rw [prod_eq_zero (mem_compl.2 hiE) (by simp [hi]), mul_zero]

theorem sum_wt (p : ℝ) : ∑ E : Finset ι, wt p E = 1 := by
  have := sum_wt_superset (ι := ι) p ∅
  simpa using this

theorem sum_wt_prod (p : ℝ) (S : κ → Finset ι) (A B : κ → ℝ) (s : Finset κ)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (S x) (S y)) :
    ∀ R : Finset ι, (∀ x ∈ s, Disjoint R (S x)) →
      ∑ E : Finset ι, wt p E * (if R ⊆ E then 1 else 0) *
        ∏ x ∈ s, (A x + B x * (if S x ⊆ E then 1 else 0)) =
      p ^ #R * ∏ x ∈ s, (A x + B x * p ^ #(S x)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro R _
    simpa using sum_wt_superset p R
  | insert a s ha ih =>
    intro R hR
    have hd' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (S x) (S y) := fun x hx y hy =>
      hd x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have h1 := ih hd' R fun x hx => hR x (mem_insert_of_mem hx)
    have h2 := ih hd' (R ∪ S a) fun x hx => by
      rw [disjoint_union_left]
      refine ⟨hR x (mem_insert_of_mem hx),
        hd a (mem_insert_self _ _) x (mem_insert_of_mem hx) ?_⟩
      rintro rfl
      exact ha hx
    rw [card_union_of_disjoint (hR a (mem_insert_self _ _)), pow_add] at h2
    rw [prod_insert ha]
    have h3 : ∀ E : Finset ι, wt p E * (if R ⊆ E then 1 else 0) *
        ∏ x ∈ insert a s, (A x + B x * (if S x ⊆ E then 1 else 0)) =
        A a * (wt p E * (if R ⊆ E then 1 else 0) *
          ∏ x ∈ s, (A x + B x * (if S x ⊆ E then 1 else 0))) +
        B a * (wt p E * (if R ∪ S a ⊆ E then 1 else 0) *
          ∏ x ∈ s, (A x + B x * (if S x ⊆ E then 1 else 0))) := by
      intro E
      rw [prod_insert ha]
      have h4 : (if R ∪ S a ⊆ E then (1 : ℝ) else 0) =
          (if R ⊆ E then 1 else 0) * (if S a ⊆ E then 1 else 0) := by
        by_cases h5 : R ⊆ E <;> by_cases h6 : S a ⊆ E <;> simp [union_subset_iff, h5, h6]
      rw [h4]
      ring
    rw [sum_congr rfl fun E _ => h3 E, sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2]
    ring

end Weight

theorem exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

theorem bernoulli_mgf {q l : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hl : |l| ≤ 1) :
    Real.exp (l * (0 - q)) + (Real.exp (l * (1 - q)) - Real.exp (l * (0 - q))) * q ≤
      Real.exp (l ^ 2) := by
  have h2 : Real.exp (l * (0 - q)) ≤ 1 + l * (0 - q) + (l * (0 - q)) ^ 2 := by
    apply exp_le_quad
    rw [abs_mul]
    refine mul_le_one₀ hl (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  have h3 : Real.exp (l * (1 - q)) ≤ 1 + l * (1 - q) + (l * (1 - q)) ^ 2 := by
    apply exp_le_quad
    rw [abs_mul]
    refine mul_le_one₀ hl (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - q)
  have h5 := mul_le_mul_of_nonneg_left h3 h0
  have h6 := Real.add_one_le_exp (l ^ 2)
  have h7 : l ^ 2 * (q * (1 - q)) ≤ l ^ 2 * 1 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
    nlinarith
  linarith

section Potential

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

theorem mgf_le {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : |l| ≤ 1) (S : κ → Finset ι)
    (s : Finset κ) (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (S x) (S y)) :
    ∑ E : Finset ι, wt p E * Real.exp (l * (#{x ∈ s | S x ⊆ E} - ∑ x ∈ s, p ^ #(S x))) ≤
      Real.exp (l ^ 2 * #s) := by
  have h2 := sum_wt_prod p S (fun x => Real.exp (l * (0 - p ^ #(S x))))
    (fun x => Real.exp (l * (1 - p ^ #(S x))) - Real.exp (l * (0 - p ^ #(S x)))) s hd ∅ (by simp)
  have h3 : ∀ E : Finset ι, wt p E * (if ∅ ⊆ E then 1 else 0) *
      ∏ x ∈ s, (Real.exp (l * (0 - p ^ #(S x))) + (Real.exp (l * (1 - p ^ #(S x))) -
        Real.exp (l * (0 - p ^ #(S x)))) * (if S x ⊆ E then 1 else 0)) =
      wt p E * Real.exp (l * (#{x ∈ s | S x ⊆ E} - ∑ x ∈ s, p ^ #(S x))) := by
    intro E
    rw [ite_eq_left (empty_subset E), mul_one]
    congr 1
    have h4 : l * ((#{x ∈ s | S x ⊆ E} : ℝ) - ∑ x ∈ s, p ^ #(S x)) =
        ∑ x ∈ s, l * ((if S x ⊆ E then 1 else 0) - p ^ #(S x)) := by
      rw [← mul_sum, sum_sub_distrib, sum_boole]
    rw [h4, Real.exp_sum]
    refine prod_congr rfl fun x _ => ?_
    by_cases h5 : S x ⊆ E
    · simp [h5]
    · simp [h5]
  rw [sum_congr rfl fun E _ => h3 E] at h2
  rw [h2, card_empty, pow_zero, one_mul, mul_comm (l ^ 2), Real.exp_nat_mul, ← prod_const]
  refine prod_le_prod₀ (fun x _ => ?_) fun x _ =>
    bernoulli_mgf (pow_nonneg h0 _) (pow_le_one₀ h0 h1) hl
  have h5 : 0 ≤ p ^ #(S x) := pow_nonneg h0 _
  have h6 : p ^ #(S x) ≤ 1 := pow_le_one₀ h0 h1
  have h7 := Real.exp_pos (l * (0 - p ^ #(S x)))
  have h8 := Real.exp_pos (l * (1 - p ^ #(S x)))
  have h9 : Real.exp (l * (0 - p ^ #(S x))) * p ^ #(S x) ≤ Real.exp (l * (0 - p ^ #(S x))) * 1 :=
    mul_le_mul_of_nonneg_left h6 h7.le
  have h10 := mul_nonneg h8.le h5
  linarith

theorem exists_good {Λ : Type*} [Fintype Λ] {p l a n : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l)
    (hl : l ≤ 1) (S : Λ → κ → Finset ι) (s : Λ → Finset κ)
    (hd : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (S i x) (S i y))
    (hs : ∀ i, (#(s i) : ℝ) ≤ n)
    (hbig : 2 * Fintype.card Λ * Real.exp (l ^ 2 * n) < Real.exp (l * a)) :
    ∃ E : Finset ι, ∀ i,
      |(#{x ∈ s i | S i x ⊆ E} : ℝ) - ∑ x ∈ s i, p ^ #(S i x)| ≤ a := by
  set Z : Λ → Finset ι → ℝ :=
    fun i E => (#{x ∈ s i | S i x ⊆ E} : ℝ) - ∑ x ∈ s i, p ^ #(S i x) with hZ
  set Φ : Finset ι → ℝ :=
    fun E => ∑ i, (Real.exp (l * Z i E) + Real.exp (-l * Z i E)) with hΦ
  have habs : |l| ≤ 1 := by rw [abs_of_pos hl0]; exact hl
  have h2 : ∑ E : Finset ι, wt p E * Φ E ≤ 2 * Fintype.card Λ * Real.exp (l ^ 2 * n) := by
    have h3 : ∑ E : Finset ι, wt p E * Φ E =
        ∑ i, (∑ E : Finset ι, wt p E * Real.exp (l * Z i E) +
          ∑ E : Finset ι, wt p E * Real.exp (-l * Z i E)) := by
      simp only [hΦ, mul_sum, mul_add]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_add_distrib
    have h4 : ∀ i, ∑ E : Finset ι, wt p E * Real.exp (l * Z i E) +
          ∑ E : Finset ι, wt p E * Real.exp (-l * Z i E) ≤ 2 * Real.exp (l ^ 2 * n) := by
      intro i
      have h5 := mgf_le h0 h1 habs (S i) (s i) (hd i)
      have h6 := mgf_le h0 h1 (l := -l) (by rwa [abs_neg]) (S i) (s i) (hd i)
      have h7 : Real.exp (l ^ 2 * #(s i)) ≤ Real.exp (l ^ 2 * n) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hs i) (sq_nonneg l))
      rw [neg_sq] at h6
      linarith
    rw [h3]
    refine le_trans (sum_le_sum fun i _ => h4 i) (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  have h3 : ∃ E : Finset ι, Φ E < Real.exp (l * a) := by
    by_contra h
    push Not at h
    have h4 : ∑ E : Finset ι, wt p E * Real.exp (l * a) ≤ ∑ E : Finset ι, wt p E * Φ E :=
      sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (h E) (wt_nonneg h0 h1 E)
    rw [← sum_mul, sum_wt, one_mul] at h4
    linarith
  obtain ⟨E, hE⟩ := h3
  refine ⟨E, fun i => ?_⟩
  have h4 : Real.exp (l * Z i E) + Real.exp (-l * Z i E) ≤ Φ E :=
    single_le_sum (f := fun i => Real.exp (l * Z i E) + Real.exp (-l * Z i E))
      (fun j _ => by positivity) (mem_univ i)
  have h5 := Real.exp_pos (l * Z i E)
  have h6 := Real.exp_pos (-l * Z i E)
  have h7 : l * Z i E < l * a := Real.exp_lt_exp.1 (by linarith)
  have h8 : -l * Z i E < l * a := Real.exp_lt_exp.1 (by linarith)
  have h9 : Z i E < a := lt_of_mul_lt_mul_left h7 hl0.le
  have h10 : -Z i E < a := lt_of_mul_lt_mul_left (by linarith) hl0.le
  exact abs_le.2 ⟨by linarith, h9.le⟩

end Potential

theorem threshold {β n : ℝ} (hβ : 0 < β) (hn : 12 / (β ^ 2 / 4) ^ 3 < n) :
    2 * (n * n) * Real.exp ((β / 2) ^ 2 * n) < Real.exp (β / 2 * (β * n)) := by
  have hc : 0 < (β ^ 2 / 4) ^ 3 := by positivity
  have hn0 : 0 < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ hc] at hn
  have h1 : β / 2 * (β * n) = β ^ 2 / 4 * n + (β / 2) ^ 2 * n := by ring
  rw [h1, Real.exp_add]
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  have h2 := Real.pow_div_factorial_le_exp (x := β ^ 2 / 4 * n) (by positivity) 3
  refine lt_of_lt_of_le ?_ h2
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, lt_div_iff₀ (by norm_num), mul_pow]
  have h4 : 12 * n ^ 2 < n * (β ^ 2 / 4) ^ 3 * n ^ 2 :=
    mul_lt_mul_of_pos_right hn (by positivity)
  linarith

theorem random_subgraph (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) : ∃ N₀ : ℕ,
    ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj] (ψ : ℝ),
      N₀ ≤ Fintype.card U → 0 ≤ ψ → ψ ≤ 1 →
      ∃ (P : SimpleGraph U) (_ : DecidableRel P.Adj), P ≤ J ∧
        (∀ v, |(P.degree v : ℝ) - ψ * J.degree v| ≤ β * Fintype.card U) ∧
        ∀ v w, v ≠ w → |(#{x | P.Adj v x ∧ P.Adj w x} : ℝ) -
          ψ ^ 2 * (#{x | J.Adj v x ∧ J.Adj w x} : ℝ)| ≤ β * Fintype.card U := by
  refine ⟨⌈12 / (β ^ 2 / 4) ^ 3⌉₊ + 1, ?_⟩
  intro U _ _ J _ ψ hN hψ0 hψ1
  have hn : 12 / (β ^ 2 / 4) ^ 3 < (Fintype.card U : ℝ) := by
    refine lt_of_le_of_lt (Nat.le_ceil _) ?_
    exact_mod_cast hN
  obtain ⟨E, hE⟩ := exists_good (ι := Sym2 U) (Λ := U × U) (p := ψ) (l := β / 2)
    (a := β * Fintype.card U) (n := Fintype.card U) hψ0 hψ1 (by linarith) (by linarith)
    (fun i x => {s(i.1, x), s(i.2, x)}) (fun i => {x | J.Adj i.1 x ∧ J.Adj i.2 x})
    (by
      rintro ⟨v, w⟩ x hx y hy hxy
      simp only [mem_filter, mem_univ, true_and] at hx hy
      rw [disjoint_left]
      intro e he he'
      simp only [mem_insert, mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
        exacts [hxy h, hxy (h2.trans h1)]
      · rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
        · exact hxy h
        · exact hx.2.ne h2.symm
      · rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
        · exact hxy h
        · exact hx.1.ne h2.symm
      · rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
        exacts [hxy h, hxy (h2.trans h1)])
    (by
      intro i
      exact_mod_cast card_le_univ _)
    (by
      rw [Fintype.card_prod]
      push_cast
      exact threshold hβ hn)
  refine ⟨⟨fun a b => J.Adj a b ∧ s(a, b) ∈ E, ?_, ?_⟩, fun a b => ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b h => ?_⟩
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  · exact ⟨fun a h => J.loopless.irrefl a h.1⟩
  · exact inferInstanceAs (Decidable (J.Adj a b ∧ s(a, b) ∈ E))
  · intro a b h
    exact h.1
  · intro v
    have h := hE (v, v)
    have h1 : (#{x ∈ ({x | J.Adj v x ∧ J.Adj v x} : Finset U) | {s(v, x), s(v, x)} ⊆ E}) =
        #{x | J.Adj v x ∧ s(v, x) ∈ E} := by
      congr 1
      ext x
      simp
    have h2 : ∑ x ∈ ({x | J.Adj v x ∧ J.Adj v x} : Finset U),
        ψ ^ #({s(v, x), s(v, x)} : Finset (Sym2 U)) = ψ * J.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr ?_ fun x _ => by simp
      ext x
      simp
    simp only at h
    rw [h1, h2] at h
    convert! h using 4
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp
  · intro v w hvw
    have h := hE (v, w)
    have h1 : (#{x ∈ ({x | J.Adj v x ∧ J.Adj w x} : Finset U) | {s(v, x), s(w, x)} ⊆ E}) =
        #{x | (J.Adj v x ∧ s(v, x) ∈ E) ∧ (J.Adj w x ∧ s(w, x) ∈ E)} := by
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff]
      tauto
    have h2 : ∑ x ∈ ({x | J.Adj v x ∧ J.Adj w x} : Finset U),
        ψ ^ #({s(v, x), s(w, x)} : Finset (Sym2 U)) =
        ψ ^ 2 * (#{x | J.Adj v x ∧ J.Adj w x} : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x _ => ?_
      rw [card_pair]
      intro h3
      rw [Sym2.eq_iff] at h3
      rcases h3 with ⟨h3, -⟩ | ⟨h3, h4⟩
      exacts [hvw h3, hvw (h3.trans h4)]
    simp only at h
    rw [h1, h2] at h
    exact h

end Erdos1017.Prescrito

end

section

open Finset

namespace Erdos1017.Prescrito

theorem many_pairs_arith {N m ψ θ A B : ℝ} (hN0 : 0 ≤ N) (hm0 : 0 ≤ m) (hmN : m ≤ N)
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hN : 1 ≤ θ ^ 2 * N)
    (hA : m * ((ψ - 3 * θ ^ 2) * N) ≤ A)
    (hB : B ≤ m * N + m * (m * ((ψ ^ 2 + 3 * θ ^ 2) * N))) :
    B - 2 * (ψ * m) * A + N * (ψ * m) ^ 2 ≤ 16 * θ ^ 2 * N ^ 3 := by
  have h1 : 2 * (ψ * m) * (m * ((ψ - 3 * θ ^ 2) * N)) ≤ 2 * (ψ * m) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : m * N ≤ N * N := mul_le_mul_of_nonneg_right hmN hN0
  have h3 : N * N * 1 ≤ N * N * (θ ^ 2 * N) := mul_le_mul_of_nonneg_left hN (by positivity)
  have h4 : m ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hm0 hmN 2
  have h5 : (3 * θ ^ 2 * N * (1 + 2 * ψ)) * m ^ 2 ≤ (3 * θ ^ 2 * N * (1 + 2 * ψ)) * N ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : (3 * θ ^ 2 * N * N ^ 2) * (1 + 2 * ψ) ≤ (3 * θ ^ 2 * N * N ^ 2) * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : 0 ≤ θ ^ 2 * N ^ 3 := by positivity
  linarith

theorem many_pairs {U : Type*} [Fintype U] [DecidableEq U] (P : SimpleGraph U)
    [DecidableRel P.Adj] (ψ θ : ℝ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hθ : 0 ≤ θ)
    (hN : 1 ≤ θ ^ 2 * Fintype.card U)
    (hdeg : ∀ v, |(P.degree v : ℝ) - ψ * Fintype.card U| ≤ 3 * θ ^ 2 * Fintype.card U)
    (hcod : ∀ v w, v ≠ w → |(#{x | P.Adj v x ∧ P.Adj w x} : ℝ) - ψ ^ 2 * Fintype.card U| ≤
      3 * θ ^ 2 * Fintype.card U)
    (X Y : Finset U) :
    ψ * #X * #Y - 4 * θ * (Fintype.card U : ℝ) ^ 2 ≤
      (#{p ∈ X ×ˢ Y | P.Adj p.1 p.2} : ℝ) := by
  set N : ℝ := (Fintype.card U : ℝ) with hNdef
  set I : U → U → ℝ := fun x y => if P.Adj x y then 1 else 0 with hI
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  have hXN : (#X : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast card_le_univ X
  have hYN : (#Y : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast card_le_univ Y
  have hcard : (#{p ∈ X ×ˢ Y | P.Adj p.1 p.2} : ℝ) = ∑ x ∈ X, ∑ y ∈ Y, I x y := by
    rw [card_filter, sum_product]
    push_cast
    rfl
  have hA : (#Y : ℝ) * ((ψ - 3 * θ ^ 2) * N) ≤ ∑ x, ∑ y ∈ Y, I x y := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun y _ => ?_
    have h1 : ∑ x, I x y = P.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hI]
      simp only [sum_boole]
      congr 2
      ext x
      simp [P.adj_comm]
    rw [h1]
    have := (abs_le.1 (hdeg y)).1
    linarith
  have hB : ∑ x, (∑ y ∈ Y, I x y) ^ 2 ≤
      #Y * N + #Y * (#Y * ((ψ ^ 2 + 3 * θ ^ 2) * N)) := by
    have h1 : ∑ x, (∑ y ∈ Y, I x y) ^ 2 = ∑ y ∈ Y, ∑ z ∈ Y, ∑ x, I x y * I x z := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    have h2 : ∀ y ∈ Y, ∀ z ∈ Y, ∑ x, I x y * I x z ≤
        (if y = z then N else 0) + (ψ ^ 2 + 3 * θ ^ 2) * N := by
      intro y _ z _
      have h3 : ∑ x, I x y * I x z = (#{x | P.Adj y x ∧ P.Adj z x} : ℝ) := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl fun x _ => ?_
        simp only [hI, P.adj_comm x]
        by_cases h4 : P.Adj y x <;> by_cases h5 : P.Adj z x <;> simp [h4, h5]
      rw [h3]
      by_cases hyz : y = z
      · rw [ite_eq_left hyz]
        have h4 : (#{x | P.Adj y x ∧ P.Adj z x} : ℝ) ≤ N := by
          rw [hNdef]; exact_mod_cast card_le_univ _
        have h5 : 0 ≤ (ψ ^ 2 + 3 * θ ^ 2) * N := by positivity
        linarith
      · rw [ite_eq_right hyz]
        have := (abs_le.1 (hcod y z hyz)).2
        linarith
    rw [h1]
    refine le_trans (sum_le_sum fun y hy => sum_le_sum fun z hz => h2 y hy z hz) (le_of_eq ?_)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    congr 1
    rw [sum_congr rfl fun y hy => show ∑ z ∈ Y, (if y = z then N else 0) = N by simp [hy]]
    simp
  have hvar : ∑ x, (∑ y ∈ Y, I x y - ψ * #Y) ^ 2 ≤ 16 * θ ^ 2 * N ^ 3 := by
    refine le_trans (le_of_eq ?_)
      (many_pairs_arith hN0 (by positivity : (0 : ℝ) ≤ #Y) hYN hψ0 hψ1 hN hA hB)
    have h1 : ∀ x, (∑ y ∈ Y, I x y - ψ * #Y) ^ 2 =
        (∑ y ∈ Y, I x y) ^ 2 - 2 * (ψ * #Y) * (∑ y ∈ Y, I x y) + (ψ * #Y) ^ 2 := by
      intro x; ring
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul, hNdef]
  have hCS : (∑ x ∈ X, (∑ y ∈ Y, I x y - ψ * #Y)) ^ 2 ≤ (4 * θ * N ^ 2) ^ 2 := by
    refine le_trans sq_sum_le_card_mul_sum_sq ?_
    have h1 : ∑ x ∈ X, (∑ y ∈ Y, I x y - ψ * #Y) ^ 2 ≤ 16 * θ ^ 2 * N ^ 3 :=
      le_trans (sum_le_univ_sum_of_nonneg fun x => sq_nonneg _) hvar
    have h2 : (#X : ℝ) * ∑ x ∈ X, (∑ y ∈ Y, I x y - ψ * #Y) ^ 2 ≤ N * (16 * θ ^ 2 * N ^ 3) :=
      mul_le_mul hXN h1 (sum_nonneg fun x _ => sq_nonneg _) hN0
    linarith
  have h1 := (abs_le.1 (abs_le_of_sq_le_sq hCS (by positivity))).1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hcard] at h1
  linarith

end Erdos1017.Prescrito

end

section

open Finset

namespace Erdos1017.Prescrito

variable {U : Type*} [Fintype U] [DecidableEq U]

def dS (E : Finset (Sym2 U)) (a : U) : ℕ := #{b | s(a, b) ∈ E}

def ind (a p : U) : ℕ := if a = p then 1 else 0

theorem ind_self (a : U) : ind a a = 1 := by simp [ind]

theorem ind_ne {a p : U} (h : a ≠ p) : ind a p = 0 := by simp [ind, h]

theorem sum_ind (p : U) : ∑ a, ind a p = 1 := by simp [ind]

theorem dS_insert {E : Finset (Sym2 U)} {p q : U} (hpq : p ≠ q) (h : s(p, q) ∉ E) (a : U) :
    dS (insert s(p, q) E) a = dS E a + (ind a p + ind a q) := by
  unfold dS
  have h1 : ({b | s(a, b) ∈ insert s(p, q) E} : Finset U) =
      ({b | s(a, b) ∈ E} : Finset U) ∪ ({b | s(a, b) = s(p, q)} : Finset U) := by
    ext b
    simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h2 : Disjoint ({b | s(a, b) ∈ E} : Finset U) ({b | s(a, b) = s(p, q)} : Finset U) := by
    rw [disjoint_left]
    intro b hb hb'
    simp only [mem_filter, mem_univ, true_and] at hb hb'
    rw [hb'] at hb
    exact h hb
  rw [h1, card_union_of_disjoint h2]
  congr 1
  by_cases h3 : a = p
  · subst h3
    have h4 : ({b | s(a, b) = s(a, q)} : Finset U) = {q} := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Sym2.eq_iff]
      constructor
      · rintro (h5 | h5)
        exacts [h5, h5.2.trans h5.1]
      · intro h5
        exact Or.inl h5
    rw [h4, card_singleton, ind_self, ind_ne hpq]
  · by_cases h5 : a = q
    · subst h5
      have h4 : ({b | s(a, b) = s(p, a)} : Finset U) = {p} := by
        ext b
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Sym2.eq_iff]
        constructor
        · rintro (h6 | h6)
          exacts [absurd h6.1 h3, h6]
        · intro h6
          exact Or.inr h6
      rw [h4, card_singleton, ind_self, ind_ne h3]
    · rw [ind_ne h3, ind_ne h5, card_eq_zero, filter_eq_empty_iff]
      intro b _ hb
      rw [Sym2.eq_iff] at hb
      rcases hb with ⟨h6, -⟩ | ⟨h6, -⟩
      exacts [h3 h6, h5 h6]

theorem even_sum_dS (E : Finset (Sym2 U)) (h : ∀ a b, s(a, b) ∈ E → a ≠ b) :
    Even (∑ a, dS E a) := by
  induction E using Finset.induction_on with
  | empty => simp [dS]
  | insert e E he ih =>
    induction e with
    | _ p q =>
      have h1 := ih fun a b hab => h a b (mem_insert_of_mem hab)
      have h2 := h p q (mem_insert_self _ _)
      rw [sum_congr rfl fun a _ => dS_insert h2 he a, sum_add_distrib, sum_add_distrib,
        sum_ind, sum_ind]
      exact h1.add (by decide)

structure Inv (J P : Finset (Sym2 U)) (t : U → ℕ) (cap : ℕ) (F D : Finset (Sym2 U))
    (d : U → ℕ) : Prop where
  sub : F ⊆ J
  del : ∀ e, e ∈ D ↔ ¬ (e ∈ F ↔ e ∈ P)
  deg : ∀ a, dS F a + d a = dS P a + t a
  load : ∀ a, dS D a + d a ≤ cap
  tot : ∑ a, dS D a + 3 * ∑ a, d a = 3 * ∑ a, t a

variable {J P : Finset (Sym2 U)} {t : U → ℕ} {cap : ℕ}

theorem Inv.step {F D : Finset (Sym2 U)} {d d' : U → ℕ} (hI : Inv J P t cap F D d) {v w x y : U}
    (hd : ∀ a, d a = d' a + (ind a v + ind a w)) (hxy : x ≠ y) (hvx : v ≠ x) (hwy : w ≠ y)
    (h1 : s(x, y) ∈ P) (h2 : s(x, y) ∈ F) (h3 : s(v, x) ∈ J) (h4 : s(v, x) ∉ P)
    (h5 : s(v, x) ∉ F) (h6 : s(w, y) ∈ J) (h7 : s(w, y) ∉ P) (h8 : s(w, y) ∉ F)
    (hx : dS D x + d x + 2 ≤ cap) (hy : dS D y + d y + 2 ≤ cap) :
    Inv J P t cap (insert s(v, x) (insert s(w, y) (F.erase s(x, y))))
      (insert s(v, x) (insert s(w, y) (insert s(x, y) D))) d' := by
  have n1 : s(v, x) ≠ s(w, y) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy h
    · rw [h, Sym2.eq_swap] at h4
      exact h4 h1
  have n2 : s(v, x) ≠ s(x, y) := fun h => h4 (h ▸ h1)
  have n3 : s(w, y) ≠ s(x, y) := fun h => h7 (h ▸ h1)
  have m1 : s(x, y) ∉ D := by rw [hI.del]; tauto
  have m2 : s(w, y) ∉ D := by rw [hI.del]; tauto
  have m3 : s(v, x) ∉ D := by rw [hI.del]; tauto
  have e1 : ∀ a, dS F a = dS (F.erase s(x, y)) a + (ind a x + ind a y) := by
    intro a
    rw [← dS_insert hxy (notMem_erase _ _), insert_erase h2]
  have e2 : ∀ a, dS (insert s(v, x) (insert s(w, y) (F.erase s(x, y)))) a =
      dS (F.erase s(x, y)) a + (ind a w + ind a y) + (ind a v + ind a x) := by
    intro a
    rw [dS_insert hvx, dS_insert hwy]
    · simp [h8]
    · simp [n1, h5]
  have e3 : ∀ a, dS (insert s(v, x) (insert s(w, y) (insert s(x, y) D))) a =
      dS D a + (ind a x + ind a y) + (ind a w + ind a y) + (ind a v + ind a x) := by
    intro a
    rw [dS_insert hvx, dS_insert hwy, dS_insert hxy m1]
    · simp [n3, m2]
    · simp [n1, n2, m3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [mem_insert, mem_erase] at he
    rcases he with rfl | rfl | he
    exacts [h3, h6, hI.sub he.2]
  · intro e
    simp only [mem_insert, mem_erase]
    by_cases c1 : e = s(v, x)
    · subst c1; tauto
    · by_cases c2 : e = s(w, y)
      · subst c2; tauto
      · by_cases c3 : e = s(x, y)
        · subst c3; tauto
        · have := hI.del e
          tauto
  · intro a
    have q1 := hI.deg a
    have q2 := hd a
    have q3 := e1 a
    rw [e2 a]
    omega
  · intro a
    have q1 := hI.load a
    have q2 := hd a
    rw [e3 a]
    by_cases c1 : a = x
    · subst c1
      rw [ind_self, ind_ne hxy]
      omega
    · by_cases c2 : a = y
      · subst c2
        rw [ind_self, ind_ne c1]
        omega
      · rw [ind_ne c1, ind_ne c2]
        omega
  · have q1 := hI.tot
    rw [sum_congr rfl fun a _ => hd a] at q1
    rw [sum_congr rfl fun a _ => e3 a]
    simp only [sum_add_distrib, sum_ind] at q1 ⊢
    omega

theorem card_pairs_eq (D : Finset (Sym2 U)) :
    #{p : U × U | s(p.1, p.2) ∈ D} = ∑ a, dS D a := by
  rw [card_filter, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

theorem card_fst (A : Finset U) : #{p : U × U | p.1 ∈ A} = #A * Fintype.card U := by
  rw [← card_univ, ← card_product]
  congr 1
  ext p
  simp

theorem card_snd (A : Finset U) : #{p : U × U | p.2 ∈ A} = #A * Fintype.card U := by
  rw [← card_univ, mul_comm, ← card_product]
  congr 1
  ext p
  simp

theorem Inv.exists_pair {F D : Finset (Sym2 U)} {d : U → ℕ} (hI : Inv J P t cap F D d)
    {T s : ℕ} (ht : ∀ v, t v ≤ T) (hs : 3 * (Fintype.card U * T) < (s + 1) * (cap - 1)) (v w : U)
    (hp : 3 * (Fintype.card U * T) + 2 * (cap * Fintype.card U) + 2 * (s * Fintype.card U) <
      #{p : U × U | s(p.1, p.2) ∈ P ∧ (s(v, p.1) ∈ J ∧ s(v, p.1) ∉ P) ∧
        (s(w, p.2) ∈ J ∧ s(w, p.2) ∉ P)}) :
    ∃ x y, s(x, y) ∈ P ∧ s(x, y) ∈ F ∧ s(v, x) ∈ J ∧ s(v, x) ∉ P ∧ s(v, x) ∉ F ∧
      s(w, y) ∈ J ∧ s(w, y) ∉ P ∧ s(w, y) ∉ F ∧ dS D x + d x + 2 ≤ cap ∧
      dS D y + d y + 2 ≤ cap := by
  have hT : ∑ a, t a ≤ Fintype.card U * T := by
    refine le_trans (sum_le_card_nsmul _ _ T fun a _ => ht a) (le_of_eq ?_)
    rw [card_univ, smul_eq_mul]
  set A : Finset U := {a | cap < dS D a + d a + 2} with hA
  have hAs : #A ≤ s := by
    have h1 : #A * (cap - 1) ≤ ∑ a ∈ A, (dS D a + d a) := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun a ha => ?_
      have := (mem_filter.1 ha).2
      omega
    have h2 : ∑ a ∈ A, (dS D a + d a) ≤ ∑ a, (dS D a + d a) :=
      sum_le_sum_of_subset (subset_univ A)
    have h3 := hI.tot
    have h5 : ∑ a, (dS D a + d a) = ∑ a, dS D a + ∑ a, d a := sum_add_distrib
    have h4 : #A * (cap - 1) < (s + 1) * (cap - 1) := by omega
    exact Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_right h4 (Nat.zero_le _))
  by_contra hcon
  push Not at hcon
  refine absurd hp (not_lt.2 ?_)
  have hsub : ({p : U × U | s(p.1, p.2) ∈ P ∧ (s(v, p.1) ∈ J ∧ s(v, p.1) ∉ P) ∧
        (s(w, p.2) ∈ J ∧ s(w, p.2) ∉ P)} : Finset (U × U)) ⊆
      ({p : U × U | s(p.1, p.2) ∈ D} : Finset (U × U)) ∪
      (({p : U × U | p.1 ∈ ({b | s(v, b) ∈ D} : Finset U)} : Finset (U × U)) ∪
      (({p : U × U | p.2 ∈ ({b | s(w, b) ∈ D} : Finset U)} : Finset (U × U)) ∪
      (({p : U × U | p.1 ∈ A} : Finset (U × U)) ∪ ({p : U × U | p.2 ∈ A} : Finset (U × U))))) := by
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨g1, ⟨g2, g3⟩, g4, g5⟩ := h
    simp only [mem_union, mem_filter, mem_univ, true_and, hA, hI.del]
    by_cases f1 : s(x, y) ∈ F
    · by_cases f2 : s(v, x) ∈ F
      · tauto
      · by_cases f3 : s(w, y) ∈ F
        · tauto
        · by_cases f4 : dS D x + d x + 2 ≤ cap
          · have := hcon x y g1 f1 g2 g3 f2 g4 g5 f3 f4
            tauto
          · have := not_le.1 f4
            tauto
    · tauto
  refine le_trans (card_le_card hsub) ?_
  refine le_trans (card_union_le _ _) ?_
  refine le_trans (add_le_add_right (card_union_le _ _) _) ?_
  refine le_trans (add_le_add_right (add_le_add_right (card_union_le _ _) _) _) ?_
  refine le_trans (add_le_add_right (add_le_add_right (add_le_add_right
    (card_union_le _ _) _) _) _) ?_
  rw [card_pairs_eq, card_fst, card_snd, card_fst, card_snd]
  have h1 := hI.tot
  have h2 : dS D v * Fintype.card U ≤ cap * Fintype.card U :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) (hI.load v))
  have h3 : dS D w * Fintype.card U ≤ cap * Fintype.card U :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) (hI.load w))
  have h4 : #A * Fintype.card U ≤ s * Fintype.card U := Nat.mul_le_mul_right _ hAs
  unfold dS at h2 h3
  omega

theorem exists_dec {d : U → ℕ} (h : ∑ a, d a ≠ 0) :
    ∃ (v : U) (d' : U → ℕ), ∀ a, d a = d' a + ind a v := by
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨v, fun a => d a - ind a v, fun a => ?_⟩
  change d a = d a - ind a v + ind a v
  by_cases h1 : a = v
  · subst h1
    rw [ind_self]
    omega
  · rw [ind_ne h1]
    rfl

theorem exists_final (hJ : ∀ a b, s(a, b) ∈ J → a ≠ b) (hPJ : P ⊆ J) {T s : ℕ}
    (ht : ∀ v, t v ≤ T) (heven : Even (∑ a, t a))
    (hs : 3 * (Fintype.card U * T) < (s + 1) * (cap - 1))
    (hp : ∀ v w, 3 * (Fintype.card U * T) + 2 * (cap * Fintype.card U) +
      2 * (s * Fintype.card U) <
      #{p : U × U | s(p.1, p.2) ∈ P ∧ (s(v, p.1) ∈ J ∧ s(v, p.1) ∉ P) ∧
        (s(w, p.2) ∈ J ∧ s(w, p.2) ∉ P)}) :
    ∀ (k : ℕ) (F D : Finset (Sym2 U)) (d : U → ℕ), Inv J P t cap F D d → ∑ a, d a = k →
      ∃ F D : Finset (Sym2 U), Inv J P t cap F D (fun _ => 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F D d hI hk
    by_cases hk0 : k = 0
    · refine ⟨F, D, ?_⟩
      have h1 : d = fun _ => 0 := by
        funext a
        rw [hk0, sum_eq_zero_iff] at hk
        exact hk a (mem_univ a)
      rwa [h1] at hI
    · obtain ⟨v, d1, hd1⟩ := exists_dec (d := d) (by omega)
      have h1 : ∑ a, d a = ∑ a, d1 a + 1 := by
        rw [sum_congr rfl fun a _ => hd1 a, sum_add_distrib, sum_ind]
      have h2 : Even (∑ a, d a) := by
        have h3 : ∑ a, dS F a + ∑ a, d a = ∑ a, dS P a + ∑ a, t a := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => hI.deg a
        have h4 := even_sum_dS F fun a b h => hJ a b (hI.sub h)
        have h5 := even_sum_dS P fun a b h => hJ a b (hPJ h)
        have h6 := h5.add heven
        rw [← h3] at h6
        exact (Nat.even_add.1 h6).1 h4
      have h3 : ∑ a, d1 a ≠ 0 := by
        intro h4
        rw [h1, h4] at h2
        exact absurd h2 (by decide)
      obtain ⟨w, d2, hd2⟩ := exists_dec h3
      have h4 : ∑ a, d1 a = ∑ a, d2 a + 1 := by
        rw [sum_congr rfl fun a _ => hd2 a, sum_add_distrib, sum_ind]
      obtain ⟨x, y, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hI.exists_pair ht hs v w (hp v w)
      have h5 := hI.step (d' := d2) (v := v) (w := w) (x := x) (y := y)
        (fun a => by rw [hd1 a, hd2 a]; ring)
        (hJ _ _ (hPJ g1)) (hJ _ _ g3) (hJ _ _ g6) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
      exact ih (∑ a, d2 a) (by omega) _ _ d2 h5 rfl

theorem switching {U : Type*} [Fintype U] [DecidableEq U] (J P : SimpleGraph U)
    [DecidableRel J.Adj] [DecidableRel P.Adj] (hP : P ≤ J) (t : U → ℕ) (T cap s : ℕ)
    (ht : ∀ v, t v ≤ T) (hcap : T ≤ cap) (heven : Even (∑ v, t v))
    (hs : 3 * (Fintype.card U * T) < (s + 1) * (cap - 1))
    (hpairs : ∀ v w, 3 * (Fintype.card U * T) + 2 * (cap * Fintype.card U) +
      2 * (s * Fintype.card U) <
      #{p : U × U | P.Adj p.1 p.2 ∧ (J.Adj v p.1 ∧ ¬ P.Adj v p.1) ∧
        (J.Adj w p.2 ∧ ¬ P.Adj w p.2)}) :
    ∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj), F ≤ J ∧
      (∀ v, F.degree v = P.degree v + t v) ∧
      ∀ v, #{x | ¬ (F.Adj v x ↔ P.Adj v x)} ≤ cap := by
  have hdP : ∀ v, dS P.edgeFinset v = P.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold dS
    congr 1
    ext x
    simp
  have h0 : ∀ a, dS (∅ : Finset (Sym2 U)) a = 0 := by
    intro a
    simp [dS]
  have hI : Inv J.edgeFinset P.edgeFinset t cap P.edgeFinset ∅ t := by
    refine ⟨SimpleGraph.edgeFinset_mono hP, by simp, fun a => rfl, fun a => ?_, ?_⟩
    · rw [h0, zero_add]
      exact (ht a).trans hcap
    · rw [sum_congr rfl fun a _ => h0 a, sum_const_zero, zero_add]
  obtain ⟨F, D, hF⟩ := exists_final (s := s)
    (fun a b h => ((SimpleGraph.mem_edgeFinset.1 h : J.Adj a b)).ne)
    (SimpleGraph.edgeFinset_mono hP) ht heven hs
    (by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hpairs)
    _ _ _ _ hI rfl
  have hFJ : ∀ a b, s(a, b) ∈ F → J.Adj a b := fun a b h =>
    SimpleGraph.mem_edgeFinset.1 (hF.sub h)
  refine ⟨⟨fun a b => s(a, b) ∈ F, ?_, ?_⟩, fun a b => ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b h => ?_⟩
    rw [Sym2.eq_swap]
    exact h
  · exact ⟨fun a h => J.loopless.irrefl a (hFJ a a h)⟩
  · exact inferInstanceAs (Decidable (s(a, b) ∈ F))
  · intro a b h
    exact hFJ a b h
  · intro v
    rw [← hdP, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Eq.trans ?_ (hF.deg v)
    rw [add_zero]
    unfold dS
    congr 1
    ext x
    simp
  · intro v
    refine le_trans (le_of_eq ?_) (hF.load v)
    rw [add_zero]
    unfold dS
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, hF.del, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]

end Erdos1017.Prescrito

end

section

open Finset

namespace Erdos1017

namespace Prescrito

theorem card_codeg_sub_le {U : Type*} [Fintype U] [DecidableEq U] (F P : SimpleGraph U)
    [DecidableRel F.Adj] [DecidableRel P.Adj] (cap : ℕ)
    (h : ∀ v, #{x | ¬ (F.Adj v x ↔ P.Adj v x)} ≤ cap) (v w : U) :
    |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - (#{x | P.Adj v x ∧ P.Adj w x} : ℝ)| ≤ 2 * cap := by
  have h1 : #{x | F.Adj v x ∧ F.Adj w x} ≤ #{x | P.Adj v x ∧ P.Adj w x} + 2 * cap := by
    have h2 : ({x | F.Adj v x ∧ F.Adj w x} : Finset U) ⊆
        ({x | P.Adj v x ∧ P.Adj w x} : Finset U) ∪
          (({x | ¬ (F.Adj v x ↔ P.Adj v x)} : Finset U) ∪
            ({x | ¬ (F.Adj w x ↔ P.Adj w x)} : Finset U)) := by
      intro x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h3 := card_le_card h2
    have h4 := card_union_le ({x | P.Adj v x ∧ P.Adj w x} : Finset U)
          (({x | ¬ (F.Adj v x ↔ P.Adj v x)} : Finset U) ∪
            ({x | ¬ (F.Adj w x ↔ P.Adj w x)} : Finset U))
    have h5 := card_union_le ({x | ¬ (F.Adj v x ↔ P.Adj v x)} : Finset U)
            ({x | ¬ (F.Adj w x ↔ P.Adj w x)} : Finset U)
    have h6 := h v
    have h7 := h w
    omega
  have h1' : #{x | P.Adj v x ∧ P.Adj w x} ≤ #{x | F.Adj v x ∧ F.Adj w x} + 2 * cap := by
    have h2 : ({x | P.Adj v x ∧ P.Adj w x} : Finset U) ⊆
        ({x | F.Adj v x ∧ F.Adj w x} : Finset U) ∪
          (({x | ¬ (F.Adj v x ↔ P.Adj v x)} : Finset U) ∪
            ({x | ¬ (F.Adj w x ↔ P.Adj w x)} : Finset U)) := by
      intro x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h3 := card_le_card h2
    have h4 := card_union_le ({x | F.Adj v x ∧ F.Adj w x} : Finset U)
          (({x | ¬ (F.Adj v x ↔ P.Adj v x)} : Finset U) ∪
            ({x | ¬ (F.Adj w x ↔ P.Adj w x)} : Finset U))
    have h5 := card_union_le ({x | ¬ (F.Adj v x ↔ P.Adj v x)} : Finset U)
            ({x | ¬ (F.Adj w x ↔ P.Adj w x)} : Finset U)
    have h6 := h v
    have h7 := h w
    omega
  have h2 : (#{x | F.Adj v x ∧ F.Adj w x} : ℝ) ≤ #{x | P.Adj v x ∧ P.Adj w x} + 2 * cap := by
    exact_mod_cast h1
  have h2' : (#{x | P.Adj v x ∧ P.Adj w x} : ℝ) ≤ #{x | F.Adj v x ∧ F.Adj w x} + 2 * cap := by
    exact_mod_cast h1'
  rw [abs_le]
  constructor <;> linarith

theorem codeg_ge {U : Type*} [Fintype U] [DecidableEq U] (J : SimpleGraph U)
    [DecidableRel J.Adj] (β : ℝ) (h : ∀ v, (1 - β) * Fintype.card U ≤ J.degree v) (v w : U) :
    (1 - 2 * β) * Fintype.card U ≤ (#{x | J.Adj v x ∧ J.Adj w x} : ℝ) := by
  have h1 : J.degree v + J.degree w ≤ #{x | J.Adj v x ∧ J.Adj w x} + Fintype.card U := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_union_add_card_inter, add_comm]
    refine add_le_add (le_of_eq ?_) (card_le_univ _)
    congr 1
    ext x
    simp
  have h2 : (J.degree v : ℝ) + J.degree w ≤ #{x | J.Adj v x ∧ J.Adj w x} + Fintype.card U := by
    exact_mod_cast h1
  linarith [h v, h w]

theorem card_new_nbrs {U : Type*} [Fintype U] [DecidableEq U] (J P : SimpleGraph U)
    [DecidableRel J.Adj] [DecidableRel P.Adj] (v : U) :
    (J.degree v : ℝ) - P.degree v ≤ #{x | J.Adj v x ∧ ¬ P.Adj v x} := by
  have h1 : J.degree v ≤ #{x | J.Adj v x ∧ ¬ P.Adj v x} + P.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x
    simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    tauto
  have h2 : (J.degree v : ℝ) ≤ #{x | J.Adj v x ∧ ¬ P.Adj v x} + P.degree v := by
    exact_mod_cast h1
  linarith

theorem quasi_of_near {n ψ β d x : ℝ} (hn : 0 ≤ n) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hβ : 0 ≤ β)
    (hd : (1 - 2 * β) * n ≤ d) (hd' : d ≤ n) (hx : |x - ψ * d| ≤ β * n) :
    |x - ψ * n| ≤ 3 * β * n := by
  rw [abs_le] at hx ⊢
  have h1 : ψ * d ≤ ψ * n := mul_le_mul_of_nonneg_left hd' hψ0
  have h2 : ψ * (n - d) ≤ 1 * (n - d) := mul_le_mul_of_nonneg_right hψ1 (by linarith)
  have h3 : 0 ≤ β * n := mul_nonneg hβ hn
  constructor <;> nlinarith

theorem pairs_const {n ψ θ a b c T cap s : ℝ} (hn : 0 < n) (hψ : 1 / 25 ≤ ψ) (hθ : 0 < θ)
    (hθ' : θ ≤ 1 / 10 ^ 7) (ha : 1 / 25 * n ≤ a) (hb : 1 / 25 * n ≤ b)
    (hc : ψ * a * b - 4 * θ * n ^ 2 ≤ c) (hT : T ≤ 10 * θ ^ 2 * n) (hcap : cap ≤ θ * n)
    (hs : s ≤ 60 * θ * n) :
    3 * (n * T) + 2 * (cap * n) + 2 * (s * n) < c := by
  have h1 : (1 / 25 * n) * (1 / 25 * n) ≤ a * b := by
    apply mul_le_mul ha hb (by positivity) (by linarith [mul_pos (by norm_num : (0:ℝ) < 1 / 25) hn])
  have h2 : 1 / 25 * ((1 / 25 * n) * (1 / 25 * n)) ≤ ψ * (a * b) := by
    apply mul_le_mul hψ h1 (by positivity) (by linarith)
  have h3 : n * T ≤ n * (10 * θ ^ 2 * n) := mul_le_mul_of_nonneg_left hT hn.le
  have h4 : cap * n ≤ θ * n * n := mul_le_mul_of_nonneg_right hcap hn.le
  have h5 : s * n ≤ 60 * θ * n * n := mul_le_mul_of_nonneg_right hs hn.le
  have hn2 : 0 < n ^ 2 := by positivity
  have h6 : θ * n ^ 2 ≤ 1 / 10 ^ 7 * n ^ 2 := mul_le_mul_of_nonneg_right hθ' hn2.le
  have h7 : θ ^ 2 * n ^ 2 ≤ 1 / 10 ^ 7 * n ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hn2.le
    nlinarith
  nlinarith

theorem sat_const {n θ T cap s : ℝ} (hθ : 0 < θ)
    (hT : T ≤ 10 * θ ^ 2 * n) (hcap : θ * n < cap + 1) (hn : 0 < n) (hθn : 4 ≤ θ * n)
    (hs : 60 * θ * n < s + 1) :
    3 * (n * T) < (s + 1) * (cap - 1) := by
  have h3 : n * T ≤ n * (10 * θ ^ 2 * n) := mul_le_mul_of_nonneg_left hT hn.le
  have h1 : θ * n / 2 ≤ cap - 1 := by linarith
  have h2 : 60 * θ * n * (θ * n / 2) < (s + 1) * (cap - 1) := by
    apply mul_lt_mul hs h1 (by positivity)
    have : 0 < θ * n := by positivity
    linarith
  nlinarith

end Prescrito

open Prescrito

theorem prescribed_degrees (κ : ℝ) (hκ : 0 < κ) : ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ,
    ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]
      (φ : ℝ) (g : U → ℕ), N₀ ≤ Fintype.card U → 1 / 20 ≤ φ → φ ≤ 19 / 20 →
      (∀ v, (1 - β) * Fintype.card U ≤ J.degree v) →
      (∀ v, |(g v : ℝ) - φ * Fintype.card U| ≤ β * Fintype.card U) →
      Even (∑ v, g v) →
      ∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj), F ≤ J ∧ (∀ v, F.degree v = g v) ∧
        ∀ v w, v ≠ w →
          |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - φ ^ 2 * Fintype.card U| ≤ κ * Fintype.card U := by
  set θ : ℝ := min (κ / 100) (1 / 10 ^ 7) with hθdef
  have hθ : 0 < θ := by positivity
  have hθκ : θ ≤ κ / 100 := min_le_left _ _
  have hθ7 : θ ≤ 1 / 10 ^ 7 := min_le_right _ _
  have hβ : 0 < θ ^ 2 := by positivity
  have hβθ : θ ^ 2 ≤ 1 / 10 ^ 7 * θ := by nlinarith
  have hβ7 : θ ^ 2 ≤ 1 / 10 ^ 14 := by nlinarith
  obtain ⟨N₁, hN₁⟩ := random_subgraph (θ ^ 2) hβ (by linarith)
  refine ⟨θ ^ 2, hβ, max N₁ ⌈1 / θ ^ 2⌉₊, ?_⟩
  intro U _ _ J _ φ g hN hφ0 hφ1 hJ hg heven
  have hNN₁ : N₁ ≤ Fintype.card U := le_trans (le_max_left _ _) hN
  have hNr : 1 ≤ θ ^ 2 * Fintype.card U := by
    have h1 : 1 / θ ^ 2 ≤ Fintype.card U :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
    rw [div_le_iff₀ hβ] at h1
    linarith
  obtain ⟨P, hPd, hPJ, hP1, hP2⟩ := hN₁ U J (φ - 4 * θ ^ 2) hNN₁ (by linarith) (by linarith)
  set ψ : ℝ := φ - 4 * θ ^ 2 with hψdef
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hn0 : 0 < n := by
    by_contra h
    have : θ ^ 2 * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (not_lt.1 h)
    linarith
  have hθn : 4 ≤ θ * n := by nlinarith
  have hψ0 : 1 / 25 ≤ ψ := by linarith
  have hψ1 : ψ ≤ 19 / 20 := by linarith
  have hJn : ∀ v, (J.degree v : ℝ) ≤ n := by
    intro v
    rw [hn, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast card_le_univ _
  have hPdeg : ∀ v, |(P.degree v : ℝ) - ψ * n| ≤ 3 * θ ^ 2 * n := by
    intro v
    refine quasi_of_near hn0.le (by linarith) (by linarith) hβ.le ?_ (hJn v) (hP1 v)
    have := hJ v
    nlinarith
  have hψsq : ψ ^ 2 ≤ 1 := by nlinarith
  have hPcod : ∀ v w, v ≠ w →
      |(#{x | P.Adj v x ∧ P.Adj w x} : ℝ) - ψ ^ 2 * n| ≤ 3 * θ ^ 2 * n := by
    intro v w hvw
    refine quasi_of_near hn0.le (by positivity) hψsq hβ.le (codeg_ge J _ hJ v w) ?_ (hP2 v w hvw)
    rw [hn]
    exact_mod_cast card_le_univ _
  have hlow : ∀ v, (P.degree v : ℝ) + 0 ≤ g v ∧ (g v : ℝ) ≤ P.degree v + 10 * θ ^ 2 * n := by
    intro v
    have h1 := abs_le.1 (hPdeg v)
    have h2 := abs_le.1 (hg v)
    have h3 := abs_le.1 (hP1 v)
    have h4 : ψ * J.degree v ≤ ψ * n := mul_le_mul_of_nonneg_left (hJn v) (by linarith)
    have h5 : ψ * n = φ * n - 4 * (θ ^ 2 * n) := by rw [hψdef]; ring
    have h6 : 0 < θ ^ 2 * n := by positivity
    constructor <;> linarith
  have hle : ∀ v, P.degree v ≤ g v := by
    intro v
    have := (hlow v).1
    rw [add_zero] at this
    exact_mod_cast this
  have hTr : (⌊10 * θ ^ 2 * n⌋₊ : ℝ) ≤ 10 * θ ^ 2 * n := Nat.floor_le (by positivity)
  have hcapr : (⌊θ * n⌋₊ : ℝ) ≤ θ * n := Nat.floor_le (by positivity)
  have hcapr' : θ * n < ⌊θ * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hsr : (⌊60 * θ * n⌋₊ : ℝ) ≤ 60 * θ * n := Nat.floor_le (by positivity)
  have hsr' : 60 * θ * n < ⌊60 * θ * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hcap1 : 1 ≤ ⌊θ * n⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨F, hFd, hFJ, hF1, hF2⟩ := switching J P hPJ (fun v => g v - P.degree v)
    ⌊10 * θ ^ 2 * n⌋₊ ⌊θ * n⌋₊ ⌊60 * θ * n⌋₊
    (by
      intro v
      apply Nat.le_floor
      rw [Nat.cast_sub (hle v)]
      linarith [(hlow v).2])
    (by
      apply Nat.floor_mono
      have : 10 * θ ^ 2 ≤ θ := by linarith
      exact mul_le_mul_of_nonneg_right this hn0.le)
    (by
      have h1 : ∑ v, (g v - P.degree v) + ∑ v, P.degree v = ∑ v, g v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)
      have h2 : Even (∑ v, P.degree v) := by
        rw [P.sum_degrees_eq_twice_card_edges]
        exact even_two_mul _
      rw [← h1] at heven
      exact (Nat.even_add.1 heven).2 h2)
    (by
      have h := sat_const hθ hTr hcapr' hn0 hθn hsr'
      rw [hn] at h
      rw [← Nat.cast_lt (α := ℝ)]
      push_cast [Nat.cast_sub hcap1]
      exact h)
    (by
      intro v w
      have h1 : ∀ v, 1 / 25 * n ≤ (#{x | J.Adj v x ∧ ¬ P.Adj v x} : ℝ) := by
        intro v
        refine le_trans ?_ (card_new_nbrs J P v)
        have h2 := hJ v
        have h3 := (abs_le.1 (hPdeg v)).2
        have h4 : θ ^ 2 * n ≤ 1 / 10 ^ 14 * n := mul_le_mul_of_nonneg_right hβ7 hn0.le
        have h5 : ψ * n ≤ 19 / 20 * n := mul_le_mul_of_nonneg_right hψ1 hn0.le
        linarith
      have h2 := many_pairs P ψ θ (by linarith) (by linarith) hθ.le hNr hPdeg hPcod
        {x | J.Adj v x ∧ ¬ P.Adj v x} {x | J.Adj w x ∧ ¬ P.Adj w x}
      have h3 := pairs_const hn0 hψ0 hθ hθ7 (h1 v) (h1 w) h2 hTr hcapr hsr
      rw [hn] at h3
      have h4 : #{p ∈ ({x | J.Adj v x ∧ ¬ P.Adj v x} : Finset U) ×ˢ
          ({x | J.Adj w x ∧ ¬ P.Adj w x} : Finset U) | P.Adj p.1 p.2} =
          #{p : U × U | P.Adj p.1 p.2 ∧ (J.Adj v p.1 ∧ ¬ P.Adj v p.1) ∧
            (J.Adj w p.2 ∧ ¬ P.Adj w p.2)} := by
        congr 1
        ext p
        simp only [mem_filter, mem_product, mem_univ, true_and]
        tauto
      rw [h4] at h3
      exact_mod_cast h3)
  refine ⟨F, hFd, hFJ, ?_, ?_⟩
  · intro v
    rw [hF1 v]
    exact Nat.add_sub_cancel' (hle v)
  · intro v w hvw
    have h1 := abs_le.1 (card_codeg_sub_le F P _ hF2 v w)
    have h2 := abs_le.1 (hPcod v w hvw)
    have h3 : φ ^ 2 - ψ ^ 2 = 4 * θ ^ 2 * (φ + ψ) := by rw [hψdef]; ring
    have h4 : 0 ≤ (φ ^ 2 - ψ ^ 2) * n := by
      rw [h3]
      have : 0 ≤ φ + ψ := by linarith
      positivity
    have h5 : (φ ^ 2 - ψ ^ 2) * n ≤ 8 * θ ^ 2 * n := by
      rw [h3]
      apply mul_le_mul_of_nonneg_right _ hn0.le
      nlinarith
    have h6 : θ ^ 2 * n ≤ 1 / 10 ^ 7 * θ * n := mul_le_mul_of_nonneg_right hβθ hn0.le
    have h7 : θ * n ≤ κ / 100 * n := mul_le_mul_of_nonneg_right hθκ hn0.le
    have h8 : 0 < κ * n := by positivity
    rw [abs_le]
    constructor <;> linarith

end Erdos1017

end

section

open Finset

namespace Erdos1017.LemaA

section Lift

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def lift (g : α ↪ β) (𝒬 : Finset (Finset α)) : Finset (Finset β) :=
  𝒬.map (Finset.mapEmbedding g).toEmbedding

theorem mem_lift {g : α ↪ β} {𝒬 : Finset (Finset α)} {K : Finset β} :
    K ∈ lift g 𝒬 ↔ ∃ L ∈ 𝒬, L.map g = K := by
  simp [lift]

theorem card_lift (g : α ↪ β) (𝒬 : Finset (Finset α)) : #(lift g 𝒬) = #𝒬 := card_map _

theorem used_lift {g : α ↪ β} {𝒬 : Finset (Finset α)} {x y : β} :
    Used (lift g 𝒬) x y ↔ ∃ a b, g a = x ∧ g b = y ∧ Used 𝒬 a b := by
  constructor
  · rintro ⟨K, hK, hx, hy⟩
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hK
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact ⟨a, b, rfl, rfl, L, hL, ha, hb⟩
  · rintro ⟨a, b, rfl, rfl, L, hL, ha, hb⟩
    exact ⟨L.map g, mem_lift.2 ⟨L, hL, rfl⟩, mem_map_of_mem _ ha, mem_map_of_mem _ hb⟩

theorem mult_lift (g : α ↪ β) (𝒬 : Finset (Finset α)) (a : α) :
    mult (lift g 𝒬) (g a) = mult 𝒬 a := by
  unfold mult lift
  rw [filter_map, card_map]
  congr 1
  refine filter_congr fun L _ => ?_
  simp

theorem mult_lift_of_notMem (g : α ↪ β) (𝒬 : Finset (Finset α)) {x : β} (hx : ∀ a, g a ≠ x) :
    mult (lift g 𝒬) x = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  intro K hK hxK
  obtain ⟨L, _, rfl⟩ := mem_lift.1 hK
  obtain ⟨a, _, ha⟩ := mem_map.1 hxK
  exact hx a ha

theorem isPacking_lift {g : α ↪ β} {𝒬 : Finset (Finset α)} {G : SimpleGraph α} {G' : SimpleGraph β}
    (h : IsPacking G 𝒬) (hg : ∀ a b, G.Adj a b → G'.Adj (g a) (g b)) : IsPacking G' (lift g 𝒬) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hK
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact hg a b (h.clique L hL ha hb fun e => hxy (by rw [e]))
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hK
    rw [card_map]
    exact h.two_le L hL
  · intro K hK K' hK' hne
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hK
    obtain ⟨L', hL', rfl⟩ := mem_lift.1 hK'
    rw [← map_inter, card_map]
    exact h.inter L hL L' hL' fun e => hne (by rw [e])

end Lift

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem degree_eq_dg [DecidableRel G.Adj] (v : V) : G.degree v = dg G univ v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold dg
  congr 1
  ext y
  simp

theorem card_used_tri {𝒯 : Finset (Finset V)} (h : IsPacking G 𝒯) (h3 : ∀ T ∈ 𝒯, #T = 3) (v : V) :
    #{w | w ≠ v ∧ Used 𝒯 v w} = 2 * mult 𝒯 v := by
  have h1 : ({w | w ≠ v ∧ Used 𝒯 v w} : Finset V) =
      ({T ∈ 𝒯 | v ∈ T} : Finset (Finset V)).biUnion fun T => T.erase v := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨h1, T, hT, hv, hw⟩
      exact ⟨T, ⟨hT, hv⟩, h1, hw⟩
    · rintro ⟨T, ⟨hT, hv⟩, h1, hw⟩
      exact ⟨h1, T, hT, hv, hw⟩
  rw [h1, card_biUnion]
  · rw [sum_congr rfl fun T hT => ?_, sum_const, smul_eq_mul, mul_comm]
    · rfl
    · rw [card_erase_of_mem (mem_filter.1 hT).2, h3 T (mem_filter.1 hT).1]
  · intro T hT T' hT' hne
    have hT1 := mem_filter.1 (mem_coe.1 hT)
    have hT2 := mem_filter.1 (mem_coe.1 hT')
    change Disjoint (T.erase v) (T'.erase v)
    rw [disjoint_left]
    intro w hw hw'
    exact hne (h.eq_of_mem hT1.1 hT2.1 (ne_of_mem_erase hw) (mem_of_mem_erase hw) hT1.2
      (mem_of_mem_erase hw') hT2.2)

theorem degree_eq_two_mul_mult [DecidableRel G.Adj] {𝒯 : Finset (Finset V)} (h : IsPacking G 𝒯)
    (h3 : ∀ T ∈ 𝒯, #T = 3) (hall : ∀ x y, G.Adj x y → Used 𝒯 x y) (v : V) :
    G.degree v = 2 * mult 𝒯 v := by
  rw [← card_used_tri h h3 v, degree_eq_dg]
  unfold dg
  congr 1
  refine filter_congr fun w _ => ⟨fun hw => ⟨hw.ne', hall _ _ hw⟩, fun hw => ?_⟩
  exact h.adj_of_used hw.2 hw.1.symm

theorem mult_used_pairs [DecidableRel G.Adj] {𝒯 : Finset (Finset V)} (h : IsPacking G 𝒯)
    (h3 : ∀ T ∈ 𝒯, #T = 3) (v : V) :
    mult {p ∈ pairs G univ | ∃ K ∈ 𝒯, p ⊆ K} v = 2 * mult 𝒯 v := by
  rw [← card_used_tri h h3 v]
  unfold mult
  symm
  refine card_bij (fun y _ => {v, y}) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨h1, K, hK, hv, hy⟩ := hy
    simp only [mem_filter, pair_mem_pairs, mem_univ, true_and, mem_insert, true_or, and_true]
    refine ⟨h.clique K hK hv hy h1.symm, K, hK, ?_⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · intro y hy z hz hyz
    simp only [mem_filter, mem_univ, true_and] at hy hz
    have h1 : y ∈ ({v, z} : Finset V) := by rw [← hyz]; simp
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hy.1
    · exact h1
  · intro p hp
    simp only [mem_filter] at hp
    obtain ⟨⟨hp1, K, hK, hpK⟩, hv⟩ := hp
    obtain ⟨x, y, rfl, -, -, hxy⟩ := exists_of_mem_pairs hp1
    have hx : x ∈ K := hpK (by simp)
    have hy : y ∈ K := hpK (by simp)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨y, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hxy.ne', K, hK, hx, hy⟩, rfl⟩
    · exact ⟨x, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hxy.ne, K, hK, hy, hx⟩,
        pair_comm _ _⟩

theorem mult_filter_add (𝒬 : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p] (v : V) :
    mult {K ∈ 𝒬 | p K} v + mult {K ∈ 𝒬 | ¬ p K} v = mult 𝒬 v := by
  unfold mult
  rw [filter_filter, filter_filter, ← card_filter_add_card_filter_not (s := {K ∈ 𝒬 | v ∈ K}) p,
    filter_filter, filter_filter]
  congr 2 <;> exact filter_congr fun K _ => and_comm

theorem assemble [DecidableRel G.Adj] {𝒯 X : Finset (Finset V)} (δ : V → ℕ) (h : IsPacking G 𝒯)
    (h3 : ∀ T ∈ 𝒯, #T = 3) (hX : X ⊆ pairs G univ) (hX2 : #X ≤ 2)
    (hXT : ∀ p ∈ X, ∀ T ∈ 𝒯, ¬ p ⊆ T)
    (hδ : ∀ v, mult 𝒯 v + mult X v + δ v = G.degree v) :
    ∃ 𝒥 : Finset (Finset V), IsPacking G 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 3) ∧ (∀ v, mult 𝒥 v ≤ δ v) ∧
      2 * ∑ v, δ v + ∑ v, G.degree v ≤ 6 * gain 𝒥 + 4 := by
  classical
  set N := {p ∈ pairs G univ | ¬ ∃ K ∈ 𝒯, p ⊆ K} with hN
  have hXN : X ⊆ N := fun p hp => mem_filter.2 ⟨hX hp, by
    rintro ⟨K, hK, hpK⟩
    exact hXT p hp K hK hpK⟩
  set R := N \ X with hR
  have hRN : R ⊆ N := sdiff_subset
  have hRp : R ⊆ pairs G univ := hRN.trans (filter_subset _ _)
  have hRX : Disjoint R X := sdiff_disjoint
  have hRXN : R ∪ X = N := sdiff_union_of_subset hXN
  have hmN : ∀ v, 2 * mult 𝒯 v + mult N v = G.degree v := by
    intro v
    rw [← mult_used_pairs h h3 v, hN, mult_filter_add, mult_pairs (mem_univ v), degree_eq_dg]
  have hmR : ∀ v, mult R v + mult X v = mult N v := by
    intro v
    rw [← mult_union hRX, hRXN]
  have hcN : 3 * #𝒯 + #N = #(pairs G univ) := by
    rw [← card_filter_add_card_filter_not (s := pairs G univ) (fun p => ∃ K ∈ 𝒯, p ⊆ K),
      h.card_used_pairs univ (fun K _ => subset_univ K), sum_congr rfl fun K hK => by rw [h3 K hK],
      sum_const, smul_eq_mul, mul_comm]
    rfl
  have hcR : #R + #X = #N := by rw [← card_union_of_disjoint hRX, hRXN]
  have hpR : IsPacking G R := (isPacking_pairs univ).subset hRp
  obtain ⟨hJ, hd⟩ := h.union hpR (by
    rintro x y hxy ⟨K, hK, hx, hy⟩ ⟨p, hp, hx', hy'⟩
    have h1 := mem_filter.1 (hRN hp)
    refine h1.2 ⟨K, hK, ?_⟩
    have h2 : ({x, y} : Finset V) = p := by
      apply eq_of_subset_of_card_le
      · intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
      · rw [(mem_pairs.1 h1.1).2.1, card_pair hxy]
    rw [← h2]
    intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption)
  refine ⟨𝒯 ∪ R, hJ, ?_, ?_, ?_⟩
  · intro J hJ
    rcases mem_union.1 hJ with hJ | hJ
    · exact (h3 J hJ).le
    · exact (mem_pairs.1 (hRp hJ)).2.1.le.trans (by norm_num)
  · intro v
    rw [mult_union hd]
    have h1 := hmN v
    have h2 := hmR v
    have h4 := hδ v
    omega
  · rw [gain_union hd]
    have g1 : gain 𝒯 = 2 * #𝒯 := by
      unfold gain
      rw [sum_congr rfl fun K hK => by rw [h3 K hK], sum_const, smul_eq_mul, mul_comm]
    have g2 : gain R = #R := by
      unfold gain
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun K hK => by rw [(mem_pairs.1 (hRp hK)).2.1]
    have s1 : ∑ v, mult 𝒯 v = 3 * #𝒯 := by
      rw [sum_mult, sum_congr rfl fun K hK => h3 K hK, sum_const, smul_eq_mul, mul_comm]
    have s2 : ∑ v, mult X v = 2 * #X := by
      rw [sum_mult, sum_congr rfl fun K hK => (mem_pairs.1 (hX hK)).2.1, sum_const, smul_eq_mul,
        mul_comm]
    have s3 : ∑ v, G.degree v = 2 * #(pairs G univ) := by
      rw [two_mul_card_pairs]
      exact sum_congr rfl fun v _ => degree_eq_dg v
    have s4 : ∑ v, mult 𝒯 v + ∑ v, mult X v + ∑ v, δ v = ∑ v, G.degree v := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => hδ v
    rw [g1, g2]
    omega

end Erdos1017.LemaA

end

section

open Finset

namespace Erdos1017.LemaA

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

structure Fam (H : SimpleGraph V) (Z : Finset V) (𝒯 : Finset (Finset V)) : Prop where
  pack : IsPacking H 𝒯
  three : ∀ T ∈ 𝒯, #T = 3
  one : ∀ T ∈ 𝒯, ∃ z ∈ Z, z ∈ T ∧ ∀ w ∈ T, w ∈ Z → w = z

theorem Fam.mult_le {Z : Finset V} {𝒯 : Finset (Finset V)} (h : Fam H Z 𝒯) {x : V} (hx : x ∉ Z) :
    mult 𝒯 x ≤ #Z := by
  unfold mult
  refine card_le_card_of_forall_subsingleton (fun T z => z ∈ T) ?_ ?_
  · intro T hT
    obtain ⟨z, hz, hzT, -⟩ := h.one T (mem_filter.1 hT).1
    exact ⟨z, hz, hzT⟩
  · rintro z hz T ⟨hT, hzT⟩ T' ⟨hT', hzT'⟩
    have h1 := mem_filter.1 hT
    have h2 := mem_filter.1 hT'
    have hne : x ≠ z := by rintro rfl; exact hx hz
    exact h.pack.eq_of_mem h1.1 h2.1 hne h1.2 hzT h2.2 hzT'

theorem Fam.extend [DecidableRel H.Adj] {Z : Finset V} {𝒯 : Finset (Finset V)} (h : Fam H Z 𝒯)
    {b : ℕ} (hb : ∀ x ∉ Z, ndg H univ x ≤ b) {z : V} (hz : z ∈ Z)
    (hd : 2 * mult 𝒯 z + b + 2 * #Z + 2 ≤ dg H Zᶜ z) :
    ∃ x x', x ∉ Z ∧ x' ∉ Z ∧ Fam H Z (insert {z, x, x'} 𝒯) ∧ ({z, x, x'} : Finset V) ∉ 𝒯 := by
  classical
  have hu := card_used_tri h.pack h.three
  have hB : b + 2 * #Z + 2 ≤ #({w ∈ Zᶜ | H.Adj z w} \ (univ.filter fun w => w ≠ z ∧ Used 𝒯 z w)) := by
    have h1 := le_card_sdiff (univ.filter fun w => w ≠ z ∧ Used 𝒯 z w) ({w ∈ Zᶜ | H.Adj z w})
    rw [hu z] at h1
    unfold dg at hd
    omega
  obtain ⟨x, hx⟩ : ({w ∈ Zᶜ | H.Adj z w} \ (univ.filter fun w => w ≠ z ∧ Used 𝒯 z w) : Finset V).Nonempty := by
    rw [← card_pos]; omega
  have hx0 := hx
  simp only [mem_sdiff, mem_filter, mem_compl, mem_univ, true_and, not_and] at hx0
  obtain ⟨⟨hxZ, hzx⟩, hzxu⟩ := hx0
  have hC : 0 < #(({w ∈ Zᶜ | H.Adj z w} \ (univ.filter fun w => w ≠ z ∧ Used 𝒯 z w)) \
      ((univ.filter fun w => ¬ H.Adj x w) ∪ (univ.filter fun w => w ≠ x ∧ Used 𝒯 x w))) := by
    have h1 := le_card_sdiff ((univ.filter fun w => ¬ H.Adj x w) ∪ (univ.filter fun w => w ≠ x ∧ Used 𝒯 x w) : Finset V)
      ({w ∈ Zᶜ | H.Adj z w} \ (univ.filter fun w => w ≠ z ∧ Used 𝒯 z w))
    have h2 := card_union_le (univ.filter fun w => ¬ H.Adj x w) (univ.filter fun w => w ≠ x ∧ Used 𝒯 x w)
    rw [hu x] at h2
    have h3 := h.mult_le hxZ
    have h4 := hb x hxZ
    unfold ndg at h4
    omega
  obtain ⟨x', hx'⟩ := card_pos.1 hC
  simp only [mem_sdiff, mem_filter, mem_compl, mem_univ, true_and, not_and, mem_union, not_or,
    not_not] at hx'
  obtain ⟨⟨⟨hxZ', hzx'⟩, hzxu'⟩, hxx', hxxu'⟩ := hx'
  have n1 : ¬ Used 𝒯 z x := hzxu hzx.ne'
  have n2 : ¬ Used 𝒯 z x' := hzxu' hzx'.ne'
  have n3 : ¬ Used 𝒯 x x' := hxxu' hxx'.ne'
  have hK : ∀ a ∈ ({z, x, x'} : Finset V), ∀ c ∈ ({z, x, x'} : Finset V), a ≠ c → ¬ Used 𝒯 a c := by
    intro a ha c hc hac
    simp only [mem_insert, mem_singleton] at ha hc
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hac
      | assumption
      | (rw [used_comm]; assumption)
  have h3 : #({z, x, x'} : Finset V) = 3 := card_eq_three.2 ⟨z, x, x', hzx.ne, hzx'.ne, hxx'.ne, rfl⟩
  have hcl : H.IsClique ({z, x, x'} : Finset V) :=
    (SimpleGraph.is3Clique_triple_iff.2 ⟨hzx, hzx', hxx'⟩).isClique
  have hn : ({z, x, x'} : Finset V) ∉ 𝒯 := notMem_of_not_used (by rw [h3]; norm_num) hK
  refine ⟨x, x', hxZ, hxZ', ⟨h.pack.insert hcl (by rw [h3]; norm_num) hK, ?_, ?_⟩, hn⟩
  · intro T hT
    rcases mem_insert.1 hT with rfl | hT
    exacts [h3, h.three T hT]
  · intro T hT
    rcases mem_insert.1 hT with rfl | hT
    · refine ⟨z, hz, by simp, ?_⟩
      intro w hw hwZ
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact absurd hwZ hxZ
      · exact absurd hwZ hxZ'
    · exact h.one T hT

theorem exists_fam [DecidableRel H.Adj] (Z : Finset V) (y : V → ℕ) (b : ℕ)
    (hb : ∀ x ∉ Z, ndg H univ x ≤ b) (hd : ∀ z ∈ Z, 2 * y z + b + 2 * #Z ≤ dg H Zᶜ z) :
    ∃ 𝒯, Fam H Z 𝒯 ∧ ∀ z ∈ Z, mult 𝒯 z = y z := by
  classical
  have h0 : (univ.filter fun 𝒯 : Finset (Finset V) => Fam H Z 𝒯 ∧ ∀ z ∈ Z, mult 𝒯 z ≤ y z).Nonempty :=
    ⟨∅, by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨⟨IsPacking.empty, by simp, by simp⟩, fun z _ => by simp [mult]⟩⟩
  obtain ⟨𝒯, h𝒯, hmax⟩ := exists_max_image _ (fun 𝒯 => #𝒯) h0
  simp only [mem_filter, mem_univ, true_and] at h𝒯 hmax
  refine ⟨𝒯, h𝒯.1, fun z hz => ?_⟩
  by_contra hne
  have hlt : mult 𝒯 z + 1 ≤ y z := by
    have := h𝒯.2 z hz
    omega
  obtain ⟨x, x', hx, hx', hF, hn⟩ := h𝒯.1.extend hb hz (by have := hd z hz; omega)
  have h1 := hmax _ ⟨hF, by
    intro z' hz'
    rw [mult_insert hn]
    by_cases e : z' = z
    · subst e
      split_ifs <;> omega
    · rw [ite_eq_right]
      · exact h𝒯.2 z' hz'
      · simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact e rfl
        · exact hx hz'
        · exact hx' hz'⟩
  rw [card_insert_of_notMem hn] at h1
  omega

end Erdos1017.LemaA

end

section

open Finset

namespace Erdos1017.LemaA

section Dens

variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

theorem density_nonneg : 0 ≤ density F := by unfold density; positivity

theorem density_le_one : density F ≤ 1 := by
  unfold density
  refine div_le_one_of_le₀ ?_ (by positivity)
  have := F.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem density_mul (hn : 2 ≤ n) :
    density F * (n * (n - 1)) = ∑ v, (F.degree v : ℝ) := by
  have h1 := F.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, (F.degree v : ℝ) = 2 * (#F.edgeFinset : ℝ) := by exact_mod_cast h1
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [h2]
  unfold density
  rw [Nat.cast_choose_two]
  have h4 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (n : ℝ) ≠ 0 := by linarith
  field_simp

theorem density_close {φ κ : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ * n)
    (hd : ∀ v, |(F.degree v : ℝ) - φ * n| ≤ κ * n) : |density F - φ| ≤ 2 * κ := by
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 := density_mul F hn
  have h2 : |∑ v, (F.degree v : ℝ) - φ * n * n| ≤ κ * n * n := by
    have e1 : ∑ v, (F.degree v : ℝ) - φ * n * n = ∑ v : Fin n, ((F.degree v : ℝ) - φ * n) := by
      rw [sum_sub_distrib]
      simp
      ring
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => hd v).trans ?_)
    simp
    exact le_of_eq (by ring)
  have h4 := density_nonneg F
  have h5 := density_le_one F
  rw [← h1] at h2
  set d := density F
  have h6 : |d * (n - 1) - φ * n| ≤ κ * n := by
    have e2 : d * (n * (n - 1)) - φ * n * n = (d * (n - 1) - φ * n) * n := by ring
    rw [e2, abs_mul, abs_of_pos h0] at h2
    exact le_of_mul_le_mul_right h2 h0
  have h7 := abs_le.1 h6
  have h8 : |(d - φ) * n| ≤ 2 * κ * n := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos h0] at h8
  exact le_of_mul_le_mul_right h8 h0

theorem typical {φ₀ φ κ : ℝ} (hφ₀ : 0 < φ₀) (hφ : φ₀ ≤ φ) (hφ1 : φ ≤ 1) (hκ0 : 0 < κ)
    (hκ4 : κ ≤ φ₀ / 4) (hd : |density F - φ| ≤ 2 * κ)
    (h1 : ∀ v, |(F.degree v : ℝ) - φ * n| ≤ κ * n)
    (h2 : ∀ v w, v ≠ w → |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - φ ^ 2 * n| ≤ κ * n) :
    IsCHTypical F (20 * κ / φ₀ ^ 2) 2 := by
  intro S hS
  have hd0 := density_nonneg F
  have hd1 := density_le_one F
  have hn : (0 : ℝ) ≤ n := by positivity
  have hd2 := abs_le.1 hd
  have hlow : φ₀ / 2 ≤ density F := by linarith
  set d := density F
  have hφ01 : φ₀ ≤ 1 := hφ.trans hφ1
  have key : 5 * κ ≤ 20 * κ / φ₀ ^ 2 * d ^ 2 := by
    have : (φ₀ / 2) ^ 2 ≤ d ^ 2 := by gcongr
    calc 5 * κ = 20 * κ / φ₀ ^ 2 * (φ₀ / 2) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have key1 : 5 * κ ≤ 20 * κ / φ₀ ^ 2 * d := by
    refine key.trans ?_
    have : d ^ 2 ≤ d := by nlinarith
    gcongr
  have hc : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
  rcases hc with hc | hc | hc
  · rw [card_eq_zero] at hc
    subst hc
    simp [commonNbhd]
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hc
    have e1 : #(commonNbhd F {v}) = F.degree v := by
      rw [degree_eq_dg]
      unfold commonNbhd dg
      congr 1
      ext x
      simp
    rw [e1, card_singleton, pow_one, Nat.cast_one, one_mul]
    have h3 := abs_le.1 (h1 v)
    have h4 : 5 * κ * n ≤ 20 * κ / φ₀ ^ 2 * d * n := by gcongr
    rw [← mul_assoc]
    refine le_trans ?_ h4
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 hc
    have e1 : commonNbhd F {v, w} = ({x | F.Adj v x ∧ F.Adj w x} : Finset (Fin n)) := by
      unfold commonNbhd
      ext x
      simp
    rw [e1, card_pair hvw]
    have h3 := abs_le.1 (h2 v w hvw)
    have h4 : 5 * κ * n ≤ 20 * κ / φ₀ ^ 2 * d ^ 2 * n := by gcongr
    have h5 : |φ ^ 2 - d ^ 2| ≤ 4 * κ := by
      rw [abs_le]
      constructor <;> nlinarith
    have h6 := abs_le.1 h5
    push_cast
    have h7 : |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - d ^ 2 * n| ≤ 5 * κ * n := by
      rw [abs_le]
      constructor <;> nlinarith
    refine h7.trans (h4.trans ?_)
    have h8 : 0 ≤ 20 * κ / φ₀ ^ 2 * d ^ 2 * n := by positivity
    linarith

end Dens

theorem decompose_aux (c₀ : ℝ) (hc₀ : 0 < c₀) (n₀ m : ℕ) (s : ℝ) (hs : 0 < s)
    (hK : ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      (∀ v, Even (G.degree v)) → 3 ∣ G.edgeFinset.card → IsCHTypical G c 2 →
      (n : ℝ) ^ (-s) < density G → c ≤ c₀ * density G ^ m →
      ∃ D : Finset (Finset (Fin n)), (∀ T ∈ D, T ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0)
    (φ₀ : ℝ) (hφ₀ : 0 < φ₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ,
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (φ : ℝ),
        N₀ ≤ n → φ₀ ≤ φ → φ ≤ 1 → (∀ v, Even (F.degree v)) →
        3 ∣ #F.edgeFinset →
        (∀ v, |(F.degree v : ℝ) - φ * n| ≤ κ * n) →
        (∀ v w, v ≠ w → |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - φ ^ 2 * n| ≤ κ * n) →
        ∃ 𝒯 : Finset (Finset (Fin n)), IsPacking F 𝒯 ∧ (∀ T ∈ 𝒯, #T = 3) ∧
          ∀ x y, F.Adj x y → Used 𝒯 x y := by
  have hq : 0 < (φ₀ / 2) ^ m := by positivity
  set q := (φ₀ / 2) ^ m with hqdef
  set κ := min (φ₀ / 4) (c₀ * q * φ₀ ^ 2 / 20) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ φ₀ / 4 := min_le_left _ _
  have hκ2 : κ ≤ c₀ * q * φ₀ ^ 2 / 20 := min_le_right _ _
  have hlim : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → (n : ℝ) ^ (-s) < φ₀ / 2 := by
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((φ₀ / 2) ^ (-(1 / s)))
    refine ⟨n₁, fun n hn => ?_⟩
    have h1 : (φ₀ / 2) ^ (-(1 / s)) < n := hn₁.trans_le (by exact_mod_cast hn)
    have h2 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos (by positivity) _) h1
      (neg_neg_of_pos hs)
    rwa [← Real.rpow_mul (by positivity), neg_mul_neg, one_div_mul_cancel hs.ne',
      Real.rpow_one] at h2
  obtain ⟨n₁, hn₁⟩ := hlim
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (1 / κ)
  refine ⟨κ, hκ, n₀ + n₁ + n₂ + 2, ?_⟩
  intro n F _ φ hn hφ hφ1 heven h3 hdeg hcod
  have hn2 : 1 ≤ κ * n := by
    have h1 : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    have h2 : 1 / κ ≤ n := hn₂.trans h1
    rw [div_le_iff₀ hκ] at h2
    linarith
  have hd := density_close F (by omega) hn2 hdeg
  have hlow : φ₀ / 2 ≤ density F := by
    have := abs_le.1 hd
    linarith
  obtain ⟨D, hD1, hD2⟩ := hK n (by omega) F (20 * κ / φ₀ ^ 2) heven h3
    (typical F hφ₀ hφ hφ1 hκ hκ1 hd hdeg hcod) ((hn₁ n (by omega)).trans_le hlow) (by
      have h1 : q ≤ density F ^ m := pow_le_pow_left₀ (by positivity) hlow m
      calc 20 * κ / φ₀ ^ 2 ≤ 20 * (c₀ * q * φ₀ ^ 2 / 20) / φ₀ ^ 2 := by gcongr
        _ = c₀ * q := by field_simp
        _ ≤ _ := by gcongr)
  have hsub : ∀ {x y : Fin n} {T : Finset (Fin n)}, x ∈ T → y ∈ T → {x, y} ⊆ T := by
    intro x y T hx hy z
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> assumption
  refine ⟨D, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro T hT
    exact (SimpleGraph.mem_cliqueFinset_iff.1 (hD1 T hT)).isClique
  · intro T hT
    rw [(SimpleGraph.mem_cliqueFinset_iff.1 (hD1 T hT)).card_eq]
    norm_num
  · intro T hT T' hT' hne
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    have h1 := hD2 x y hxy
    have h2 : cover D {x, y} ≤ 1 := by
      rw [h1]; split_ifs <;> norm_num
    unfold cover at h2
    rw [card_le_one] at h2
    exact hne (h2 T (mem_filter.2 ⟨hT, hsub hx hy⟩) T' (mem_filter.2 ⟨hT', hsub hx' hy'⟩))
  · intro T hT
    exact (SimpleGraph.mem_cliqueFinset_iff.1 (hD1 T hT)).card_eq
  · intro x y hxy
    have h1 := hD2 x y hxy.ne
    rw [ite_eq_left hxy] at h1
    unfold cover at h1
    obtain ⟨T, hT⟩ := card_pos.1 (by rw [h1]; norm_num)
    have h2 := mem_filter.1 hT
    exact ⟨T, h2.1, h2.2 (by simp), h2.2 (by simp)⟩

end Erdos1017.LemaA

namespace Erdos1017

theorem LemaA.decompose_typical (hK : KeevashTriangleDecomposition) (φ₀ : ℝ) (hφ₀ : 0 < φ₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ,
      ∀ (U : Type) [Fintype U] [DecidableEq U] (F : SimpleGraph U) [DecidableRel F.Adj] (φ : ℝ),
        N₀ ≤ Fintype.card U → φ₀ ≤ φ → φ ≤ 1 → (∀ v, Even (F.degree v)) →
        3 ∣ #F.edgeFinset →
        (∀ v, |(F.degree v : ℝ) - φ * Fintype.card U| ≤ κ * Fintype.card U) →
        (∀ v w, v ≠ w →
          |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - φ ^ 2 * Fintype.card U| ≤ κ * Fintype.card U) →
        ∃ 𝒯 : Finset (Finset U), IsPacking F 𝒯 ∧ (∀ T ∈ 𝒯, #T = 3) ∧
          ∀ x y, F.Adj x y → Used 𝒯 x y := by
  obtain ⟨c₀, hc₀, n₀, hn₀⟩ := hK
  obtain ⟨κ, hκ, N₀, h⟩ := LemaA.decompose_aux c₀ hc₀ n₀ (10 ^ 6) (1 / 10 ^ 7) (by positivity)
    hn₀ φ₀ hφ₀
  refine ⟨κ, hκ, N₀, ?_⟩
  intro U _ _ F _ φ hN hφ hφ1 heven h3 hdeg hcod
  let e := (Fintype.equivFin U).symm
  let F' : SimpleGraph (Fin (Fintype.card U)) := F.comap e
  let i : F' ≃g F := SimpleGraph.Iso.comap e F
  letI : DecidableRel F'.Adj := Classical.decRel _
  have hdg : ∀ a, F'.degree a = F.degree (e a) := fun a => (i.degree_eq a).symm
  obtain ⟨𝒯, h1, h2, h4⟩ := h (Fintype.card U) F' φ hN hφ hφ1
    (fun a => by rw [hdg]; exact heven _) (by rw [i.card_edgeFinset_eq]; exact h3)
    (fun a => by rw [hdg]; exact hdeg _) (fun a b hab => by
      have h5 := hcod (e a) (e b) fun h => hab (e.injective h)
      have h6 : #{x | F'.Adj a x ∧ F'.Adj b x} = #{x | F.Adj (e a) x ∧ F.Adj (e b) x} := by
        refine card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact hx
        · intro x _ y _ hxy
          exact e.injective hxy
        · intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          simp only [mem_filter, mem_univ, true_and]
          change F.Adj (e a) (e (e.symm y)) ∧ F.Adj (e b) (e (e.symm y))
          rw [e.apply_symm_apply]
          exact hy
      rw [h6]
      exact h5)
  refine ⟨LemaA.lift e.toEmbedding 𝒯, LemaA.isPacking_lift h1 fun a b hab => hab, ?_, ?_⟩
  · intro T hT
    obtain ⟨L, hL, rfl⟩ := LemaA.mem_lift.1 hT
    rw [card_map]
    exact h2 L hL
  · intro x y hxy
    refine LemaA.used_lift.2 ⟨e.symm x, e.symm y, e.apply_symm_apply x, e.apply_symm_apply y, ?_⟩
    apply h4
    change F.Adj (e (e.symm x)) (e (e.symm y))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hxy

end Erdos1017

end

section

open Finset

namespace Erdos1017.LemaA

section Quita

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pack_mono {G G' : SimpleGraph V} (hle : G ≤ G') {𝒬 : Finset (Finset V)}
    (h : IsPacking G 𝒬) : IsPacking G' 𝒬 :=
  ⟨fun K hK => (h.clique K hK).mono hle, h.two_le, h.inter⟩

def quita (J : SimpleGraph V) (X : Finset (Finset V)) : SimpleGraph V where
  Adj x y := J.Adj x y ∧ {x, y} ∉ X
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

instance (J : SimpleGraph V) [DecidableRel J.Adj] (X : Finset (Finset V)) :
    DecidableRel (quita J X).Adj := fun x y => inferInstanceAs (Decidable (J.Adj x y ∧ {x, y} ∉ X))

theorem degree_quita (J : SimpleGraph V) [DecidableRel J.Adj] {X : Finset (Finset V)}
    (hX : X ⊆ pairs J univ) (v : V) : (quita J X).degree v + mult X v = J.degree v := by
  have h1 : pairs (quita J X) univ = pairs J univ \ X := by
    ext p
    rw [mem_sdiff]
    constructor
    · intro hp
      obtain ⟨x, y, rfl, -, -, h⟩ := exists_of_mem_pairs hp
      exact ⟨pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, h.1⟩, h.2⟩
    · rintro ⟨hp, hpX⟩
      obtain ⟨x, y, rfl, -, -, h⟩ := exists_of_mem_pairs hp
      exact pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, h, hpX⟩
  rw [degree_eq_dg, degree_eq_dg, ← mult_pairs (mem_univ v), ← mult_pairs (mem_univ v), h1,
    ← mult_union sdiff_disjoint, sdiff_union_of_subset hX]

end Quita

theorem core (hK : KeevashTriangleDecomposition) : ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ,
    ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]
      (φ : ℝ) (t : U → ℕ), N₀ ≤ Fintype.card U → 1 / 20 ≤ φ → φ ≤ 19 / 20 →
      (∀ v, (1 - β) * Fintype.card U ≤ J.degree v) →
      (∀ v, |2 * (t v : ℝ) - φ * Fintype.card U| ≤ β * Fintype.card U) →
      ∃ 𝒯 X : Finset (Finset U), IsPacking J 𝒯 ∧ (∀ T ∈ 𝒯, #T = 3) ∧ X ⊆ pairs J univ ∧
        #X ≤ 2 ∧ (∀ p ∈ X, ∀ T ∈ 𝒯, ¬ p ⊆ T) ∧ ∀ v, mult 𝒯 v + mult X v = t v := by
  obtain ⟨κ, hκ, N₁, h₁⟩ := decompose_typical hK (1 / 20) (by norm_num)
  obtain ⟨β₁, hβ₁, N₂, h₂⟩ := prescribed_degrees κ hκ
  set β := min (min β₁ κ) (1 / 100) / 2 with hβdef
  have hβ : 0 < β := by positivity
  have b1 : 2 * β ≤ β₁ := by
    have : min (min β₁ κ) (1 / 100) ≤ β₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have b2 : 2 * β ≤ κ := by
    have : min (min β₁ κ) (1 / 100) ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have b3 : 2 * β ≤ 1 / 100 := by
    have : min (min β₁ κ) (1 / 100) ≤ 1 / 100 := min_le_right _ _
    linarith
  clear_value β
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (4 / β)
  refine ⟨β, hβ, N₁ + N₂ + N₃ + 1000, ?_⟩
  intro U _ _ J _ φ t hN hφ1 hφ2 hJ ht
  have n4 : 4 ≤ β * Fintype.card U := by
    have h1 : (N₃ : ℝ) ≤ Fintype.card U := by exact_mod_cast (by omega : N₃ ≤ Fintype.card U)
    have h2 := hN₃.trans h1
    rw [div_le_iff₀ hβ] at h2
    linarith
  have n5 : (1000 : ℝ) ≤ Fintype.card U := by exact_mod_cast (by omega : 1000 ≤ Fintype.card U)
  have hN1 : N₁ ≤ Fintype.card U := by omega
  have hN2 : N₂ ≤ Fintype.card U := by omega
  have hne : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  set N : ℝ := (Fintype.card U : ℝ) with hNdef
  have b4 : β * N ≤ 1 / 200 * N := by gcongr; linarith
  have ht2 : ∀ v, 2 ≤ t v := by
    intro v
    have h1 := (abs_le.1 (ht v)).1
    have h2 : 1 / 20 * N ≤ φ * N := by gcongr
    have h3 : (2 : ℝ) ≤ t v := by linarith
    exact_mod_cast h3
  have hr : (3 - (∑ v, t v) % 3) % 3 ≤ #(pairs J univ) := by
    obtain ⟨v⟩ := hne
    have h1 : mult (pairs J univ) v ≤ #(pairs J univ) := card_filter_le _ _
    rw [mult_pairs (mem_univ v), ← degree_eq_dg] at h1
    have h2 := hJ v
    have h3 : (2 : ℝ) ≤ J.degree v := by linarith
    have h4 : 2 ≤ J.degree v := by exact_mod_cast h3
    omega
  obtain ⟨X, hX, hXr⟩ := exists_subset_card_eq hr
  have hX2 : #X ≤ 2 := by omega
  have hmX : ∀ v, mult X v ≤ 2 := fun v => (card_filter_le _ _).trans hX2
  have hg : ∀ v, ((2 * (t v - mult X v) : ℕ) : ℝ) = 2 * (t v : ℝ) - 2 * mult X v := by
    intro v
    rw [Nat.cast_mul, Nat.cast_sub ((hmX v).trans (ht2 v))]
    push_cast
    ring
  have hg2 : ∀ v, |((2 * (t v - mult X v) : ℕ) : ℝ) - φ * N| ≤ 2 * β * N := by
    intro v
    rw [hg]
    have h1 := abs_le.1 (ht v)
    have h2 : (mult X v : ℝ) ≤ 2 := by exact_mod_cast hmX v
    have h3 : (0 : ℝ) ≤ mult X v := by positivity
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨F, hdec, hle, hdeg, hcod⟩ := h₂ U (quita J X) φ (fun v => 2 * (t v - mult X v)) hN2
    hφ1 hφ2 (fun v => by
      have h1 := degree_quita J hX v
      have h2 : ((quita J X).degree v : ℝ) + mult X v = J.degree v := by exact_mod_cast h1
      have h3 : (mult X v : ℝ) ≤ 2 := by exact_mod_cast hmX v
      have h4 := hJ v
      have h5 : 2 * β * N ≤ β₁ * N := by gcongr
      linarith) (fun v => (hg2 v).trans (by gcongr)) (by rw [← mul_sum]; exact even_two_mul _)
  have hE : #F.edgeFinset + 2 * #X = ∑ v, t v := by
    have h1 := F.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => hdeg v, ← mul_sum] at h1
    have h2 : ∑ v, mult X v = 2 * #X := by
      rw [sum_mult, sum_congr rfl fun K hK => (mem_pairs.1 (hX hK)).2.1, sum_const, smul_eq_mul,
        mul_comm]
    have h3 : ∑ v, (t v - mult X v) + ∑ v, mult X v = ∑ v, t v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => Nat.sub_add_cancel ((hmX v).trans (ht2 v))
    omega
  obtain ⟨𝒯, p1, p2, p3⟩ := h₁ U F φ hN1 hφ1 (hφ2.trans (by norm_num))
    (fun v => by rw [hdeg]; exact even_two_mul _) (by omega)
    (fun v => by rw [hdeg]; exact (hg2 v).trans (by gcongr)) hcod
  refine ⟨𝒯, X, pack_mono (hle.trans fun x y h => h.1) p1, p2, hX, hX2, ?_, ?_⟩
  · intro p hp T hT hpT
    obtain ⟨x, y, rfl, -, -, hxy⟩ := exists_of_mem_pairs (hX hp)
    exact (hle (p1.adj_of_used ⟨T, hT, hpT (by simp), hpT (by simp)⟩ hxy.ne)).2 hp
  · intro v
    have h1 := degree_eq_two_mul_mult p1 p2 p3 v
    rw [hdeg] at h1
    have h2 := hmX v
    have h3 := ht2 v
    omega

end Erdos1017.LemaA

end

section

open Finset

namespace Erdos1017.LemaA

variable {V : Type*} [Fintype V] [DecidableEq V]

def resto (H : SimpleGraph V) (Z : Finset V) (𝒯 : Finset (Finset V)) :
    SimpleGraph {w : V // w ∉ Z} where
  Adj a b := H.Adj a b ∧ ¬ Used 𝒯 a.1 b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hu => h.2 hu.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (H : SimpleGraph V) [DecidableRel H.Adj] (Z : Finset V) (𝒯 : Finset (Finset V)) :
    DecidableRel (resto H Z 𝒯).Adj :=
  fun a b => inferInstanceAs (Decidable (H.Adj a b ∧ ¬ Used 𝒯 a.1 b.1))

variable {H : SimpleGraph V}

theorem degree_resto [DecidableRel H.Adj] {Z : Finset V} {𝒯 : Finset (Finset V)}
    (h : Fam H Z 𝒯) (a : {w : V // w ∉ Z}) :
    H.degree a.1 ≤ (resto H Z 𝒯).degree a + 3 * #Z := by
  have h1 : (univ.filter fun w => H.Adj a.1 w) ⊆
      (Z ∪ (univ.filter fun w => w ≠ a.1 ∧ Used 𝒯 a.1 w)) ∪
        (univ.filter fun b => (resto H Z 𝒯).Adj a b).map (Function.Embedding.subtype _) := by
    intro w hw
    have hw := (mem_filter.1 hw).2
    by_cases hZ : w ∈ Z
    · exact mem_union_left _ (mem_union_left _ hZ)
    by_cases hu : Used 𝒯 a.1 w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hw.ne', hu⟩))
    · refine mem_union_right _ (mem_map.2 ⟨⟨w, hZ⟩, mem_filter.2 ⟨mem_univ _, hw, hu⟩, rfl⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_union_le Z (univ.filter fun w => w ≠ a.1 ∧ Used 𝒯 a.1 w)
  rw [card_map] at h2
  rw [card_used_tri h.pack h.three] at h3
  have h4 := h.mult_le a.2
  rw [degree_eq_dg, degree_eq_dg]
  unfold dg
  omega

theorem dg_compl [DecidableRel H.Adj] (Z : Finset V) (v : V) :
    H.degree v ≤ dg H Zᶜ v + #Z := by
  have h1 : (univ.filter fun w => H.Adj v w) ⊆ (Zᶜ.filter fun w => H.Adj v w) ∪ Z := by
    intro w hw
    have hw := (mem_filter.1 hw).2
    by_cases hZ : w ∈ Z
    · exact mem_union_right _ hZ
    · exact mem_union_left _ (mem_filter.2 ⟨mem_compl.2 hZ, hw⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [degree_eq_dg]
  exact h2

theorem glue [DecidableRel H.Adj] {Z : Finset V} {𝒯 : Finset (Finset V)} (h : Fam H Z 𝒯)
    (y : V → ℕ) (hy : ∀ z ∈ Z, mult 𝒯 z = y z) (hy' : ∀ w ∉ Z, mult 𝒯 w ≤ y w)
    {𝒯₁ X₁ : Finset (Finset {w : V // w ∉ Z})} (h1 : IsPacking (resto H Z 𝒯) 𝒯₁)
    (h2 : ∀ T ∈ 𝒯₁, #T = 3) (h3 : X₁ ⊆ pairs (resto H Z 𝒯) univ) (h4 : #X₁ ≤ 2)
    (h5 : ∀ p ∈ X₁, ∀ T ∈ 𝒯₁, ¬ p ⊆ T)
    (h6 : ∀ a, mult 𝒯₁ a + mult X₁ a = y a.1 - mult 𝒯 a.1) :
    ∃ 𝒯' X : Finset (Finset V), IsPacking H 𝒯' ∧ (∀ T ∈ 𝒯', #T = 3) ∧ X ⊆ pairs H univ ∧
      #X ≤ 2 ∧ (∀ p ∈ X, ∀ T ∈ 𝒯', ¬ p ⊆ T) ∧ ∀ v, mult 𝒯' v + mult X v = y v := by
  set g : {w : V // w ∉ Z} ↪ V := Function.Embedding.subtype _ with hg
  have hp : IsPacking H (lift g 𝒯₁) := isPacking_lift h1 fun a b hab => hab.1
  obtain ⟨hU, hD⟩ := h.pack.union hp (by
    intro x y hxy hu hu'
    obtain ⟨a, b, rfl, rfl, hab⟩ := used_lift.1 hu'
    exact (h1.adj_of_used hab fun e => hxy (by rw [e])).2 hu)
  refine ⟨𝒯 ∪ lift g 𝒯₁, lift g X₁, hU, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    rcases mem_union.1 hT with hT | hT
    · exact h.three T hT
    · obtain ⟨L, hL, rfl⟩ := mem_lift.1 hT
      rw [card_map]
      exact h2 L hL
  · intro p hp
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hp
    obtain ⟨a, b, rfl, -, -, hab⟩ := exists_of_mem_pairs (h3 hL)
    rw [map_insert, map_singleton]
    exact pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, hab.1⟩
  · rw [card_lift]
    exact h4
  · intro p hp T hT hpT
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hp
    rcases mem_union.1 hT with hT | hT
    · obtain ⟨a, b, rfl, -, -, hab⟩ := exists_of_mem_pairs (h3 hL)
      rw [map_insert, map_singleton] at hpT
      exact hab.2 ⟨T, hT, hpT (mem_insert_self _ _), hpT (mem_insert_of_mem (mem_singleton_self _))⟩
    · obtain ⟨L', hL', rfl⟩ := mem_lift.1 hT
      exact h5 L hL L' hL' (map_subset_map.1 hpT)
  · intro v
    rw [mult_union hD]
    by_cases hv : v ∈ Z
    · have hn : ∀ a, g a ≠ v := by
        rintro a rfl
        exact a.2 hv
      rw [mult_lift_of_notMem g 𝒯₁ hn, mult_lift_of_notMem g X₁ hn, hy v hv,
        add_zero, add_zero]
    · have e1 : mult (lift g 𝒯₁) v = mult 𝒯₁ ⟨v, hv⟩ := mult_lift g 𝒯₁ ⟨v, hv⟩
      have e2 : mult (lift g X₁) v = mult X₁ ⟨v, hv⟩ := mult_lift g X₁ ⟨v, hv⟩
      have e3 := h6 ⟨v, hv⟩
      have e4 := hy' v hv
      rw [e1, e2]
      simp only at e3
      omega

end Erdos1017.LemaA

end

section

open Finset

namespace Erdos1017

theorem decompose_of_typical (hK : KeevashTriangleDecomposition) (φ₀ : ℝ) (hφ₀ : 0 < φ₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ,
      ∀ (U : Type) [Fintype U] [DecidableEq U] (F : SimpleGraph U) [DecidableRel F.Adj] (φ : ℝ),
        N₀ ≤ Fintype.card U → φ₀ ≤ φ → φ ≤ 1 → (∀ v, Even (F.degree v)) →
        3 ∣ #F.edgeFinset →
        (∀ v, |(F.degree v : ℝ) - φ * Fintype.card U| ≤ κ * Fintype.card U) →
        (∀ v w, v ≠ w →
          |(#{x | F.Adj v x ∧ F.Adj w x} : ℝ) - φ ^ 2 * Fintype.card U| ≤ κ * Fintype.card U) →
        ∃ 𝒯 : Finset (Finset U), IsPacking F 𝒯 ∧ (∀ T ∈ 𝒯, #T = 3) ∧
          ∀ x y, F.Adj x y → Used 𝒯 x y :=
  LemaA.decompose_typical hK φ₀ hφ₀

namespace LemaA

theorem card_malos {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (ρ : U → ℕ) {β : ℝ} (hβ : 0 < β) (hu : 0 < Fintype.card U)
    (hR : ∑ v, (ρ v : ℝ) + defect H ≤ β ^ 2 / 20 * (Fintype.card U : ℝ) ^ 2) (Z : Finset U)
    (hZ : ∀ v ∈ Z, β * Fintype.card U ≤ ρ v + ((Fintype.card U : ℝ) - 1 - H.degree v)) :
    (#Z : ℝ) ≤ β * Fintype.card U / 10 := by
  have h0 : (0 : ℝ) < Fintype.card U := by exact_mod_cast hu
  have hpos : ∀ v, 0 ≤ (Fintype.card U : ℝ) - 1 - H.degree v := by
    intro v
    have h1 : H.degree v + 1 ≤ Fintype.card U := H.degree_lt_card_verts v
    have h2 : (H.degree v : ℝ) + 1 ≤ Fintype.card U := by exact_mod_cast h1
    linarith
  have hρ : 0 ≤ ∑ v, (ρ v : ℝ) := by positivity
  have h1 : ∑ v, ((ρ v : ℝ) + ((Fintype.card U : ℝ) - 1 - H.degree v)) ≤
      β ^ 2 / 10 * (Fintype.card U : ℝ) ^ 2 := by
    rw [sum_add_distrib]
    unfold defect at hR
    linarith
  have h2 : (#Z : ℝ) * (β * Fintype.card U) ≤
      ∑ v ∈ Z, ((ρ v : ℝ) + ((Fintype.card U : ℝ) - 1 - H.degree v)) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hZ
  have h3 : ∑ v ∈ Z, ((ρ v : ℝ) + ((Fintype.card U : ℝ) - 1 - H.degree v)) ≤
      ∑ v, ((ρ v : ℝ) + ((Fintype.card U : ℝ) - 1 - H.degree v)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      add_nonneg (Nat.cast_nonneg _) (hpos v)
  have h4 : 0 < β * Fintype.card U := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  calc _ ≤ _ := h2.trans (h3.trans h1)
    _ = _ := by ring

theorem cuenta_phi {u N z D β β₁ : ℝ} (hu : 0 < u) (hN : N + z = u) (hz0 : 0 ≤ z)
    (hz : z ≤ β * u / 10) (hβ1 : 100 * β ≤ β₁) (hβ2 : β ≤ 1 / 1000) (hβu : 10 ≤ β * u)
    (hD : 55 / 100 * u ≤ D) (hD' : D ≤ 95 / 100 * u) {d r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hmz : m ≤ z) (hd : d ≤ u) (hdr : r + (u - 1 - d) ≤ β * u) :
    |2 * (d - (D + r) - m) - 2 * (1 - D / u) * N| ≤ β₁ * N := by
  have hD0 : D / u ≤ 1 := by rw [div_le_one hu]; linarith
  have hD1 : 1 / 2 ≤ D / u := by rw [le_div_iff₀ hu]; linarith
  have e1 : 2 * (1 - D / u) * N = 2 * (u - D) - 2 * (1 - D / u) * z := by
    have : N = u - z := by linarith
    rw [this]
    field_simp
  have h1 : 0 ≤ 2 * (1 - D / u) * z := by
    have : 0 ≤ 1 - D / u := by linarith
    positivity
  have h2 : 2 * (1 - D / u) * z ≤ 1 * z := by gcongr; linarith
  have h3 : β * u ≤ 1 / 1000 * u := by gcongr
  have h4 : 1 / 2 * u ≤ N := by linarith
  have h5 : 100 * β * (1 / 2 * u) ≤ β₁ * N := by
    have : 0 < β := by
      by_contra hneg
      have : β * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
      linarith
    have hβ₁ : 0 ≤ β₁ := by linarith
    gcongr
  rw [e1, abs_le]
  constructor <;> linarith

end LemaA

theorem lemma_A (hK : KeevashTriangleDecomposition) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 10 ∧ ∃ u₀ : ℕ,
    ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
      (D₀ : ℕ) (ρ : U → ℕ), u₀ ≤ Fintype.card U →
      55 / 100 * (Fintype.card U : ℝ) ≤ D₀ → (D₀ : ℝ) ≤ 95 / 100 * Fintype.card U →
      ∑ v, (ρ v : ℝ) + defect H ≤ ε * (Fintype.card U : ℝ) ^ 2 →
      (∀ v, D₀ + ρ v < H.degree v) →
      ∃ 𝒥 : Finset (Finset U), IsPacking H 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 3) ∧
        (∀ v, mult 𝒥 v ≤ D₀ + ρ v) ∧
        2 * ∑ v, (D₀ + ρ v) + ∑ v, H.degree v ≤ 6 * gain 𝒥 + 4 := by
  classical
  obtain ⟨β₁, hβ₁, N₁, hcore⟩ := LemaA.core hK
  obtain ⟨β, hβ, b1, b2⟩ : ∃ β : ℝ, 0 < β ∧ 100 * β ≤ β₁ ∧ β ≤ 1 / 1000 := by
    refine ⟨min β₁ (1 / 1000) / 100, by positivity, ?_, ?_⟩
    · have : min β₁ (1 / 1000) ≤ β₁ := min_le_left _ _
      linarith
    · have : min β₁ (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
      linarith
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (10 / β)
  refine ⟨β ^ 2 / 20, by positivity, by nlinarith, 2 * N₁ + N₂ + 1000, ?_⟩
  intro U _ _ H _ D₀ ρ hU hD hD' hR hδ
  have n1 : 0 < Fintype.card U := by omega
  have n2 : 10 ≤ β * Fintype.card U := by
    have h1 : (N₂ : ℝ) ≤ Fintype.card U := by exact_mod_cast (by omega : N₂ ≤ Fintype.card U)
    have h2 := hN₂.trans h1
    rw [div_le_iff₀ hβ] at h2
    linarith
  have n3 : (0 : ℝ) < Fintype.card U := by exact_mod_cast n1
  have n4 : β * Fintype.card U ≤ 1 / 1000 * Fintype.card U := by gcongr
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset U, ∀ v, v ∈ Z ↔
      β * Fintype.card U ≤ ρ v + ((Fintype.card U : ℝ) - 1 - H.degree v) :=
    ⟨univ.filter fun v => β * Fintype.card U ≤ ρ v + ((Fintype.card U : ℝ) - 1 - H.degree v),
      fun v => by simp only [mem_filter, mem_univ, true_and]⟩
  have hZc := LemaA.card_malos H ρ hβ n1 hR Z fun v hv => (hZ v).1 hv
  have hfl := Nat.lt_floor_add_one (β * (Fintype.card U : ℝ))
  have hfl' := Nat.floor_le (by positivity : 0 ≤ β * (Fintype.card U : ℝ))
  have hδR : ∀ v, ((H.degree v - (D₀ + ρ v) : ℕ) : ℝ) = (H.degree v : ℝ) - (D₀ + ρ v) := by
    intro v
    rw [Nat.cast_sub (hδ v).le, Nat.cast_add]
  have hdu : ∀ v, (H.degree v : ℝ) ≤ Fintype.card U := fun v => by
    exact_mod_cast (H.degree_lt_card_verts v).le
  obtain ⟨𝒯, hF, hFm⟩ := LemaA.exists_fam (H := H) Z (fun v => H.degree v - (D₀ + ρ v))
    (⌊β * (Fintype.card U : ℝ)⌋₊ + 1) (by
      intro x hx
      have h1 : (ρ x : ℝ) + ((Fintype.card U : ℝ) - 1 - H.degree x) < β * Fintype.card U :=
        not_le.1 fun h => hx ((hZ x).2 h)
      have h2 := dg_add_ndg (G := H) univ x
      rw [← LemaA.degree_eq_dg, card_univ] at h2
      have h3 : (H.degree x : ℝ) + ndg H univ x = Fintype.card U := by exact_mod_cast h2
      have h4 : (0 : ℝ) ≤ ρ x := Nat.cast_nonneg _
      have h5 : (ndg H univ x : ℝ) < (⌊β * (Fintype.card U : ℝ)⌋₊ + 1 + 1 : ℕ) := by
        push_cast
        linarith
      have h6 : ndg H univ x < ⌊β * (Fintype.card U : ℝ)⌋₊ + 1 + 1 := by exact_mod_cast h5
      omega) (by
      intro z hz
      have h1 := LemaA.dg_compl (H := H) Z z
      have h2 : (H.degree z : ℝ) ≤ dg H Zᶜ z + #Z := by exact_mod_cast h1
      have h3 := hδR z
      have h4 := hdu z
      have h5 : (0 : ℝ) ≤ ρ z := Nat.cast_nonneg _
      have h6 : ((2 * (H.degree z - (D₀ + ρ z)) + (⌊β * (Fintype.card U : ℝ)⌋₊ + 1) + 2 * #Z : ℕ) : ℝ)
          ≤ dg H Zᶜ z := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, h3]
        push_cast
        linarith
      exact_mod_cast h6)
  have hout : ∀ w ∉ Z, (ρ w : ℝ) + ((Fintype.card U : ℝ) - 1 - H.degree w) ≤ β * Fintype.card U :=
    fun w hw => (not_le.1 fun h => hw ((hZ w).2 h)).le
  have hle : ∀ w ∉ Z, mult 𝒯 w ≤ H.degree w - (D₀ + ρ w) := by
    intro w hw
    have h1 : (mult 𝒯 w : ℝ) ≤ #Z := by exact_mod_cast hF.mult_le hw
    have h2 := hout w hw
    have h3 := hδR w
    have h4 : (mult 𝒯 w : ℝ) ≤ (H.degree w - (D₀ + ρ w) : ℕ) := by
      rw [h3]
      linarith
    exact_mod_cast h4
  have hcard : (Fintype.card {w : U // w ∉ Z} : ℝ) + #Z = Fintype.card U := by
    have h1 : Fintype.card {w : U // w ∉ Z} + #Z = Fintype.card U := by
      have h2 := Fintype.card_subtype_compl (fun w : U => w ∈ Z)
      rw [Fintype.card_coe] at h2
      have h3 := card_le_univ Z
      omega
    exact_mod_cast h1
  have hz0 : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
  have hq1 : (D₀ : ℝ) / Fintype.card U ≤ 95 / 100 := by rw [div_le_iff₀ n3]; exact hD'
  have hq2 : 55 / 100 ≤ (D₀ : ℝ) / Fintype.card U := by rw [le_div_iff₀ n3]; exact hD
  obtain ⟨𝒯₁, X₁, k1, k2, k3, k4, k5, k6⟩ := hcore {w : U // w ∉ Z} (LemaA.resto H Z 𝒯)
    (2 * (1 - (D₀ : ℝ) / Fintype.card U))
    (fun a => H.degree a.1 - (D₀ + ρ a.1) - mult 𝒯 a.1) (by
      have h1 : (2 * N₁ : ℝ) + 1000 ≤ Fintype.card U := by
        exact_mod_cast (by omega : 2 * N₁ + 1000 ≤ Fintype.card U)
      have h2 : (N₁ : ℝ) ≤ Fintype.card {w : U // w ∉ Z} := by linarith
      exact_mod_cast h2) (by linarith) (by linarith) (by
      intro a
      have h1 := LemaA.degree_resto hF a
      have h2 : (H.degree a.1 : ℝ) ≤ (LemaA.resto H Z 𝒯).degree a + 3 * #Z := by exact_mod_cast h1
      have h3 := hout a.1 a.2
      have h4 : (0 : ℝ) ≤ ρ a.1 := Nat.cast_nonneg _
      have h5 : (1 - β₁) * Fintype.card {w : U // w ∉ Z} ≤
          (1 - 100 * β) * Fintype.card {w : U // w ∉ Z} := by gcongr
      have h6 : (1 - 100 * β) * Fintype.card {w : U // w ∉ Z} ≤ (1 - 100 * β) * Fintype.card U := by
        have : 0 ≤ 1 - 100 * β := by linarith
        exact mul_le_mul_of_nonneg_left (by linarith) this
      linarith) (by
      intro a
      have h1 : (mult 𝒯 a.1 : ℝ) ≤ #Z := by exact_mod_cast hF.mult_le a.2
      rw [Nat.cast_sub (hle a.1 a.2), hδR]
      exact LemaA.cuenta_phi n3 hcard hz0 hZc b1 b2 n2 hD hD' (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) h1 (hdu _) (hout a.1 a.2))
  obtain ⟨𝒯', X, m1, m2, m3, m4, m5, m6⟩ :=
    LemaA.glue hF (fun v => H.degree v - (D₀ + ρ v)) hFm hle k1 k2 k3 k4 k5 k6
  exact LemaA.assemble (fun v => D₀ + ρ v) m1 m2 m3 m4 m5 fun v => by
    rw [m6 v]
    exact Nat.sub_add_cancel (hδ v).le

end Erdos1017

end

section

open Finset

namespace Erdos1017.LemaB

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem exists_perm {A B : Finset P} (h : #A = #B) :
    ∃ τ : Equiv.Perm P, A.map τ.toEmbedding = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  exact e.extendSubtype_mem x hx

def cnt (A T : Finset P) : ℕ := #{σ : Equiv.Perm P | A.map σ.toEmbedding = T}

theorem cnt_le {A T T' : Finset P} (h : #T = #T') : cnt A T ≤ cnt A T' := by
  obtain ⟨τ, rfl⟩ := exists_perm h
  refine card_le_card_of_injOn (fun σ => σ.trans τ) ?_ ?_
  · intro σ hσ
    have h1 := (mem_filter.1 (mem_coe.1 hσ)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [← h1, map_map]
    rfl
  · intro σ _ σ' _ h1
    ext x
    have h2 := congrArg (fun ρ : Equiv.Perm P => ρ x) h1
    exact τ.injective (show τ (σ x) = τ (σ' x) from h2)

theorem cnt_mul {k : ℕ} {A T : Finset P} (hA : #A = k) (hT : #T = k) :
    cnt A T * (Fintype.card P).choose k = Fintype.card (Equiv.Perm P) := by
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm P)))
    (t := powersetCard k (univ : Finset P)) (f := fun σ => A.map σ.toEmbedding)
    (fun σ _ => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, hA]⟩))
  have h2 : ∀ T' ∈ powersetCard k (univ : Finset P),
      #{σ : Equiv.Perm P | A.map σ.toEmbedding = T'} = cnt A T := by
    intro T' hT'
    have h3 := (mem_powersetCard.1 hT').2
    exact le_antisymm (cnt_le (by omega)) (cnt_le (by omega))
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, card_univ, smul_eq_mul] at h1
  rw [h1, mul_comm]

theorem average {k : ℕ} {𝓑 𝒮 : Finset (Finset P)} (hB : ∀ B ∈ 𝓑, #B = k) (hS : ∀ T ∈ 𝒮, #T = k) :
    ∃ σ : Equiv.Perm P, #𝓑 * #𝒮 ≤
      #{B ∈ 𝓑 | B.map σ.toEmbedding ∈ 𝒮} * (Fintype.card P).choose k := by
  by_contra! hc
  have h1 : ∑ σ : Equiv.Perm P, #{B ∈ 𝓑 | B.map σ.toEmbedding ∈ 𝒮} =
      ∑ B ∈ 𝓑, ∑ T ∈ 𝒮, cnt B T := by
    have h2 : ∀ B : Finset P, ∑ T ∈ 𝒮, cnt B T =
        ∑ σ : Equiv.Perm P, if B.map σ.toEmbedding ∈ 𝒮 then 1 else 0 := by
      intro B
      simp only [cnt, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => by rw [sum_ite_eq]
    simp only [h2, card_filter]
    exact sum_comm
  have h3 : (∑ σ : Equiv.Perm P, #{B ∈ 𝓑 | B.map σ.toEmbedding ∈ 𝒮}) *
      (Fintype.card P).choose k = Fintype.card (Equiv.Perm P) * (#𝓑 * #𝒮) := by
    rw [h1, sum_mul]
    have h4 : ∀ B ∈ 𝓑, (∑ T ∈ 𝒮, cnt B T) * (Fintype.card P).choose k =
        #𝒮 * Fintype.card (Equiv.Perm P) := by
      intro B hB'
      rw [sum_mul, sum_congr rfl fun T hT => cnt_mul (hB B hB') (hS T hT), sum_const, smul_eq_mul]
    rw [sum_congr rfl h4, sum_const, smul_eq_mul]
    ring
  have h5 : ∑ σ : Equiv.Perm P, #{B ∈ 𝓑 | B.map σ.toEmbedding ∈ 𝒮} * (Fintype.card P).choose k <
      ∑ _σ : Equiv.Perm P, #𝓑 * #𝒮 :=
    sum_lt_sum_of_nonempty univ_nonempty fun σ _ => hc σ
  rw [← sum_mul, h3, sum_const, card_univ, smul_eq_mul] at h5
  exact lt_irrefl _ h5

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017.LemaB

variable {P : Type*} [Fintype P] [DecidableEq P]

def rest (𝓣 : Finset (Finset P)) : SimpleGraph P where
  Adj x y := x ≠ y ∧ ¬ Used 𝓣 x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (𝓣 : Finset (Finset P)) : DecidableRel (rest 𝓣).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ¬ Used 𝓣 x y))

def fam (𝓣 : Finset (Finset P)) : Finset (Finset P) := 𝓣 ∪ pairs (rest 𝓣) univ

theorem packing_top {G : SimpleGraph P} {𝒬 : Finset (Finset P)} (h : IsPacking G 𝒬) :
    IsPacking (⊤ : SimpleGraph P) 𝒬 :=
  ⟨fun K hK _ hx _ hy hxy => (h.clique K hK hx hy hxy).ne, h.two_le, h.inter⟩

variable {𝓣 : Finset (Finset P)}

theorem fam_packing (h : IsPacking (⊤ : SimpleGraph P) 𝓣) :
    IsPacking (⊤ : SimpleGraph P) (fam 𝓣) ∧ Disjoint 𝓣 (pairs (rest 𝓣) univ) := by
  refine h.union (packing_top (isPacking_pairs univ)) ?_
  intro x y hxy hu hu'
  exact ((used_pairs hxy).1 hu').2.2.2 hu

theorem dg_rest (h : IsPacking (⊤ : SimpleGraph P) 𝓣) (h3 : ∀ T ∈ 𝓣, #T = 3) (x : P) :
    dg (rest 𝓣) univ x + 2 * mult 𝓣 x + 1 = Fintype.card P := by
  set Q := ({T ∈ 𝓣 | x ∈ T}).biUnion fun T => T.erase x with hQ
  have h1 : #Q = 2 * mult 𝓣 x := by
    rw [hQ, card_biUnion]
    · rw [sum_congr rfl fun T hT => ?_, sum_const, smul_eq_mul, mul_comm]
      · rfl
      · rw [card_erase_of_mem (mem_filter.1 hT).2, h3 T (mem_filter.1 hT).1]
    · intro T hT T' hT' hne
      change Disjoint (T.erase x) (T'.erase x)
      have hT1 := mem_filter.1 (mem_coe.1 hT)
      have hT2 := mem_filter.1 (mem_coe.1 hT')
      rw [disjoint_left]
      intro y hy hy'
      exact hne (h.eq_of_mem hT1.1 hT2.1 (ne_of_mem_erase hy) (mem_of_mem_erase hy) hT1.2
        (mem_of_mem_erase hy') hT2.2)
  have h2 : ({y | (rest 𝓣).Adj x y} : Finset P) = univ \ insert x Q := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, hQ, mem_biUnion, mem_erase,
      not_or]
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨h4.symm, ?_⟩
      rintro ⟨T, ⟨h6, h7⟩, _, h8⟩
      exact h5 ⟨T, h6, h7, h8⟩
    · rintro ⟨h4, h5⟩
      refine ⟨Ne.symm h4, ?_⟩
      rintro ⟨T, h6, h7, h8⟩
      exact h5 ⟨T, ⟨h6, h7⟩, h4, h8⟩
  have h4 : x ∉ Q := by
    simp [hQ]
  have h5 := card_sdiff_add_card_eq_card (subset_univ (insert x Q))
  rw [card_insert_of_notMem h4, h1, card_univ, ← h2] at h5
  change dg (rest 𝓣) univ x + (2 * mult 𝓣 x + 1) = _ at h5
  omega

theorem mult_fam (h : IsPacking (⊤ : SimpleGraph P) 𝓣) (h3 : ∀ T ∈ 𝓣, #T = 3) (x : P) :
    mult (fam 𝓣) x + mult 𝓣 x + 1 = Fintype.card P := by
  have h1 := mult_union (fam_packing h).2 x
  rw [mult_pairs (mem_univ x)] at h1
  have h2 := dg_rest h h3 x
  change mult (fam 𝓣) x = _ at h1
  omega

theorem fam_card_le (h3 : ∀ T ∈ 𝓣, #T = 3) : ∀ B ∈ fam 𝓣, #B ≤ 4 := by
  intro B hB
  rcases mem_union.1 hB with h | h
  · rw [h3 B h]; norm_num
  · rw [(mem_pairs.1 h).2.1]; norm_num

theorem gain_triples (h3 : ∀ T ∈ 𝓣, #T = 3) : gain 𝓣 = 2 * #𝓣 := by
  unfold gain
  rw [sum_congr rfl fun T hT => by rw [h3 T hT], sum_const, smul_eq_mul, mul_comm]

theorem sum_mult_triples (h3 : ∀ T ∈ 𝓣, #T = 3) : ∑ x, mult 𝓣 x = 3 * #𝓣 := by
  rw [sum_mult, sum_congr rfl fun T hT => h3 T hT, sum_const, smul_eq_mul, mul_comm]

theorem gain_fam (h : IsPacking (⊤ : SimpleGraph P) 𝓣) (h3 : ∀ T ∈ 𝓣, #T = 3) :
    2 * gain (fam 𝓣) + 2 * #𝓣 + Fintype.card P = Fintype.card P * Fintype.card P := by
  have h1 := gain_union (fam_packing h).2
  change gain (fam 𝓣) = _ at h1
  have h2 : gain (pairs (rest 𝓣) univ) = #(pairs (rest 𝓣) univ) := by
    unfold gain
    rw [sum_congr rfl fun T hT => by rw [(mem_pairs.1 hT).2.1], sum_const, smul_eq_mul]
    omega
  have h4 := two_mul_card_pairs (G := rest 𝓣) univ
  have h5 : ∑ x : P, (dg (rest 𝓣) univ x + 2 * mult 𝓣 x + 1) =
      Fintype.card P * Fintype.card P := by
    rw [sum_congr rfl fun x _ => dg_rest h h3 x, sum_const, card_univ, smul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_mult_triples h3, ← h4, sum_const, card_univ,
    smul_eq_mul, mul_one] at h5
  rw [h1, h2, gain_triples h3]
  omega

theorem kirkman (hKTS : KirkmanTripleSystems) {N s₀ s : ℕ} (hN : N % 6 = 3) (h0 : s₀ ≤ s)
    (hs : s ≤ (N - 1) / 2) :
    ∃ 𝓣₀ 𝓣 : Finset (Finset (Fin N)), 𝓣₀ ⊆ 𝓣 ∧ IsPacking (⊤ : SimpleGraph (Fin N)) 𝓣 ∧
      (∀ T ∈ 𝓣, #T = 3) ∧ (∀ x, mult 𝓣 x = s) ∧ (∀ x, mult 𝓣₀ x = s₀) := by
  obtain ⟨𝒞, hc3, hcl, hpair⟩ := hKTS N hN
  choose t ht hu using hcl
  have hi : ∀ i i' T, T ∈ 𝒞 i → T ∈ 𝒞 i' → i = i' := by
    intro i i' T hT hT'
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [hc3 i T hT]; norm_num : 1 < #T)
    exact congrArg Prod.fst ((hpair x y hxy).unique (y₁ := (i, T)) (y₂ := (i', T))
      ⟨hT, hx, hy⟩ ⟨hT', hx, hy⟩)
  have hm : ∀ (I : Finset (Fin ((N - 1) / 2))) x, mult (I.biUnion 𝒞) x = #I := by
    intro I x
    unfold mult
    rw [← card_image_of_injective I (f := fun i => t i x)]
    · congr 1
      ext T
      simp only [mem_filter, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨i, h1, h2⟩, h3⟩
        exact ⟨i, h1, (hu i x T ⟨h2, h3⟩).symm⟩
      · rintro ⟨i, h1, rfl⟩
        exact ⟨⟨i, h1, (ht i x).1⟩, (ht i x).2⟩
    · intro i i' h
      exact hi i i' (t i x) (ht i x).1 (by
        have h' : t i x = t i' x := h
        rw [h']; exact (ht i' x).1)
  have hcard : ∀ r ≤ (N - 1) / 2, #{i : Fin ((N - 1) / 2) | i.val < r} = r := by
    intro r hr
    refine Eq.trans (card_bij (t := range r) (fun i _ => i.val) ?_ ?_ ?_) (card_range r)
    · intro i hi
      exact mem_range.2 (mem_filter.1 hi).2
    · intro i _ i' _ h
      exact Fin.ext h
    · intro m hm
      have h1 := mem_range.1 hm
      exact ⟨⟨m, by omega⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
  refine ⟨({i | i.val < s₀} : Finset _).biUnion 𝒞, ({i | i.val < s} : Finset _).biUnion 𝒞, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine biUnion_subset_biUnion_of_subset_left _ fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  · intro K _ x _ y _ hxy
    exact hxy
  · intro T hT
    obtain ⟨i, _, h⟩ := mem_biUnion.1 hT
    rw [hc3 i T h]; norm_num
  · intro T hT T' hT' hne
    obtain ⟨i, _, h⟩ := mem_biUnion.1 hT
    obtain ⟨i', _, h'⟩ := mem_biUnion.1 hT'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hne (congrArg Prod.snd ((hpair x y hxy).unique (y₁ := (i, T)) (y₂ := (i', T'))
      ⟨h, hx, hy⟩ ⟨h', hx', hy'⟩))
  · intro T hT
    obtain ⟨i, _, h⟩ := mem_biUnion.1 hT
    exact hc3 i T h
  · intro x
    rw [hm, hcard s hs]
  · intro x
    rw [hm, hcard s₀ (h0.trans hs)]

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017.LemaB

variable {m : ℕ}

abbrev Pt (m : ℕ) := ZMod (6 * m + 1) × Fin 4

theorem card_Pt : Fintype.card (Pt m) = 4 * (6 * m + 1) := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]

theorem six : (6 * m + 1 : ZMod (6 * m + 1)) = 0 := by
  exact_mod_cast ZMod.natCast_self (6 * m + 1)

theorem eq_zero_of_mul {a b : ℕ} (ha : a < 4) (hb : b < 4) (hne : a ≠ b) {d : ZMod (6 * m + 1)}
    (e : (a : ZMod (6 * m + 1)) * d = b * d) : d = 0 := by
  have h6 := six (m := m)
  interval_cases a <;> interval_cases b <;> push_cast at e <;>
  first
  | exact absurd rfl hne
  | linear_combination e
  | linear_combination -e
  | linear_combination (3 * m + 1) * e - d * h6
  | linear_combination -(3 * m + 1) * e - d * h6
  | linear_combination (4 * m + 1) * e - 2 * d * h6
  | linear_combination -(4 * m + 1) * e - 2 * d * h6

def blk (q : ZMod (6 * m + 1) × ZMod (6 * m + 1)) : Finset (Pt m) :=
  univ.image fun h : Fin 4 => (q.1 + (h.val : ZMod (6 * m + 1)) * q.2, h)

theorem mem_blk {q : ZMod (6 * m + 1) × ZMod (6 * m + 1)} {a : Pt m} :
    a ∈ blk q ↔ a.1 = q.1 + (a.2.val : ZMod (6 * m + 1)) * q.2 := by
  simp only [blk, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro h
    exact ⟨a.2, Prod.ext h.symm rfl⟩

theorem card_blk (q : ZMod (6 * m + 1) × ZMod (6 * m + 1)) : #(blk q) = 4 := by
  unfold blk
  rw [card_image_of_injective _ fun h h' e => (Prod.ext_iff.1 e).2, card_univ, Fintype.card_fin]

theorem snd_ne {q : ZMod (6 * m + 1) × ZMod (6 * m + 1)} {a b : Pt m} (hne : a ≠ b)
    (h1 : a ∈ blk q) (h2 : b ∈ blk q) : a.2 ≠ b.2 := by
  intro h
  rw [mem_blk] at h1 h2
  exact hne (Prod.ext (by rw [h1, h2, h]) h)

theorem blk_unique {q q' : ZMod (6 * m + 1) × ZMod (6 * m + 1)} {a b : Pt m} (hne : a ≠ b)
    (h1 : a ∈ blk q) (h2 : b ∈ blk q) (h3 : a ∈ blk q') (h4 : b ∈ blk q') : q = q' := by
  have h5 := snd_ne hne h1 h2
  rw [mem_blk] at h1 h2 h3 h4
  have h6 : q.2 - q'.2 = 0 := by
    refine eq_zero_of_mul a.2.isLt b.2.isLt (fun h => h5 (Fin.ext h)) ?_
    linear_combination h2 - h1 + h3 - h4
  have h7 : q.2 = q'.2 := sub_eq_zero.1 h6
  refine Prod.ext ?_ h7
  rw [h7] at h1
  linear_combination h3 - h1

theorem blk_injective : Function.Injective (blk (m := m)) := by
  intro q q' h
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by rw [card_blk q]; norm_num : 1 < #(blk q))
  exact blk_unique hab ha hb (h ▸ ha) (h ▸ hb)

def blks (m : ℕ) : Finset (Finset (Pt m)) := univ.image blk

theorem blks_packing : IsPacking (⊤ : SimpleGraph (Pt m)) (blks m) := by
  refine ⟨fun K _ x _ y _ hxy => hxy, ?_, ?_⟩
  · intro K hK
    obtain ⟨q, _, rfl⟩ := mem_image.1 hK
    rw [card_blk]; norm_num
  · intro K hK K' hK' hne
    obtain ⟨q, _, rfl⟩ := mem_image.1 hK
    obtain ⟨q', _, rfl⟩ := mem_image.1 hK'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hne (congrArg blk (blk_unique hxy hx hy hx' hy'))

theorem gain_blks : gain (blks m) = 3 * (6 * m + 1) ^ 2 := by
  unfold gain blks
  rw [sum_image blk_injective.injOn, sum_congr rfl fun q _ => by rw [card_blk q], sum_const,
    card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
  ring

theorem mult_blks (a : Pt m) : mult (blks m) a ≤ 6 * m + 1 := by
  have h : ({K ∈ blks m | a ∈ K} : Finset (Finset (Pt m))) ⊆
      univ.image fun i : ZMod (6 * m + 1) => blk (a.1 - (a.2.val : ZMod (6 * m + 1)) * i, i) := by
    intro K hK
    obtain ⟨h1, h2⟩ := mem_filter.1 hK
    obtain ⟨q, _, rfl⟩ := mem_image.1 h1
    rw [mem_blk] at h2
    refine mem_image.2 ⟨q.2, mem_univ _, congrArg blk (Prod.ext ?_ rfl)⟩
    change a.1 - (a.2.val : ZMod (6 * m + 1)) * q.2 = q.1
    linear_combination h2
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_univ, ZMod.card]

def lev (Γ : Finset (ZMod (6 * m + 1))) : SimpleGraph (Pt m) where
  Adj a b := a ≠ b ∧ a.2 = b.2 ∧ a.1 + b.1 ∈ Γ
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.1.symm, (add_comm a.1 b.1) ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (Γ : Finset (ZMod (6 * m + 1))) : DecidableRel (lev Γ).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.2 = b.2 ∧ a.1 + b.1 ∈ Γ))

theorem dg_lev (Γ : Finset (ZMod (6 * m + 1))) (a : Pt m) :
    dg (lev Γ) univ a = #(Γ.erase (a.1 + a.1)) := by
  unfold dg
  rw [← card_image_of_injective (Γ.erase (a.1 + a.1)) (f := fun γ => ((γ - a.1, a.2) : Pt m))]
  · congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨a.1 + b.1, ⟨fun h => h1 (Prod.ext (add_left_cancel h).symm h2), h3⟩, ?_⟩
      exact Prod.ext (add_sub_cancel_left _ _) h2
    · rintro ⟨γ, ⟨h1, h2⟩, rfl⟩
      refine ⟨fun h => h1 ?_, rfl, ?_⟩
      · have h3 : a.1 = γ - a.1 := (Prod.ext_iff.1 h).1
        linear_combination -h3
      · have h3 : a.1 + (γ - a.1) = γ := by ring
        change a.1 + (γ - a.1) ∈ Γ
        rw [h3]; exact h2
  · intro γ γ' h
    have h3 : γ - a.1 = γ' - a.1 := (Prod.ext_iff.1 h).1
    linear_combination h3

theorem quad (m : ℕ) {t : ℕ} (ht : t ≤ 6 * m + 1) :
    ∃ 𝓑 : Finset (Finset (Pt m)), IsPacking (⊤ : SimpleGraph (Pt m)) 𝓑 ∧ (∀ B ∈ 𝓑, #B ≤ 4) ∧
      (∀ x, mult 𝓑 x ≤ 6 * m + 1 + t) ∧
      3 * (6 * m + 1) ^ 2 + 2 * (6 * m + 1) * t ≤ gain 𝓑 + 2 * (6 * m + 1) := by
  obtain ⟨Γ, _, hΓ⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod (6 * m + 1)))) (n := t)
    (by rw [card_univ, ZMod.card]; exact ht)
  have h1 := blks_packing (m := m).union (packing_top (isPacking_pairs (G := lev Γ) univ)) (by
    intro x y hxy hu hu'
    obtain ⟨K, hK, hx, hy⟩ := hu
    obtain ⟨q, _, rfl⟩ := mem_image.1 hK
    exact snd_ne hxy hx hy ((used_pairs hxy).1 hu').2.2.2.1)
  refine ⟨blks m ∪ pairs (lev Γ) univ, h1.1, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_union.1 hB with h | h
    · obtain ⟨q, _, rfl⟩ := mem_image.1 h
      rw [card_blk]
    · rw [(mem_pairs.1 h).2.1]; norm_num
  · intro x
    rw [mult_union h1.2, mult_pairs (mem_univ x), dg_lev]
    have h2 := mult_blks x
    have h3 := card_erase_le (s := Γ) (a := x.1 + x.1)
    omega
  · have h2 : gain (pairs (lev Γ) univ) = #(pairs (lev Γ) univ) := by
      unfold gain
      rw [sum_congr rfl fun T hT => by rw [(mem_pairs.1 hT).2.1], sum_const, smul_eq_mul]
      omega
    have h3 := two_mul_card_pairs (G := lev Γ) univ
    have h4 : ∑ _x : Pt m, t ≤ ∑ x : Pt m, (dg (lev Γ) univ x + 1) := by
      refine sum_le_sum fun x _ => ?_
      rw [dg_lev, ← hΓ]
      have h5 := pred_card_le_card_erase (s := Γ) (a := x.1 + x.1)
      omega
    rw [sum_add_distrib, ← h3, sum_const, sum_const, card_univ, card_Pt, smul_eq_mul,
      smul_eq_mul, mul_one] at h4
    rw [gain_union h1.2, gain_blks, h2]
    have h5 : 4 * (6 * m + 1) * t = 2 * (2 * (6 * m + 1) * t) := by ring
    omega

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017.LemaB

variable {U P : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]

def nadj (H : SimpleGraph U) [DecidableRel H.Adj] (A : Finset U) : Finset (U × U) :=
  {p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2}

def pre (ι : U → P) (B : Finset P) : Finset U := {v | ι v ∈ B}

theorem mem_pre {ι : U → P} {B : Finset P} {v : U} : v ∈ pre ι B ↔ ι v ∈ B := by
  simp [pre]

variable (H : SimpleGraph U) [DecidableRel H.Adj]

theorem mem_nadj {A : Finset U} {p : U × U} :
    p ∈ nadj H A ↔ (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2 := by
  simp only [nadj, mem_filter, mem_product]

theorem nadj_erase {A N : Finset U} {v : U} (hv : v ∈ A)
    (hN : ∀ x ∈ N, x ∈ A ∧ x ≠ v ∧ ¬ H.Adj v x) :
    #(nadj H (A.erase v)) + 2 * #N ≤ #(nadj H A) := by
  have h1 : #(N.image fun x => (v, x)) = #N :=
    card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).2
  have h2 : #(N.image fun x => (x, v)) = #N :=
    card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).1
  have d1 : Disjoint (N.image fun x => (v, x)) (N.image fun x => (x, v)) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, h⟩ := mem_image.1 hp'
    exact (hN y hy).2.1 (Prod.ext_iff.1 h).1
  have d2 : Disjoint (nadj H (A.erase v))
      ((N.image fun x => (v, x)) ∪ (N.image fun x => (x, v))) := by
    rw [disjoint_left]
    intro p hp hp'
    have h3 := ((mem_nadj H).1 hp).1
    simp only [mem_erase] at h3
    rcases mem_union.1 hp' with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      exact h3.1.1 rfl
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      exact h3.2.1 rfl
  have h4 := card_union_of_disjoint d2
  rw [card_union_of_disjoint d1, h1, h2] at h4
  rw [two_mul, ← h4]
  refine card_le_card ?_
  intro p hp
  rcases mem_union.1 hp with h | h
  · obtain ⟨⟨h5, h6⟩, h7⟩ := (mem_nadj H).1 h
    exact (mem_nadj H).2 ⟨⟨mem_of_mem_erase h5, mem_of_mem_erase h6⟩, h7⟩
  · rcases mem_union.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      obtain ⟨h5, h6, h7⟩ := hN x hx
      exact (mem_nadj H).2 ⟨⟨hv, h5⟩, h6.symm, h7⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      obtain ⟨h5, h6, h7⟩ := hN x hx
      exact (mem_nadj H).2 ⟨⟨h5, hv⟩, h6, fun h8 => h7 h8.symm⟩

theorem exists_clique (n : ℕ) : ∀ A : Finset U, #A = n →
    ∃ K ⊆ A, H.IsClique K ∧ 2 * #A ≤ 2 * #K + #(nadj H A) := by
  induction n with
  | zero =>
    intro A hA
    refine ⟨A, Subset.rfl, ?_, by omega⟩
    rw [card_eq_zero.1 hA]
    simp
  | succ n ih =>
    intro A hA
    by_cases h : H.IsClique A
    · exact ⟨A, Subset.rfl, h, by omega⟩
    · have h' : ∃ v ∈ A, ∃ x ∈ A, v ≠ x ∧ ¬ H.Adj v x := by
        by_contra hc
        refine h fun v hv x hx hvx => ?_
        by_contra hn
        exact hc ⟨v, hv, x, hx, hvx, hn⟩
      obtain ⟨v, hv, x, hx, hvx, hn⟩ := h'
      have h1 := card_erase_of_mem hv
      obtain ⟨K, hK, hc, hle⟩ := ih (A.erase v) (by omega)
      have h2 := nadj_erase H (N := {x}) hv
        (fun y hy => by rw [mem_singleton.1 hy]; exact ⟨hx, hvx.symm, hn⟩)
      rw [card_singleton] at h2
      exact ⟨K, hK.trans (erase_subset _ _), hc, by omega⟩

theorem exists_clique_bad {A : Finset U} (h3 : 3 ≤ #A) {v : U} (hv : v ∈ A)
    (hb : ∀ x ∈ A, ¬ H.Adj v x) :
    ∃ K ⊆ A, H.IsClique K ∧ 2 * #A + 2 ≤ 2 * #K + #(nadj H A) := by
  obtain ⟨K, hK, hc, hle⟩ := exists_clique H _ (A.erase v) rfl
  have h1 := card_erase_of_mem hv
  have h2 := nadj_erase H (N := A.erase v) hv
    (fun y hy => ⟨mem_of_mem_erase hy, ne_of_mem_erase hy, hb y (mem_of_mem_erase hy)⟩)
  exact ⟨K, hK.trans (erase_subset _ _), hc, by omega⟩

theorem exists_sel (A : Finset U) : ∃ K ⊆ A, H.IsClique K ∧ 2 * #A ≤ 2 * #K + #(nadj H A) ∧
    ((3 ≤ #A ∧ ∃ v ∈ A, ∀ x ∈ A, ¬ H.Adj v x) → 2 * #A + 2 ≤ 2 * #K + #(nadj H A)) := by
  by_cases h : 3 ≤ #A ∧ ∃ v ∈ A, ∀ x ∈ A, ¬ H.Adj v x
  · obtain ⟨h3, v, hv, hb⟩ := h
    obtain ⟨K, hK, hc, hle⟩ := exists_clique_bad H h3 hv hb
    exact ⟨K, hK, hc, by omega, fun _ => hle⟩
  · obtain ⟨K, hK, hc, hle⟩ := exists_clique H _ A rfl
    exact ⟨K, hK, hc, hle, fun h' => absurd h' h⟩

theorem card_nonnbrs (v : U) :
    #{x | v ≠ x ∧ ¬ H.Adj v x} + H.degree v + 1 = Fintype.card U := by
  have h1 : ({x | v ≠ x ∧ ¬ H.Adj v x} : Finset U) = univ \ insert v (H.neighborFinset v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
      SimpleGraph.mem_neighborFinset, not_or, ne_eq, eq_comm]
  have h2 : v ∉ H.neighborFinset v := by simp
  have h3 := card_sdiff_add_card_eq_card (subset_univ (insert v (H.neighborFinset v)))
  rw [card_insert_of_notMem h2, SimpleGraph.card_neighborFinset_eq_degree, card_univ] at h3
  rw [h1]
  omega

theorem card_nadj_univ_nat : #(nadj H univ) = ∑ v, #{x | v ≠ x ∧ ¬ H.Adj v x} := by
  unfold nadj
  rw [card_filter, sum_product]
  exact sum_congr rfl fun v _ => (card_filter _ _).symm

theorem card_nadj_univ : (#(nadj H univ) : ℝ) = 2 * defect H := by
  rw [card_nadj_univ_nat, defect]
  push_cast
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  refine sum_congr rfl fun v _ => ?_
  have := card_nonnbrs H v
  rw [← this]
  push_cast
  ring

theorem defect_nonneg : 0 ≤ defect H := by
  have := card_nadj_univ H
  have h : (0 : ℝ) ≤ #(nadj H univ) := Nat.cast_nonneg _
  linarith

theorem sum_nadj_pre {𝓑 : Finset (Finset P)} (hp : IsPacking (⊤ : SimpleGraph P) 𝓑) {ι : U → P}
    (hι : Function.Injective ι) : ∑ B ∈ 𝓑, #(nadj H (pre ι B)) ≤ #(nadj H univ) := by
  rw [← card_biUnion]
  · refine card_le_card fun p hp => ?_
    obtain ⟨B, hB, h⟩ := mem_biUnion.1 hp
    exact (mem_nadj H).2 ⟨⟨mem_univ _, mem_univ _⟩, ((mem_nadj H).1 h).2⟩
  · intro B hB B' hB' hne
    change Disjoint (nadj H (pre ι B)) (nadj H (pre ι B'))
    rw [disjoint_left]
    intro p h h'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem_nadj H).1 h
    obtain ⟨⟨h1', h2'⟩, -⟩ := (mem_nadj H).1 h'
    exact hne (hp.eq_of_mem hB hB' (fun h => h3 (hι h)) (mem_pre.1 h1) (mem_pre.1 h2)
      (mem_pre.1 h1') (mem_pre.1 h2'))

theorem card_pre {ι : U → P} (hι : Function.Injective ι) (B : Finset P) :
    #B = #(pre ι B) + #{p ∈ univ \ univ.image ι | p ∈ B} := by
  rw [← card_image_of_injective (pre ι B) hι, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_image, mem_pre, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · intro h
      by_cases hv : ∃ v, ι v = p
      · obtain ⟨v, rfl⟩ := hv
        exact Or.inl ⟨v, h, rfl⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (⟨v, h, rfl⟩ | ⟨_, h⟩)
      · exact h
      · exact h
  · rw [disjoint_left]
    intro p h h'
    obtain ⟨v, _, rfl⟩ := mem_image.1 h
    exact (mem_sdiff.1 (mem_filter.1 h').1).2 (mem_image_of_mem _ (mem_univ v))

theorem restrict {𝓑 𝒢 : Finset (Finset P)} (hp : IsPacking (⊤ : SimpleGraph P) 𝓑)
    (h4 : ∀ B ∈ 𝓑, #B ≤ 4) {ι : U → P} (hι : Function.Injective ι) (hG : 𝒢 ⊆ 𝓑)
    (hbad : ∀ B ∈ 𝒢, 3 ≤ #(pre ι B) ∧ ∃ v ∈ pre ι B, ∀ x ∈ pre ι B, ¬ H.Adj v x) :
    ∃ 𝒥 : Finset (Finset U), IsPacking H 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 4) ∧
      (∀ v, mult 𝒥 v ≤ mult 𝓑 (ι v)) ∧
      (gain 𝓑 : ℝ) + #𝒢 ≤ gain 𝒥 + ∑ p ∈ univ \ univ.image ι, (mult 𝓑 p : ℝ) + defect H := by
  classical
  choose K hK hc hle hb using exists_sel H
  set g : Finset P → Finset U := fun B => K (pre ι B) with hg
  set 𝓕 := {B ∈ 𝓑 | 2 ≤ #(g B)} with hF
  have hmem : ∀ B v, v ∈ g B → ι v ∈ B := fun B v hv => mem_pre.1 (hK _ hv)
  have key : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, ∀ x y, x ≠ y → x ∈ g B → y ∈ g B → x ∈ g B' → y ∈ g B' →
      B = B' := fun B hB B' hB' x y hxy h1 h2 h3 h4 =>
    hp.eq_of_mem hB hB' (fun h => hxy (hι h)) (hmem _ _ h1) (hmem _ _ h2) (hmem _ _ h3)
      (hmem _ _ h4)
  have hinj : Set.InjOn g 𝓕 := by
    intro B hB B' hB' h
    have hB1 := mem_filter.1 (mem_coe.1 hB)
    have hB2 := mem_filter.1 (mem_coe.1 hB')
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hB1.2
    exact key B hB1.1 B' hB2.1 x y hxy hx hy (h ▸ hx) (h ▸ hy)
  have hcard : ∀ B ∈ 𝓑, #(g B) ≤ 4 := by
    intro B hB
    have h1 := card_le_card (hK (pre ι B))
    have h2 := card_pre hι B
    have h3 := h4 B hB
    change #(K (pre ι B)) ≤ 4
    omega
  refine ⟨𝓕.image g, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro J hJ
    obtain ⟨B, _, rfl⟩ := mem_image.1 hJ
    exact hc _
  · intro J hJ
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hJ
    exact (mem_filter.1 hB).2
  · intro J hJ J' hJ' hne
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hJ
    obtain ⟨B', hB', rfl⟩ := mem_image.1 hJ'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hne (congrArg g (key B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 x y hxy hx hy hx' hy'))
  · intro J hJ
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hJ
    exact hcard B (mem_filter.1 hB).1
  · intro v
    unfold mult
    refine (card_le_card (t := ({B ∈ 𝓑 | ι v ∈ B}).image g) ?_).trans card_image_le
    intro J hJ
    obtain ⟨h1, h2⟩ := mem_filter.1 hJ
    obtain ⟨B, hB, rfl⟩ := mem_image.1 h1
    exact mem_image_of_mem _ (mem_filter.2 ⟨(mem_filter.1 hB).1, hmem _ _ h2⟩)
  · have e1 : gain (𝓕.image g) = ∑ B ∈ 𝓑, (#(g B) - 1) := by
      unfold gain
      rw [sum_image hinj, hF, sum_filter]
      refine sum_congr rfl fun B _ => ?_
      split_ifs with h
      · rfl
      · omega
    have e2 : ∑ B ∈ 𝓑, #{p ∈ univ \ univ.image ι | p ∈ B} =
        ∑ p ∈ univ \ univ.image ι, mult 𝓑 p := by
      simp only [mult, card_filter]
      exact sum_comm
    have e3 : #𝒢 = ∑ B ∈ 𝓑, if B ∈ 𝒢 then 1 else 0 := by
      rw [← card_filter]
      congr 1
      ext B
      simp only [mem_filter]
      exact ⟨fun h => ⟨hG h, h⟩, fun h => h.2⟩
    have e4 : ∑ B ∈ 𝓑, (2 * (#B - 1) + 2 * (if B ∈ 𝒢 then 1 else 0)) ≤
        ∑ B ∈ 𝓑, (2 * (#(g B) - 1) + #(nadj H (pre ι B)) +
          2 * #{p ∈ univ \ univ.image ι | p ∈ B}) := by
      refine sum_le_sum fun B hB => ?_
      have h1 := card_pre hι B
      have h2 := hle (pre ι B)
      have h3 := hp.two_le B hB
      change 2 * #(pre ι B) ≤ 2 * #(g B) + _ at h2
      split_ifs with h
      · have h5 := hb (pre ι B) (hbad B h)
        change 2 * #(pre ι B) + 2 ≤ 2 * #(g B) + _ at h5
        omega
      · omega
    simp only [sum_add_distrib, ← mul_sum] at e4
    rw [← e1, e2, ← e3] at e4
    have e5 := sum_nadj_pre H hp hι
    have e6 := card_nadj_univ H
    change 2 * gain 𝓑 + 2 * #𝒢 ≤ _ at e4
    have e7 : (2 * gain 𝓑 + 2 * #𝒢 : ℝ) ≤ 2 * gain (𝓕.image g) + #(nadj H univ) +
        2 * ∑ p ∈ univ \ univ.image ι, (mult 𝓑 p : ℝ) := by
      exact_mod_cast e4.trans (by gcongr)
    rw [e6] at e7
    linarith

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017.LemaB

variable {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]

def nn (v : U) : Finset U := {x | v ≠ x ∧ ¬ H.Adj v x}

theorem mem_nn {v x : U} : x ∈ nn H v ↔ v ≠ x ∧ ¬ H.Adj v x := by
  simp only [nn, mem_filter, mem_univ, true_and]

theorem bad_triples : ∃ 𝒮 : Finset (Finset U),
    (∀ T ∈ 𝒮, #T = 3 ∧ ∃ v ∈ T, ∀ x ∈ T, ¬ H.Adj v x) ∧
    ∑ v, #(nn H v) ^ 2 ≤ 27 * #𝒮 + ∑ v, #(nn H v) := by
  set C : Finset (Σ _ : U, U × U) := univ.sigma fun v => (nn H v).offDiag with hC
  set g : (Σ _ : U, U × U) → Finset U := fun c => {c.1, c.2.1, c.2.2} with hg
  have hmem : ∀ c ∈ C, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 ∧ ¬ H.Adj c.1 c.2.1 ∧
      ¬ H.Adj c.1 c.2.2 := by
    intro c hc
    have h1 := mem_offDiag.1 (mem_sigma.1 hc).2
    have h2 := (mem_nn H).1 h1.1
    have h3 := (mem_nn H).1 h1.2.1
    exact ⟨h2.1, h3.1, h1.2.2, h2.2, h3.2⟩
  refine ⟨C.image g, ?_, ?_⟩
  · intro T hT
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmem c hc
    refine ⟨card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩, c.1, by simp [hg], ?_⟩
    intro x hx
    simp only [hg, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact H.irrefl
    · exact h4
    · exact h5
  · have h1 : #C ≤ 27 * #(C.image g) := by
      refine card_le_mul_card_image C 27 ?_
      intro T hT
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hT
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem c hc
      have h6 : #(g c) = 3 := card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
      have h7 : #((g c).sigma fun _ => g c ×ˢ g c) = 27 := by
        rw [card_sigma, sum_const, card_product, h6]
        rfl
      rw [← h7]
      refine card_le_card ?_
      intro d hd
      have h8 := (mem_filter.1 hd).2
      rw [mem_sigma, mem_product, ← h8]
      simp [hg]
    have h2 : #C + ∑ v, #(nn H v) = ∑ v, #(nn H v) ^ 2 := by
      rw [hC, card_sigma, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [offDiag_card, sq]
      exact Nat.sub_add_cancel (Nat.le_mul_self _)
    omega

theorem sum_nn : (∑ v, (#(nn H v) : ℝ)) = 2 * defect H := by
  rw [← card_nadj_univ, card_nadj_univ_nat]
  push_cast
  rfl

theorem bad_count {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε * (Fintype.card U : ℝ) ^ 2 ≤ 2 * defect H) (hu : 0 < Fintype.card U) :
    ∃ 𝒮 : Finset (Finset U), (∀ T ∈ 𝒮, #T = 3 ∧ ∃ v ∈ T, ∀ x ∈ T, ¬ H.Adj v x) ∧
      ε ^ 2 * (Fintype.card U : ℝ) ^ 3 - (Fintype.card U : ℝ) ^ 2 ≤ 27 * #𝒮 := by
  obtain ⟨𝒮, h1, h2⟩ := bad_triples H
  refine ⟨𝒮, h1, ?_⟩
  have h3 : (∑ v, (#(nn H v) : ℝ) ^ 2) ≤ 27 * #𝒮 + ∑ v, (#(nn H v) : ℝ) := by exact_mod_cast h2
  have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset U)) (f := fun v => (#(nn H v) : ℝ))
  have h5 : (∑ v, (#(nn H v) : ℝ)) ≤ (Fintype.card U : ℝ) ^ 2 := by
    calc (∑ v, (#(nn H v) : ℝ)) ≤ ∑ _v : U, (Fintype.card U : ℝ) :=
          sum_le_sum fun v _ => by exact_mod_cast card_le_univ _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, sq]
  rw [card_univ] at h4
  rw [← sum_nn] at h
  have hu' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hu
  have h6 : (ε * (Fintype.card U : ℝ) ^ 2) ^ 2 ≤ (∑ v, (#(nn H v) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have h7 : (Fintype.card U : ℝ) * (ε ^ 2 * (Fintype.card U : ℝ) ^ 3) ≤
      Fintype.card U * ∑ v, (#(nn H v) : ℝ) ^ 2 := by
    calc _ = (ε * (Fintype.card U : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := h6.trans h4
  have h8 := le_of_mul_le_mul_left h7 hu'
  linarith

theorem rho_count {ε : ℝ} {ρ : U → ℕ} {s₀ : ℕ} (hρ : ∀ v, ρ v ≤ Fintype.card U)
    (h : 2 * ε * (Fintype.card U : ℝ) ^ 2 ≤ ∑ v, (ρ v : ℝ)) (hs : (s₀ : ℝ) ≤ ε * Fintype.card U)
    (hu : 0 < Fintype.card U) : ε * Fintype.card U ≤ #{v | s₀ ≤ ρ v} := by
  have hu' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hu
  have h1 : ∑ v, (ρ v : ℝ) ≤ ∑ v, ((if s₀ ≤ ρ v then (Fintype.card U : ℝ) else 0) + s₀) := by
    refine sum_le_sum fun v _ => ?_
    split_ifs with h2
    · have : (ρ v : ℝ) ≤ Fintype.card U := by exact_mod_cast hρ v
      have : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      linarith
    · have : (ρ v : ℝ) ≤ s₀ := by exact_mod_cast (not_le.1 h2).le
      linarith
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul] at h1
  have h2 : (Fintype.card U : ℝ) * (ε * Fintype.card U) ≤
      Fintype.card U * #{v | s₀ ≤ ρ v} := by nlinarith
  exact le_of_mul_le_mul_left h2 hu'

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017.LemaB

variable {U P : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]
variable (H : SimpleGraph U) [DecidableRel H.Adj]

def Good (D₀ : ℕ) (ρ : U → ℕ) (X : ℝ) : Prop :=
  ∃ 𝒥 : Finset (Finset U), IsPacking H 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 4) ∧
    (∀ v, mult 𝒥 v ≤ D₀ + ρ v) ∧ (Fintype.card U : ℝ) * D₀ - gain 𝒥 ≤ defect H + X

variable {H} in
theorem Good.mono {D₀ : ℕ} {ρ : U → ℕ} {X Y : ℝ} (h : Good H D₀ ρ X) (hXY : X ≤ Y) :
    Good H D₀ ρ Y := by
  obtain ⟨𝒥, h1, h2, h3, h4⟩ := h
  exact ⟨𝒥, h1, h2, h3, by linarith⟩

theorem good_of {𝓑 𝒢 : Finset (Finset P)} (hp : IsPacking (⊤ : SimpleGraph P) 𝓑)
    (h4 : ∀ B ∈ 𝓑, #B ≤ 4) {ι : U → P} (hι : Function.Injective ι) (hG : 𝒢 ⊆ 𝓑)
    (hbad : ∀ B ∈ 𝒢, 3 ≤ #(pre ι B) ∧ ∃ v ∈ pre ι B, ∀ x ∈ pre ι B, ¬ H.Adj v x)
    {D₀ : ℕ} {ρ : U → ℕ} (hm : ∀ v, mult 𝓑 (ι v) ≤ D₀ + ρ v)
    (hm' : ∀ p, (∀ v, ι v ≠ p) → mult 𝓑 p ≤ D₀) :
    Good H D₀ ρ (Fintype.card P * D₀ - gain 𝓑 - #𝒢) := by
  obtain ⟨𝒥, h1, h2, h3, h5⟩ := restrict H hp h4 hι hG hbad
  refine ⟨𝒥, h1, h2, fun v => (h3 v).trans (hm v), ?_⟩
  have h6 : ∑ p ∈ univ \ univ.image ι, (mult 𝓑 p : ℝ) ≤
      ∑ _p ∈ univ \ univ.image ι, (D₀ : ℝ) := by
    refine sum_le_sum fun p hp => ?_
    have h7 := (mem_sdiff.1 hp).2
    exact_mod_cast hm' p fun v hv => h7 (mem_image.2 ⟨v, mem_univ _, hv⟩)
  have h8 := card_sdiff_add_card_eq_card (subset_univ (univ.image ι))
  rw [card_image_of_injective _ hι, card_univ, card_univ] at h8
  rw [sum_const, nsmul_eq_mul] at h6
  have h9 : (Fintype.card P : ℝ) = #(univ \ univ.image ι) + Fintype.card U := by
    exact_mod_cast h8.symm
  rw [h9, add_mul]
  linarith

theorem exists_inj (h : Fintype.card U ≤ Fintype.card P) : ∃ ι : U → P, Function.Injective ι := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨f, f.injective⟩

theorem card_triples {N s : ℕ} {𝓣 : Finset (Finset (Fin N))} (h3 : ∀ T ∈ 𝓣, #T = 3)
    (hm : ∀ x, mult 𝓣 x = s) : (#𝓣 : ℝ) = N * s / 3 := by
  have h := sum_mult_triples h3
  rw [sum_congr rfl fun x _ => hm x, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h' : (N * s : ℝ) = 3 * #𝓣 := by exact_mod_cast h
  linarith

theorem good_K1 (hKTS : KirkmanTripleSystems) {N D₀ : ℕ} (ρ : U → ℕ) (hN : N % 6 = 3)
    (hu : Fintype.card U ≤ N) (hD : 2 * D₀ + 1 ≤ N) : Good H D₀ ρ (N * D₀ / 3) := by
  obtain ⟨_, 𝓣, _, hp, h3, hm, _⟩ := kirkman hKTS hN (le_refl D₀) (by omega)
  obtain ⟨ι, hι⟩ := exists_inj (U := U) (P := Fin N) (by rw [Fintype.card_fin]; exact hu)
  refine (good_of H hp (fun B hB => by rw [h3 B hB]; norm_num) hι (empty_subset _)
    (fun B hB => absurd hB (notMem_empty B)) (fun v => by rw [hm]; omega)
    (fun p _ => (hm p).le)).mono ?_
  rw [gain_triples h3, Fintype.card_fin, card_empty]
  have h1 := card_triples h3 hm
  push_cast
  rw [h1]
  apply le_of_eq
  ring

theorem good_Q {m D₀ : ℕ} (ρ : U → ℕ) (hu : Fintype.card U ≤ 4 * (6 * m + 1))
    (h1 : 6 * m + 1 ≤ D₀) (h2 : D₀ ≤ 2 * (6 * m + 1)) :
    Good H D₀ ρ (2 * (6 * m + 1) * D₀ - (6 * m + 1) ^ 2 + 2 * (6 * m + 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨𝓑, hp, h4, hm, hg⟩ := quad m (t := t) (by omega)
  obtain ⟨ι, hι⟩ := exists_inj (U := U) (P := Pt m) (by rw [card_Pt]; exact hu)
  refine (good_of H hp h4 hι (empty_subset _)
    (fun B hB => absurd hB (notMem_empty B)) (fun v => (hm _).trans (Nat.le_add_right _ _))
    (fun p _ => hm p)).mono ?_
  rw [card_Pt, card_empty]
  have hg' : (3 * (6 * m + 1) ^ 2 + 2 * (6 * m + 1) * t : ℝ) ≤ gain 𝓑 + 2 * (6 * m + 1) := by
    exact_mod_cast hg
  push_cast
  linarith

noncomputable def val (N D₀ : ℕ) : ℝ := N * D₀ - N * (N - 1) / 2 + N * (N - 1 - D₀) / 3

theorem good_K2 (hKTS : KirkmanTripleSystems) {N D₀ : ℕ} (ρ : U → ℕ) (hN : N % 6 = 3)
    (hu : Fintype.card U ≤ N) (hD : N ≤ 2 * D₀ + 1) (hD' : D₀ + 1 ≤ N) :
    Good H D₀ ρ (val N D₀) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hD'
  obtain ⟨_, 𝓣, _, hp, h3, hm, _⟩ := kirkman hKTS hN (le_refl s) (by omega)
  obtain ⟨ι, hι⟩ := exists_inj (U := U) (P := Fin (D₀ + 1 + s))
    (by rw [Fintype.card_fin]; exact hu)
  have h5 : ∀ x, mult (fam 𝓣) x = D₀ := by
    intro x
    have h1 := mult_fam hp h3 x
    rw [hm, Fintype.card_fin] at h1
    omega
  refine (good_of H (fam_packing hp).1 (fam_card_le h3) hι (empty_subset _)
    (fun B hB => absurd hB (notMem_empty B)) (fun v => by rw [h5]; omega)
    (fun p _ => (h5 p).le)).mono ?_
  have h6 := gain_fam hp h3
  have h1 := card_triples h3 hm
  rw [Fintype.card_fin] at h6
  have h7 : (2 * gain (fam 𝓣) + 2 * #𝓣 + (D₀ + 1 + s : ℕ) : ℝ) =
      (D₀ + 1 + s : ℕ) * (D₀ + 1 + s : ℕ) := by exact_mod_cast h6
  rw [h1] at h7
  rw [Fintype.card_fin, card_empty, val]
  push_cast at h7 ⊢
  apply le_of_eq
  linear_combination -(1 / 2 : ℝ) * h7

theorem good_K2a (hKTS : KirkmanTripleSystems) {N D₀ : ℕ} (ρ : U → ℕ) (hN : N % 6 = 3)
    (hu : Fintype.card U ≤ N) (hD : N ≤ 2 * D₀ + 1) (hD' : D₀ + 1 ≤ N)
    {𝒮 : Finset (Finset U)} (hS : ∀ T ∈ 𝒮, #T = 3 ∧ ∃ v ∈ T, ∀ x ∈ T, ¬ H.Adj v x) :
    ∃ X : ℝ, (N * (N - 1 - D₀) / 3 : ℝ) * #𝒮 ≤ X * N.choose 3 ∧ Good H D₀ ρ (val N D₀ - X) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hD'
  obtain ⟨_, 𝓣, _, hp, h3, hm, _⟩ := kirkman hKTS hN (le_refl s) (by omega)
  obtain ⟨ι, hι⟩ := exists_inj (U := U) (P := Fin (D₀ + 1 + s))
    (by rw [Fintype.card_fin]; exact hu)
  have hS' : ∀ T ∈ 𝒮.image (fun T => T.map ⟨ι, hι⟩), #T = 3 := by
    intro T hT
    obtain ⟨T', hT', rfl⟩ := mem_image.1 hT
    rw [card_map]
    exact (hS T' hT').1
  obtain ⟨σ, hσ⟩ := average h3 hS'
  rw [card_image_of_injective _ (map_injective _), Fintype.card_fin] at hσ
  set 𝒢 := {B ∈ 𝓣 | B.map σ.toEmbedding ∈ 𝒮.image (fun T => T.map ⟨ι, hι⟩)} with hG
  have h1 := card_triples h3 hm
  refine ⟨#𝒢, ?_, ?_⟩
  · have h2 : (#𝓣 * #𝒮 : ℝ) ≤ #𝒢 * (D₀ + 1 + s).choose 3 := by exact_mod_cast hσ
    rw [h1] at h2
    refine le_trans (le_of_eq ?_) h2
    push_cast
    ring
  · have h5 : ∀ x, mult (fam 𝓣) x = D₀ := by
      intro x
      have h1 := mult_fam hp h3 x
      rw [hm, Fintype.card_fin] at h1
      omega
    have hι' : Function.Injective fun v => σ.symm (ι v) := σ.symm.injective.comp hι
    refine (good_of H (𝒢 := 𝒢) (fam_packing hp).1 (fam_card_le h3) hι'
      ((filter_subset _ _).trans subset_union_left) ?_ (fun v => by rw [h5]; omega)
      (fun p _ => (h5 p).le)).mono ?_
    · intro B hB
      obtain ⟨T, hT, hTB⟩ := mem_image.1 (mem_filter.1 hB).2
      have h6 : pre (fun v => σ.symm (ι v)) B = T := by
        ext v
        rw [mem_pre]
        have h7 : ι v ∈ B.map σ.toEmbedding ↔ σ.symm (ι v) ∈ B := mem_map_equiv
        rw [← h7, ← hTB]
        exact mem_map' ⟨ι, hι⟩
      rw [h6]
      exact ⟨(hS T hT).1.ge, (hS T hT).2⟩
    · have h6 := gain_fam hp h3
      rw [Fintype.card_fin] at h6
      have h7 : (2 * gain (fam 𝓣) + 2 * #𝓣 + (D₀ + 1 + s : ℕ) : ℝ) =
          (D₀ + 1 + s : ℕ) * (D₀ + 1 + s : ℕ) := by exact_mod_cast h6
      rw [h1] at h7
      rw [Fintype.card_fin, val]
      push_cast at h7 ⊢
      apply le_of_eq
      linear_combination -(1 / 2 : ℝ) * h7

theorem mult_mono {𝓐 𝓑 : Finset (Finset P)} (h : 𝓐 ⊆ 𝓑) (x : P) : mult 𝓐 x ≤ mult 𝓑 x :=
  card_le_card (filter_subset_filter _ h)

theorem good_K2b (hKTS : KirkmanTripleSystems) {N D₀ s₀ : ℕ} (ρ : U → ℕ) (hN : N % 6 = 3)
    (hu : Fintype.card U ≤ N) (hD : N ≤ 2 * D₀ + 1) (hD' : D₀ + 1 + s₀ ≤ N)
    {A : Finset U} (hA : ∀ v ∈ A, s₀ ≤ ρ v) :
    ∃ X : ℝ, (N * s₀ / 3 : ℝ) * (#A).choose 3 ≤ X * N.choose 3 ∧ Good H D₀ ρ (val N D₀ - X) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show D₀ + 1 ≤ N by omega)
  obtain ⟨𝓣₀, 𝓣, hsub, hp, h3, hm, hm₀⟩ := kirkman hKTS hN (show s₀ ≤ s by omega) (by omega)
  obtain ⟨ι, hι⟩ := exists_inj (U := U) (P := Fin (D₀ + 1 + s))
    (by rw [Fintype.card_fin]; exact hu)
  set A' := A.map ⟨ι, hι⟩ with hA'
  obtain ⟨σ, hσ⟩ := average (𝒮 := powersetCard 3 A') (fun B hB => h3 B (hsub hB))
    (fun T hT => (mem_powersetCard.1 hT).2)
  rw [card_powersetCard, card_map, Fintype.card_fin] at hσ
  set 𝒟 := {B ∈ 𝓣₀ | B.map σ.toEmbedding ∈ powersetCard 3 A'} with hDD
  have hDT : 𝒟 ⊆ 𝓣 := (filter_subset _ _).trans hsub
  have h1 := card_triples h3 hm
  have h1₀ := card_triples (fun B hB => h3 B (hsub hB)) hm₀
  have hp' := hp.subset (sdiff_subset (s := 𝓣) (t := 𝒟))
  have h3' : ∀ T ∈ 𝓣 \ 𝒟, #T = 3 := fun T hT => h3 T (mem_sdiff.1 hT).1
  have h5 : ∀ x, mult (fam (𝓣 \ 𝒟)) x = D₀ + mult 𝒟 x := by
    intro x
    have h6 := mult_fam hp' h3' x
    have h7 := mult_union (sdiff_disjoint (s := 𝒟) (t := 𝓣)) x
    rw [sdiff_union_of_subset hDT, hm] at h7
    rw [Fintype.card_fin] at h6
    omega
  have h8 : ∀ x, σ x ∉ A' → mult 𝒟 x = 0 := by
    intro x hx
    unfold mult
    rw [card_eq_zero, filter_eq_empty_iff]
    intro B hB hxB
    exact hx ((mem_powersetCard.1 (mem_filter.1 hB).2).1 (mem_map_of_mem _ hxB))
  have h9 : ∀ x, mult 𝒟 x ≤ s₀ := fun x => (mult_mono (filter_subset _ _) x).trans (hm₀ x).le
  refine ⟨#𝒟, ?_, ?_⟩
  · have h2 : (#𝓣₀ * (#A).choose 3 : ℝ) ≤ #𝒟 * (D₀ + 1 + s).choose 3 := by exact_mod_cast hσ
    rw [h1₀] at h2
    exact h2
  · have hι' : Function.Injective fun v => σ.symm (ι v) := σ.symm.injective.comp hι
    refine (good_of H (𝒢 := ∅) (fam_packing hp').1 (fam_card_le h3') hι'
      (empty_subset _) (fun B hB => absurd hB (notMem_empty B)) ?_ ?_).mono ?_
    · intro v
      rw [h5]
      by_cases hv : v ∈ A
      · have := h9 (σ.symm (ι v))
        have := hA v hv
        omega
      · rw [h8 _ (by
          rw [Equiv.apply_symm_apply]
          exact fun h => hv ((mem_map' ⟨ι, hι⟩).1 h))]
        omega
    · intro p hp
      rw [h5, h8 p]
      · exact le_rfl
      · intro h
        obtain ⟨v, _, hv⟩ := mem_map.1 h
        refine hp v ?_
        rw [Equiv.symm_apply_eq]
        exact hv
    · have h6 := gain_fam hp' h3'
      rw [Fintype.card_fin] at h6
      have h10 := card_sdiff_add_card_eq_card hDT
      have h11 : (#(𝓣 \ 𝒟) : ℝ) + #𝒟 = #𝓣 := by exact_mod_cast h10
      have h7 : (2 * gain (fam (𝓣 \ 𝒟)) + 2 * #(𝓣 \ 𝒟) + (D₀ + 1 + s : ℕ) : ℝ) =
          (D₀ + 1 + s : ℕ) * (D₀ + 1 + s : ℕ) := by exact_mod_cast h6
      rw [h1] at h11
      rw [Fintype.card_fin, card_empty, val]
      push_cast at h7 h11 ⊢
      apply le_of_eq
      linear_combination -(1 / 2 : ℝ) * h7 + h11

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017.LemaB

theorem ar_N {u N : ℝ} (hu : 1 ≤ u) (h1 : u ≤ N) (h2 : N ≤ u + 5) :
    N ^ 2 / 18 ≤ u ^ 2 / 18 + 2 * u := by
  have h3 : N ^ 2 ≤ (u + 5) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  linarith

theorem ar_sq {a u : ℝ} (hu : 0 ≤ u) (h : 3 / 100 * u ≤ a ∨ a ≤ -(3 / 100 * u)) :
    9 / 10000 * u ^ 2 ≤ a ^ 2 := by
  rcases h with h | h
  · have := pow_le_pow_left₀ (by positivity) h 2
    linarith
  · have := pow_le_pow_left₀ (by positivity) (le_neg_of_le_neg h) 2
    linarith

theorem ar_K1 {u N D : ℝ} (hu : 1 ≤ u) (h1 : u ≤ N) (h2 : N ≤ u + 5)
    (h : 3 / 100 * u ≤ D - N / 3 ∨ D - N / 3 ≤ -(3 / 100 * u)) :
    N * D / 3 ≤ D ^ 2 / 2 + u ^ 2 / 18 - 1 / 3000 * u ^ 2 + 20 * u := by
  have h3 := ar_sq (by linarith) h
  have h4 := ar_N hu h1 h2
  have h5 : N * D / 3 = D ^ 2 / 2 + N ^ 2 / 18 - (D - N / 3) ^ 2 / 2 := by ring
  have h6 := sq_nonneg u
  linarith

theorem val_eq (N D : ℕ) : val N D = (D : ℝ) ^ 2 / 2 + (N : ℝ) ^ 2 / 18 + N / 6 -
    ((D : ℝ) - 2 * N / 3) ^ 2 / 2 := by
  unfold val; ring

theorem ar_K2 {u : ℝ} {N D : ℕ} (hu : 1 ≤ u) (h1 : u ≤ N) (h2 : (N : ℝ) ≤ u + 5)
    (h : 3 / 100 * u ≤ (D : ℝ) - 2 * N / 3 ∨ (D : ℝ) - 2 * N / 3 ≤ -(3 / 100 * u)) :
    val N D ≤ (D : ℝ) ^ 2 / 2 + u ^ 2 / 18 - 1 / 3000 * u ^ 2 + 20 * u := by
  have h3 := ar_sq (by linarith) h
  have h4 := ar_N hu h1 h2
  have h6 := sq_nonneg u
  rw [val_eq]
  linarith

theorem ar_K2' {u : ℝ} {N D : ℕ} (hu : 1 ≤ u) (h1 : u ≤ N) (h2 : (N : ℝ) ≤ u + 5) :
    val N D ≤ (D : ℝ) ^ 2 / 2 + u ^ 2 / 18 + 20 * u := by
  have h4 := ar_N hu h1 h2
  have h6 := sq_nonneg ((D : ℝ) - 2 * N / 3)
  rw [val_eq]
  linarith

theorem ar_Q {u p D : ℝ} (hu : 1 ≤ u) (h1 : u / 4 ≤ p) (h2 : p ≤ u / 4 + 6) (h3 : 0 ≤ D)
    (h4 : D ≤ 37 / 100 * u) :
    2 * p * D - p ^ 2 + 2 * p ≤ D ^ 2 / 2 + u ^ 2 / 18 - 1 / 3000 * u ^ 2 + 20 * u := by
  have h5 : p * D ≤ (u / 4 + 6) * D := mul_le_mul_of_nonneg_right h2 h3
  have h6 : (u / 4) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h7 : (13 / 100 * u) ^ 2 ≤ (u / 2 - D) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h8 : D ^ 2 / 2 = (u / 2 - D) ^ 2 / 2 + u * D / 2 - u ^ 2 / 8 := by ring
  have h9 := sq_nonneg u
  linarith

theorem ar_X {u N X C K : ℝ} (hu : 250 ≤ u) (h1 : u ≤ N) (h2 : N ≤ u + 5) (hC0 : 0 < C)
    (hC : C ≤ N ^ 3 / 6) (hK : 0 ≤ K) (h : N * K ≤ X * C) : 3 * K ≤ X * u ^ 2 := by
  have hN : 0 < N := by linarith
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_left ((mul_nonneg hN.le hK).trans h) hC0
  have h3 : N * K ≤ N * (X * N ^ 2 / 6) := by
    calc N * K ≤ X * C := h
      _ ≤ X * (N ^ 3 / 6) := mul_le_mul_of_nonneg_left hC hX
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_left h3 hN
  have h5 : N ^ 2 ≤ 2 * u ^ 2 := by
    have : N ^ 2 ≤ (u + 5) ^ 2 := pow_le_pow_left₀ hN.le h2 2
    nlinarith
  have h6 : X * N ^ 2 ≤ X * (2 * u ^ 2) := mul_le_mul_of_nonneg_left h5 hX
  linarith

theorem ar_div {u X c : ℝ} (hu : 0 < u) (h : c * u ^ 4 ≤ X * u ^ 2) : c * u ^ 2 ≤ X := by
  have h1 : u ^ 2 * (c * u ^ 2) ≤ u ^ 2 * X := by
    calc _ = c * u ^ 4 := by ring
      _ ≤ _ := h.trans (le_of_eq (mul_comm _ _))
  exact le_of_mul_le_mul_left h1 (by positivity)

theorem ar_a {u N X C S D δ : ℝ} (hδ : 0 < δ) (hu : 250 ≤ u) (hu' : 2 ≤ δ ^ 2 * u) (h1 : u ≤ N)
    (h2 : N ≤ u + 5) (hC0 : 0 < C) (hC : C ≤ N ^ 3 / 6) (hD : D ≤ 95 / 100 * u)
    (hS : δ ^ 2 * u ^ 3 - u ^ 2 ≤ 27 * S) (h : N * (N - 1 - D) / 3 * S ≤ X * C) :
    δ ^ 2 / 2000 * u ^ 2 ≤ X := by
  have hu0 : 0 < u := by linarith
  have h3 : 4 / 100 * u ≤ N - 1 - D := by linarith
  have h4 : δ ^ 2 * u ^ 3 / 54 ≤ S := by
    have h5 : 2 * u ^ 2 ≤ δ ^ 2 * u * u ^ 2 := mul_le_mul_of_nonneg_right hu' (by positivity)
    have h6 : δ ^ 2 * u * u ^ 2 = δ ^ 2 * u ^ 3 := by ring
    linarith
  have h7 : 4 / 100 * u * (δ ^ 2 * u ^ 3 / 54) ≤ (N - 1 - D) * S :=
    mul_le_mul h3 h4 (by positivity) (le_trans (by positivity) h3)
  have h8 := ar_X (K := (N - 1 - D) * S / 3) hu h1 h2 hC0 hC
    (div_nonneg (le_trans (by positivity) h7) (by norm_num)) (le_trans (le_of_eq (by ring)) h)
  refine ar_div hu0 ?_
  have h9 : 0 ≤ δ ^ 2 * u ^ 4 := by positivity
  have h10 : 4 / 100 * u * (δ ^ 2 * u ^ 3 / 54) = δ ^ 2 * u ^ 4 / 1350 := by ring
  linarith

theorem ar_b {u N X C S s δ : ℝ} (hδ : 0 < δ) (hu : 250 ≤ u) (h1 : u ≤ N)
    (h2 : N ≤ u + 5) (hC0 : 0 < C) (hC : C ≤ N ^ 3 / 6) (hs : δ * u / 8 ≤ s)
    (hS : (δ * u / 8) ^ 3 ≤ 6 * S) (h : N * s / 3 * S ≤ X * C) :
    δ ^ 4 / 30000 * u ^ 2 ≤ X := by
  have hu0 : 0 < u := by linarith
  have h4 : (δ * u / 8) ^ 3 / 6 ≤ S := by linarith
  have h7 : δ * u / 8 * ((δ * u / 8) ^ 3 / 6) ≤ s * S :=
    mul_le_mul hs h4 (by positivity) (le_trans (by positivity) hs)
  have h8 := ar_X (K := s * S / 3) hu h1 h2 hC0 hC
    (div_nonneg (le_trans (by positivity) h7) (by norm_num)) (le_trans (le_of_eq (by ring)) h)
  refine ar_div hu0 ?_
  have h9 : 0 ≤ δ ^ 4 * u ^ 4 := by positivity
  have h10 : δ * u / 8 * ((δ * u / 8) ^ 3 / 6) = δ ^ 4 * u ^ 4 / 24576 := by ring
  linarith

theorem choose_three_le (N : ℕ) : (N.choose 3 : ℝ) ≤ (N : ℝ) ^ 3 / 6 := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose N 3
  have h2 := Nat.descFactorial_le_pow N 3
  have h3 : 6 * N.choose 3 ≤ N ^ 3 := by
    have : Nat.factorial 3 = 6 := rfl
    rw [this] at h1
    omega
  have h4 : (6 * N.choose 3 : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast h3
  linarith

theorem le_choose_three {a : ℕ} {x : ℝ} (hx : 2 ≤ x) (h : 2 * x ≤ a) :
    x ^ 3 ≤ 6 * (a.choose 3 : ℝ) := by
  have h0 : (4 : ℝ) ≤ a := by linarith
  have h0' : 4 ≤ a := by exact_mod_cast h0
  have h1 := Nat.descFactorial_eq_factorial_mul_choose a 3
  have h2 := Nat.pow_sub_le_descFactorial a 3
  have h3 : (a - 2) ^ 3 ≤ 6 * a.choose 3 := by
    have h4 : Nat.factorial 3 = 6 := rfl
    have h5 : a + 1 - 3 = a - 2 := by omega
    rw [h4] at h1
    rw [h5] at h2
    omega
  have h6 : (((a - 2 : ℕ) : ℝ)) ^ 3 ≤ 6 * (a.choose 3 : ℝ) := by exact_mod_cast h3
  refine le_trans (pow_le_pow_left₀ (by linarith) ?_ 3) h6
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

end Erdos1017.LemaB

end

section

open Finset

namespace Erdos1017

namespace LemaB

variable {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]

theorem far (hKTS : KirkmanTripleSystems) {D₀ : ℕ} (ρ : U → ℕ) (hu : 250 ≤ Fintype.card U)
    (hD : D₀ + 2 ≤ Fintype.card U)
    (h : (D₀ : ℝ) < 55 / 100 * Fintype.card U ∨ 95 / 100 * (Fintype.card U : ℝ) < D₀) :
    Good H D₀ ρ ((D₀ : ℝ) ^ 2 / 2 + (Fintype.card U : ℝ) ^ 2 / 18
      - 1 / 3000 * (Fintype.card U : ℝ) ^ 2 + 20 * Fintype.card U) := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = Fintype.card U := ⟨_, rfl⟩
  rw [← hu_def] at hu hD h ⊢
  have hur : (250 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨N, hN, h1, h2⟩ : ∃ N, N % 6 = 3 ∧ u ≤ N ∧ N ≤ u + 5 :=
    ⟨6 * ((u + 2) / 6) + 3, by omega, by omega, by omega⟩
  have h1r : (u : ℝ) ≤ N := by exact_mod_cast h1
  have h2r : (N : ℝ) ≤ u + 5 := by exact_mod_cast h2
  have hu1 : (1 : ℝ) ≤ u := by linarith
  by_cases hN2 : 2 * D₀ + 1 ≤ N
  · by_cases h3 : (D₀ : ℝ) < 30 / 100 * u
    · exact (good_K1 H hKTS ρ hN (hu_def ▸ h1) hN2).mono
        (ar_K1 hu1 h1r h2r (Or.inr (by linarith)))
    · by_cases h4 : (D₀ : ℝ) ≤ 37 / 100 * u
      · obtain ⟨m, h5, h6⟩ : ∃ m, u ≤ 4 * (6 * m + 1) ∧ 4 * (6 * m + 1) ≤ u + 24 :=
          ⟨(u + 19) / 24, by omega, by omega⟩
        have h5r : (u : ℝ) ≤ 4 * (6 * m + 1) := by exact_mod_cast h5
        have h6r : (4 * (6 * m + 1) : ℝ) ≤ u + 24 := by exact_mod_cast h6
        have h7 : 6 * m + 1 ≤ D₀ := by
          have : (6 * m + 1 : ℝ) ≤ D₀ := by linarith
          exact_mod_cast this
        have h8 : D₀ ≤ 2 * (6 * m + 1) := by
          have : (D₀ : ℝ) ≤ 2 * (6 * m + 1) := by linarith
          exact_mod_cast this
        exact (good_Q H ρ (hu_def ▸ h5) h7 h8).mono
          (ar_Q hu1 (by linarith) (by linarith) (Nat.cast_nonneg _) h4)
      · exact (good_K1 H hKTS ρ hN (hu_def ▸ h1) hN2).mono
          (ar_K1 hu1 h1r h2r (Or.inl (by linarith)))
  · refine (good_K2 H hKTS ρ hN (hu_def ▸ h1) (by omega) (by omega)).mono
      (ar_K2 hu1 h1r h2r ?_)
    rcases h with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem near (hKTS : KirkmanTripleSystems) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) {D₀ : ℕ}
    (ρ : U → ℕ) (hu : 1000 ≤ δ ^ 2 * Fintype.card U) (hD : ∀ v, D₀ + ρ v + 2 ≤ Fintype.card U)
    (h1 : 55 / 100 * (Fintype.card U : ℝ) ≤ D₀) (h2 : (D₀ : ℝ) ≤ 95 / 100 * Fintype.card U)
    (h : δ * (Fintype.card U : ℝ) ^ 2 ≤ ∑ v, (ρ v : ℝ) + defect H) :
    Good H D₀ ρ ((D₀ : ℝ) ^ 2 / 2 + (Fintype.card U : ℝ) ^ 2 / 18
      - δ ^ 4 / 30000 * (Fintype.card U : ℝ) ^ 2 + 20 * Fintype.card U) := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = Fintype.card U := ⟨_, rfl⟩
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hur : 1000 / δ ≤ δ * u ∧ 100000 ≤ δ * u ∧ (250 : ℝ) ≤ u := by
    rw [← hu_def] at hu
    have h3 : 1000 / δ ≤ δ * u := by
      rw [div_le_iff₀ hδ]
      linarith
    have h4 : 100000 ≤ 1000 / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h5 : δ * u ≤ 1 / 100 * u := mul_le_mul_of_nonneg_right hδ' hu0
    exact ⟨h3, h4.trans h3, by linarith⟩
  obtain ⟨-, hδu, hur⟩ := hur
  have hδu' : δ * u ≤ 1 / 100 * u := mul_le_mul_of_nonneg_right hδ' hu0
  have hupos : 0 < Fintype.card U := by
    rw [← hu_def]
    have : (0 : ℝ) < u := by linarith
    exact_mod_cast this
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hu250 : 250 ≤ u := by exact_mod_cast hur
  obtain ⟨N, hN, hN1, hN2⟩ : ∃ N, N % 6 = 3 ∧ u ≤ N ∧ N ≤ u + 5 :=
    ⟨6 * ((u + 2) / 6) + 3, by omega, by omega, by omega⟩
  have h1r : (u : ℝ) ≤ N := by exact_mod_cast hN1
  have h2r : (N : ℝ) ≤ u + 5 := by exact_mod_cast hN2
  have hC0 : (0 : ℝ) < N.choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
  have hC := choose_three_le N
  rw [← hu_def] at h1 h2
  have hN3 : N ≤ 2 * D₀ + 1 := by
    have : (N : ℝ) ≤ 2 * D₀ + 1 := by linarith
    exact_mod_cast this
  have hval := ar_K2' (N := N) (D := D₀) hu1 h1r h2r
  have hδ4 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le (by linarith) (by norm_num)
  have husq : (0 : ℝ) ≤ (u : ℝ) ^ 2 := sq_nonneg _
  by_cases hdef : δ * (Fintype.card U : ℝ) ^ 2 ≤ 2 * defect H
  · obtain ⟨𝒮, hS, hS'⟩ := bad_count H hδ.le hdef hupos
    have hD' : D₀ + 1 ≤ N := by
      have : (D₀ : ℝ) + 1 ≤ N := by linarith
      exact_mod_cast this
    obtain ⟨X, hX, hg⟩ := good_K2a H hKTS ρ hN (hu_def ▸ hN1) hN3 hD' hS
    rw [← hu_def] at hS' hu ⊢
    have hX' := ar_a hδ hur (by linarith) h1r h2r hC0 hC h2 hS' hX
    refine hg.mono ?_
    have h5 : δ ^ 4 * (u : ℝ) ^ 2 ≤ δ ^ 2 * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hδ4 husq
    have h6 : 0 ≤ δ ^ 2 * (u : ℝ) ^ 2 := by positivity
    linarith
  · have hρ : 2 * (δ / 4) * (Fintype.card U : ℝ) ^ 2 ≤ ∑ v, (ρ v : ℝ) := by linarith
    have hs1 := Nat.floor_le (show 0 ≤ δ * u / 4 by positivity)
    have hs2 := Nat.lt_floor_add_one (δ * u / 4)
    set s₀ := ⌊δ * u / 4⌋₊ with hs0
    have hA := rho_count (ρ := ρ) (s₀ := s₀) (fun v => by have := hD v; omega) hρ
      (by rw [← hu_def]; linarith) hupos
    have hD' : D₀ + 1 + s₀ ≤ N := by
      have : (D₀ : ℝ) + 1 + s₀ ≤ N := by linarith
      exact_mod_cast this
    obtain ⟨X, hX, hg⟩ := good_K2b H hKTS ρ hN (hu_def ▸ hN1) hN3 hD' (A := {v | s₀ ≤ ρ v})
      (fun v hv => (mem_filter.1 hv).2)
    rw [← hu_def] at hA ⊢
    have hS := le_choose_three (a := #{v | s₀ ≤ ρ v}) (x := δ * u / 8) (by linarith) (by linarith)
    have hX' := ar_b hδ hur h1r h2r hC0 hC (by linarith) hS hX
    refine hg.mono ?_
    linarith

end LemaB

theorem lemma_B (hKTS : KirkmanTripleSystems) (ε : ℝ) (hε : 0 < ε) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ C₂ : ℝ,
    ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
      (D₀ : ℕ) (ρ : U → ℕ), 1 ≤ D₀ → (∀ v, D₀ + ρ v + 2 ≤ Fintype.card U) →
      ((D₀ : ℝ) < 55 / 100 * Fintype.card U ∨ 95 / 100 * (Fintype.card U : ℝ) < D₀ ∨
        ε * (Fintype.card U : ℝ) ^ 2 < ∑ v, (ρ v : ℝ) + defect H) →
      ∃ 𝒥 : Finset (Finset U), IsPacking H 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 4) ∧
        (∀ v, mult 𝒥 v ≤ D₀ + ρ v) ∧
        (Fintype.card U : ℝ) * D₀ - gain 𝒥 ≤ (D₀ : ℝ) ^ 2 / 2 + (Fintype.card U : ℝ) ^ 2 / 18
          - ε₁ * (Fintype.card U : ℝ) ^ 2 + defect H + C₂ * Fintype.card U := by
  obtain ⟨δ, hδ, hδ', hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧ δ ≤ ε :=
    ⟨min ε (1 / 100), lt_min hε (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
  have hC : 0 ≤ 1000 / δ ^ 2 := by positivity
  refine ⟨δ ^ 4 / 30000, by positivity, 20 + 1000 / δ ^ 2, ?_⟩
  intro U _ _ H _ D₀ ρ _ hD h
  have hu0 : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
  have husq := sq_nonneg (Fintype.card U : ℝ)
  have h4 : δ ^ 4 * (Fintype.card U : ℝ) ^ 2 ≤ 1 * (Fintype.card U : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hδ4 husq
  have hCu := mul_nonneg hC hu0
  by_cases hu : 1000 ≤ δ ^ 2 * Fintype.card U
  · have hgood : LemaB.Good H D₀ ρ ((D₀ : ℝ) ^ 2 / 2 + (Fintype.card U : ℝ) ^ 2 / 18
        - δ ^ 4 / 30000 * (Fintype.card U : ℝ) ^ 2 + 20 * Fintype.card U) := by
      by_cases hfar : (D₀ : ℝ) < 55 / 100 * Fintype.card U ∨ 95 / 100 * (Fintype.card U : ℝ) < D₀
      · have h1 : δ ^ 2 * Fintype.card U ≤ 1 * Fintype.card U :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le (by linarith)) hu0
        have h2 : (1000 : ℝ) ≤ Fintype.card U := by linarith
        have h3 : 1000 ≤ Fintype.card U := by exact_mod_cast h2
        have hne : Nonempty U := Fintype.card_pos_iff.1 (by omega)
        obtain ⟨v⟩ := hne
        refine (LemaB.far H hKTS ρ (by omega) (by have := hD v; omega) hfar).mono ?_
        linarith
      · rw [not_or, not_lt, not_lt] at hfar
        refine LemaB.near H hKTS hδ hδ' ρ hu hD hfar.1 hfar.2 ?_
        rcases h with h | h | h
        · exact absurd h (not_lt.2 hfar.1)
        · exact absurd h (not_lt.2 hfar.2)
        · exact (mul_le_mul_of_nonneg_right hδε husq).trans h.le
    obtain ⟨𝒥, h1, h2, h3, h5⟩ := hgood
    exact ⟨𝒥, h1, h2, h3, by linarith⟩
  · refine ⟨∅, IsPacking.empty, by simp, by simp [mult], ?_⟩
    have h5 := LemaB.defect_nonneg H
    have h6 : (Fintype.card U : ℝ) ≤ 1000 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h7 : (Fintype.card U : ℝ) * D₀ ≤ 1000 / δ ^ 2 * Fintype.card U := by
      rcases isEmpty_or_nonempty U with hU | ⟨⟨v⟩⟩
      · simp
      · have h8 : (D₀ : ℝ) ≤ Fintype.card U := by
          have := hD v
          exact_mod_cast (by omega : D₀ ≤ Fintype.card U)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (h8.trans h6) hu0
    have h9 := sq_nonneg (D₀ : ℝ)
    have h10 : (gain (∅ : Finset (Finset U)) : ℝ) = 0 := by simp [gain]
    rw [h10]
    linarith

end Erdos1017

end

section

open Finset

namespace Erdos1017.Estructura

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem dg_union {X Y : Finset V} (h : Disjoint X Y) (v : V) :
    dg G (X ∪ Y) v = dg G X v + dg G Y v := by
  unfold dg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem dg_mono {X Y : Finset V} (h : X ⊆ Y) (v : V) : dg G X v ≤ dg G Y v :=
  card_le_card (filter_subset_filter _ h)

theorem ndg_mono {X Y : Finset V} (h : X ⊆ Y) (v : V) : ndg G X v ≤ ndg G Y v :=
  card_le_card (filter_subset_filter _ h)

theorem dg_le_add {X A S : Finset V} (h : X ⊆ A ∪ S) (v : V) : dg G X v ≤ dg G A v + #S := by
  refine (dg_mono h v).trans ?_
  unfold dg
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

theorem ndg_le_add {X A S : Finset V} (h : X ⊆ A ∪ S) (v : V) : ndg G X v ≤ ndg G A v + #S := by
  refine (ndg_mono h v).trans ?_
  unfold ndg
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

theorem sum_dg_comm (X Y : Finset V) : ∑ x ∈ X, dg G Y x = ∑ y ∈ Y, dg G X y := by
  simp only [dg, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x y]

theorem sum_ndg_comm (X Y : Finset V) : ∑ x ∈ X, ndg G Y x = ∑ y ∈ Y, ndg G X y := by
  simp only [ndg, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x y]

theorem card_edges_eq {X Y : Finset V} (hd : Disjoint X Y) (hu : X ∪ Y = univ) :
    #G.edgeFinset = #(pairs G X) + #(pairs G Y) + ∑ x ∈ X, dg G Y x := by
  have h1 := two_mul_card_pairs (G := G) (X ∪ Y)
  have h2 := two_mul_card_pairs (G := G) X
  have h3 := two_mul_card_pairs (G := G) Y
  have h4 := sum_dg_comm (G := G) X Y
  rw [sum_union hd] at h1
  simp only [dg_union hd, sum_add_distrib] at h1
  rw [hu] at h1
  rw [card_edgeFinset_eq]
  omega

theorem sum_dg_add_sum_ndg (X Y : Finset V) :
    ∑ x ∈ X, dg G Y x + ∑ x ∈ X, ndg G Y x = #X * #Y := by
  rw [← sum_add_distrib, sum_congr rfl fun x _ => dg_add_ndg Y x, sum_const, smul_eq_mul]

theorem dg_singleton_self (v : V) : dg G {v} v = 0 := by
  simp [dg]

theorem card_pairs_insert {X : Finset V} {v : V} (hv : v ∉ X) :
    #(pairs G (insert v X)) = #(pairs G X) + dg G X v := by
  have hd : Disjoint {v} X := disjoint_singleton_left.2 hv
  have h1 := two_mul_card_pairs (G := G) ({v} ∪ X)
  have h2 := two_mul_card_pairs (G := G) X
  have h3 := sum_dg_comm (G := G) X {v}
  rw [sum_union hd] at h1
  simp only [dg_union hd, sum_add_distrib, sum_singleton, dg_singleton_self] at h1
  rw [sum_singleton] at h3
  rw [insert_eq]
  omega

theorem opt_of_min {X : Finset V}
    (h : ∀ Z : Finset V, #(pairs G X) + #(pairs G Xᶜ) ≤ #(pairs G Z) + #(pairs G Zᶜ))
    {v : V} (hv : v ∈ X) : dg G X v ≤ dg G Xᶜ v := by
  have h1 := h (X.erase v)
  have h2 := card_pairs_insert (G := G) (notMem_erase v X)
  have h3 := card_pairs_insert (G := G) (X := Xᶜ) (v := v) (by simp [hv])
  have h4 := dg_union (G := G) (disjoint_singleton_left.2 (notMem_erase v X)) v
  rw [compl_erase] at h1
  rw [insert_erase hv] at h2
  rw [← insert_eq, insert_erase hv, dg_singleton_self] at h4
  omega

theorem exists_cut (N : Finset V) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = univ ∧
      #(pairs G X) + #(pairs G Y) ≤ #(pairs G N) + #(pairs G Nᶜ) ∧
      (∀ v ∈ X, dg G X v ≤ dg G Y v) ∧ ∀ v ∈ Y, dg G Y v ≤ dg G X v := by
  obtain ⟨X, -, hX⟩ := exists_min_image (univ : Finset (Finset V))
    (fun Z => #(pairs G Z) + #(pairs G Zᶜ)) ⟨∅, mem_univ _⟩
  refine ⟨X, Xᶜ, disjoint_compl_right, union_compl X, hX N (mem_univ _),
    fun v hv => opt_of_min (fun Z => hX Z (mem_univ _)) hv, fun v hv => ?_⟩
  have h := opt_of_min (G := G) (X := Xᶜ) (fun Z => ?_) hv
  · rwa [compl_compl] at h
  · rw [compl_compl, add_comm]
    exact hX Z (mem_univ _)

theorem exists_triangles (G : SimpleGraph V) : ∃ 𝒬 : Finset (Finset V), IsPacking G 𝒬 ∧
    (∀ K ∈ 𝒬, #K = 3) ∧ ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      Used 𝒬 x y ∨ Used 𝒬 y z ∨ Used 𝒬 x z := by
  classical
  obtain ⟨𝒬, hQ, hmax⟩ := exists_max_image
    (univ.filter fun 𝒬 : Finset (Finset V) => IsPacking G 𝒬 ∧ ∀ K ∈ 𝒬, #K = 3) card
    ⟨∅, by simp [IsPacking.empty]⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hQ
  refine ⟨𝒬, h1, h2, fun x y z hxy hyz hxz => ?_⟩
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have hc : G.IsClique ({x, y, z} : Finset V) := by
    simp [SimpleGraph.isClique_iff, Set.pairwise_insert, hxy, hyz, hxz, hxy.symm, hyz.symm,
      hxz.symm]
  have h3 : #({x, y, z} : Finset V) = 3 := card_eq_three.2 ⟨x, y, z, hxy.ne, hxz.ne, hyz.ne, rfl⟩
  have hun : ∀ a ∈ ({x, y, z} : Finset V), ∀ b ∈ ({x, y, z} : Finset V), a ≠ b → ¬ Used 𝒬 a b := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | assumption
        | (rw [used_comm]; assumption)
  have hP := h1.insert hc (by omega) hun
  have hnot := notMem_of_not_used (by omega) hun
  have h4 := hmax (insert {x, y, z} 𝒬) (mem_filter.2 ⟨mem_univ _, hP, fun K hK => ?_⟩)
  · rw [card_insert_of_notMem hnot] at h4
    omega
  · rcases mem_insert.1 hK with rfl | hK
    exacts [h3, h2 K hK]

def free (G : SimpleGraph V) (𝒬 : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Used 𝒬 x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (𝒬 : Finset (Finset V)) : DecidableRel (free G 𝒬).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ ¬ Used 𝒬 x y))

theorem card_pairs_free {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) (h3 : ∀ K ∈ 𝒬, #K = 3)
    (X : Finset V) : #(pairs G X) ≤ #(pairs (free G 𝒬) X) + 3 * #𝒬 := by
  have h1 := h.card_used_pairs univ fun K _ => subset_univ K
  have h2 : ∑ K ∈ 𝒬, (#K).choose 2 = 3 * #𝒬 := by
    rw [sum_congr rfl fun K hK => by rw [h3 K hK], sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [← h2, ← h1]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨x, y, rfl, hx, hy, hxy⟩ := exists_of_mem_pairs hp
  rw [mem_union]
  by_cases hu : Used 𝒬 x y
  · right
    obtain ⟨K, hK, hxK, hyK⟩ := hu
    refine mem_filter.2 ⟨pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, hxy⟩, K, hK, ?_⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · left
    exact pair_mem_pairs.2 ⟨hx, hy, hxy, hu⟩

theorem exists_indep (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ x y z, H.Adj x y → H.Adj y z → H.Adj x z → False) :
    ∃ N : Finset V, #(pairs H N) = 0 ∧ #(pairs H univ) + #(pairs H Nᶜ) ≤ #N * #Nᶜ := by
  obtain ⟨N, hN, hmax⟩ := exists_max_image
    (univ.filter fun N : Finset V => ∀ x ∈ N, ∀ y ∈ N, ¬ H.Adj x y) card ⟨∅, by simp⟩
  have hN' := (mem_filter.1 hN).2
  have h0 : #(pairs H N) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨x, y, -, hx, hy, h⟩ := exists_of_mem_pairs hp
    exact hN' x hx y hy h
  refine ⟨N, h0, ?_⟩
  have h1 := card_edges_eq (G := H) (disjoint_compl_right (a := N)) (union_compl N)
  have h2 := two_mul_card_pairs (G := H) Nᶜ
  have h3 := sum_dg_comm (G := H) N Nᶜ
  have h4 : ∑ x ∈ Nᶜ, (dg H N x + dg H Nᶜ x) ≤ ∑ _x ∈ Nᶜ, #N := by
    refine sum_le_sum fun x _ => ?_
    rw [← dg_union disjoint_compl_right, union_compl]
    refine hmax _ (mem_filter.2 ⟨mem_univ _, fun y hy z hz hyz => ?_⟩)
    exact hH x y z (mem_filter.1 hy).2 hyz (mem_filter.1 hz).2
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at h4
  rw [card_edgeFinset_eq] at h1
  omega

theorem exists_near (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ ν : ℕ, cp G + 2 * ν ≤ #G.edgeFinset ∧ ∃ N : Finset V,
      #(pairs G N) + #(pairs G Nᶜ) + #G.edgeFinset ≤ 9 * ν + #N * #Nᶜ := by
  obtain ⟨𝒬, h1, h2, h3⟩ := exists_triangles G
  have h4 := cp_add_sav_le h1
  have h5 : sav 𝒬 = 2 * #𝒬 := by
    unfold sav
    rw [sum_congr rfl fun K hK => by rw [h2 K hK], sum_const, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨N, h6, h7⟩ := exists_indep (free G 𝒬) fun x y z hxy hyz hxz => by
    rcases h3 x y z hxy.1 hyz.1 hxz.1 with h | h | h
    exacts [hxy.2 h, hyz.2 h, hxz.2 h]
  refine ⟨#𝒬, by omega, N, ?_⟩
  have h8 := card_pairs_free h1 h2 N
  have h9 := card_pairs_free h1 h2 Nᶜ
  have h10 := card_pairs_free h1 h2 univ
  rw [card_edgeFinset_eq]
  omega

end Erdos1017.Estructura

end

section

open Finset

namespace Erdos1017.Estructura

section Sets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def good (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  {v ∈ X | 100 * dg G X v ≤ Fintype.card V ∧ 100 * ndg G Y v ≤ Fintype.card V}

def bad (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  {v ∈ X | ¬ (100 * dg G X v ≤ Fintype.card V ∧ 100 * ndg G Y v ≤ Fintype.card V)}

theorem good_subset (X Y : Finset V) : good G X Y ⊆ X := filter_subset _ _

theorem bad_subset (X Y : Finset V) : bad G X Y ⊆ X := filter_subset _ _

theorem good_union_bad (X Y : Finset V) : good G X Y ∪ bad G X Y = X :=
  filter_union_filter_not_eq _ _

theorem disjoint_good_bad (X Y : Finset V) : Disjoint (good G X Y) (bad G X Y) :=
  disjoint_filter_filter_not _ _ _

theorem card_mul_bad_le (X Y : Finset V) :
    Fintype.card V * #(bad G X Y) ≤ 100 * (2 * #(pairs G X) + ∑ x ∈ X, ndg G Y x) := by
  have h1 : ∑ _v ∈ bad G X Y, Fintype.card V ≤ ∑ v ∈ bad G X Y, 100 * (dg G X v + ndg G Y v) := by
    refine sum_le_sum fun v hv => ?_
    have := (mem_filter.1 hv).2
    omega
  have h2 : ∑ v ∈ bad G X Y, 100 * (dg G X v + ndg G Y v) ≤
      ∑ v ∈ X, 100 * (dg G X v + ndg G Y v) :=
    sum_le_sum_of_subset (bad_subset X Y)
  have h3 : ∑ v ∈ X, 100 * (dg G X v + ndg G Y v) =
      100 * (2 * #(pairs G X) + ∑ x ∈ X, ndg G Y x) := by
    rw [← mul_sum, sum_add_distrib, ← two_mul_card_pairs]
  rw [sum_const, smul_eq_mul, mul_comm] at h1
  exact (h1.trans h2).trans h3.le

theorem alt_aux {X Y A B S : Finset V} {n d : ℕ} (hX : X ⊆ A ∪ S) (hY : Y ⊆ B ∪ S) (hA : A ⊆ X)
    (hc : n ≤ 4 * #A) (hsmall : 100000 * d ≤ n) (hS : #S ≤ d) {v : V}
    (hopt : dg G X v ≤ dg G Y v) (hv : ¬ (100 * dg G X v ≤ n ∧ 100 * ndg G Y v ≤ n)) :
    (12 * d ≤ ndg G A v ∧ 12 * d ≤ ndg G B v) ∨
      (n ≤ 100 * (dg G A v + #S) ∧ n ≤ 100 * (dg G B v + #S)) := by
  have a1 := dg_le_add (G := G) hX v
  have a2 := dg_le_add (G := G) hY v
  have a3 := ndg_le_add (G := G) hY v
  have a4 := dg_mono (G := G) hA v
  have a5 := dg_add_ndg (G := G) A v
  by_cases h : 100 * dg G X v ≤ n
  · left
    have h' : n < 100 * ndg G Y v := by
      by_contra hcon
      exact hv ⟨h, by omega⟩
    clear hv
    omega
  · right
    clear hv
    omega

theorem setup_of_cut {X Y : Finset V} (hd : Disjoint X Y) (hu : X ∪ Y = univ)
    (h1 : ∀ v ∈ X, dg G X v ≤ dg G Y v) (h2 : ∀ v ∈ Y, dg G Y v ≤ dg G X v)
    (hle : #(good G Y X) ≤ #(good G X Y))
    (hsmall : 100000 * (#(bad G X Y ∪ bad G Y X) + (#(good G X Y) - #(good G Y X))) ≤
      Fintype.card V)
    (hI : 1000000 * (#(pairs G X) + #(pairs G Y)) ≤ Fintype.card V ^ 2)
    (hM : 1000000 * ∑ x ∈ X, ndg G Y x ≤ Fintype.card V ^ 2) :
    Setup G (good G X Y) (good G Y X) (bad G X Y ∪ bad G Y X) := by
  have sA := good_subset (G := G) X Y
  have sB := good_subset (G := G) Y X
  have tA := bad_subset (G := G) X Y
  have tB := bad_subset (G := G) Y X
  have uA := good_union_bad (G := G) X Y
  have uB := good_union_bad (G := G) Y X
  have dAB : Disjoint (good G X Y) (good G Y X) := disjoint_of_subset_left sA
    (disjoint_of_subset_right sB hd)
  have dAS : Disjoint (good G X Y) (bad G X Y ∪ bad G Y X) := disjoint_union_right.2
    ⟨disjoint_good_bad X Y, disjoint_of_subset_left sA (disjoint_of_subset_right tB hd)⟩
  have dBS : Disjoint (good G Y X) (bad G X Y ∪ bad G Y X) := disjoint_union_right.2
    ⟨disjoint_of_subset_left sB (disjoint_of_subset_right tA hd.symm), disjoint_good_bad Y X⟩
  have cX : X ⊆ good G X Y ∪ (bad G X Y ∪ bad G Y X) := by
    conv_lhs => rw [← uA]
    exact union_subset_union_right subset_union_left
  have cY : Y ⊆ good G Y X ∪ (bad G X Y ∪ bad G Y X) := by
    conv_lhs => rw [← uB]
    exact union_subset_union_right subset_union_right
  have hcov : good G X Y ∪ good G Y X ∪ (bad G X Y ∪ bad G Y X) = univ := by
    rw [union_union_union_comm, uA, uB, hu]
  have hcard : #(good G X Y) + #(good G Y X) + #(bad G X Y ∪ bad G Y X) = Fintype.card V := by
    rw [← card_union_of_disjoint dAB, ← card_union_of_disjoint (disjoint_union_left.2 ⟨dAS, dBS⟩),
      hcov, card_univ]
  have pmono : ∀ {P Q : Finset V}, P ⊆ Q → #(pairs G P) ≤ #(pairs G Q) := fun hPQ =>
    card_le_card fun p hp => mem_pairs.2 ⟨(mem_pairs.1 hp).1.trans hPQ, (mem_pairs.1 hp).2⟩
  refine ⟨dAB, dAS, dBS, hcov, hle, hsmall, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := (mem_filter.1 hx).2
    exact ⟨(Nat.mul_le_mul_left _ (dg_mono sA x)).trans h.1,
      (Nat.mul_le_mul_left _ (ndg_mono sB x)).trans h.2⟩
  · intro x hx
    have h := (mem_filter.1 hx).2
    exact ⟨(Nat.mul_le_mul_left _ (dg_mono sB x)).trans h.1,
      (Nat.mul_le_mul_left _ (ndg_mono sA x)).trans h.2⟩
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (pmono sA) (pmono sB))).trans hI
  · refine (Nat.mul_le_mul_left _ ?_).trans hM
    exact (sum_le_sum fun x _ => ndg_mono sB x).trans (sum_le_sum_of_subset sA)
  · intro v hv
    rcases mem_union.1 hv with hv | hv
    · exact alt_aux cX cY sA (by omega) hsmall (Nat.le_add_right _ _) (h1 v (tA hv))
        (mem_filter.1 hv).2
    · have h := alt_aux cY cX sB (by omega) hsmall (Nat.le_add_right _ _) (h2 v (tB hv))
        (mem_filter.1 hv).2
      exact h.imp And.symm And.symm

end Sets

theorem num_basic {n k I M x y c : ℝ} (hxy : x + y = n) (hk : k + M = I + x * y)
    (hI : I ≤ 8 * (k - n ^ 2 / 4)) (hc : k - n ^ 2 / 4 ≤ c * n ^ 2) (hI0 : 0 ≤ I) (hM0 : 0 ≤ M) :
    I ≤ 8 * c * n ^ 2 ∧ M ≤ 8 * c * n ^ 2 ∧ (x - y) ^ 2 ≤ 28 * c * n ^ 2 := by
  have h1 : (x - y) ^ 2 = n ^ 2 - 4 * (x * y) := by rw [← hxy]; ring
  have h2 := sq_nonneg (x - y)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem num_small {n δ I M s z : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100000)
    (hI : I ≤ 8 * (δ ^ 2 / 1000000) * n ^ 2) (hM : M ≤ 8 * (δ ^ 2 / 1000000) * n ^ 2)
    (hz : z ^ 2 ≤ 28 * (δ ^ 2 / 1000000) * n ^ 2) (hs : n * s ≤ 100 * (2 * I + 2 * M)) :
    1000000 * I ≤ n ^ 2 ∧ 1000000 * M ≤ n ^ 2 ∧ 2 * s + |z| ≤ δ * n := by
  have hd2 : δ ^ 2 ≤ δ * (1 / 100000) := by rw [sq]; gcongr
  have hn2 : 0 < n ^ 2 := by positivity
  have e1 : δ ^ 2 * n ^ 2 ≤ δ * (1 / 100000) * n ^ 2 := by gcongr
  have e2 : δ * (1 / 100000) * n ^ 2 ≤ 1 / 100000 * (1 / 100000) * n ^ 2 := by gcongr
  have h1 : s ≤ δ * n / 4 := by
    refine le_of_mul_le_mul_left ?_ hn
    have : n * (δ * n / 4) = δ * (1 / 100000) * n ^ 2 * 25000 := by ring
    have h0 : 0 ≤ δ ^ 2 * n ^ 2 := by positivity
    linarith
  have h2 : |z| ≤ δ * n / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h0 : 0 ≤ δ ^ 2 * n ^ 2 := by positivity
    have : (δ * n / 2) ^ 2 = δ ^ 2 * n ^ 2 / 4 := by ring
    linarith
  refine ⟨by linarith, by linarith, by linarith⟩

end Erdos1017.Estructura

end

section

open Finset

namespace Erdos1017.Estructura

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem finish {X Y : Finset V} {δ : ℝ} (hd : Disjoint X Y) (hu : X ∪ Y = univ)
    (h1 : ∀ v ∈ X, dg G X v ≤ dg G Y v) (h2 : ∀ v ∈ Y, dg G Y v ≤ dg G X v)
    (hle : #(good G Y X) ≤ #(good G X Y)) (hδ' : δ ≤ 1 / 100000)
    (hI : 1000000 * ((#(pairs G X) + #(pairs G Y) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2)
    (hM : 1000000 * ((∑ x ∈ X, ndg G Y x : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2)
    (hs : 2 * (#(bad G X Y ∪ bad G Y X) : ℝ) + |(#X : ℝ) - #Y| ≤ δ * Fintype.card V) :
    ∃ A B S : Finset V, Setup G A B S ∧
      ((#S + (#A - #B) : ℕ) : ℝ) ≤ δ * Fintype.card V := by
  have c1 : #(good G X Y) ≤ #X := card_le_card (good_subset X Y)
  have c2 : #Y ≤ #(good G Y X) + #(bad G X Y ∪ bad G Y X) := by
    conv_lhs => rw [← good_union_bad (G := G) Y X]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card subset_union_right) _)
  have c3 : (#(good G X Y) : ℝ) ≤ #X := by exact_mod_cast c1
  have c4 : (#Y : ℝ) ≤ #(good G Y X) + #(bad G X Y ∪ bad G Y X) := by exact_mod_cast c2
  have c5 := le_abs_self ((#X : ℝ) - #Y)
  have key : ((#(bad G X Y ∪ bad G Y X) + (#(good G X Y) - #(good G Y X)) : ℕ) : ℝ) ≤
      δ * Fintype.card V := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    linarith
  refine ⟨_, _, _, setup_of_cut hd hu h1 h2 hle ?_ (by exact_mod_cast hI) (by exact_mod_cast hM),
    key⟩
  have h3 : δ * (Fintype.card V : ℝ) ≤ 1 / 100000 * Fintype.card V := by gcongr
  have h4 : 100000 * ((#(bad G X Y ∪ bad G Y X) + (#(good G X Y) - #(good G Y X)) : ℕ) : ℝ) ≤
      Fintype.card V := by linarith
  exact_mod_cast h4

theorem core (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100000)
    (hn : 1 ≤ Fintype.card V)
    (hk : (#G.edgeFinset : ℝ) ≤ (1 / 4 + δ ^ 2 / 1000000) * (Fintype.card V : ℝ) ^ 2)
    (hcp : (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset < cp G) :
    ∃ A B S : Finset V, Setup G A B S ∧
      ((#S + (#A - #B) : ℕ) : ℝ) ≤ δ * Fintype.card V := by
  obtain ⟨ν, hν, N, hN⟩ := exists_near G
  obtain ⟨X, Y, hd, hu, hXY, h1, h2⟩ := exists_cut (G := G) N
  have e1 := card_edges_eq (G := G) hd hu
  have e2 := sum_dg_add_sum_ndg (G := G) X Y
  have e3 : #X + #Y = Fintype.card V := by rw [← card_union_of_disjoint hd, hu, card_univ]
  have e4 : #N + #Nᶜ = Fintype.card V := card_add_card_compl N
  have b1 := card_mul_bad_le (G := G) X Y
  have b2 := card_mul_bad_le (G := G) Y X
  rw [← sum_ndg_comm X Y] at b2
  have b3 := Nat.mul_le_mul_left (Fintype.card V) (card_union_le (bad G X Y) (bad G Y X))
  rw [Nat.mul_add] at b3
  have hS : Fintype.card V * #(bad G X Y ∪ bad G Y X) ≤
      100 * (2 * (#(pairs G X) + #(pairs G Y)) + 2 * ∑ x ∈ X, ndg G Y x) := by omega
  have hkM : #G.edgeFinset + ∑ x ∈ X, ndg G Y x = (#(pairs G X) + #(pairs G Y)) + #X * #Y := by
    omega
  have hIk : #(pairs G X) + #(pairs G Y) + #G.edgeFinset ≤ 9 * ν + #N * #Nᶜ := by omega
  have hM' := sum_ndg_comm (G := G) X Y
  have hS' : (Fintype.card V : ℝ) * #(bad G X Y ∪ bad G Y X) ≤
      100 * (2 * ((#(pairs G X) + #(pairs G Y) : ℕ) : ℝ) + 2 * ((∑ x ∈ X, ndg G Y x : ℕ) : ℝ)) := by
    exact_mod_cast hS
  have hkM' : (#G.edgeFinset : ℝ) + ((∑ x ∈ X, ndg G Y x : ℕ) : ℝ) =
      ((#(pairs G X) + #(pairs G Y) : ℕ) : ℝ) + #X * #Y := by
    exact_mod_cast hkM
  have hIk' : ((#(pairs G X) + #(pairs G Y) : ℕ) : ℝ) + #G.edgeFinset ≤ 9 * ν + #N * #Nᶜ := by
    exact_mod_cast hIk
  have hν' : (cp G : ℝ) + 2 * ν ≤ #G.edgeFinset := by exact_mod_cast hν
  have e3' : (#X : ℝ) + #Y = Fintype.card V := by exact_mod_cast e3
  have e4' : (#N : ℝ) + #Nᶜ = Fintype.card V := by exact_mod_cast e4
  have hNN : (#N : ℝ) * #Nᶜ ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
    have h := sq_nonneg ((#N : ℝ) - #Nᶜ)
    have h' : ((#N : ℝ) - #Nᶜ) ^ 2 = (Fintype.card V : ℝ) ^ 2 - 4 * (#N * #Nᶜ) := by
      rw [← e4']; ring
    linarith
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  obtain ⟨n1, n2, n3⟩ := num_basic e3' hkM' (by linarith) (c := δ ^ 2 / 1000000) (by linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨m1, m2, m3⟩ := num_small hn' hδ hδ' n1 n2 n3 hS'
  rcases le_total #(good G Y X) #(good G X Y) with hle | hle
  · exact finish hd hu h1 h2 hle hδ' m1 m2 m3
  · refine finish hd.symm (by rw [union_comm, hu]) h2 h1 hle hδ' ?_ ?_ ?_
    · rwa [add_comm #(pairs G Y)]
    · rwa [← hM']
    · rwa [union_comm, abs_sub_comm]

end Erdos1017.Estructura

namespace Erdos1017

theorem structure_theorem (γ : ℝ) (hγ : 0 < γ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → (Fintype.card V : ℝ) ^ 2 / 4 ≤ #G.edgeFinset →
      (#G.edgeFinset : ℝ) ≤ (1 / 4 + c) * (Fintype.card V : ℝ) ^ 2 →
      (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset < cp G →
      ∃ A B S : Finset V, Setup G A B S ∧
        ((#S + (#A - #B) : ℕ) : ℝ) ≤ γ * Fintype.card V := by
  have hδ : 0 < min γ (1 / 100000) := lt_min hγ (by norm_num)
  refine ⟨min γ (1 / 100000) ^ 2 / 1000000, by positivity, 1, ?_⟩
  intro V _ _ G _ hn _ hk hcp
  obtain ⟨A, B, S, h1, h2⟩ := Estructura.core G hδ (min_le_right _ _) hn hk hcp
  exact ⟨A, B, S, h1, h2.trans (by gcongr; exact min_le_left _ _)⟩

end Erdos1017

end

section

open Finset

namespace Erdos1017

variable {V : Type*} [Fintype V] [DecidableEq V]

def sg (A B S : Finset V) : ℕ := #S + (#A - #B)

def Tb (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Finset V :=
  {v ∈ S | 12 * sg A B S ≤ ndg G A v ∧ 12 * sg A B S ≤ ndg G B v}

def Sp (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Finset V :=
  {v ∈ S | v ∉ Tb G A B S ∧ ndg G A v ≤ (#A - #B) + ndg G B v}

def Sm (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Finset V :=
  {v ∈ S | v ∉ Tb G A B S ∧ (#A - #B) + ndg G B v < ndg G A v}

def U1 (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Finset V :=
  {v ∈ Sp G A B S | dg G (Sp G A B S) v ≤ (#A - #B) + ndg G B v}

def U0 (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Finset V :=
  {v ∈ Sp G A B S | (#A - #B) + ndg G B v < dg G (Sp G A B S) v}

end Erdos1017

end

section

open Finset

namespace Erdos1017.Interior

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure St (G : SimpleGraph V) (A B : Finset V) (t : ℕ) (𝒟 𝒬 : Finset (Finset V))
    (tip : V → ℕ) : Prop where
  pack : IsPacking G 𝒬
  three : ∀ K ∈ 𝒬, #K = 3 ∧ K ⊆ A ∪ B
  card : #𝒬 = #𝒟
  inA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Used 𝒬 x y → {x, y} ∈ 𝒟
  inB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Used 𝒬 x y → {x, y} ∈ 𝒟
  tipLe : ∀ v, tip v ≤ t
  tipSum : ∑ v, tip v = #𝒟
  usA : ∀ x ∈ A, #{y ∈ B | Used 𝒬 x y} ≤ mult 𝒟 x + 2 * tip x
  usB : ∀ y ∈ B, #{x ∈ A | Used 𝒬 y x} ≤ mult 𝒟 y + 2 * tip y

theorem St.swap {A B : Finset V} {t : ℕ} {𝒟 𝒬 : Finset (Finset V)} {tip : V → ℕ}
    (h : St G A B t 𝒟 𝒬 tip) : St G B A t 𝒟 𝒬 tip :=
  ⟨h.pack, fun K hK => by rw [union_comm]; exact h.three K hK, h.card, h.inB, h.inA, h.tipLe,
    h.tipSum, h.usB, h.usA⟩

theorem St.start (A B : Finset V) (t : ℕ) : St G A B t ∅ ∅ fun _ => 0 := by
  have hu : ∀ x y : V, ¬ Used (∅ : Finset (Finset V)) x y := by simp [Used]
  refine ⟨IsPacking.empty, by simp, rfl, fun x _ y _ _ h => absurd h (hu x y),
    fun x _ y _ _ h => absurd h (hu x y), fun _ => Nat.zero_le _, by simp, fun x _ => ?_,
    fun x _ => ?_⟩
  · rw [filter_false_of_mem fun y _ => hu x y]
    simp
  · rw [filter_false_of_mem fun y _ => hu x y]
    simp

theorem card_used_insert (K : Finset V) (𝒬 : Finset (Finset V)) (B : Finset V) (a : V) :
    #{b ∈ B | Used (insert K 𝒬) a b} ≤
      #{b ∈ B | Used 𝒬 a b} + if a ∈ K then #(K ∩ B) else 0 := by
  split_ifs with h
  · refine (card_le_card ?_).trans (card_union_le _ _)
    intro b hb
    obtain ⟨hb, hu⟩ := mem_filter.1 hb
    rcases used_insert.1 hu with hu | hu
    · exact mem_union_right _ (mem_inter.2 ⟨hu.2, hb⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hb, hu⟩)
  · rw [add_zero]
    refine card_le_card ?_
    intro b hb
    obtain ⟨hb, hu⟩ := mem_filter.1 hb
    rcases used_insert.1 hu with hu | hu
    · exact absurd hu.1 h
    · exact mem_filter.2 ⟨hb, hu⟩

theorem St.step {A B : Finset V} {t : ℕ} {𝒟 𝒬 : Finset (Finset V)} {tip : V → ℕ}
    (h : St G A B t 𝒟 𝒬 tip) (hAB : Disjoint A B) {x y z : V} (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ B) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) (hD : {x, y} ∉ 𝒟)
    (ux : ¬ Used 𝒬 x z) (uy : ¬ Used 𝒬 y z) (tz : tip z < t) :
    St G A B t (insert {x, y} 𝒟) (insert {x, y, z} 𝒬)
      (fun v => tip v + if v = z then 1 else 0) := by
  have zA : z ∉ A := fun h' => disjoint_left.1 hAB h' hz
  have xB : x ∉ B := disjoint_left.1 hAB hx
  have yB : y ∉ B := disjoint_left.1 hAB hy
  have uxy : ¬ Used 𝒬 x y := fun hu => hD (h.inA x hx y hy hxy.ne hu)
  have hc : G.IsClique ({x, y, z} : Finset V) := by
    simp [SimpleGraph.isClique_iff, Set.pairwise_insert, hxy, hyz, hxz, hxy.symm, hyz.symm,
      hxz.symm]
  have h3 : #({x, y, z} : Finset V) = 3 := card_eq_three.2 ⟨x, y, z, hxy.ne, hxz.ne, hyz.ne, rfl⟩
  have hun : ∀ a ∈ ({x, y, z} : Finset V), ∀ b ∈ ({x, y, z} : Finset V), a ≠ b →
      ¬ Used 𝒬 a b := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | assumption
        | (rw [used_comm]; assumption)
  have hnot := notMem_of_not_used (by omega) hun
  have iB : #(({x, y, z} : Finset V) ∩ B) ≤ 1 := by
    rw [← card_singleton z]
    refine card_le_card fun a ha => ?_
    obtain ⟨ha, haB⟩ := mem_inter.1 ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [absurd haB xB, absurd haB yB, mem_singleton_self _]
  have iA : #(({x, y, z} : Finset V) ∩ A) ≤ 2 := by
    refine (card_le_card fun a ha => ?_).trans (card_le_two (a := x) (b := y))
    obtain ⟨ha, haA⟩ := mem_inter.1 ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with ha | ha | rfl
    exacts [Or.inl ha, Or.inr ha, absurd haA zA]
  refine ⟨h.pack.insert hc (by omega) hun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    rcases mem_insert.1 hK with rfl | hK
    · refine ⟨h3, fun a ha => ?_⟩
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [mem_union_left _ hx, mem_union_left _ hy, mem_union_right _ hz]
    · exact h.three K hK
  · rw [card_insert_of_notMem hnot, card_insert_of_notMem hD, h.card]
  · intro a ha b hb hab hu
    rcases used_insert.1 hu with hu | hu
    · obtain ⟨h1, h2⟩ := hu
      simp only [mem_insert, mem_singleton] at h1 h2
      refine mem_insert.2 (Or.inl ?_)
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hab
          | exact absurd ha zA
          | exact absurd hb zA
          | rfl
          | exact pair_comm _ _
    · exact mem_insert_of_mem (h.inA a ha b hb hab hu)
  · intro a ha b hb hab hu
    rcases used_insert.1 hu with hu | hu
    · exfalso
      have := card_le_one.1 iB a (mem_inter.2 ⟨hu.1, ha⟩) b (mem_inter.2 ⟨hu.2, hb⟩)
      exact hab this
    · exact mem_insert_of_mem (h.inB a ha b hb hab hu)
  · intro v
    have := h.tipLe v
    split_ifs with hv
    · subst hv
      omega
    · omega
  · rw [sum_add_distrib, h.tipSum, card_insert_of_notMem hD]
    simp
  · intro a ha
    have haz : a ≠ z := fun h' => zA (h' ▸ ha)
    have h1 := card_used_insert {x, y, z} 𝒬 B a
    have h2 := h.usA a ha
    rw [mult_insert hD, ite_eq_right haz]
    by_cases hm : a ∈ ({x, y} : Finset V)
    · have hm' : a ∈ ({x, y, z} : Finset V) := by
        simp only [mem_insert, mem_singleton] at hm ⊢
        tauto
      rw [ite_eq_left hm'] at h1
      rw [ite_eq_left hm]
      omega
    · have hm' : a ∉ ({x, y, z} : Finset V) := by
        simp only [mem_insert, mem_singleton] at hm ⊢
        tauto
      rw [ite_eq_right hm'] at h1
      rw [ite_eq_right hm]
      omega
  · intro b hb
    have h1 := card_used_insert {x, y, z} 𝒬 A b
    have h2 := h.usB b hb
    have hm : b ∉ ({x, y} : Finset V) := by
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      exacts [xB hb, yB hb]
    rw [mult_insert hD, ite_eq_right hm]
    by_cases hbz : b = z
    · rw [ite_eq_left (by simp [hbz])] at h1
      rw [ite_eq_left hbz]
      omega
    · have hm' : b ∉ ({x, y, z} : Finset V) := by
        simp only [mem_insert, mem_singleton] at hm ⊢
        tauto
      rw [ite_eq_right hm'] at h1
      rw [ite_eq_right hbz]
      omega

end Erdos1017.Interior

end

section

open Finset

namespace Erdos1017.Interior

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem num_sat {n t s d : ℕ} (hn : 1000000 ≤ n) (ht : t = n / 100) (hs : s * t ≤ d)
    (hd : 1000000 * d ≤ n ^ 2) : 100 * s < n := by
  by_contra hcon
  have h1 : n * (10000 * t) ≤ 100 * s * (10000 * t) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 100 * s * (10000 * t) = 1000000 * (s * t) := by ring
  have h3 : n * (10000 * t) ≤ n * n := by
    rw [← sq]
    omega
  have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

theorem exists_apex {A B : Finset V} {n t : ℕ} {𝒟 𝒬 : Finset (Finset V)} {tip : V → ℕ}
    (h : St G A B t 𝒟 𝒬 tip) (hn : 1000000 ≤ n) (ht : t = n / 100)
    (hD : 1000000 * #𝒟 ≤ n ^ 2) (hB : 9 * n < 100 * #B) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (mx : 100 * mult 𝒟 x ≤ n) (my : 100 * mult 𝒟 y ≤ n) (nx : 100 * ndg G B x ≤ n)
    (ny : 100 * ndg G B y ≤ n) :
    ∃ z ∈ B, G.Adj x z ∧ G.Adj y z ∧ ¬ Used 𝒬 x z ∧ ¬ Used 𝒬 y z ∧ tip z < t := by
  by_contra hcon
  have hsub : B ⊆ ({z ∈ B | ¬ G.Adj x z} ∪ {z ∈ B | ¬ G.Adj y z}) ∪
      ({z ∈ B | Used 𝒬 x z} ∪ {z ∈ B | Used 𝒬 y z}) ∪ {z ∈ B | t ≤ tip z} := by
    intro z hz
    by_contra hz'
    simp only [mem_union, mem_filter, hz, true_and, not_or, not_not, not_le] at hz'
    exact hcon ⟨z, hz, hz'.1.1.1, hz'.1.1.2, hz'.1.2.1, hz'.1.2.2, hz'.2⟩
  have c0 := card_le_card hsub
  have c1 := card_union_le (({z ∈ B | ¬ G.Adj x z} ∪ {z ∈ B | ¬ G.Adj y z}) ∪
      ({z ∈ B | Used 𝒬 x z} ∪ {z ∈ B | Used 𝒬 y z})) {z ∈ B | t ≤ tip z}
  have c2 := card_union_le ({z ∈ B | ¬ G.Adj x z} ∪ {z ∈ B | ¬ G.Adj y z})
      ({z ∈ B | Used 𝒬 x z} ∪ {z ∈ B | Used 𝒬 y z})
  have c3 := card_union_le {z ∈ B | ¬ G.Adj x z} {z ∈ B | ¬ G.Adj y z}
  have c4 := card_union_le {z ∈ B | Used 𝒬 x z} {z ∈ B | Used 𝒬 y z}
  have d1 := h.usA x hx
  have d2 := h.usA y hy
  have d3 := h.tipLe x
  have d4 := h.tipLe y
  have hs : #{z ∈ B | t ≤ tip z} * t ≤ #𝒟 := by
    rw [← h.tipSum, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum fun z hz => (mem_filter.1 hz).2).trans
      (sum_le_sum_of_subset (subset_univ _))
  have d5 := num_sat hn ht hs hD
  have e1 : 100 * #{z ∈ B | Used 𝒬 x z} ≤ 3 * n := by omega
  have e2 : 100 * #{z ∈ B | Used 𝒬 y z} ≤ 3 * n := by omega
  unfold ndg at nx ny
  clear hcon hsub hs d1 d2 d3 d4 mx my hD ht
  omega

theorem mult_le {A B : Finset V} (hAB : Disjoint A B) {𝒟 : Finset (Finset V)}
    (hD : 𝒟 ⊆ pairs G A ∪ pairs G B) {x : V} (hx : x ∈ A) : mult 𝒟 x ≤ dg G A x := by
  rw [← mult_pairs hx]
  refine card_le_card fun K hK => ?_
  obtain ⟨hK, hxK⟩ := mem_filter.1 hK
  rcases mem_union.1 (hD hK) with h | h
  · exact mem_filter.2 ⟨h, hxK⟩
  · exact absurd ((mem_pairs.1 h).1 hxK) (disjoint_left.1 hAB hx)

theorem add_one {A B : Finset V} {n t : ℕ} {𝒟 𝒬 : Finset (Finset V)} {tip : V → ℕ}
    (hAB : Disjoint A B) (h : St G A B t 𝒟 𝒬 tip) (hn : 1000000 ≤ n) (ht : t = n / 100)
    (hD : 1000000 * #𝒟 ≤ n ^ 2) (hB : 9 * n < 100 * #B) (hs : 𝒟 ⊆ pairs G A ∪ pairs G B)
    (hA : ∀ x ∈ A, 100 * dg G A x ≤ n ∧ 100 * ndg G B x ≤ n) {p : Finset V}
    (hp : p ∈ pairs G A) (hpD : p ∉ 𝒟) :
    ∃ (𝒬' : Finset (Finset V)) (tip' : V → ℕ), St G A B t (insert p 𝒟) 𝒬' tip' := by
  obtain ⟨x, y, rfl, hx, hy, hxy⟩ := exists_of_mem_pairs hp
  obtain ⟨z, hz, h1, h2, h3, h4, h5⟩ := exists_apex h hn ht hD hB hx hy
    ((Nat.mul_le_mul_left _ (mult_le hAB hs hx)).trans (hA x hx).1)
    ((Nat.mul_le_mul_left _ (mult_le hAB hs hy)).trans (hA y hy).1) (hA x hx).2 (hA y hy).2
  exact ⟨_, _, h.step hAB hx hy hz hxy h1 h2 hpD h3 h4 h5⟩

theorem exists_state {A B : Finset V} {n t : ℕ} (hAB : Disjoint A B) (hn : 1000000 ≤ n)
    (ht : t = n / 100) (hA' : 9 * n < 100 * #A) (hB' : 9 * n < 100 * #B)
    (hA : ∀ x ∈ A, 100 * dg G A x ≤ n ∧ 100 * ndg G B x ≤ n)
    (hB : ∀ y ∈ B, 100 * dg G B y ≤ n ∧ 100 * ndg G A y ≤ n)
    (hI : 1000000 * #(pairs G A ∪ pairs G B) ≤ n ^ 2) (𝒟 : Finset (Finset V)) :
    𝒟 ⊆ pairs G A ∪ pairs G B →
      ∃ (𝒬 : Finset (Finset V)) (tip : V → ℕ), St G A B t 𝒟 𝒬 tip := by
  induction 𝒟 using Finset.induction_on with
  | empty => exact fun _ => ⟨_, _, St.start A B t⟩
  | insert p 𝒟 hpD ih =>
    intro hs
    have hs' : 𝒟 ⊆ pairs G A ∪ pairs G B := (subset_insert _ _).trans hs
    obtain ⟨𝒬, tip, h⟩ := ih hs'
    have hD : 1000000 * #𝒟 ≤ n ^ 2 := (Nat.mul_le_mul_left _ (card_le_card hs')).trans hI
    rcases mem_union.1 (hs (mem_insert_self _ _)) with hp | hp
    · exact add_one hAB h hn ht hD hB' hs' hA hp hpD
    · obtain ⟨𝒬', tip', h'⟩ := add_one hAB.symm h.swap hn ht hD hA'
        (by rwa [union_comm]) hB hp hpD
      exact ⟨𝒬', tip', h'.swap⟩

theorem card_cross_le {A B : Finset V} (hAB : Disjoint A B) {𝒬 : Finset (Finset V)}
    (h3 : ∀ K ∈ 𝒬, #K = 3) : #{p ∈ A ×ˢ B | Used 𝒬 p.1 p.2} ≤ 2 * #𝒬 := by
  have hsub : {p ∈ A ×ˢ B | Used 𝒬 p.1 p.2} ⊆ 𝒬.biUnion fun K => (K ∩ A) ×ˢ (K ∩ B) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hp, K, hK, ha, hb⟩ := mem_filter.1 hp
    obtain ⟨haA, hbB⟩ := mem_product.1 hp
    exact mem_biUnion.2 ⟨K, hK, mem_product.2 ⟨mem_inter.2 ⟨ha, haA⟩, mem_inter.2 ⟨hb, hbB⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun K hK => ?_
  rw [card_product]
  have h1 : #(K ∩ A) + #(K ∩ B) ≤ 3 := by
    rw [← h3 K hK, ← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hAB))]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  generalize #(K ∩ A) = a at *
  generalize #(K ∩ B) = b at *
  have ha : a ≤ 3 := by omega
  interval_cases a <;> omega

end Erdos1017.Interior

namespace Erdos1017

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem inner_triangles (G : SimpleGraph V) [DecidableRel G.Adj] {A B S : Finset V}
    (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) :
    ∃ 𝒬 : Finset (Finset V), IsPacking G 𝒬 ∧ (∀ K ∈ 𝒬, #K = 3 ∧ K ⊆ A ∪ B) ∧
      #𝒬 = #(pairs G A) + #(pairs G B) ∧
      (∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬 x y} ≤ 3 * Fintype.card V) ∧
      (∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬 y x} ≤ 3 * Fintype.card V) ∧
      #{p ∈ A ×ˢ B | Used 𝒬 p.1 p.2} ≤ 2 * (#(pairs G A) + #(pairs G B)) := by
  have hdis : Disjoint (pairs G A) (pairs G B) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨x, y, rfl, hx, -, -⟩ := exists_of_mem_pairs hp
    exact disjoint_left.1 hS.disjAB hx ((mem_pairs.1 hq).1 (by simp))
  have hcard : #A + #B + #S = Fintype.card V := by
    rw [← card_union_of_disjoint hS.disjAB, ← card_union_of_disjoint
      (disjoint_union_left.2 ⟨hS.disjAS, hS.disjBS⟩), hS.cover, card_univ]
  have hle := hS.le
  have hsmall := hS.small
  have hU := card_union_of_disjoint hdis
  obtain ⟨𝒬, tip, h⟩ := Interior.exists_state hS.disjAB hn rfl (by omega) (by omega) hS.nearA
    hS.nearB (by rw [hU]; exact hS.few) _ Subset.rfl
  have hQ : #𝒬 = #(pairs G A) + #(pairs G B) := h.card.trans hU
  refine ⟨𝒬, h.pack, h.three, hQ, fun x hx => ?_, fun y hy => ?_, ?_⟩
  · have h1 := h.usA x hx
    have h2 := h.tipLe x
    have h3 := Interior.mult_le hS.disjAB (Subset.refl (pairs G A ∪ pairs G B)) hx
    have h4 := (hS.nearA x hx).1
    omega
  · have h1 := h.usB y hy
    have h2 := h.tipLe y
    have h3 := Interior.mult_le hS.disjAB.symm (union_comm (pairs G A) (pairs G B)).subset hy
    have h4 := (hS.nearB y hy).1
    omega
  · rw [← hQ]
    exact Interior.card_cross_le hS.disjAB fun K hK => (h.three K hK).1

end Erdos1017

end

section

open Finset

namespace Erdos1017.Extiende

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem mult_le {𝒥 : Finset (Finset V)} {S : Finset V} (h : IsPacking G 𝒥)
    (hS : ∀ J ∈ 𝒥, J ⊆ S) (v : V) : mult 𝒥 v ≤ #S := by
  have h1 : ∀ J ∈ 𝒥, ∃ w ∈ J, w ≠ v := fun J hJ =>
    exists_mem_ne (h.two_le J hJ) v
  haveI : Nonempty V := ⟨v⟩
  choose! g hg1 hg2 using h1
  unfold mult
  refine card_le_card_of_injOn g ?_ ?_
  · intro J hJ
    have hJ' := (mem_filter.1 hJ).1
    exact hS J hJ' (hg1 J hJ')
  · intro J hJ J' hJ' he
    have h2 := mem_filter.1 hJ
    have h3 := mem_filter.1 hJ'
    refine h.eq_of_mem h2.1 h3.1 (hg2 J h2.1) (hg1 J h2.1) h2.2 ?_ h3.2
    rw [he]
    exact hg1 J' h3.1

theorem card_le_sq {𝒥 : Finset (Finset V)} {S : Finset V} (h : IsPacking G 𝒥)
    (hS : ∀ J ∈ 𝒥, J ⊆ S) : #𝒥 ≤ #S * #S := by
  have h1 := sum_mult 𝒥
  have h2 : ∑ v, mult 𝒥 v = ∑ v ∈ S, mult 𝒥 v := by
    symm
    refine sum_subset (subset_univ S) fun v _ hv => ?_
    unfold mult
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun J hJ hvJ => hv (hS J hJ hvJ)
  have h3 : ∑ v ∈ S, mult 𝒥 v ≤ #S * #S := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ => mult_le h hS v
  have h4 : #𝒥 ≤ ∑ J ∈ 𝒥, #J := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun J hJ => (Nat.le_succ 1).trans (h.two_le J hJ)
  omega

theorem cnt_insert {𝒲 : Finset (Finset V)} {K X : Finset V} {v : V}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Used 𝒲 x y) (hv : v ∉ X) :
    #{x ∈ X | Used (insert K 𝒲) v x} = #{x ∈ X | Used 𝒲 v x} + if v ∈ K then #(X ∩ K) else 0 := by
  simp only [used_insert]
  split_ifs with h
  · rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_union, mem_inter, h, true_and]
      tauto
    · rw [disjoint_left]
      intro x hx hx'
      have h1 := mem_filter.1 hx
      have h2 := mem_inter.1 hx'
      exact hK v h x h2.2 (fun h3 => hv (h3 ▸ h1.1)) h1.2
  · simp only [h, false_and, false_or, add_zero]

structure St (G : SimpleGraph V) (A B S : Finset V) (𝒬 : Finset (Finset V)) (a b : Finset V → ℕ)
    (𝒟 𝒲 : Finset (Finset V)) : Prop where
  pack : IsPacking G 𝒲
  sv : sav 𝒲 = sav 𝒬 + ∑ J ∈ 𝒟, ((#J + a J + b J).choose 2 - 1)
  cA : ∀ v ∈ S, #{x ∈ A | Used 𝒲 v x} = ∑ J ∈ 𝒟 with v ∈ J, a J
  cB : ∀ v ∈ S, #{y ∈ B | Used 𝒲 v y} = ∑ J ∈ 𝒟 with v ∈ J, b J
  rA : ∀ x ∈ A, #{y ∈ B | Used 𝒲 x y} ≤ #{y ∈ B | Used 𝒬 x y} + #{v ∈ S | Used 𝒲 x v}
  rB : ∀ y ∈ B, #{x ∈ A | Used 𝒲 y x} ≤ #{x ∈ A | Used 𝒬 y x} + #{v ∈ S | Used 𝒲 y v}
  tot : #{p ∈ A ×ˢ B | Used 𝒲 p.1 p.2} ≤ #{p ∈ A ×ˢ B | Used 𝒬 p.1 p.2} + #𝒟
  core : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Used 𝒲 v w → ∃ J ∈ 𝒟, v ∈ J ∧ w ∈ J

theorem side_step {𝒲 𝒟 : Finset (Finset V)} {S X K J : Finset V} {a : Finset V → ℕ}
    (hd : Disjoint X S) (hun : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Used 𝒲 x y)
    (hKS : S ∩ K = J) (hKX : #(X ∩ K) = a J) (hJ : J ∉ 𝒟)
    (h : ∀ v ∈ S, #{x ∈ X | Used 𝒲 v x} = ∑ J ∈ 𝒟 with v ∈ J, a J) :
    ∀ v ∈ S, #{x ∈ X | Used (insert K 𝒲) v x} = ∑ J ∈ insert J 𝒟 with v ∈ J, a J := by
  intro v hv
  have h1 : v ∈ K ↔ v ∈ J := by rw [← hKS, mem_inter]; tauto
  rw [cnt_insert hun (disjoint_right.1 hd hv), h v hv, filter_insert, hKX]
  simp only [h1]
  split_ifs with h2
  · rw [sum_insert (fun h3 => hJ (mem_filter.1 h3).1), add_comm]
  · rfl

theorem row_step {𝒬 𝒲 : Finset (Finset V)} {S X Y K : Finset V}
    (hXS : Disjoint X S) (hXY : Disjoint X Y) (hun : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Used 𝒲 x y)
    (hle : #(Y ∩ K) ≤ #(S ∩ K))
    (h : ∀ x ∈ X, #{y ∈ Y | Used 𝒲 x y} ≤ #{y ∈ Y | Used 𝒬 x y} + #{v ∈ S | Used 𝒲 x v}) :
    ∀ x ∈ X, #{y ∈ Y | Used (insert K 𝒲) x y} ≤
      #{y ∈ Y | Used 𝒬 x y} + #{v ∈ S | Used (insert K 𝒲) x v} := by
  intro x hx
  rw [cnt_insert hun (disjoint_left.1 hXY hx), cnt_insert hun (disjoint_left.1 hXS hx)]
  have h1 := h x hx
  split_ifs <;> omega

theorem St.step {A B S K J : Finset V} {𝒬 𝒟 𝒲 : Finset (Finset V)} {a b : Finset V → ℕ}
    (h : St G A B S 𝒬 a b 𝒟 𝒲) (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hK : G.IsClique K) (hun : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ Used 𝒲 x y) (hsub : K ⊆ A ∪ B ∪ S)
    (hKS : S ∩ K = J) (hKA : #(A ∩ K) = a J) (hKB : #(B ∩ K) = b J) (ha : a J ≤ 1) (hb : b J ≤ 1)
    (hJ2 : 2 ≤ #J) (hJ : J ∉ 𝒟) : St G A B S 𝒬 a b (insert J 𝒟) (insert K 𝒲) := by
  have hcard : #K = #J + a J + b J := by
    have h1 : K = S ∩ K ∪ A ∩ K ∪ B ∩ K := by
      rw [← union_inter_distrib_right, ← union_inter_distrib_right]
      symm
      rw [inter_eq_right]
      intro x hx
      have := hsub hx
      simp only [mem_union] at this ⊢
      tauto
    have d1 : Disjoint (S ∩ K) (A ∩ K) :=
      hAS.symm.mono inter_subset_left inter_subset_left
    have d2 : Disjoint (S ∩ K ∪ A ∩ K) (B ∩ K) := by
      rw [disjoint_union_left]
      exact ⟨hBS.symm.mono inter_subset_left inter_subset_left,
        hAB.mono inter_subset_left inter_subset_left⟩
    calc #K = #(S ∩ K ∪ A ∩ K ∪ B ∩ K) := by rw [← h1]
      _ = _ := by rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hKS, hKA, hKB]
  have hK2 : 2 ≤ #K := by omega
  have hnot := notMem_of_not_used hK2 hun
  refine ⟨h.pack.insert hK hK2 hun, ?_, side_step hAS hun hKS hKA hJ h.cA,
    side_step hBS hun hKS hKB hJ h.cB, row_step hAS hAB hun (by rw [hKB, hKS]; omega) h.rA,
    row_step hBS hAB.symm hun (by rw [hKA, hKS]; omega) h.rB, ?_, ?_⟩
  · rw [sav_insert hnot, h.sv, sum_insert hJ, hcard]
    ring
  · have h1 : {p ∈ A ×ˢ B | Used (insert K 𝒲) p.1 p.2} ⊆
        {p ∈ A ×ˢ B | Used 𝒲 p.1 p.2} ∪ (A ∩ K) ×ˢ (B ∩ K) := by
      intro p hp
      simp only [mem_filter, mem_product, mem_union, mem_inter, used_insert] at hp ⊢
      tauto
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_product, hKA, hKB] at h2
    have h3 : a J * b J ≤ 1 * 1 := Nat.mul_le_mul ha hb
    have h4 := h.tot
    rw [card_insert_of_notMem hJ]
    omega
  · intro v hv w hw hvw hu
    rcases used_insert.1 hu with h1 | h1
    · refine ⟨J, mem_insert_self _ _, ?_, ?_⟩ <;> rw [← hKS, mem_inter]
      exacts [⟨hv, h1.1⟩, ⟨hw, h1.2⟩]
    · obtain ⟨J', h2, h3⟩ := h.core v hv w hw hvw h1
      exact ⟨J', mem_insert_of_mem h2, h3⟩

theorem St.init {A B S : Finset V} {𝒬 : Finset (Finset V)} (a b : Finset V → ℕ)
    (h : IsPacking G 𝒬) (hQ : ∀ K ∈ 𝒬, K ⊆ A ∪ B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    St G A B S 𝒬 a b ∅ 𝒬 := by
  have h1 : ∀ v ∈ S, ∀ x, ¬ Used 𝒬 v x := by
    rintro v hv x ⟨K, hK, hvK, -⟩
    rcases mem_union.1 (hQ K hK hvK) with h1 | h1
    · exact disjoint_left.1 hAS h1 hv
    · exact disjoint_left.1 hBS h1 hv
  have h2 : ∀ X : Finset V, ∀ v ∈ S, #{x ∈ X | Used 𝒬 v x} = 0 := by
    intro X v hv
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x _ => h1 v hv x
  exact ⟨h, by simp, fun v hv => by simp [h2 A v hv], fun v hv => by simp [h2 B v hv],
    fun x _ => Nat.le_add_right _ _, fun x _ => Nat.le_add_right _ _, by simp,
    fun v hv w _ _ hu => absurd hu (h1 v hv w)⟩

def Good (G : SimpleGraph V) (𝒲 : Finset (Finset V)) (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y ∧ ¬ Used 𝒲 x y

theorem Good.insert {𝒲 : Finset (Finset V)} {K : Finset V} (h : Good G 𝒲 K) {x : V}
    (hx : ∀ v ∈ K, G.Adj v x ∧ ¬ Used 𝒲 v x) : Good G 𝒲 (insert x K) := by
  intro y hy z hz hyz
  rcases mem_insert.1 hy with h1 | h1 <;> rcases mem_insert.1 hz with h2 | h2
  · exact absurd (h1.trans h2.symm) hyz
  · rw [h1]
    exact ⟨(hx z h2).1.symm, fun hu => (hx z h2).2 hu.symm⟩
  · rw [h2]
    exact hx y h1
  · exact h y h1 z h2 hyz

theorem Good.clique {𝒲 : Finset (Finset V)} {K : Finset V} (h : Good G 𝒲 K) : G.IsClique K :=
  fun x hx y hy hxy => (h x hx y hy hxy).1

theorem good_core {A B S J : Finset V} {𝒬 𝒟 𝒲 𝒥 : Finset (Finset V)} {a b : Finset V → ℕ}
    (h : St G A B S 𝒬 a b 𝒟 𝒲) (hJ : IsPacking G 𝒥) (hD : 𝒟 ⊆ 𝒥) (hS : ∀ J ∈ 𝒥, J ⊆ S)
    (h1 : J ∈ 𝒥) (h2 : J ∉ 𝒟) : Good G 𝒲 J := by
  intro x hx y hy hxy
  refine ⟨hJ.clique J h1 hx hy hxy, fun hu => ?_⟩
  obtain ⟨J', h3, h4, h5⟩ := h.core x (hS J h1 hx) y (hS J h1 hy) hxy hu
  exact h2 (hJ.eq_of_mem h1 (hD h3) hxy hx hy h4 h5 ▸ h3)

theorem side_le {𝒲 𝒟 𝒥 : Finset (Finset V)} {S X : Finset V} {a : Finset V → ℕ}
    (hJ : IsPacking G 𝒥) (hD : 𝒟 ⊆ 𝒥) (hS : ∀ J ∈ 𝒥, J ⊆ S) (ha : ∀ J, a J ≤ 1)
    (h : ∀ v ∈ S, #{x ∈ X | Used 𝒲 v x} = ∑ J ∈ 𝒟 with v ∈ J, a J) :
    ∀ v ∈ S, #{x ∈ X | Used 𝒲 v x} ≤ #S := by
  intro v hv
  rw [h v hv]
  refine le_trans ?_ (mult_le hJ hS v)
  unfold mult
  rw [card_eq_sum_ones]
  refine (sum_le_sum fun J _ => ha J).trans ?_
  exact sum_le_sum_of_subset (filter_subset_filter _ hD)

theorem cand [DecidableRel G.Adj] {𝒲 : Finset (Finset V)} {S X J : Finset V}
    (h : ∀ v ∈ S, #{x ∈ X | Used 𝒲 v x} ≤ #S) (hJ : J ⊆ S) :
    #{x ∈ X | ∀ v ∈ J, G.Adj v x} ≤
      #{x ∈ X | ∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x} + #J * #S := by
  have h1 : {x ∈ X | ∀ v ∈ J, G.Adj v x} ⊆
      {x ∈ X | ∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x} ∪ J.biUnion fun v => {x ∈ X | Used 𝒲 v x} := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_biUnion]
    by_cases hc : ∃ v ∈ J, Used 𝒲 v x
    · obtain ⟨v, hv, hu⟩ := hc
      exact Or.inr ⟨v, hv, mem_filter.2 ⟨hx.1, hu⟩⟩
    · exact Or.inl ⟨hx.1, fun v hv => ⟨hx.2 v hv, fun hu => hc ⟨v, hv, hu⟩⟩⟩
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun v hv => h v (hJ hv)

theorem pick_one [DecidableRel G.Adj] {𝒲 : Finset (Finset V)} {S X J : Finset V} {n : ℕ}
    (hn : 0 < n) (hs : 100000 * #S ≤ n) (h : ∀ v ∈ S, #{x ∈ X | Used 𝒲 v x} ≤ #S) (hJ : J ⊆ S)
    (h4 : #J ≤ 4) (hc : n ≤ 10 * #{x ∈ X | ∀ v ∈ J, G.Adj v x}) :
    ∃ x ∈ X, ∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x := by
  have h1 := cand (G := G) h hJ
  have h2 : #J * #S ≤ 4 * #S := Nat.mul_le_mul_right _ h4
  have h3 : 0 < #{x ∈ X | ∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x} := by omega
  obtain ⟨x, hx⟩ := card_pos.1 h3
  exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

theorem card_nonadj [DecidableRel G.Adj] (A B : Finset V) :
    #{p ∈ A ×ˢ B | ¬ G.Adj p.1 p.2} = ∑ x ∈ A, ndg G B x := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  unfold ndg
  rw [card_filter]

theorem pick_two [DecidableRel G.Adj] {𝒲 : Finset (Finset V)} {S A B J : Finset V} {n t d : ℕ}
    (hn : 0 < n) (hs : 100000 * #S ≤ n) (hA : ∀ v ∈ S, #{x ∈ A | Used 𝒲 v x} ≤ #S)
    (hB : ∀ v ∈ S, #{x ∈ B | Used 𝒲 v x} ≤ #S) (hJ : J ⊆ S) (h2 : #J = 2)
    (hcA : n ≤ 200 * #{x ∈ A | ∀ v ∈ J, G.Adj v x})
    (hcB : n ≤ 200 * #{x ∈ B | ∀ v ∈ J, G.Adj v x})
    (hf : 1000000 * ∑ x ∈ A, ndg G B x ≤ n ^ 2) (ht : 1000000 * t ≤ 2 * n ^ 2)
    (hd : d ≤ #S * #S) (hu : #{p ∈ A ×ˢ B | Used 𝒲 p.1 p.2} ≤ t + d) :
    ∃ x ∈ A, ∃ y ∈ B, (∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x) ∧ (∀ v ∈ J, G.Adj v y ∧ ¬ Used 𝒲 v y) ∧
      G.Adj x y ∧ ¬ Used 𝒲 x y := by
  by_contra hcon
  have a1 := cand (G := G) hA hJ
  have a2 := cand (G := G) hB hJ
  rw [h2] at a1 a2
  set X := {x ∈ A | ∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x} with hX
  set Y := {x ∈ B | ∀ v ∈ J, G.Adj v x ∧ ¬ Used 𝒲 v x} with hY
  have b1 : n ≤ 250 * #X := by omega
  have b2 : n ≤ 250 * #Y := by omega
  have h3 : X ×ˢ Y ⊆ {p ∈ A ×ˢ B | ¬ G.Adj p.1 p.2} ∪ {p ∈ A ×ˢ B | Used 𝒲 p.1 p.2} := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    obtain ⟨q1, r1⟩ := mem_filter.1 p1
    obtain ⟨q2, r2⟩ := mem_filter.1 p2
    rw [mem_union, mem_filter, mem_filter, mem_product]
    by_cases c1 : G.Adj p.1 p.2
    · by_cases c2 : Used 𝒲 p.1 p.2
      · exact Or.inr ⟨⟨q1, q2⟩, c2⟩
      · exact absurd ⟨p.1, q1, p.2, q2, r1, r2, c1, c2⟩ hcon
    · exact Or.inl ⟨⟨q1, q2⟩, c1⟩
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  rw [card_product, card_nonadj] at h4
  have h5 := Nat.mul_le_mul b1 b2
  have h6 := Nat.mul_le_mul hs hs
  have h7 : 0 < n ^ 2 := by positivity
  have e5 : 250 * #X * (250 * #Y) = 62500 * (#X * #Y) := by ring
  have e6 : 100000 * #S * (100000 * #S) = 10000000000 * (#S * #S) := by ring
  rw [← sq n, e5] at h5
  rw [← sq n, e6] at h6
  generalize #X * #Y = m at *
  generalize #S * #S = s at *
  generalize n ^ 2 = N at *
  clear a1 a2 hcon h3 hX hY hA hB hcA hcB
  omega

end Erdos1017.Extiende

end

section

open Finset

namespace Erdos1017

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Extiende.inter_insert_core {S J X : Finset V} {x : V} (hx : x ∉ S) (hJ : S ∩ X = J) :
    S ∩ insert x X = J := by
  rw [inter_insert_of_notMem hx, hJ]

theorem Extiende.sum_side {𝒥 𝒥₁ 𝒥₂ 𝒥₃ : Finset (Finset V)} (h : 𝒥 = 𝒥₁ ∪ 𝒥₂ ∪ 𝒥₃)
    (h12 : Disjoint 𝒥₁ 𝒥₂) (h3 : Disjoint (𝒥₁ ∪ 𝒥₂) 𝒥₃) (a : Finset V → ℕ)
    (h1 : ∀ J ∈ 𝒥₁, a J = 1) (h2 : ∀ J ∈ 𝒥₂, a J = 0) (h4 : ∀ J ∈ 𝒥₃, a J = 1) (v : V) :
    ∑ J ∈ 𝒥 with v ∈ J, a J = mult 𝒥₁ v + mult 𝒥₃ v := by
  rw [h, filter_union, filter_union, sum_union, sum_union (disjoint_filter_filter h12),
    sum_congr rfl fun J hJ => h1 J (mem_filter.1 hJ).1,
    sum_congr rfl fun J hJ => h2 J (mem_filter.1 hJ).1,
    sum_congr rfl fun J hJ => h4 J (mem_filter.1 hJ).1]
  · simp [mult]
  · rw [← filter_union]
    exact disjoint_filter_filter h3

open Extiende in
theorem extend_cores (G : SimpleGraph V) [DecidableRel G.Adj] {A B S : Finset V}
    (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V)
    {𝒬 𝒥A 𝒥B 𝒥K : Finset (Finset V)}
    (h𝒬 : IsPacking G 𝒬) (h𝒬AB : ∀ K ∈ 𝒬, K ⊆ A ∪ B)
    (hrowA : ∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬 x y} ≤ 3 * Fintype.card V)
    (hrowB : ∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬 y x} ≤ 3 * Fintype.card V)
    (htot : 1000000 * #{p ∈ A ×ˢ B | Used 𝒬 p.1 p.2} ≤ 2 * Fintype.card V ^ 2)
    (hJ : IsPacking G (𝒥A ∪ 𝒥B ∪ 𝒥K)) (hAB : Disjoint 𝒥A 𝒥B) (hABK : Disjoint (𝒥A ∪ 𝒥B) 𝒥K)
    (hJS : ∀ J ∈ 𝒥A ∪ 𝒥B ∪ 𝒥K, J ⊆ S) (hJ4 : ∀ J ∈ 𝒥A ∪ 𝒥B, #J ≤ 4) (hK2 : ∀ J ∈ 𝒥K, #J = 2)
    (hcA : ∀ J ∈ 𝒥A, Fintype.card V ≤ 10 * #{x ∈ A | ∀ v ∈ J, G.Adj v x})
    (hcB : ∀ J ∈ 𝒥B, Fintype.card V ≤ 10 * #{y ∈ B | ∀ v ∈ J, G.Adj v y})
    (hcK : ∀ J ∈ 𝒥K, Fintype.card V ≤ 200 * #{x ∈ A | ∀ v ∈ J, G.Adj v x} ∧
      Fintype.card V ≤ 200 * #{y ∈ B | ∀ v ∈ J, G.Adj v y}) :
    ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧
      sav 𝒬' = sav 𝒬 + ∑ J ∈ 𝒥A, ((#J + 1).choose 2 - 1) + ∑ J ∈ 𝒥B, ((#J + 1).choose 2 - 1)
        + 5 * #𝒥K ∧
      (∀ v ∈ S, #{x ∈ A | Used 𝒬' v x} = mult 𝒥A v + mult 𝒥K v) ∧
      (∀ v ∈ S, #{y ∈ B | Used 𝒬' v y} = mult 𝒥B v + mult 𝒥K v) ∧
      (∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬' x y} ≤
        3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬' v x}) ∧
      (∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬' y x} ≤
        3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬' v y}) := by
  set a : Finset V → ℕ := fun J => if J ∈ 𝒥B then 0 else 1 with ha
  set b : Finset V → ℕ := fun J => if J ∈ 𝒥A then 0 else 1 with hb
  have ha1 : ∀ J, a J ≤ 1 := fun J => by simp only [ha]; split_ifs <;> omega
  have hb1 : ∀ J, b J ≤ 1 := fun J => by simp only [hb]; split_ifs <;> omega
  have aA : ∀ J ∈ 𝒥A, a J = 1 := fun J h => ite_eq_right (disjoint_left.1 hAB h)
  have bA : ∀ J ∈ 𝒥A, b J = 0 := fun J h => ite_eq_left h
  have aB : ∀ J ∈ 𝒥B, a J = 0 := fun J h => ite_eq_left h
  have bB : ∀ J ∈ 𝒥B, b J = 1 := fun J h => ite_eq_right (disjoint_right.1 hAB h)
  have aK : ∀ J ∈ 𝒥K, a J = 1 := fun J h =>
    ite_eq_right fun h' => disjoint_right.1 hABK h (mem_union_right _ h')
  have bK : ∀ J ∈ 𝒥K, b J = 1 := fun J h =>
    ite_eq_right fun h' => disjoint_right.1 hABK h (mem_union_left _ h')
  have dAB := hS.disjAB
  have dAS := hS.disjAS
  have dBS := hS.disjBS
  have hs : 100000 * #S ≤ Fintype.card V :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hS.small
  have hpos : 0 < Fintype.card V := by omega
  have main : ∀ 𝒟 : Finset (Finset V), 𝒟 ⊆ 𝒥A ∪ 𝒥B ∪ 𝒥K → ∃ 𝒲, St G A B S 𝒬 a b 𝒟 𝒲 := by
    intro 𝒟
    induction 𝒟 using Finset.induction_on with
    | empty => exact fun _ => ⟨𝒬, St.init a b h𝒬 h𝒬AB dAS dBS⟩
    | insert J 𝒟 hJD ih =>
      intro hsub
      have hD : 𝒟 ⊆ 𝒥A ∪ 𝒥B ∪ 𝒥K := (subset_insert _ _).trans hsub
      have hJm : J ∈ 𝒥A ∪ 𝒥B ∪ 𝒥K := hsub (mem_insert_self _ _)
      obtain ⟨𝒲, hP⟩ := ih hD
      have g0 := good_core hP hJ hD hJS hJm hJD
      have cA := side_le hJ hD hJS ha1 hP.cA
      have cB := side_le hJ hD hJS hb1 hP.cB
      have hJs := hJS J hJm
      have hJ2 := hJ.two_le J hJm
      have jS : S ∩ J = J := inter_eq_right.2 hJs
      have jA : A ∩ J = ∅ := disjoint_iff_inter_eq_empty.1 (dAS.mono_right hJs)
      have jB : B ∩ J = ∅ := disjoint_iff_inter_eq_empty.1 (dBS.mono_right hJs)
      have usub : J ⊆ A ∪ B ∪ S := hJs.trans subset_union_right
      rcases mem_union.1 hJm with h1 | h1
      · have h4 := hJ4 J h1
        rcases mem_union.1 h1 with h1 | h1
        · obtain ⟨x, hx, hx'⟩ := pick_one (G := G) hpos hs cA hJs h4 (hcA J h1)
          have g1 := g0.insert hx'
          refine ⟨_, hP.step dAB dAS dBS g1.clique (fun y hy z hz h => (g1 y hy z hz h).2)
            (insert_subset (by simp [hx]) usub)
            (inter_insert_core (disjoint_left.1 dAS hx) jS) ?_ ?_ (ha1 J) (hb1 J) hJ2 hJD⟩
          · rw [inter_insert_of_mem hx, jA, aA J h1]; rfl
          · rw [inter_insert_of_notMem (disjoint_left.1 dAB hx), jB, bA J h1]; rfl
        · obtain ⟨x, hx, hx'⟩ := pick_one (G := G) hpos hs cB hJs h4 (hcB J h1)
          have g1 := g0.insert hx'
          refine ⟨_, hP.step dAB dAS dBS g1.clique (fun y hy z hz h => (g1 y hy z hz h).2)
            (insert_subset (by simp [hx]) usub)
            (inter_insert_core (disjoint_left.1 dBS hx) jS) ?_ ?_ (ha1 J) (hb1 J) hJ2 hJD⟩
          · rw [inter_insert_of_notMem (disjoint_right.1 dAB hx), jA, aB J h1]; rfl
          · rw [inter_insert_of_mem hx, jB, bB J h1]; rfl
      · obtain ⟨x, hx, y, hy, hx', hy', hxy, hun⟩ := pick_two (G := G) hpos hs cA cB hJs (hK2 J h1)
          (hcK J h1).1 (hcK J h1).2 hS.few' htot
          ((card_le_card hD).trans (card_le_sq hJ hJS)) hP.tot
        have g1 := g0.insert hx'
        have g2 := g1.insert (x := y) (by
          intro v hv
          rcases mem_insert.1 hv with h2 | h2
          · rw [h2]; exact ⟨hxy, hun⟩
          · exact hy' v h2)
        refine ⟨_, hP.step dAB dAS dBS g2.clique (fun y hy z hz h => (g2 y hy z hz h).2)
          (insert_subset (by simp [hy]) (insert_subset (by simp [hx]) usub))
          (inter_insert_core (disjoint_left.1 dBS hy)
            (inter_insert_core (disjoint_left.1 dAS hx) jS)) ?_ ?_ (ha1 J) (hb1 J) hJ2 hJD⟩
        · rw [inter_insert_of_notMem (disjoint_right.1 dAB hy), inter_insert_of_mem hx, jA,
            aK J h1]; rfl
        · rw [inter_insert_of_mem hy, inter_insert_of_notMem (disjoint_left.1 dAB hx), jB,
            bK J h1]; rfl
  obtain ⟨𝒲, hP⟩ := main _ Subset.rfl
  refine ⟨𝒲, hP.pack, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP.sv, sum_union hABK, sum_union hAB,
      sum_congr rfl fun J h => by rw [aA J h, bA J h, add_zero],
      sum_congr (s₁ := 𝒥B) rfl fun J h => by rw [aB J h, bB J h, add_zero],
      sum_congr (s₁ := 𝒥K) rfl fun J h => by rw [aK J h, bK J h, hK2 J h], sum_const, smul_eq_mul,
      mul_comm #𝒥K]
    simp only [← add_assoc]
    rfl
  · intro v hv
    rw [hP.cA v hv, sum_side rfl hAB hABK a aA aB aK]
  · intro v hv
    rw [hP.cB v hv, sum_side (by rw [union_comm 𝒥A]) hAB.symm (by rwa [union_comm]) b bB bA bK]
  · intro x hx
    have h1 := hP.rA x hx
    have h2 := hrowA x hx
    simp only [used_comm (y := x)]
    omega
  · intro x hx
    have h1 := hP.rB x hx
    have h2 := hrowB x hx
    simp only [used_comm (y := x)]
    omega

end Erdos1017

end

section

open Finset

namespace Erdos1017.Cierra

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem matching_small (X Y : Finset V) (good : V → V → Prop) [DecidableRel good] {m D : ℕ}
    (hm : m ≤ #X) (hXY : #X ≤ #Y) (hD : 2 * D ≤ #Y)
    (h1 : ∀ x ∈ X, #{y ∈ Y | ¬ good x y} ≤ D) (h2 : ∀ y ∈ Y, #{x ∈ X | ¬ good x y} ≤ D) :
    ∃ M : Finset (V × V), #M = m ∧ (∀ p ∈ M, p.1 ∈ X ∧ p.2 ∈ Y ∧ good p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q := by
  obtain ⟨Z, hZ, hZm⟩ := exists_subset_card_eq hm
  have hall : ∀ T : Finset Z, #T ≤ #(T.biUnion fun x => {y ∈ Y | good x y}) := by
    intro T
    have hT : #T ≤ #X := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact hZ y.2
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    by_cases hc : #T + D ≤ #Y
    · have h3 := h1 x (hZ x.2)
      have h4 := card_filter_add_card_filter_not (s := Y) (fun y => good x y)
      have h5 : #{y ∈ Y | good x y} ≤ #(T.biUnion fun x => {y ∈ Y | good x y}) :=
        card_le_card (subset_biUnion_of_mem (fun x : Z => {y ∈ Y | good x y}) hx)
      omega
    · refine le_trans (hT.trans hXY) (card_le_card fun y hy => ?_)
      by_contra hcon
      have h3 : T.map (Function.Embedding.subtype _) ⊆ {x ∈ X | ¬ good x y} := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
        refine mem_filter.2 ⟨hZ u.2, fun hg => hcon ?_⟩
        exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hy, hg⟩⟩
      have h4 := card_le_card h3
      rw [card_map] at h4
      have h5 := h2 y hy
      omega
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨univ.image fun x : Z => ((x : V), g x), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective, card_univ, Fintype.card_coe, hZm]
    intro x y hxy
    exact Subtype.ext (Prod.ext_iff.1 hxy).1
  · intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    have := mem_filter.1 (hgt x)
    exact ⟨hZ x.2, this.1, this.2⟩
  · intro p hp q hq h
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    obtain ⟨y, -, rfl⟩ := mem_image.1 hq
    have h3 : x = y := Subtype.ext h
    rw [h3]
  · intro p hp q hq h
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    obtain ⟨y, -, rfl⟩ := mem_image.1 hq
    have h3 : x = y := hg h
    rw [h3]

theorem exists_matching (X Y : Finset V) (good : V → V → Prop) [DecidableRel good] {m D : ℕ}
    (hmX : m ≤ #X) (hmY : m ≤ #Y) (hD : 2 * D ≤ #X ∨ 2 * D ≤ #Y)
    (h1 : ∀ x ∈ X, #{y ∈ Y | ¬ good x y} ≤ D) (h2 : ∀ y ∈ Y, #{x ∈ X | ¬ good x y} ≤ D) :
    ∃ M : Finset (V × V), #M = m ∧ (∀ p ∈ M, p.1 ∈ X ∧ p.2 ∈ Y ∧ good p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q := by
  rcases le_total #X #Y with h | h
  · exact matching_small X Y good hmX h (by omega) h1 h2
  · obtain ⟨M, a1, a2, a3, a4⟩ := matching_small Y X (fun y x => good x y) hmY h (by omega) h2 h1
    refine ⟨M.map (Equiv.prodComm V V).toEmbedding, by rw [card_map, a1], ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      have := a2 q hq
      exact ⟨this.2.1, this.1, this.2.2⟩
    · intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := mem_map.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
      rw [a4 p' hp' q' hq' hpq]
    · intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := mem_map.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
      rw [a3 p' hp' q' hq' hpq]

variable {G : SimpleGraph V}

theorem add_triangles {A B : Finset V} (hAB : Disjoint A B) {v : V} (hvA : v ∉ A) (hvB : v ∉ B)
    {𝒬 : Finset (Finset V)} (h𝒬 : IsPacking G 𝒬) (M : Finset (V × V))
    (hM : ∀ p ∈ M, (p.1 ∈ A ∧ p.2 ∈ B) ∧ (G.Adj v p.1 ∧ ¬ Used 𝒬 v p.1) ∧
      (G.Adj v p.2 ∧ ¬ Used 𝒬 v p.2) ∧ G.Adj p.1 p.2 ∧ ¬ Used 𝒬 p.1 p.2)
    (i1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) (i2 : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) :
    ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧ sav 𝒬' = sav 𝒬 + 2 * #M ∧
      ∀ a b, Used 𝒬' a b ↔ Used 𝒬 a b ∨
        ∃ p ∈ M, a ∈ ({v, p.1, p.2} : Finset V) ∧ b ∈ ({v, p.1, p.2} : Finset V) := by
  induction M using Finset.induction_on with
  | empty => exact ⟨𝒬, h𝒬, by simp, by simp⟩
  | insert p M hp ih =>
    obtain ⟨𝒬', a1, a2, a3⟩ := ih (fun q hq => hM q (mem_insert_of_mem hq))
      (fun q hq r hr => i1 q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
      (fun q hq r hr => i2 q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    obtain ⟨⟨hx, hy⟩, ⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := hM p (mem_insert_self _ _)
    have nx : v ≠ p.1 := fun h => hvA (h ▸ hx)
    have ny : v ≠ p.2 := fun h => hvB (h ▸ hy)
    have key : ∀ q ∈ M, p.1 ∉ ({v, q.1, q.2} : Finset V) ∧ p.2 ∉ ({v, q.1, q.2} : Finset V) := by
      intro q hq
      obtain ⟨⟨hqx, hqy⟩, -⟩ := hM q (mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨⟨nx.symm, fun h => hne ?_, fun h => ?_⟩, ny.symm, fun h => ?_, fun h => hne ?_⟩
      · exact i1 p (mem_insert_self _ _) q (mem_insert_of_mem hq) h
      · exact disjoint_left.1 hAB hx (h ▸ hqy)
      · exact disjoint_left.1 hAB hqx (h ▸ hy)
      · exact i2 p (mem_insert_self _ _) q (mem_insert_of_mem hq) h
    have c1 : ¬ Used 𝒬' v p.1 := by
      rw [a3]
      rintro (h | ⟨q, hq, -, h⟩)
      exacts [b2 h, (key q hq).1 h]
    have c2 : ¬ Used 𝒬' v p.2 := by
      rw [a3]
      rintro (h | ⟨q, hq, -, h⟩)
      exacts [b4 h, (key q hq).2 h]
    have c3 : ¬ Used 𝒬' p.1 p.2 := by
      rw [a3]
      rintro (h | ⟨q, hq, h, -⟩)
      exacts [b6 h, (key q hq).1 h]
    have hc : G.IsClique ({v, p.1, p.2} : Finset V) := by
      simp [SimpleGraph.isClique_iff, Set.pairwise_insert, b1, b3, b5, b1.symm, b3.symm, b5.symm]
    have h3 : #({v, p.1, p.2} : Finset V) = 3 := card_eq_three.2 ⟨v, p.1, p.2, nx, ny, b5.ne, rfl⟩
    have hun : ∀ a ∈ ({v, p.1, p.2} : Finset V), ∀ b ∈ ({v, p.1, p.2} : Finset V), a ≠ b →
        ¬ Used 𝒬' a b := by
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hab
          | assumption
          | (rw [used_comm]; assumption)
    refine ⟨insert {v, p.1, p.2} 𝒬', a1.insert hc (by omega) hun, ?_, ?_⟩
    · rw [sav_insert (notMem_of_not_used (by omega) hun), h3, a2, card_insert_of_notMem hp]
      have : Nat.choose 3 2 = 3 := rfl
      omega
    · intro a b
      rw [used_insert, a3]
      constructor
      · rintro (h | h | ⟨q, hq, h⟩)
        · exact Or.inr ⟨p, mem_insert_self _ _, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨q, mem_insert_of_mem hq, h⟩
      · rintro (h | ⟨q, hq, h⟩)
        · exact Or.inr (Or.inl h)
        · rcases mem_insert.1 hq with rfl | hq
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨q, hq, h⟩)

theorem row_le {B S : Finset V} {𝒬 𝒬' : Finset (Finset V)} {v x : V} (hv : v ∈ S) {c : ℕ}
    (h0 : ∀ w, Used 𝒬 w x → Used 𝒬' w x)
    (h1 : (∀ y ∈ B, Used 𝒬' x y → Used 𝒬 x y) ∨
      ∃ z, (∀ y ∈ B, Used 𝒬' x y → Used 𝒬 x y ∨ y = z) ∧ Used 𝒬' v x ∧ ¬ Used 𝒬 v x)
    (h : 100 * #{y ∈ B | Used 𝒬 x y} ≤ c + 100 * #{w ∈ S | Used 𝒬 w x}) :
    100 * #{y ∈ B | Used 𝒬' x y} ≤ c + 100 * #{w ∈ S | Used 𝒬' w x} := by
  rcases h1 with h1 | ⟨z, h1, h2, h3⟩
  · have h4 : #{y ∈ B | Used 𝒬' x y} ≤ #{y ∈ B | Used 𝒬 x y} := by
      refine card_le_card fun y hy => ?_
      rw [mem_filter] at hy ⊢
      exact ⟨hy.1, h1 y hy.1 hy.2⟩
    have h5 : #{w ∈ S | Used 𝒬 w x} ≤ #{w ∈ S | Used 𝒬' w x} :=
      card_le_card (monotone_filter_right S fun w _ hw => h0 w hw)
    omega
  · have h4 : #{y ∈ B | Used 𝒬' x y} ≤ #{y ∈ B | Used 𝒬 x y} + 1 := by
      refine (card_le_card fun y hy => ?_).trans (card_insert_le z _)
      rw [mem_filter] at hy
      rw [mem_insert, mem_filter]
      rcases h1 y hy.1 hy.2 with h5 | h5
      exacts [Or.inr ⟨hy.1, h5⟩, Or.inl h5]
    have h5 : #{w ∈ S | Used 𝒬 w x} + 1 ≤ #{w ∈ S | Used 𝒬' w x} := by
      rw [← card_insert_of_notMem (a := v) (by simp [h3])]
      refine card_le_card fun w hw => ?_
      rw [mem_filter]
      rcases mem_insert.1 hw with rfl | hw
      · exact ⟨hv, h2⟩
      · exact ⟨(mem_filter.1 hw).1, h0 w (mem_filter.1 hw).2⟩
    omega

end Erdos1017.Cierra

end

section

open Finset

namespace Erdos1017

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Cierra

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bad_le {X Y : Finset V} (hYX : Y ⊆ X) {𝒬 : Finset (Finset V)} {x : V} {N s : ℕ}
    (h1 : 100 * ndg G X x ≤ N) (h2 : 100 * #{y ∈ X | Used 𝒬 x y} ≤ 3 * N + 100 * s)
    (h3 : 100000 * s ≤ N) : #{y ∈ Y | ¬ (G.Adj x y ∧ ¬ Used 𝒬 x y)} ≤ N / 20 := by
  have h4 : #{y ∈ Y | ¬ (G.Adj x y ∧ ¬ Used 𝒬 x y)} ≤ ndg G X x + #{y ∈ X | Used 𝒬 x y} := by
    refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    rw [mem_filter] at hy
    rw [mem_union, mem_filter, mem_filter]
    by_cases h5 : G.Adj x y
    · exact Or.inr ⟨hYX hy.1, by_contra fun h6 => hy.2 ⟨h5, h6⟩⟩
    · exact Or.inl ⟨hYX hy.1, h5⟩
  omega

theorem close_one {A B S : Finset V} (hS : Setup G A B S) {𝒬 : Finset (Finset V)}
    (h𝒬 : IsPacking G 𝒬)
    (hrowA : ∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬 x y} ≤
      3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬 v x})
    (hrowB : ∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬 y x} ≤
      3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬 v y})
    {v : V} (hv : v ∈ S) {m : ℕ}
    (hmX : m ≤ #{x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x}) (hmY : m ≤ #{y ∈ B | G.Adj v y ∧ ¬ Used 𝒬 v y})
    (hbig : Fintype.card V ≤ 10 * #{x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x} ∨
      Fintype.card V ≤ 10 * #{y ∈ B | G.Adj v y ∧ ¬ Used 𝒬 v y}) :
    ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧ sav 𝒬' = sav 𝒬 + 2 * m ∧
      (∀ w ∈ S, w ≠ v → ∀ z ∈ A ∪ B, (Used 𝒬' w z ↔ Used 𝒬 w z)) ∧
      (∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬' x y} ≤
        3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬' v x}) ∧
      ∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬' y x} ≤
        3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬' v y} := by
  have hsm : 100000 * #S ≤ Fintype.card V := by
    have := hS.small
    omega
  have hvA : v ∉ A := fun h => disjoint_left.1 hS.disjAS h hv
  have hvB : v ∉ B := fun h => disjoint_left.1 hS.disjBS h hv
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_matching {x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x}
    {y ∈ B | G.Adj v y ∧ ¬ Used 𝒬 v y} (fun x y => G.Adj x y ∧ ¬ Used 𝒬 x y)
    (D := Fintype.card V / 20) hmX hmY (by omega)
    (fun x hx => bad_le (filter_subset _ _) (hS.nearA x (mem_filter.1 hx).1).2
      ((hrowA x (mem_filter.1 hx).1).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _)) _)) hsm)
    (fun y hy => by
      have h := bad_le (Y := {x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x}) (filter_subset _ _)
        (hS.nearB y (mem_filter.1 hy).1).2
        ((hrowB y (mem_filter.1 hy).1).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _)) _)) hsm
      simpa only [G.adj_comm y, used_comm (x := y)] using h)
  simp only [mem_filter] at m2
  obtain ⟨𝒬', q1, q2, q3⟩ := add_triangles hS.disjAB hvA hvB h𝒬 M
    (fun p hp => ⟨⟨(m2 p hp).1.1, (m2 p hp).2.1.1⟩, (m2 p hp).1.2, (m2 p hp).2.1.2, (m2 p hp).2.2⟩)
    m3 m4
  have hmono : ∀ a b, Used 𝒬 a b → Used 𝒬' a b := fun a b h => (q3 a b).2 (Or.inl h)
  have e1 : ∀ p ∈ M, ∀ x ∈ A, x ∈ ({v, p.1, p.2} : Finset V) → x = p.1 := by
    intro p hp x hx h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | h | rfl
    · exact absurd hx hvA
    · exact h
    · exact absurd (m2 p hp).2.1.1 (disjoint_left.1 hS.disjAB hx)
  have e2 : ∀ p ∈ M, ∀ y ∈ B, y ∈ ({v, p.1, p.2} : Finset V) → y = p.2 := by
    intro p hp y hy h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | h
    · exact absurd hy hvB
    · exact absurd hy (disjoint_left.1 hS.disjAB (m2 p hp).1.1)
    · exact h
  refine ⟨𝒬', q1, by rw [q2, m1], ?_, ?_, ?_⟩
  · intro w hw hwv z _
    rw [q3]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨p, hp, h, -⟩)
    · exact h
    · simp only [mem_insert, mem_singleton] at h
      rcases h with h | rfl | rfl
      · exact absurd h hwv
      · exact absurd hw (disjoint_left.1 hS.disjAS (m2 p hp).1.1)
      · exact absurd hw (disjoint_left.1 hS.disjBS (m2 p hp).2.1.1)
  · intro x hx
    refine row_le hv (fun w => hmono w x) ?_ (hrowA x hx)
    by_cases hex : ∃ p ∈ M, p.1 = x
    · obtain ⟨p, hp, rfl⟩ := hex
      refine Or.inr ⟨p.2, ?_, (q3 _ _).2 (Or.inr ⟨p, hp, by simp, by simp⟩), (m2 p hp).1.2.2⟩
      intro y hy h
      rcases (q3 _ _).1 h with h | ⟨q, hq, h1, h2⟩
      · exact Or.inl h
      · right
        rw [e2 q hq y hy h2, m3 p hp q hq (e1 q hq _ hx h1)]
    · refine Or.inl fun y _ h => ?_
      rcases (q3 _ _).1 h with h | ⟨q, hq, h1, -⟩
      · exact h
      · exact absurd ⟨q, hq, (e1 q hq x hx h1).symm⟩ hex
  · intro y hy
    refine row_le hv (fun w => hmono w y) ?_ (hrowB y hy)
    by_cases hex : ∃ p ∈ M, p.2 = y
    · obtain ⟨p, hp, rfl⟩ := hex
      refine Or.inr ⟨p.1, ?_, (q3 _ _).2 (Or.inr ⟨p, hp, by simp, by simp⟩), (m2 p hp).2.1.2.2⟩
      intro x hx h
      rcases (q3 _ _).1 h with h | ⟨q, hq, h1, h2⟩
      · exact Or.inl h
      · right
        rw [e1 q hq x hx h2, m4 p hp q hq (e2 q hq _ hy h1)]
    · refine Or.inl fun x _ h => ?_
      rcases (q3 _ _).1 h with h | ⟨q, hq, h1, -⟩
      · exact h
      · exact absurd ⟨q, hq, (e2 q hq y hy h1).symm⟩ hex

end Cierra

theorem close_vertices (G : SimpleGraph V) [DecidableRel G.Adj] {A B S : Finset V}
    (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) {𝒬 : Finset (Finset V)}
    (h𝒬 : IsPacking G 𝒬)
    (hrowA : ∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬 x y} ≤
      3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬 v x})
    (hrowB : ∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬 y x} ≤
      3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬 v y})
    (m : V → ℕ)
    (hm : ∀ v ∈ S, m v = 0 ∨
      (m v ≤ #{x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x} ∧ m v ≤ #{y ∈ B | G.Adj v y ∧ ¬ Used 𝒬 v y} ∧
        (Fintype.card V ≤ 10 * #{x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x} ∨
          Fintype.card V ≤ 10 * #{y ∈ B | G.Adj v y ∧ ¬ Used 𝒬 v y}))) :
    ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧ sav 𝒬' = sav 𝒬 + 2 * ∑ v ∈ S, m v := by
  have key : ∀ T : Finset V, T ⊆ S → ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧
      sav 𝒬' = sav 𝒬 + 2 * ∑ v ∈ T, m v ∧
      (∀ w ∈ S, w ∉ T → ∀ z ∈ A ∪ B, (Used 𝒬' w z ↔ Used 𝒬 w z)) ∧
      (∀ x ∈ A, 100 * #{y ∈ B | Used 𝒬' x y} ≤
        3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬' v x}) ∧
      ∀ y ∈ B, 100 * #{x ∈ A | Used 𝒬' y x} ≤
        3 * Fintype.card V + 100 * #{v ∈ S | Used 𝒬' v y} := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨𝒬, h𝒬, by simp, fun _ _ _ _ _ => Iff.rfl, hrowA, hrowB⟩
    | insert v T hvT ih =>
      intro hT
      obtain ⟨𝒬₁, a1, a2, a3, a4, a5⟩ := ih ((subset_insert v T).trans hT)
      have hv : v ∈ S := hT (mem_insert_self v T)
      rw [sum_insert hvT]
      rcases hm v hv with h0 | ⟨h1, h2, h3⟩
      · exact ⟨𝒬₁, a1, by rw [a2, h0, zero_add],
          fun w hw hwT => a3 w hw fun h => hwT (mem_insert_of_mem h), a4, a5⟩
      · have eX : {x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x} = {x ∈ A | G.Adj v x ∧ ¬ Used 𝒬₁ v x} :=
          filter_congr fun x hx => by rw [a3 v hv hvT x (mem_union_left _ hx)]
        have eY : {y ∈ B | G.Adj v y ∧ ¬ Used 𝒬 v y} = {y ∈ B | G.Adj v y ∧ ¬ Used 𝒬₁ v y} :=
          filter_congr fun y hy => by rw [a3 v hv hvT y (mem_union_right _ hy)]
        rw [eX] at h1 h3
        rw [eY] at h2 h3
        obtain ⟨𝒬₂, b1, b2, b3, b4, b5⟩ := Cierra.close_one hS a1 a4 a5 hv h1 h2 h3
        refine ⟨𝒬₂, b1, by rw [b2, a2]; ring, fun w hw hwT z hz => ?_, b4, b5⟩
        rw [mem_insert, not_or] at hwT
        rw [b3 w hw hwT.1 z hz, a3 w hw hwT.2 z hz]
  obtain ⟨𝒬', h1, h2, -⟩ := key S Subset.rfl
  exact ⟨𝒬', h1, h2⟩

end Erdos1017

end

section

open Finset

namespace Erdos1017.Paquete

open Estructura

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_pairs_union {X Y : Finset V} (hd : Disjoint X Y) :
    #(pairs G (X ∪ Y)) = #(pairs G X) + #(pairs G Y) + ∑ x ∈ X, dg G Y x := by
  have h1 := two_mul_card_pairs (G := G) (X ∪ Y)
  have h2 := two_mul_card_pairs (G := G) X
  have h3 := two_mul_card_pairs (G := G) Y
  have h4 := sum_dg_comm (G := G) X Y
  rw [sum_union hd] at h1
  simp only [dg_union hd, sum_add_distrib] at h1
  omega

theorem mult_le_card {S : Finset V} {𝒥 : Finset (Finset V)} (h : IsPacking G 𝒥)
    (hS : ∀ J ∈ 𝒥, J ⊆ S) (v : V) : mult 𝒥 v ≤ #S := by
  haveI : Nonempty V := ⟨v⟩
  have h1 : ∀ J ∈ ({J ∈ 𝒥 | v ∈ J} : Finset (Finset V)), ∃ x, x ∈ J ∧ x ≠ v := by
    intro J hJ
    obtain ⟨x, hx, hxv⟩ := exists_mem_ne (h.two_le J (mem_filter.1 hJ).1) v
    exact ⟨x, hx, hxv⟩
  choose! g hg using h1
  refine card_le_card_of_injOn g (fun J hJ => ?_) ?_
  · exact hS J (mem_filter.1 (mem_coe.1 hJ)).1 (hg J hJ).1
  · intro J hJ J' hJ' he
    have h2 := mem_filter.1 (mem_coe.1 hJ)
    have h3 := mem_filter.1 (mem_coe.1 hJ')
    exact h.eq_of_mem h2.1 h3.1 (hg J hJ).2 (hg J hJ).1 h2.2 (he ▸ (hg J' hJ').1) h3.2

theorem common_ge (A J : Finset V) :
    #A ≤ #{x ∈ A | ∀ v ∈ J, G.Adj v x} + ∑ v ∈ J, ndg G A v := by
  have h1 : A ⊆ {x ∈ A | ∀ v ∈ J, G.Adj v x} ∪ J.biUnion fun v => {x ∈ A | ¬ G.Adj v x} := by
    intro x hx
    rw [mem_union, mem_filter, mem_biUnion]
    by_cases h : ∀ v ∈ J, G.Adj v x
    · exact Or.inl ⟨hx, h⟩
    · right
      by_contra hc
      refine h fun v hv => ?_
      by_contra hn
      exact hc ⟨v, hv, mem_filter.2 ⟨hx, hn⟩⟩
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem common_pair (A : Finset V) (v w : V) :
    dg G A v ≤ #{x ∈ A | ∀ u ∈ ({v, w} : Finset V), G.Adj u x} + ndg G A w := by
  have h1 : ({x ∈ A | G.Adj v x} : Finset V) ⊆
      {x ∈ A | ∀ u ∈ ({v, w} : Finset V), G.Adj u x} ∪ {x ∈ A | ¬ G.Adj w x} := by
    intro x hx
    obtain ⟨hx, hv⟩ := mem_filter.1 hx
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : G.Adj w x
    · refine Or.inl ⟨hx, fun u hu => ?_⟩
      rcases mem_insert.1 hu with rfl | hu
      · exact hv
      · rw [mem_singleton.1 hu]
        exact h
    · exact Or.inr ⟨hx, h⟩
  exact (card_le_card h1).trans (card_union_le _ _)

theorem card_free {A : Finset V} {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) {v : V}
    (hv : v ∉ A) : #{x ∈ A | G.Adj v x ∧ ¬ Used 𝒬 v x} + #{x ∈ A | Used 𝒬 v x} = dg G A v := by
  rw [← card_union_of_disjoint]
  · unfold dg
    congr 1
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h.adj_of_used h2 fun h3 => hv (h3 ▸ h1)⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : Used 𝒬 v x
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
  · rw [disjoint_left]
    intro x h1 h2
    exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2

theorem pair_mem_of_used {X : Finset V} {𝓡 : Finset (Finset V)} (hP : 𝓡 ⊆ pairs G X) {x y : V}
    (hxy : x ≠ y) (h : Used 𝓡 x y) : {x, y} ∈ 𝓡 := by
  obtain ⟨K, hK, hx, hy⟩ := h
  have h1 : ({x, y} : Finset V) = K := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [mem_singleton.1 hz]
        exact hy
    · rw [(mem_pairs.1 (hP hK)).2.1, card_pair hxy]
  rw [h1]
  exact hK

variable (G) in
def JB (A B S : Finset V) : Finset (Finset V) :=
  {q ∈ pairs G (Sm G A B S) | ∀ v ∈ q, Fintype.card V ≤ 300 * ndg G A v}

variable (G) in
def JK (A B S : Finset V) (𝒥 : Finset (Finset V)) : Finset (Finset V) :=
  {q ∈ pairs G (Sp G A B S ∪ Sm G A B S) | (¬ ∃ J ∈ 𝒥, q ⊆ J) ∧ q ∉ JB G A B S}

variable {A B S : Finset V}

theorem Sp_spec {v : V} (h : v ∈ Sp G A B S) :
    v ∈ S ∧ ¬ (12 * sg A B S ≤ ndg G A v ∧ 12 * sg A B S ≤ ndg G B v) ∧
      ndg G A v ≤ (#A - #B) + ndg G B v := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  exact ⟨h1, fun h4 => h2 (mem_filter.2 ⟨h1, h4⟩), h3⟩

theorem Sm_spec {v : V} (h : v ∈ Sm G A B S) :
    v ∈ S ∧ ¬ (12 * sg A B S ≤ ndg G A v ∧ 12 * sg A B S ≤ ndg G B v) ∧
      (#A - #B) + ndg G B v < ndg G A v := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  exact ⟨h1, fun h4 => h2 (mem_filter.2 ⟨h1, h4⟩), h3⟩

theorem disj_pm : Disjoint (Sp G A B S) (Sm G A B S) := by
  rw [disjoint_left]
  intro v h1 h2
  have h3 := (Sp_spec h1).2.2
  have h4 := (Sm_spec h2).2.2
  omega

theorem disj_T : Disjoint (Sp G A B S ∪ Sm G A B S) (Tb G A B S) := by
  rw [disjoint_left]
  intro v h1 h2
  rcases mem_union.1 h1 with h | h
  · exact (mem_filter.1 h).2.1 h2
  · exact (mem_filter.1 h).2.1 h2

theorem split_S : Sp G A B S ∪ Sm G A B S ∪ Tb G A B S = S := by
  ext v
  simp only [mem_union]
  constructor
  · rintro ((h | h) | h)
    exacts [(mem_filter.1 h).1, (mem_filter.1 h).1, (mem_filter.1 h).1]
  · intro h
    by_cases h1 : v ∈ Tb G A B S
    · exact Or.inr h1
    · left
      by_cases h2 : ndg G A v ≤ (#A - #B) + ndg G B v
      · exact Or.inl (mem_filter.2 ⟨h, h1, h2⟩)
      · exact Or.inr (mem_filter.2 ⟨h, h1, not_le.1 h2⟩)

theorem sum_split {M : Type*} [AddCommMonoid M] (g : V → M) : ∑ v ∈ S, g v =
    ∑ v ∈ Sp G A B S, g v + ∑ v ∈ Sm G A B S, g v + ∑ v ∈ Tb G A B S, g v := by
  rw [← sum_union disj_pm, ← sum_union disj_T, split_S]

theorem JB_sub : JB G A B S ⊆ pairs G (Sm G A B S) := filter_subset _ _

theorem JK_sub {𝒥 : Finset (Finset V)} : JK G A B S 𝒥 ⊆ pairs G (Sp G A B S ∪ Sm G A B S) :=
  filter_subset _ _

theorem packing_JJJ {𝒥 : Finset (Finset V)} (h𝒥 : IsPacking G 𝒥)
    (hsub : ∀ J ∈ 𝒥, J ⊆ Sp G A B S) :
    IsPacking G (𝒥 ∪ JB G A B S ∪ JK G A B S 𝒥) ∧ Disjoint 𝒥 (JB G A B S) ∧
      Disjoint (𝒥 ∪ JB G A B S) (JK G A B S 𝒥) := by
  have h1 := h𝒥.union ((isPacking_pairs (G := G) _).subset (JB_sub (A := A) (B := B) (S := S))) (by
    intro x y hxy hu hu'
    obtain ⟨J, hJ, hx, -⟩ := hu
    obtain ⟨q, hq, hx', -⟩ := hu'
    exact disjoint_left.1 disj_pm (hsub J hJ hx) ((mem_pairs.1 (JB_sub hq)).1 hx'))
  have h2 := h1.1.union ((isPacking_pairs (G := G) _).subset
    (JK_sub (A := A) (B := B) (S := S) (𝒥 := 𝒥))) (by
    intro x y hxy hu hu'
    have h3 := (mem_filter.1 (pair_mem_of_used JK_sub hxy hu')).2
    rcases used_union.1 hu with hu | hu
    · obtain ⟨J, hJ, hx, hy⟩ := hu
      refine h3.1 ⟨J, hJ, fun z hz => ?_⟩
      rcases mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [mem_singleton.1 hz]
        exact hy
    · exact h3.2 (pair_mem_of_used JB_sub hxy hu))
  exact ⟨h2.1, h1.2, h2.2⟩

theorem Sp_sub : Sp G A B S ⊆ S := filter_subset _ _

theorem Sm_sub : Sm G A B S ⊆ S := filter_subset _ _

theorem mult_zero {X : Finset V} {𝓡 : Finset (Finset V)} (h : ∀ J ∈ 𝓡, J ⊆ X) {v : V}
    (hv : v ∉ X) : mult 𝓡 v = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun J hJ hvJ => hv (h J hJ hvJ)

theorem JB_sub_Sm : ∀ J ∈ JB G A B S, J ⊆ Sm G A B S := fun _ hJ => (mem_pairs.1 (JB_sub hJ)).1

theorem JK_sub_SS {𝒥 : Finset (Finset V)} :
    ∀ J ∈ JK G A B S 𝒥, J ⊆ Sp G A B S ∪ Sm G A B S := fun _ hJ => (mem_pairs.1 (JK_sub hJ)).1

theorem sum_mult_JK (𝒥 : Finset (Finset V)) :
    ∑ v ∈ Sp G A B S, mult (JK G A B S 𝒥) v + ∑ v ∈ Sm G A B S, mult (JK G A B S 𝒥) v =
      2 * #(JK G A B S 𝒥) := by
  have h1 := sum_mult (JK G A B S 𝒥)
  rw [sum_congr rfl fun K hK => (mem_pairs.1 (JK_sub hK)).2.1, sum_const, smul_eq_mul, mul_comm,
    ← sum_subset (subset_univ (Sp G A B S ∪ Sm G A B S)) fun v _ hv => mult_zero JK_sub_SS hv,
    sum_union disj_pm] at h1
  exact h1

theorem card_pairs_S {𝒥 : Finset (Finset V)} (h𝒥 : IsPacking G 𝒥)
    (hsub : ∀ J ∈ 𝒥, J ⊆ Sp G A B S) :
    #(pairs G S) ≤ ∑ J ∈ 𝒥, (#J).choose 2 + #(JB G A B S) + #(JK G A B S 𝒥) +
      #(Tb G A B S) * #S := by
  have h1 : pairs G S ⊆ ({p ∈ pairs G S | ∃ K ∈ 𝒥, p ⊆ K} ∪ JB G A B S ∪ JK G A B S 𝒥) ∪
      (Tb G A B S).biUnion fun v => S.image fun x => {v, x} := by
    intro p hp
    obtain ⟨x, y, rfl, hx, hy, hxy⟩ := exists_of_mem_pairs hp
    rw [mem_union]
    by_cases hxT : x ∈ Tb G A B S
    · exact Or.inr (mem_biUnion.2 ⟨x, hxT, mem_image_of_mem _ hy⟩)
    by_cases hyT : y ∈ Tb G A B S
    · refine Or.inr (mem_biUnion.2 ⟨y, hyT, mem_image.2 ⟨x, hx, pair_comm _ _⟩⟩)
    have h2 : ∀ z ∈ S, z ∉ Tb G A B S → z ∈ Sp G A B S ∪ Sm G A B S := by
      intro z hz hzT
      rw [← split_S (G := G) (A := A) (B := B) (S := S)] at hz
      exact (mem_union.1 hz).resolve_right hzT
    left
    rw [mem_union, mem_union, mem_filter]
    by_cases h3 : ∃ K ∈ 𝒥, ({x, y} : Finset V) ⊆ K
    · exact Or.inl (Or.inl ⟨hp, h3⟩)
    by_cases h4 : ({x, y} : Finset V) ∈ JB G A B S
    · exact Or.inl (Or.inr h4)
    exact Or.inr (mem_filter.2 ⟨pair_mem_pairs.2 ⟨h2 x hx hxT, h2 y hy hyT, hxy⟩, h3, h4⟩)
  have h2 := h𝒥.card_used_pairs S fun J hJ => (hsub J hJ).trans Sp_sub
  have h3 : #((Tb G A B S).biUnion fun v => S.image fun x => ({v, x} : Finset V)) ≤
      #(Tb G A B S) * #S := card_biUnion_le_card_mul _ _ _ fun v _ => card_image_le
  have h4 := (card_le_card h1).trans (card_union_le _ _)
  have h5 := card_union_le ({p ∈ pairs G S | ∃ K ∈ 𝒥, p ⊆ K} ∪ JB G A B S) (JK G A B S 𝒥)
  have h6 := card_union_le {p ∈ pairs G S | ∃ K ∈ 𝒥, p ⊆ K} (JB G A B S)
  omega

theorem Sp_p {v : V} (h : v ∈ Sp G A B S) : ndg G A v ≤ 13 * sg A B S := by
  have h1 := Sp_spec h
  have h2 : sg A B S = #S + (#A - #B) := rfl
  omega

theorem Sm_r {v : V} (h : v ∈ Sm G A B S) : ndg G B v ≤ 12 * sg A B S := by
  have h1 := Sm_spec h
  omega

theorem card_setup (hS : Setup G A B S) : #A + #B + #S = Fintype.card V := by
  rw [← card_univ, ← hS.cover, card_union_of_disjoint, card_union_of_disjoint hS.disjAB]
  exact disjoint_union_left.2 ⟨hS.disjAS, hS.disjBS⟩

theorem alt_of {v : V} (hS : Setup G A B S) (h : v ∈ Sp G A B S ∪ Sm G A B S) :
    Fintype.card V ≤ 100 * (dg G A v + #S) ∧ Fintype.card V ≤ 100 * (dg G B v + #S) := by
  have h1 : v ∈ S ∧ ¬ (12 * sg A B S ≤ ndg G A v ∧ 12 * sg A B S ≤ ndg G B v) := by
    rcases mem_union.1 h with h | h
    exacts [⟨(Sp_spec h).1, (Sp_spec h).2.1⟩, ⟨(Sm_spec h).1, (Sm_spec h).2.1⟩]
  exact (hS.alt v h1.1).resolve_left h1.2

theorem common_Sp (hS : Setup G A B S) {J : Finset V} (hJ : J ⊆ Sp G A B S) (h4 : #J ≤ 4) :
    Fintype.card V ≤ 10 * #{x ∈ A | ∀ v ∈ J, G.Adj v x} := by
  have h1 := common_ge (G := G) A J
  have h2 := sum_le_card_nsmul J (fun v => ndg G A v) (13 * sg A B S) fun v hv => Sp_p (hJ hv)
  have h3 : #J * (13 * sg A B S) ≤ 4 * (13 * sg A B S) := Nat.mul_le_mul_right _ h4
  rw [smul_eq_mul] at h2
  have h5 := hS.small
  have h6 := card_setup hS
  have h7 := hS.le
  have h8 : sg A B S = #S + (#A - #B) := rfl
  omega

theorem common_Sm (hS : Setup G A B S) {J : Finset V} (hJ : J ⊆ Sm G A B S) (h4 : #J ≤ 2) :
    Fintype.card V ≤ 10 * #{y ∈ B | ∀ v ∈ J, G.Adj v y} := by
  have h1 := common_ge (G := G) B J
  have h2 := sum_le_card_nsmul J (fun v => ndg G B v) (12 * sg A B S) fun v hv => Sm_r (hJ hv)
  have h3 : #J * (12 * sg A B S) ≤ 2 * (12 * sg A B S) := Nat.mul_le_mul_right _ h4
  rw [smul_eq_mul] at h2
  have h5 := hS.small
  have h6 := card_setup hS
  have h7 := hS.le
  have h8 : sg A B S = #S + (#A - #B) := rfl
  omega

theorem common_side {X : Finset V} {v w : V} {n s : ℕ} (hs : 100000 * s ≤ n)
    (hv : n ≤ 100 * (dg G X v + s)) (hw : n ≤ 100 * (dg G X w + s))
    (h : ¬ (n ≤ 300 * ndg G X v ∧ n ≤ 300 * ndg G X w)) :
    n ≤ 200 * #{x ∈ X | ∀ u ∈ ({v, w} : Finset V), G.Adj u x} := by
  have h1 := common_pair (G := G) X v w
  have h2 := common_pair (G := G) X w v
  rw [pair_comm w v] at h2
  omega

theorem common_JK (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) {𝒥 : Finset (Finset V)}
    (hZ : ∀ v ∈ Sp G A B S, ∀ w ∈ Sp G A B S, G.Adj v w →
      Fintype.card V ≤ 300 * ndg G B v → Fintype.card V ≤ 300 * ndg G B w → Used 𝒥 v w) :
    ∀ J ∈ JK G A B S 𝒥, Fintype.card V ≤ 200 * #{x ∈ A | ∀ v ∈ J, G.Adj v x} ∧
      Fintype.card V ≤ 200 * #{y ∈ B | ∀ v ∈ J, G.Adj v y} := by
  intro q hq
  obtain ⟨hq1, hq2, hq3⟩ := mem_filter.1 hq
  obtain ⟨v, w, rfl, hv, hw, hvw⟩ := exists_of_mem_pairs hq1
  have h5 := hS.small
  have h8 : sg A B S = #S + (#A - #B) := rfl
  have hv1 := alt_of hS hv
  have hw1 := alt_of hS hw
  have hp : ∀ u ∈ Sp G A B S ∪ Sm G A B S, Fintype.card V ≤ 300 * ndg G B u →
      u ∈ Sp G A B S := by
    intro u hu h
    refine (mem_union.1 hu).resolve_right fun hu' => ?_
    have h1 := Sm_r hu'
    omega
  have hm : ∀ u ∈ Sp G A B S ∪ Sm G A B S, Fintype.card V ≤ 300 * ndg G A u →
      u ∈ Sm G A B S := by
    intro u hu h
    refine (mem_union.1 hu).resolve_left fun hu' => ?_
    have h1 := Sp_p hu'
    omega
  constructor
  · refine common_side (by omega) hv1.1 hw1.1 fun h => hq3 ?_
    refine mem_filter.2 ⟨pair_mem_pairs.2 ⟨hm v hv h.1, hm w hw h.2, hvw⟩, fun u hu => ?_⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact h.1
    · rw [mem_singleton.1 hu]
      exact h.2
  · refine common_side (by omega) hv1.2 hw1.2 fun h => hq2 ?_
    obtain ⟨J, hJ, h1, h2⟩ := hZ v (hp v hv h.1) w (hp w hw h.2) hvw h.1 h.2
    refine ⟨J, hJ, fun u hu => ?_⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact h1
    · rw [mem_singleton.1 hu]
      exact h2

end Erdos1017.Paquete

end

section

open Finset

namespace Erdos1017.Paquete

open Estructura

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}

variable (G) in
def mm (A B S : Finset V) (𝒥 : Finset (Finset V)) (v : V) : ℕ :=
  if v ∈ Sp G A B S then dg G B v - mult (JK G A B S 𝒥) v
  else if v ∈ Sm G A B S then dg G A v - mult (JK G A B S 𝒥) v
  else if Fintype.card V ≤ 10 * max (dg G A v) (dg G B v) then min (dg G A v) (dg G B v)
  else 0

theorem mm_Sp {𝒥 : Finset (Finset V)} {v : V} (h : v ∈ Sp G A B S) :
    mm G A B S 𝒥 v = dg G B v - mult (JK G A B S 𝒥) v := ite_eq_left h

theorem mm_Sm {𝒥 : Finset (Finset V)} {v : V} (h : v ∈ Sm G A B S) :
    mm G A B S 𝒥 v = dg G A v - mult (JK G A B S 𝒥) v := by
  unfold mm
  rw [ite_eq_right (disjoint_right.1 disj_pm h), ite_eq_left h]

theorem mm_Tb {𝒥 : Finset (Finset V)} {v : V} (h : v ∈ Tb G A B S) :
    mm G A B S 𝒥 v = if Fintype.card V ≤ 10 * max (dg G A v) (dg G B v) then
      min (dg G A v) (dg G B v) else 0 := by
  have h1 := disjoint_right.1 disj_T h
  rw [mem_union, not_or] at h1
  unfold mm
  rw [ite_eq_right h1.1, ite_eq_right h1.2]

theorem ar_Sp {n a b s p r al be X Y mJ mK : ℕ} (hs : 100000 * (s + (a - b)) ≤ n)
    (hc : a + b + s = n) (hba : b ≤ a) (h1 : al + p = a) (h2 : be + r = b)
    (hX : X + (mJ + mK) = al) (hY : Y + (0 + mK) = be) (hJ : mJ ≤ s) (hK : mK ≤ s)
    (hp : p ≤ 13 * (s + (a - b))) (hm : mJ + p ≤ (a - b) + r) :
    be - mK ≤ X ∧ be - mK ≤ Y ∧ n ≤ 10 * X := by
  omega

theorem ar_Sm {n a b s p r al be X Y mB mK : ℕ} (hs : 100000 * (s + (a - b)) ≤ n)
    (hn : 1000000 ≤ n) (hc : a + b + s = n) (hba : b ≤ a) (h1 : al + p = a) (h2 : be + r = b)
    (hX : X + (0 + mK) = al) (hY : Y + (mB + mK) = be) (hB : mB ≤ s) (hK : mK ≤ s)
    (hr : r ≤ 12 * (s + (a - b))) (hpr : (a - b) + r < p) (hm : mB = 0 ∨ n ≤ 300 * p) :
    al - mK ≤ X ∧ al - mK ≤ Y ∧ n ≤ 10 * Y := by
  omega

theorem mult_JB_cases (v : V) :
    mult (JB G A B S) v = 0 ∨ Fintype.card V ≤ 300 * ndg G A v := by
  by_cases h : mult (JB G A B S) v = 0
  · exact Or.inl h
  · right
    obtain ⟨q, hq⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    exact (mem_filter.1 h1).2 v h2

theorem mm_ok (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) {𝒥 : Finset (Finset V)}
    (h𝒥 : IsPacking G 𝒥) (hsub : ∀ J ∈ 𝒥, J ⊆ Sp G A B S)
    (hmult : ∀ v ∈ Sp G A B S, mult 𝒥 v + ndg G A v ≤ (#A - #B) + ndg G B v)
    {X Y : V → ℕ} (hX : ∀ v ∈ S, X v + (mult 𝒥 v + mult (JK G A B S 𝒥) v) = dg G A v)
    (hY : ∀ v ∈ S, Y v + (mult (JB G A B S) v + mult (JK G A B S 𝒥) v) = dg G B v) :
    ∀ v ∈ S, mm G A B S 𝒥 v = 0 ∨ (mm G A B S 𝒥 v ≤ X v ∧ mm G A B S 𝒥 v ≤ Y v ∧
      (Fintype.card V ≤ 10 * X v ∨ Fintype.card V ≤ 10 * Y v)) := by
  intro v hv
  have hx := hX v hv
  have hy := hY v hv
  have hK : mult (JK G A B S 𝒥) v ≤ #S := mult_le_card ((isPacking_pairs _).subset JK_sub)
    (fun J hJ => (JK_sub_SS J hJ).trans (union_subset Sp_sub Sm_sub)) v
  have hv' := hv
  rw [← split_S (G := G) (A := A) (B := B) (S := S), mem_union, mem_union] at hv'
  rcases hv' with (h | h) | h
  · right
    have hJ : mult 𝒥 v ≤ #S := mult_le_card h𝒥 (fun J hJ => (hsub J hJ).trans Sp_sub) v
    rw [mult_zero JB_sub_Sm (disjoint_left.1 disj_pm h)] at hy
    rw [mm_Sp h]
    have h1 := ar_Sp hS.small (card_setup hS) hS.le (dg_add_ndg A v) (dg_add_ndg B v) hx hy hJ hK
      (Sp_p h) (hmult v h)
    exact ⟨h1.1, h1.2.1, Or.inl h1.2.2⟩
  · right
    have hJ : mult (JB G A B S) v ≤ #S := mult_le_card ((isPacking_pairs _).subset JB_sub)
      (fun J hJ => (JB_sub_Sm J hJ).trans Sm_sub) v
    rw [mult_zero hsub (disjoint_right.1 disj_pm h)] at hx
    rw [mm_Sm h]
    have h1 := ar_Sm hS.small hn (card_setup hS) hS.le (dg_add_ndg A v) (dg_add_ndg B v) hx hy hJ hK
      (Sm_r h) (Sm_spec h).2.2 (mult_JB_cases v)
    exact ⟨h1.1, h1.2.1, Or.inr h1.2.2⟩
  · have h1 := disjoint_right.1 disj_T h
    rw [mult_zero JK_sub_SS h1] at hx hy
    rw [mem_union, not_or] at h1
    rw [mult_zero hsub h1.1] at hx
    rw [mult_zero JB_sub_Sm h1.2] at hy
    rw [mm_Tb h]
    split_ifs with h2
    · right
      omega
    · exact Or.inl rfl

theorem total (hS : Setup G A B S) {𝒥 : Finset (Finset V)}
    (hKA : ∀ v ∈ S, mult (JK G A B S 𝒥) v ≤ dg G A v)
    (hKB : ∀ v ∈ S, mult (JK G A B S 𝒥) v ≤ dg G B v) :
    ((∑ v ∈ S, (dg G A v + dg G B v) : ℕ) : ℤ) + ((#(Tb G A B S) * #S : ℕ) : ℤ) ≤
      2 * ((∑ v ∈ S, mm G A B S 𝒥 v : ℕ) : ℤ) + 4 * #(JK G A B S 𝒥)
        + ∑ v ∈ Sp G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v - ndg G A v)
        + ∑ v ∈ Sm G A B S, ((ndg G A v : ℤ) - ndg G B v - (#A - #B : ℕ))
        + ∑ v ∈ Tb G A B S,
          ((ndg G A v : ℤ) + ndg G B v - min (ndg G A v) (ndg G B v) + sg A B S) := by
  have hba := hS.le
  have e1 : ∑ v ∈ Sp G A B S, ((dg G A v : ℤ) + dg G B v) = 2 * ∑ v ∈ Sp G A B S,
      (mm G A B S 𝒥 v : ℤ) + 2 * ∑ v ∈ Sp G A B S, (mult (JK G A B S 𝒥) v : ℤ) +
      ∑ v ∈ Sp G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v - ndg G A v) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [mm_Sp hv]
    have h1 := dg_add_ndg (G := G) A v
    have h2 := dg_add_ndg (G := G) B v
    have h3 := hKB v (Sp_sub hv)
    omega
  have e2 : ∑ v ∈ Sm G A B S, ((dg G A v : ℤ) + dg G B v) = 2 * ∑ v ∈ Sm G A B S,
      (mm G A B S 𝒥 v : ℤ) + 2 * ∑ v ∈ Sm G A B S, (mult (JK G A B S 𝒥) v : ℤ) +
      ∑ v ∈ Sm G A B S, ((ndg G A v : ℤ) - ndg G B v - (#A - #B : ℕ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [mm_Sm hv]
    have h1 := dg_add_ndg (G := G) A v
    have h2 := dg_add_ndg (G := G) B v
    have h3 := hKA v (Sm_sub hv)
    omega
  have e3 : ∑ v ∈ Tb G A B S, ((dg G A v : ℤ) + dg G B v) + (#(Tb G A B S) : ℤ) * (#S : ℤ) ≤
      2 * ∑ v ∈ Tb G A B S, (mm G A B S 𝒥 v : ℤ) + ∑ v ∈ Tb G A B S,
        ((ndg G A v : ℤ) + ndg G B v - min (ndg G A v) (ndg G B v) + sg A B S) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [mm_Tb hv]
    have h1 := dg_add_ndg (G := G) A v
    have h2 := dg_add_ndg (G := G) B v
    have h4 := hS.small
    have h5 := card_setup hS
    have h6 : sg A B S = #S + (#A - #B) := rfl
    split_ifs with h3 <;> omega
  have e4 : 2 * ((∑ v ∈ Sp G A B S, (mult (JK G A B S 𝒥) v : ℤ)) +
      ∑ v ∈ Sm G A B S, (mult (JK G A B S 𝒥) v : ℤ)) = 4 * #(JK G A B S 𝒥) := by
    have h1 := sum_mult_JK (G := G) (A := A) (B := B) (S := S) 𝒥
    have h2 : (∑ v ∈ Sp G A B S, (mult (JK G A B S 𝒥) v : ℤ)) +
      ∑ v ∈ Sm G A B S, (mult (JK G A B S 𝒥) v : ℤ) = 2 * #(JK G A B S 𝒥) := by
      exact_mod_cast h1
    linarith
  push_cast
  rw [sum_split (G := G) (A := A) (B := B) (fun v => (dg G A v : ℤ) + dg G B v),
    sum_split (G := G) (A := A) (B := B) (fun v => (mm G A B S 𝒥 v : ℤ))]
  push_cast at e1 e2 e3
  linarith

end Erdos1017.Paquete

end

section

open Finset

namespace Erdos1017

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edge_count (G : SimpleGraph V) [DecidableRel G.Adj] {A B S : Finset V}
    (hS : Setup G A B S) :
    #G.edgeFinset + ∑ x ∈ A, ndg G B x + ∑ v ∈ S, (ndg G A v + ndg G B v) =
      #A * #B + #(pairs G A) + #(pairs G B) + #S * (#A + #B) + #(pairs G S) := by
  have h1 := Paquete.card_pairs_union (G := G) (disjoint_union_left.2 ⟨hS.disjAS, hS.disjBS⟩)
  have h2 := Paquete.card_pairs_union (G := G) hS.disjAB
  rw [hS.cover, ← card_edgeFinset_eq] at h1
  have h3 := Estructura.sum_dg_comm (G := G) (A ∪ B) S
  have h4 : ∑ v ∈ S, (dg G (A ∪ B) v + (ndg G A v + ndg G B v)) = #S * (#A + #B) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v _ => ?_
    rw [Estructura.dg_union hS.disjAB]
    have h5 := dg_add_ndg (G := G) A v
    have h6 := dg_add_ndg (G := G) B v
    omega
  rw [sum_add_distrib] at h4
  have h5 := Estructura.sum_dg_add_sum_ndg (G := G) A B
  omega

theorem packing_bound (G : SimpleGraph V) [DecidableRel G.Adj] {A B S : Finset V}
    (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) {𝒥 : Finset (Finset V)}
    (h𝒥 : IsPacking G 𝒥) (hsub : ∀ J ∈ 𝒥, J ⊆ Sp G A B S) (h4 : ∀ J ∈ 𝒥, #J ≤ 4)
    (hmult : ∀ v ∈ Sp G A B S, mult 𝒥 v + ndg G A v ≤ (#A - #B) + ndg G B v)
    (hZ : ∀ v ∈ Sp G A B S, ∀ w ∈ Sp G A B S, G.Adj v w →
      Fintype.card V ≤ 300 * ndg G B v → Fintype.card V ≤ 300 * ndg G B w → Used 𝒥 v w) :
    (cp G : ℤ) + ∑ x ∈ A, (ndg G B x : ℤ) + #(pairs G A) + #(pairs G B) + gain 𝒥 ≤
      #A * #B + ∑ v ∈ Sp G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v - ndg G A v)
        + ∑ v ∈ Sm G A B S, ((ndg G A v : ℤ) - ndg G B v - (#A - #B : ℕ))
        + ∑ v ∈ Tb G A B S,
          ((ndg G A v : ℤ) + ndg G B v - min (ndg G A v) (ndg G B v) + sg A B S) := by
  obtain ⟨𝒬, q1, q2, q3, q4, q5, q6⟩ := inner_triangles G hS hn
  obtain ⟨p1, p2, p3⟩ := Paquete.packing_JJJ h𝒥 hsub
  have hJ2 : ∀ J ∈ Paquete.JB G A B S, #J = 2 := fun J hJ =>
    (mem_pairs.1 (Paquete.JB_sub hJ)).2.1
  have hK2 : ∀ J ∈ Paquete.JK G A B S 𝒥, #J = 2 := fun J hJ =>
    (mem_pairs.1 (Paquete.JK_sub hJ)).2.1
  obtain ⟨𝒬₁, r1, r2, r3, r4, r5, r6⟩ := extend_cores G hS hn q1 (fun K hK => (q2 K hK).2) q4 q5
    (by have := hS.few; omega) p1 p2 p3
    (by
      intro J hJ
      rcases mem_union.1 hJ with hJ | hJ
      · rcases mem_union.1 hJ with hJ | hJ
        · exact (hsub J hJ).trans Paquete.Sp_sub
        · exact (Paquete.JB_sub_Sm J hJ).trans Paquete.Sm_sub
      · exact (Paquete.JK_sub_SS J hJ).trans (union_subset Paquete.Sp_sub Paquete.Sm_sub))
    (by
      intro J hJ
      rcases mem_union.1 hJ with hJ | hJ
      · exact h4 J hJ
      · rw [hJ2 J hJ]; norm_num)
    hK2 (fun J hJ => Paquete.common_Sp hS (hsub J hJ) (h4 J hJ))
    (fun J hJ => Paquete.common_Sm hS (Paquete.JB_sub_Sm J hJ) (hJ2 J hJ).le)
    (Paquete.common_JK hS hn hZ)
  have hX : ∀ v ∈ S, #{x ∈ A | G.Adj v x ∧ ¬ Used 𝒬₁ v x} +
      (mult 𝒥 v + mult (Paquete.JK G A B S 𝒥) v) = dg G A v := by
    intro v hv
    rw [← r3 v hv]
    exact Paquete.card_free r1 (disjoint_right.1 hS.disjAS hv)
  have hY : ∀ v ∈ S, #{x ∈ B | G.Adj v x ∧ ¬ Used 𝒬₁ v x} +
      (mult (Paquete.JB G A B S) v + mult (Paquete.JK G A B S 𝒥) v) = dg G B v := by
    intro v hv
    rw [← r4 v hv]
    exact Paquete.card_free r1 (disjoint_right.1 hS.disjBS hv)
  obtain ⟨𝒬₂, t1, t2⟩ := close_vertices G hS hn r1 r5 r6 (Paquete.mm G A B S 𝒥)
    (Paquete.mm_ok hS hn h𝒥 hsub hmult hX hY)
  have u1 := cp_add_sav_le t1
  have u2 := edge_count G hS
  have u3 := Paquete.card_pairs_S h𝒥 hsub
  have u4 : sav 𝒬 = 2 * #𝒬 := by
    unfold sav
    rw [sum_congr rfl fun K hK => by rw [(q2 K hK).1], sum_const, smul_eq_mul, mul_comm]
    rfl
  have u5 : ∑ J ∈ 𝒥, ((#J + 1).choose 2 - 1) = ∑ J ∈ 𝒥, (#J).choose 2 + gain 𝒥 := by
    unfold gain
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have h1 := h𝒥.two_le J hJ
    have h2 : (#J + 1).choose 2 = (#J).choose 1 + (#J).choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at h2
    omega
  have u6 : ∑ J ∈ Paquete.JB G A B S, ((#J + 1).choose 2 - 1) = 2 * #(Paquete.JB G A B S) := by
    rw [sum_congr rfl fun K hK => by rw [hJ2 K hK], sum_const, smul_eq_mul, mul_comm]
    rfl
  have u7 : ∑ v ∈ S, (dg G A v + dg G B v) + ∑ v ∈ S, (ndg G A v + ndg G B v) =
      #S * (#A + #B) := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v _ => ?_
    have h5 := dg_add_ndg (G := G) A v
    have h6 := dg_add_ndg (G := G) B v
    omega
  have u8 := Paquete.total hS (𝒥 := 𝒥) (fun v hv => by have := hX v hv; omega)
    (fun v hv => by have := hY v hv; omega)
  rw [t2, r2, u4, u5, u6, q3] at u1
  have u9 : cp G + ∑ x ∈ A, ndg G B x + #(pairs G A) + #(pairs G B) + gain 𝒥 +
      4 * #(Paquete.JK G A B S 𝒥) + 2 * ∑ v ∈ S, Paquete.mm G A B S 𝒥 v ≤
      #A * #B + ∑ v ∈ S, (dg G A v + dg G B v) + #(Tb G A B S) * #S := by
    omega
  have u10 : (cp G : ℤ) + ∑ x ∈ A, (ndg G B x : ℤ) + #(pairs G A) + #(pairs G B) + gain 𝒥 +
      4 * #(Paquete.JK G A B S 𝒥) + 2 * ((∑ v ∈ S, Paquete.mm G A B S 𝒥 v : ℕ) : ℤ) ≤
      #A * #B + ((∑ v ∈ S, (dg G A v + dg G B v) : ℕ) : ℤ) + ((#(Tb G A B S) * #S : ℕ) : ℤ) := by
    exact_mod_cast u9
  linarith

end Erdos1017

end

section

open Finset

namespace Erdos1017.Cinco

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem mult_erase {𝒬 : Finset (Finset V)} {K : Finset V} (hK : K ∈ 𝒬) (w : V) :
    mult (𝒬.erase K) w + (if w ∈ K then 1 else 0) = mult 𝒬 w := by
  rw [← mult_insert (notMem_erase K 𝒬), insert_erase hK]

theorem gain_erase {𝒬 : Finset (Finset V)} {K : Finset V} (hK : K ∈ 𝒬) :
    gain (𝒬.erase K) + (#K - 1) = gain 𝒬 := by
  rw [← gain_insert (notMem_erase K 𝒬), insert_erase hK]

theorem poda_uno {𝒬 : Finset (Finset V)} (h : IsPacking G 𝒬) {v : V} (hv : 0 < mult 𝒬 v) :
    ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧ (∀ L ∈ 𝒬', ∃ K ∈ 𝒬, L ⊆ K) ∧
      mult 𝒬' v + 1 = mult 𝒬 v ∧ (∀ w, mult 𝒬' w ≤ mult 𝒬 w) ∧ gain 𝒬' + 1 = gain 𝒬 ∧
      ∀ x y, x ≠ y → x ≠ v → y ≠ v → Used 𝒬 x y → Used 𝒬' x y := by
  obtain ⟨K, hK⟩ := card_pos.1 hv
  obtain ⟨hK, hvK⟩ := mem_filter.1 hK
  have h2 := h.two_le K hK
  have he : IsPacking G (𝒬.erase K) := h.subset (erase_subset _ _)
  have hm := mult_erase hK
  have hg := gain_erase hK
  have hv1 := hm v
  rw [ite_eq_left hvK] at hv1
  have hc := card_erase_of_mem hvK
  by_cases h3 : 3 ≤ #K
  · have hnu : ∀ x ∈ K.erase v, ∀ y ∈ K.erase v, x ≠ y → ¬ Used (𝒬.erase K) x y := by
      rintro x hx y hy hxy ⟨K', hK', hx', hy'⟩
      exact (mem_erase.1 hK').1 (h.eq_of_mem (mem_of_mem_erase hK') hK hxy hx' hy'
        (mem_of_mem_erase hx) (mem_of_mem_erase hy))
    have hn : K.erase v ∉ 𝒬.erase K := notMem_of_not_used (by omega) hnu
    refine ⟨insert (K.erase v) (𝒬.erase K), he.insert ?_ (by omega) hnu, ?_, ?_, ?_, ?_, ?_⟩
    · exact (h.clique K hK).subset (by exact_mod_cast erase_subset v K)
    · intro L hL
      rcases mem_insert.1 hL with rfl | hL
      · exact ⟨K, hK, erase_subset _ _⟩
      · exact ⟨L, mem_of_mem_erase hL, Subset.rfl⟩
    · rw [mult_insert hn, ite_eq_right (notMem_erase v K)]
      omega
    · intro w
      rw [mult_insert hn, ← hm w]
      by_cases hw : w ∈ K.erase v
      · rw [ite_eq_left hw, ite_eq_left (mem_of_mem_erase hw)]
      · rw [ite_eq_right hw]
        omega
    · rw [gain_insert hn]
      omega
    · rintro x y hxy hx hy ⟨K', hK', hx', hy'⟩
      by_cases e : K' = K
      · subst e
        exact ⟨_, mem_insert_self _ _, mem_erase.2 ⟨hx, hx'⟩, mem_erase.2 ⟨hy, hy'⟩⟩
      · exact ⟨K', mem_insert_of_mem (mem_erase.2 ⟨e, hK'⟩), hx', hy'⟩
  · refine ⟨𝒬.erase K, he, fun L hL => ⟨L, mem_of_mem_erase hL, Subset.rfl⟩, by omega, ?_,
      by omega, ?_⟩
    · intro w
      have := hm w
      omega
    · rintro x y hxy hx hy ⟨K', hK', hx', hy'⟩
      by_cases e : K' = K
      · subst e
        have h4 : #({x, y} : Finset V) ≤ #(K'.erase v) := by
          refine card_le_card ?_
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_erase.2 ⟨hx, hx'⟩
          · exact mem_erase.2 ⟨hy, hy'⟩
        rw [card_pair hxy] at h4
        omega
      · exact ⟨K', mem_erase.2 ⟨e, hK'⟩, hx', hy'⟩

theorem poda (τ : V → ℕ) (m : ℕ) : ∀ 𝒬 : Finset (Finset V), IsPacking G 𝒬 →
    ∑ v, (mult 𝒬 v - τ v) ≤ m →
    ∃ 𝒬' : Finset (Finset V), IsPacking G 𝒬' ∧ (∀ L ∈ 𝒬', ∃ K ∈ 𝒬, L ⊆ K) ∧
      (∀ v, mult 𝒬' v ≤ τ v) ∧ gain 𝒬 ≤ gain 𝒬' + m ∧
      ∀ x y, x ≠ y → mult 𝒬 x ≤ τ x → mult 𝒬 y ≤ τ y → Used 𝒬 x y → Used 𝒬' x y := by
  induction m with
  | zero =>
    intro 𝒬 h hm
    refine ⟨𝒬, h, fun L hL => ⟨L, hL, Subset.rfl⟩, fun v => ?_, by omega, fun x y _ _ _ h => h⟩
    have h1 := single_le_sum (f := fun v => mult 𝒬 v - τ v) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  | succ m ih =>
    intro 𝒬 h hm
    by_cases hall : ∀ v, mult 𝒬 v ≤ τ v
    · exact ⟨𝒬, h, fun L hL => ⟨L, hL, Subset.rfl⟩, hall, by omega, fun x y _ _ _ h => h⟩
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    obtain ⟨𝒬₁, p1, p2, p3, p4, p5, p6⟩ := poda_uno h (v := v) (by omega)
    have hlt : ∑ w, (mult 𝒬₁ w - τ w) < ∑ w, (mult 𝒬 w - τ w) := by
      refine sum_lt_sum (fun w _ => ?_) ⟨v, mem_univ v, by omega⟩
      have := p4 w
      omega
    obtain ⟨𝒬₂, q1, q2, q3, q4, q5⟩ := ih 𝒬₁ p1 (by omega)
    refine ⟨𝒬₂, q1, ?_, q3, by omega, ?_⟩
    · intro L hL
      obtain ⟨K, hK, hLK⟩ := q2 L hL
      obtain ⟨K', hK', hKK'⟩ := p2 K hK
      exact ⟨K', hK', hLK.trans hKK'⟩
    · intro x y hxy hx hy hu
      refine q5 x y hxy ((p4 x).trans hx) ((p4 y).trans hy) (p6 x y hxy ?_ ?_ hu)
      · rintro rfl; omega
      · rintro rfl; omega

theorem cruce [DecidableRel G.Adj] {X Y : Finset V} (hd : Disjoint X Y) (N : V → Finset V)
    (hN : ∀ v ∈ X, N v ⊆ Y) (hA : ∀ v ∈ X, ∀ w ∈ N v, G.Adj v w) :
    ∃ 𝒞 : Finset (Finset V), IsPacking G 𝒞 ∧ (∀ p ∈ 𝒞, #p = 2 ∧ p ⊆ X ∪ Y) ∧
      gain 𝒞 = ∑ v ∈ X, #(N v) ∧ (∀ v ∈ X, mult 𝒞 v ≤ #(N v)) ∧
      (∀ w ∈ Y, mult 𝒞 w ≤ dg G X w) ∧
      ∀ x y, x ≠ y → Used 𝒞 x y → (x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X) := by
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy e => disjoint_left.1 hd hx (e ▸ hy)
  have huniq : ∀ v ∈ X, ∀ w ∈ Y, ∀ v' ∈ X, ∀ w' ∈ Y, ({v, w} : Finset V) = {v', w'} →
      v = v' ∧ w = w' := by
    intro v hv w hw v' hv' w' hw' e
    have h1 : v ∈ ({v', w'} : Finset V) := by rw [← e]; simp
    have h2 : w ∈ ({v', w'} : Finset V) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    refine ⟨h1.resolve_right (hXY v hv w' hw'), h2.resolve_left (hXY v' hv' w hw).symm⟩
  set 𝒞 := X.biUnion fun v => (N v).image fun w => ({v, w} : Finset V) with h𝒞
  have hmem : ∀ p, p ∈ 𝒞 ↔ ∃ v ∈ X, ∃ w ∈ N v, {v, w} = p := by
    intro p
    simp only [h𝒞, mem_biUnion, mem_image]
  have hsub : 𝒞 ⊆ pairs G univ := by
    intro p hp
    obtain ⟨v, hv, w, hw, rfl⟩ := (hmem p).1 hp
    exact pair_mem_pairs.2 ⟨mem_univ _, mem_univ _, hA v hv w hw⟩
  have h2 : ∀ p ∈ 𝒞, #p = 2 := fun p hp => (mem_pairs.1 (hsub hp)).2.1
  refine ⟨𝒞, (isPacking_pairs univ).subset hsub, fun p hp => ⟨h2 p hp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, w, hw, rfl⟩ := (hmem p).1 hp
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_union_left _ hv
    · exact mem_union_right _ (hN v hv hw)
  · have g2 : gain 𝒞 = #𝒞 := by
      unfold gain
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun K hK => by rw [h2 K hK]
    rw [g2, h𝒞, card_biUnion]
    · refine sum_congr rfl fun v hv => card_image_of_injOn ?_
      intro w hw w' hw' e
      exact (huniq v hv w (hN v hv hw) v hv w' (hN v hv hw') e).2
    · intro v hv v' hv' hne
      change Disjoint ((N v).image fun w => ({v, w} : Finset V))
        ((N v').image fun w => ({v', w} : Finset V))
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
      obtain ⟨w', hw', e⟩ := mem_image.1 hp'
      exact hne (huniq v hv w (hN v hv hw) v' hv' w' (hN v' hv' hw') e.symm).1
  · intro v hv
    have h1 : ({p ∈ 𝒞 | v ∈ p} : Finset (Finset V)) ⊆ (N v).image fun w => ({v, w} : Finset V) := by
      intro p hp
      obtain ⟨hp, hvp⟩ := mem_filter.1 hp
      obtain ⟨v', hv', w, hw, rfl⟩ := (hmem p).1 hp
      simp only [mem_insert, mem_singleton] at hvp
      rcases hvp with rfl | rfl
      · exact mem_image.2 ⟨w, hw, rfl⟩
      · exact absurd rfl (hXY v hv v (hN v' hv' hw))
    exact (card_le_card h1).trans card_image_le
  · intro w hw
    have h1 : ({p ∈ 𝒞 | w ∈ p} : Finset (Finset V)) ⊆
        ({v ∈ X | G.Adj w v} : Finset V).image fun v => ({v, w} : Finset V) := by
      intro p hp
      obtain ⟨hp, hwp⟩ := mem_filter.1 hp
      obtain ⟨v, hv, w', hw', rfl⟩ := (hmem p).1 hp
      simp only [mem_insert, mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact absurd rfl (hXY w hv w hw)
      · exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, (hA v hv w hw').symm⟩, rfl⟩
    exact (card_le_card h1).trans card_image_le
  · rintro x y hxy ⟨p, hp, hx, hy⟩
    obtain ⟨v, hv, w, hw, rfl⟩ := (hmem p).1 hp
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨hv, hN _ hv hw⟩
    · exact Or.inr ⟨hN _ hv hw, hv⟩
    · exact absurd rfl hxy

end Erdos1017.Cinco

end

section

open Finset

namespace Erdos1017.Cinco

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem mult_fuera {𝒬 : Finset (Finset V)} {X : Finset V} (h : ∀ K ∈ 𝒬, K ⊆ X) {v : V}
    (hv : v ∉ X) : mult 𝒬 v = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun K hK hvK => hv (h K hK hvK)

theorem familia [DecidableRel G.Adj] {X Y : Finset V} (hd : Disjoint X Y) (c : V → ℕ)
    {𝒥 : Finset (Finset V)} (h𝒥 : IsPacking G 𝒥) (hsub : ∀ J ∈ 𝒥, J ⊆ X) (h4 : ∀ J ∈ 𝒥, #J ≤ 4)
    (hX : ∀ v ∈ X, mult 𝒥 v ≤ c v - dg G Y v) (hY : ∀ v ∈ Y, dg G (X ∪ Y) v ≤ c v) :
    ∃ 𝒬 : Finset (Finset V), IsPacking G 𝒬 ∧ (∀ K ∈ 𝒬, K ⊆ X ∪ Y ∧ #K ≤ 4) ∧
      (∀ v ∈ X ∪ Y, mult 𝒬 v ≤ c v) ∧ (∀ v ∈ Y, mult 𝒬 v ≤ dg G (X ∪ Y) v) ∧
      gain 𝒬 + ∑ v ∈ X, (c v - dg G Y v) = gain 𝒥 + ∑ v ∈ X, c v + #(pairs G Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, G.Adj x y → Used 𝒬 x y := by
  have hXY : ∀ {x}, x ∈ X → x ∉ Y := fun hx hy => disjoint_left.1 hd hx hy
  choose N hN1 hN2 using fun v => exists_subset_card_eq (s := {w ∈ Y | G.Adj v w})
    (n := min (c v) (dg G Y v)) (min_le_right _ _)
  obtain ⟨𝒞, c1, c2, c3, c4, c5, c6⟩ := cruce (G := G) hd N
    (fun v _ w hw => (mem_filter.1 (hN1 v hw)).1) (fun v _ w hw => (mem_filter.1 (hN1 v hw)).2)
  obtain ⟨u1, d1⟩ := h𝒥.union c1 (by
    rintro x y hxy ⟨J, hJ, hx, hy⟩ hu
    rcases c6 x y hxy hu with h | h
    · exact hXY (hsub J hJ hy) h.2
    · exact hXY (hsub J hJ hx) h.1)
  obtain ⟨u2, d2⟩ := u1.union (isPacking_pairs (G := G) Y) (by
    intro x y hxy hu hu'
    obtain ⟨hx, hy, -⟩ := (used_pairs hxy).1 hu'
    rcases used_union.1 hu with ⟨J, hJ, hxJ, -⟩ | hu
    · exact hXY (hsub J hJ hxJ) hx
    · rcases c6 x y hxy hu with h | h
      · exact hXY h.1 hx
      · exact hXY h.2 hy)
  have mY : ∀ v ∈ Y, mult ((𝒥 ∪ 𝒞) ∪ pairs G Y) v ≤ dg G (X ∪ Y) v := by
    intro v hv
    rw [mult_union d2, mult_union d1, mult_fuera hsub fun h => hXY h hv, mult_pairs hv, Estructura.dg_union hd]
    have := c5 v hv
    omega
  refine ⟨(𝒥 ∪ 𝒞) ∪ pairs G Y, u2, ?_, ?_, mY, ?_, ?_⟩
  · intro K hK
    rcases mem_union.1 hK with hK | hK
    · rcases mem_union.1 hK with hK | hK
      · exact ⟨(hsub K hK).trans subset_union_left, h4 K hK⟩
      · exact ⟨(c2 K hK).2, (c2 K hK).1.le.trans (by norm_num)⟩
    · have := mem_pairs.1 hK
      exact ⟨this.1.trans subset_union_right, this.2.1.le.trans (by norm_num)⟩
  · intro v hv
    rcases mem_union.1 hv with hv | hv
    · rw [mult_union d2, mult_union d1, mult_pairs_of_notMem (hXY hv)]
      have h1 := hX v hv
      have h2 := c4 v hv
      rw [hN2 v] at h2
      omega
    · exact (mY v hv).trans (hY v hv)
  · have g1 : gain (pairs G Y) = #(pairs G Y) := by
      unfold gain
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun K hK => by rw [(mem_pairs.1 hK).2.1]
    have g2 : ∑ v ∈ X, #(N v) + ∑ v ∈ X, (c v - dg G Y v) = ∑ v ∈ X, c v := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [hN2 v]
      omega
    rw [gain_union d2, gain_union d1, c3, g1]
    omega
  · intro x hx y hy hxy
    exact used_union.2 (Or.inr ((used_pairs hxy.ne).2 ⟨hx, hy, hxy⟩))

theorem U_union [DecidableRel G.Adj] (A B S : Finset V) :
    U0 G A B S ∪ U1 G A B S = Sp G A B S := by
  ext v
  simp only [U0, U1, mem_union, mem_filter, ← and_or_left]
  exact and_iff_left (lt_or_ge _ _)

theorem U_disj [DecidableRel G.Adj] (A B S : Finset V) :
    Disjoint (U0 G A B S) (U1 G A B S) := by
  rw [disjoint_left]
  intro v h0 h1
  exact absurd (mem_filter.1 h1).2 (not_le.2 (mem_filter.1 h0).2)

theorem recorte [DecidableRel G.Adj] {A B S : Finset V} (hS : Setup G A B S)
    {𝒥 : Finset (Finset V)} (h𝒥 : IsPacking G 𝒥) (hsub : ∀ J ∈ 𝒥, J ⊆ U0 G A B S)
    (h4 : ∀ J ∈ 𝒥, #J ≤ 4)
    (hmult : ∀ v ∈ U0 G A B S, mult 𝒥 v ≤ (#A - #B) + ndg G B v - dg G (U1 G A B S) v) :
    ∃ 𝒬 : Finset (Finset V), IsPacking G 𝒬 ∧ (∀ K ∈ 𝒬, K ⊆ Sp G A B S) ∧ (∀ K ∈ 𝒬, #K ≤ 4) ∧
      (∀ v ∈ Sp G A B S, mult 𝒬 v + ndg G A v ≤ (#A - #B) + ndg G B v) ∧
      (∀ v ∈ Sp G A B S, ∀ w ∈ Sp G A B S, G.Adj v w →
        Fintype.card V ≤ 300 * ndg G B v → Fintype.card V ≤ 300 * ndg G B w → Used 𝒬 v w) ∧
      gain 𝒥 + ∑ v ∈ U0 G A B S, ((#A - #B) + ndg G B v) + #(pairs G (U1 G A B S)) ≤
        gain 𝒬 + ∑ v ∈ Sp G A B S, ndg G A v
          + ∑ v ∈ U0 G A B S, ((#A - #B) + ndg G B v - dg G (U1 G A B S) v) := by
  obtain ⟨𝒬, q1, q2, q3, q4, q5, q6⟩ := familia (U_disj A B S) (fun v => (#A - #B) + ndg G B v)
    h𝒥 hsub h4 hmult (fun v hv => by rw [U_union]; exact (mem_filter.1 hv).2)
  rw [U_union] at q2 q3 q4
  have hexc : ∑ v, (mult 𝒬 v - ((#A - #B) + ndg G B v - ndg G A v)) ≤
      ∑ v ∈ Sp G A B S, ndg G A v := by
    rw [← sum_subset (subset_univ (Sp G A B S))]
    · refine sum_le_sum fun v hv => ?_
      have h1 := q3 v hv
      omega
    · intro v _ hv
      rw [mult_fuera (fun K hK => (q2 K hK).1) hv, Nat.zero_sub]
  obtain ⟨𝒬', r1, r2, r3, r4, r5⟩ := poda (fun v => (#A - #B) + ndg G B v - ndg G A v) _ 𝒬 q1 hexc
  refine ⟨𝒬', r1, ?_, ?_, ?_, ?_, by omega⟩
  · intro L hL
    obtain ⟨K, hK, hLK⟩ := r2 L hL
    exact hLK.trans (q2 K hK).1
  · intro L hL
    obtain ⟨K, hK, hLK⟩ := r2 L hL
    exact (card_le_card hLK).trans (q2 K hK).2
  · intro v hv
    have h1 := r3 v
    have h2 := (mem_filter.1 hv).2.2
    omega
  · have hs := hS.small
    have key : ∀ v ∈ Sp G A B S, Fintype.card V ≤ 300 * ndg G B v →
        v ∈ U1 G A B S ∧ mult 𝒬 v ≤ (#A - #B) + ndg G B v - ndg G A v := by
      intro v hv hr
      have h1 : dg G (Sp G A B S) v ≤ #S :=
        (card_filter_le _ _).trans (card_le_card (filter_subset _ _))
      have hU : v ∈ U1 G A B S := mem_filter.2 ⟨hv, by omega⟩
      have h2 := q4 v hU
      have h3 : ndg G A v < 12 * sg A B S := by
        by_contra hge
        have h5 := (mem_filter.1 hv).2.1
        refine h5 (mem_filter.2 ⟨(mem_filter.1 hv).1, not_lt.1 hge, ?_⟩)
        unfold sg
        omega
      unfold sg at h3
      exact ⟨hU, by omega⟩
    intro v hv w hw hvw hrv hrw
    obtain ⟨a1, a2⟩ := key v hv hrv
    obtain ⟨b1, b2⟩ := key w hw hrw
    exact r5 v w hvw.ne a2 b2 (q6 v a1 w b1 hvw)

end Erdos1017.Cinco

end

section

open Finset

namespace Erdos1017

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem five (G : SimpleGraph V) [DecidableRel G.Adj] {A B S : Finset V}
    (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) {𝒥 : Finset (Finset V)}
    (h𝒥 : IsPacking G 𝒥) (hsub : ∀ J ∈ 𝒥, J ⊆ U0 G A B S) (h4 : ∀ J ∈ 𝒥, #J ≤ 4)
    (hmult : ∀ v ∈ U0 G A B S, mult 𝒥 v ≤ (#A - #B) + ndg G B v - dg G (U1 G A B S) v) :
    (cp G : ℤ) + ∑ x ∈ A, (ndg G B x : ℤ) + #(pairs G A) + #(pairs G B) + gain 𝒥
        + #(pairs G (U1 G A B S)) ≤
      #A * #B + ∑ v ∈ U0 G A B S, (((#A - #B) + ndg G B v - dg G (U1 G A B S) v : ℕ) : ℤ)
        + ∑ v ∈ U1 G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v)
        + ∑ v ∈ Sm G A B S, ((ndg G A v : ℤ) - ndg G B v - (#A - #B : ℕ))
        + ∑ v ∈ Tb G A B S,
          ((ndg G A v : ℤ) + ndg G B v - min (ndg G A v) (ndg G B v) + sg A B S) := by
  obtain ⟨𝒬, q1, q2, q3, q4, q5, q6⟩ := Cinco.recorte hS h𝒥 hsub h4 hmult
  have h1 := packing_bound G hS hn q1 q2 q3 q4 q5
  have h2 : ∑ v ∈ Sp G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v - ndg G A v) =
      ∑ v ∈ U0 G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v)
        + ∑ v ∈ U1 G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v)
        - ∑ v ∈ Sp G A B S, (ndg G A v : ℤ) := by
    rw [sum_sub_distrib, ← sum_union (Cinco.U_disj A B S), Cinco.U_union]
  have h3 : (gain 𝒥 : ℤ) + ∑ v ∈ U0 G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v)
      + #(pairs G (U1 G A B S)) ≤ gain 𝒬 + ∑ v ∈ Sp G A B S, (ndg G A v : ℤ)
        + ∑ v ∈ U0 G A B S, (((#A - #B) + ndg G B v - dg G (U1 G A B S) v : ℕ) : ℤ) := by
    exact_mod_cast q6
  rw [h2] at h1
  linarith

end Erdos1017

end

section

open Finset

namespace Erdos1017.Cierre

theorem exists_parity (n u : ℕ) (hu : 100 * u ≤ n) (hn : 1000 ≤ n) :
    ∃ D : ℕ, Admissible n u D ∧ |(D : ℝ) - 2 * u / 3| ≤ 1 := by
  have h : ∃ D : ℕ, D % 2 = (n - u) % 2 ∧ 2 * u ≤ 3 * D + 3 ∧ 3 * D ≤ 2 * u + 3 := by
    by_cases h : (2 * u / 3) % 2 = (n - u) % 2
    · exact ⟨2 * u / 3, h, by omega, by omega⟩
    · exact ⟨2 * u / 3 + 1, by omega, by omega, by omega⟩
  obtain ⟨D, h1, h2, h3⟩ := h
  refine ⟨D, ⟨hu, by omega, h1⟩, ?_⟩
  have h2' : (2 * u : ℝ) ≤ 3 * D + 3 := by exact_mod_cast h2
  have h3' : (3 * D : ℝ) ≤ 2 * u + 3 := by exact_mod_cast h3
  rw [abs_le]
  constructor <;> linarith

theorem W_far {n k u : ℕ} {Q ε γ : ℝ} (hn : 1000 ≤ n) (hk : (n : ℝ) ^ 2 / 4 ≤ k) (hQ : 0 ≤ Q)
    (hγ : γ ≤ ε / 4) (hγ1 : γ ≤ 1 / 1000) (hu : (u : ℝ) ≤ γ * n)
    (h : (n : ℝ) ^ 2 / 4 + n * u / 2 - (u : ℝ) ^ 2 / 4 - u / 2 ≤ k + 4 * (u : ℝ) ^ 2 + 2 * Q) :
    (n : ℝ) ^ 2 / 2 - k + (u : ℝ) ^ 2 / 18 - ε * (u : ℝ) ^ 2 / 2 - Q / 2 - u - 1 ≤ W n k := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hγ0 : 0 ≤ γ := by
    by_contra hc
    linarith [mul_neg_of_neg_of_pos (not_le.1 hc) (by linarith : (0 : ℝ) < n)]
  set z : ℝ := (4 * (u : ℝ) ^ 2 + 2 * Q) / (4 / 10 * n) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzn : 4 / 10 * n * z = 4 * (u : ℝ) ^ 2 + 2 * Q := by
    rw [hz]; field_simp
  have huz : (u : ℝ) * z ≤ γ * (10 * (u : ℝ) ^ 2 + 5 * Q) := by
    have h1 : (u : ℝ) * z ≤ γ * n * z := mul_le_mul_of_nonneg_right hu hz0
    linear_combination h1 + 5 / 2 * γ * hzn
  have hkey : (u : ℝ) * (z + 1) / 9 ≤ u / 9 + ε * (u : ℝ) ^ 2 / 2 + Q / 2 := by
    have h1 : γ * (u : ℝ) ^ 2 ≤ ε / 4 * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ (sq_nonneg _)
    have h2 : γ * Q ≤ 1 / 1000 * Q := mul_le_mul_of_nonneg_right hγ1 hQ
    have h3 : 0 ≤ γ * (u : ℝ) ^ 2 := by positivity
    linarith
  have hi1 : z ≤ ⌈z⌉₊ := Nat.le_ceil z
  have hi2 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one hz0
  by_cases hiu : ⌈z⌉₊ ≤ u
  · obtain ⟨u', hu'⟩ : ∃ u', u = u' + ⌈z⌉₊ := ⟨u - ⌈z⌉₊, by omega⟩
    have hR : (u : ℝ) = u' + (⌈z⌉₊ : ℝ) := by exact_mod_cast hu'
    have hun : 100 * u' ≤ n := by
      have : (100 * u' : ℝ) ≤ n := by
        have : (0 : ℝ) ≤ (⌈z⌉₊ : ℝ) := Nat.cast_nonneg _
        linarith [mul_le_mul_of_nonneg_right hγ1 (by linarith : (0 : ℝ) ≤ n)]
      exact_mod_cast this
    obtain ⟨D, hD, hD1⟩ := exists_parity n u' hun hn
    refine le_trans ?_ (le_W (k := k) hD)
    set i : ℝ := (⌈z⌉₊ : ℝ) with hi
    have hi0 : 0 ≤ i := Nat.cast_nonneg _
    have hu'0 : (0 : ℝ) ≤ u' := Nat.cast_nonneg _
    have h4 : (4 / 10 * n) * i ≤ (n / 2 - (2 * u - i) / 4 - 1 / 2) * i := by
      apply mul_le_mul_of_nonneg_right _ hi0
      linarith [mul_le_mul_of_nonneg_right hγ1 (by linarith : (0 : ℝ) ≤ n)]
    have h5 : (4 / 10 * n) * z ≤ (4 / 10 * n) * i := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h6 : e n u' D - k ≤ 0 := by
      unfold e
      have : (u' : ℝ) = u - i := by linarith
      rw [this]
      linarith [sq_nonneg (D : ℝ)]
    rw [max_eq_right h6]
    have h7 : ((D : ℝ) - 2 * u' / 3) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      have := abs_nonneg ((D : ℝ) - 2 * u' / 3)
      nlinarith
    have h8 : (u : ℝ) * i ≤ u * (z + 1) := mul_le_mul_of_nonneg_left hi2.le hu0
    unfold j
    have h9 : (u' : ℝ) = u - i := by linarith
    rw [h9] at h7 ⊢
    linarith [sq_nonneg i]
  · refine le_trans ?_ (W_ge (by omega) hk)
    have h1 : (u : ℝ) < (⌈z⌉₊ : ℝ) := by exact_mod_cast not_le.1 hiu
    have h2 : (u : ℝ) * u ≤ u * (z + 1) := mul_le_mul_of_nonneg_left (by linarith) hu0
    linarith [sq_nonneg (u : ℝ)]

theorem num_end {N cp Q u ε C₂ w : ℝ} (hε : 0 < ε)
    (h1 : cp ≤ N + u ^ 2 / 18 - ε * u ^ 2 + C₂ * u - 11 / 12 * Q) (hQ : 0 ≤ Q)
    (h2 : N + u ^ 2 / 18 - ε * u ^ 2 / 2 - Q / 2 - u - 1 ≤ w) :
    cp ≤ w + (1 + (C₂ + 1) ^ 2 / (2 * ε)) := by
  have h3 : (C₂ + 1) * u - ε * u ^ 2 / 2 ≤ (C₂ + 1) ^ 2 / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (ε * u - (C₂ + 1))]
  linarith

end Erdos1017.Cierre

end

section

open Finset

namespace Erdos1017.Cierre

theorem num_five {n k a b u s₁ s₂ t D s σ : ℝ} {cp M I P0 R0 P1 R1 P2 R2 Pt Rt Gt e1 eS sd g : ℝ}
    (hs : s = u + s₁ + s₂ + t) (hn : n = a + b + s) (hD : a = b + D)
    (hs2 : 0 ≤ s₂) (ht : 0 ≤ t)
    (hk : k + M + (P0 + R0 + (P1 + R1) + (P2 + R2) + (Pt + Rt)) = a * b + I + s * (a + b) + eS)
    (h5 : cp + M + I + g + e1 ≤ a * b + sd + (D * s₁ + R1) + (P2 - R2 - D * s₂)
      + (Pt + Rt - Gt + σ * t))
    (hM : 0 ≤ M) (hP1 : 0 ≤ P1) (hR2 : 0 ≤ R2) (hG : 12 * (σ * t) ≤ Gt) :
    cp ≤ n ^ 2 / 2 - k + (sd - g) - (D - s₁) ^ 2 / 2 - u / 2
      - (P0 + R0 + (s * (s - 1) / 2 - eS) - (s₁ * (s₁ - 1) / 2 - e1)) - s₂ * D
      - 11 / 12 * (M + P1 + R2 + Gt) := by
  subst hs hn hD
  linarith

theorem num_six {n k a b u s₁ s₂ tA tB s : ℝ} {M I P0 R0 P1 R1 P2 R2 Pt Rt Gt e1 eS : ℝ}
    (hs : s = u + s₁ + s₂ + (tA + tB)) (hn : n = a + b + s)
    (hs1 : 0 ≤ s₁) (hs2 : s₂ = 0 ∨ 1 ≤ s₂) (htA : tA = 0 ∨ 1 ≤ tA) (htB : tB = 0 ∨ 1 ≤ tB)
    (hk : k + M + (P0 + R0 + (P1 + R1) + (P2 + R2) + (Pt + Rt)) = a * b + I + s * (a + b) + eS)
    (hI : 0 ≤ I) (he1 : 0 ≤ e1) (hR1 : R1 ≤ b * s₁) (hP2 : P2 ≤ a * s₂)
    (hT : Pt + Rt ≤ Gt + b * tB + a * tA) :
    e n u ((a + s₂ + tA) - (b + s₁ + tB)) ≤
      k + (P0 + R0 + (s * (s - 1) / 2 - eS) - (s₁ * (s₁ - 1) / 2 - e1)) + (M + P1 + R2 + Gt) := by
  have h1 : 0 ≤ (s₂ + tA) * (s₂ + tA - 1) := by
    rcases hs2 with h | h <;> rcases htA with h' | h' <;> (try subst h) <;> (try subst h') <;>
      nlinarith
  have h2 : 0 ≤ tB * (tB - 1) := by
    rcases htB with h | h
    · rw [h]; simp
    · nlinarith
  have h3 : 0 ≤ s₁ * tB := by
    rcases htB with h | h
    · rw [h]; simp
    · nlinarith
  subst hs hn
  unfold e
  linarith

theorem num_easy {N cp sd D0 D u s₂ Q0 Q1 sr C : ℝ}
    (h5 : cp ≤ N + (sd - 0) - D0 ^ 2 / 2 - u / 2 - Q0 - s₂ * D - 11 / 12 * Q1)
    (hQ1 : 0 ≤ Q1) (hR : sr ≤ Q0) (hu : 0 ≤ u) (hs2 : 0 ≤ s₂) (hD : 0 ≤ D) (hD0 : D0 ≤ D)
    (hC : 0 ≤ C)
    (h : (D0 ≤ 0 ∧ sd ≤ sr) ∨ (0 ≤ D0 ∧ sd ≤ u * D0 + sr ∧ (u ≤ s₂ ∨ u * D0 ≤ C))) :
    cp ≤ N + C := by
  have h1 : 0 ≤ s₂ * D := mul_nonneg hs2 hD
  rcases h with ⟨h0, h⟩ | ⟨h0, h, h' | h'⟩
  · linarith [sq_nonneg D0]
  · linarith [sq_nonneg D0, mul_le_mul h' hD0 h0 hs2]
  · linarith [sq_nonneg D0]

theorem num_near {n k cp sd g D0 D u s₂ t t' σ Q0 Q1 sr e0 : ℝ}
    (h5 : cp ≤ n ^ 2 / 2 - k + (sd - g) - D0 ^ 2 / 2 - u / 2 - Q0 - s₂ * D - 11 / 12 * Q1)
    (h6 : e n u (D0 + s₂ + t') ≤ k + Q0 + Q1)
    (hg : 2 * sd + 2 * e0 ≤ 6 * g + 4) (hδ : sd = u * D0 + sr)
    (hρ : 0 ≤ sr) (he0 : e0 ≤ u * (u - 1) / 2)
    (hR : sr + (u * (u - 1) / 2 - e0) ≤ Q0) (hQ1 : 12 * (σ * t) ≤ Q1)
    (hu : 0 ≤ u) (hs2 : 0 ≤ s₂) (hs2u : s₂ ≤ u) (ht : 0 ≤ t) (ht' : |t'| ≤ t) (hσ : u + s₂ + t ≤ σ)
    (hD0 : D0 ≤ D) (h1 : 0 ≤ D0) (h2 : D0 ≤ u) :
    cp ≤ n ^ 2 / 2 - k + (j u (D0 + s₂ + t') - max (e n u (D0 + s₂ + t') - k) 0 / 3) + 1 := by
  have a0 : 0 ≤ σ * t := by nlinarith
  have a1 : max (e n u (D0 + s₂ + t') - k) 0 ≤ Q0 + Q1 := by
    apply max_le <;> linarith
  have a2 : -t ≤ t' ∧ t' ≤ t := abs_le.1 ht'
  have a3 : t' ^ 2 ≤ t ^ 2 := by nlinarith
  have a4 : t' * (D0 - 2 * u / 3) ≤ t * (2 * u / 3) := by
    have : |t' * (D0 - 2 * u / 3)| ≤ t * (2 * u / 3) := by
      rw [abs_mul]
      apply mul_le_mul ht' _ (abs_nonneg _) ht
      rw [abs_le]; constructor <;> linarith
    exact (le_abs_self _).trans this
  have a5 : s₂ * t' ≤ s₂ * t := mul_le_mul_of_nonneg_left a2.2 hs2
  have a6 : s₂ * D0 ≤ s₂ * D := mul_le_mul_of_nonneg_left hD0 hs2
  have a7 : s₂ * s₂ ≤ s₂ * u := mul_le_mul_of_nonneg_left hs2u hs2
  have a8 : t * (u + s₂ + t) ≤ t * σ := mul_le_mul_of_nonneg_left hσ ht
  unfold j
  linarith [mul_nonneg hs2 hu, mul_nonneg ht hu, sq_nonneg t]

theorem num_far {n k cp sd g D0 D u s₂ t t' σ Q0 Q1 sr e0 ε₁ C₂ : ℝ}
    (h5 : cp ≤ n ^ 2 / 2 - k + (sd - g) - D0 ^ 2 / 2 - u / 2 - Q0 - s₂ * D - 11 / 12 * Q1)
    (h6 : e n u (D0 + s₂ + t') ≤ k + Q0 + Q1)
    (hg : u * D0 - g ≤ D0 ^ 2 / 2 + u ^ 2 / 18 - ε₁ * u ^ 2 + (u * (u - 1) / 2 - e0) + C₂ * u)
    (hδ : sd = u * D0 + sr) (hρu : sr ≤ u * u) (he00 : 0 ≤ e0)
    (hR : sr + (u * (u - 1) / 2 - e0) ≤ Q0) (hQ1 : 12 * (σ * t) ≤ Q1)
    (hu : 0 ≤ u) (hs2 : 0 ≤ s₂) (hs2u : s₂ ≤ u) (ht : 0 ≤ t) (ht' : |t'| ≤ t) (hσ : u + s₂ + t ≤ σ)
    (hD : 0 ≤ D) (h1 : 0 ≤ D0) (h2 : D0 ≤ u) :
    ∃ Q : ℝ, 0 ≤ Q ∧
      cp ≤ n ^ 2 / 2 - k + u ^ 2 / 18 - ε₁ * u ^ 2 + C₂ * u - 11 / 12 * Q ∧
      n ^ 2 / 4 + n * u / 2 - u ^ 2 / 4 - u / 2 ≤ k + 4 * u ^ 2 + 2 * Q := by
  have a0 : 0 ≤ σ * t := by nlinarith
  have a2 : -t ≤ t' ∧ t' ≤ t := abs_le.1 ht'
  have a8 : t * (u + s₂ + t) ≤ t * σ := mul_le_mul_of_nonneg_left hσ ht
  have a9 : 0 ≤ s₂ * D := mul_nonneg hs2 hD
  have a10 : 0 ≤ t * u := mul_nonneg ht hu
  have a11 : 0 ≤ t * s₂ := mul_nonneg ht hs2
  have b1 : (D0 + s₂ + t') ^ 2 ≤ (2 * u + t) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine ⟨Q0 - (sr + (u * (u - 1) / 2 - e0)) + Q1, by linarith, by linarith, ?_⟩
  unfold e at h6
  linarith [sq_nonneg (2 * u - t)]

end Erdos1017.Cierre

end

section

open Finset

namespace Erdos1017.Cierre

open Erdos1017.Estructura

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_pairs_union {X Y : Finset V} (hd : Disjoint X Y) :
    #(pairs G (X ∪ Y)) = #(pairs G X) + #(pairs G Y) + ∑ x ∈ X, dg G Y x := by
  have h1 := two_mul_card_pairs (G := G) (X ∪ Y)
  have h2 := two_mul_card_pairs (G := G) X
  have h3 := two_mul_card_pairs (G := G) Y
  have h4 := sum_dg_comm (G := G) X Y
  rw [sum_union hd] at h1
  simp only [dg_union hd, sum_add_distrib] at h1
  omega

theorem card_pairs_le (X : Finset V) : (#(pairs G X) : ℝ) ≤ #X * (#X - 1) / 2 := by
  rw [← Nat.cast_choose_two]
  exact_mod_cast (card_filter_le _ _).trans (card_powersetCard 2 X).le

theorem sum_dg_le (X Y : Finset V) : ∑ x ∈ X, dg G Y x ≤ #X * #Y := by
  have := sum_dg_add_sum_ndg (G := G) X Y
  omega

theorem sum_ndg_le (X Y : Finset V) : ∑ x ∈ X, ndg G Y x ≤ #X * #Y := by
  have := sum_dg_add_sum_ndg (G := G) X Y
  omega

theorem split_card {A B S : Finset V} (hS : Setup G A B S) :
    #A + #B + #S = Fintype.card V := by
  have h := hS.cover
  have h1 : Disjoint (A ∪ B) S := disjoint_union_left.2 ⟨hS.disjAS, hS.disjBS⟩
  rw [← card_univ, ← h, card_union_of_disjoint h1, card_union_of_disjoint hS.disjAB]

section Partes

variable (G) (A B S : Finset V)

theorem U_union : U0 G A B S ∪ U1 G A B S = Sp G A B S := by
  ext v
  simp only [U0, U1, mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases lt_or_ge ((#A - #B) + ndg G B v) (dg G (Sp G A B S) v) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

theorem U_disj : Disjoint (U0 G A B S) (U1 G A B S) := by
  rw [disjoint_left]
  intro v h h'
  have h1 := (mem_filter.1 h).2
  have h2 := (mem_filter.1 h').2
  omega

theorem mt_disj : Disjoint (Sm G A B S) (Tb G A B S) := by
  rw [disjoint_left]
  intro v h h'
  exact (mem_filter.1 h).2.1 h'

theorem S_union : Sp G A B S ∪ (Sm G A B S ∪ Tb G A B S) = S := by
  ext v
  simp only [Sp, Sm, mem_union, mem_filter]
  constructor
  · rintro (h | h | h)
    · exact h.1
    · exact h.1
    · exact (mem_filter.1 h).1
  · intro h
    by_cases h1 : v ∈ Tb G A B S
    · exact Or.inr (Or.inr h1)
    rcases lt_or_ge ((#A - #B) + ndg G B v) (ndg G A v) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h1, h'⟩)
    · exact Or.inl ⟨h, h1, h'⟩

theorem S_disj : Disjoint (Sp G A B S) (Sm G A B S ∪ Tb G A B S) := by
  rw [disjoint_union_right]
  constructor <;> rw [disjoint_left] <;> intro v h h'
  · have h1 := (mem_filter.1 h).2.2
    have h2 := (mem_filter.1 h').2.2
    omega
  · exact (mem_filter.1 h).2.1 h'

theorem sum_S {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ v ∈ S, f v = ∑ v ∈ U0 G A B S, f v + ∑ v ∈ U1 G A B S, f v
      + (∑ v ∈ Sm G A B S, f v + ∑ v ∈ Tb G A B S, f v) := by
  conv_lhs => rw [← S_union G A B S]
  rw [sum_union (S_disj G A B S), sum_union (mt_disj G A B S), ← U_union,
    sum_union (U_disj G A B S)]

theorem card_S : #S = #(U0 G A B S) + #(U1 G A B S) + (#(Sm G A B S) + #(Tb G A B S)) := by
  simpa only [card_eq_sum_ones] using sum_S G A B S (fun _ => 1)

theorem pairs_S : (#(pairs G S) : ℝ) ≤ #(pairs G (U0 G A B S)) + #(pairs G (U1 G A B S))
      + ∑ v ∈ U0 G A B S, (dg G (U1 G A B S) v : ℝ)
      + (#S * (#S - 1) / 2 - #(U0 G A B S) * (#(U0 G A B S) - 1) / 2
        - #(U1 G A B S) * (#(U1 G A B S) - 1) / 2 - #(U0 G A B S) * #(U1 G A B S) : ℝ) := by
  have h1 := card_pairs_union (G := G) (S_disj G A B S)
  have h2 := card_pairs_union (G := G) (U_disj G A B S)
  rw [S_union, ← U_union, h2] at h1
  have h3 := card_pairs_le (G := G) (Sm G A B S ∪ Tb G A B S)
  have h4 := sum_dg_le (G := G) (U0 G A B S ∪ U1 G A B S) (Sm G A B S ∪ Tb G A B S)
  rw [card_union_of_disjoint (U_disj G A B S), card_union_of_disjoint (mt_disj G A B S)] at h4
  rw [card_union_of_disjoint (mt_disj G A B S)] at h3
  have h5 : (#S : ℝ) = _ := congrArg (Nat.cast (R := ℝ)) (card_S G A B S)
  have h1' : (#(pairs G S) : ℝ) = _ := congrArg (Nat.cast (R := ℝ)) h1
  have h4' : ((∑ x ∈ U0 G A B S ∪ U1 G A B S, dg G (Sm G A B S ∪ Tb G A B S) x : ℕ) : ℝ) ≤ _ :=
    Nat.cast_le.2 h4
  push_cast at h1' h3 h4' h5
  rw [h1', h5]
  nlinarith

theorem bad_sum : ∃ tA tB : ℕ, #(Tb G A B S) = tA + tB ∧
    ∑ v ∈ Tb G A B S, (ndg G A v + ndg G B v) ≤
      ∑ v ∈ Tb G A B S, min (ndg G A v) (ndg G B v) + #B * tB + #A * tA := by
  refine ⟨#{v ∈ Tb G A B S | ¬ ndg G A v ≤ ndg G B v}, #{v ∈ Tb G A B S | ndg G A v ≤ ndg G B v},
    ?_, ?_⟩
  · rw [add_comm]; exact (card_filter_add_card_filter_not _).symm
  · have h : ∀ v, ndg G A v + ndg G B v ≤ min (ndg G A v) (ndg G B v) +
        ((if ndg G A v ≤ ndg G B v then #B else 0) + if ¬ ndg G A v ≤ ndg G B v then #A else 0) := by
      intro v
      have h1 : ndg G A v ≤ #A := card_filter_le _ _
      have h2 : ndg G B v ≤ #B := card_filter_le _ _
      split_ifs <;> omega
    refine (sum_le_sum fun v _ => h v).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul]
    exact le_of_eq (by ring)

theorem bad_big : 12 * sg A B S * #(Tb G A B S) ≤ ∑ v ∈ Tb G A B S, min (ndg G A v) (ndg G B v) := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => ?_
  exact le_min (mem_filter.1 hv).2.1 (mem_filter.1 hv).2.2

end Partes

end Erdos1017.Cierre

end

section

open Finset

namespace Erdos1017.Cierre

open Erdos1017.Estructura Erdos1017.LemaA

section Nucleo

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A B S : Finset V)

abbrev Nuc := {v : V // v ∈ U0 G A B S}

def H0 : SimpleGraph (Nuc G A B S) := G.comap Subtype.val

instance : DecidableRel (H0 G A B S).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))

def dem (v : V) : ℕ := (#A - #B) + ndg G B v - dg G (U1 G A B S) v

def rho (v : V) : ℕ := ndg G B v + ndg G (U1 G A B S) v

theorem sum_nuc (f : V → ℝ) : ∑ v : Nuc G A B S, f v.1 = ∑ v ∈ U0 G A B S, f v :=
  sum_coe_sort (U0 G A B S) f

theorem card_nuc : Fintype.card (Nuc G A B S) = #(U0 G A B S) := Fintype.card_coe _

theorem degree_H0 (v : Nuc G A B S) : (H0 G A B S).degree v = dg G (U0 G A B S) v.1 := by
  rw [degree_eq_dg]
  unfold dg
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨w, h1⟩, h2, rfl⟩

theorem sum_degree : ∑ v, ((H0 G A B S).degree v : ℝ) = 2 * #(pairs G (U0 G A B S)) := by
  have h := two_mul_card_pairs (G := G) (U0 G A B S)
  have h1 : (2 * #(pairs G (U0 G A B S)) : ℝ) =
      ∑ x ∈ U0 G A B S, (dg G (U0 G A B S) x : ℝ) := by exact_mod_cast h
  rw [h1, ← sum_nuc]
  exact sum_congr rfl fun v _ => by rw [degree_H0]

theorem gain_lift {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (g : α ↪ β) (𝒬 : Finset (Finset α)) : gain (lift g 𝒬) = gain 𝒬 := by
  unfold gain lift
  rw [sum_map]
  exact sum_congr rfl fun L _ => by simp

variable {G A B S}

theorem dem_lt {v : V} (hv : v ∈ U0 G A B S) (hp : 0 < dem G A B S v) :
    dem G A B S v < dg G (U0 G A B S) v := by
  have h1 := (mem_filter.1 hv).2
  rw [← U_union G A B S, dg_union (U_disj G A B S)] at h1
  unfold dem at *
  omega

theorem dg_lt_card {X : Finset V} {v : V} (hv : v ∈ X) : dg G X v + 1 ≤ #X := by
  have h1 : ({x ∈ X | G.Adj v x} : Finset V) ⊆ X.erase v := by
    intro x hx
    have hx := mem_filter.1 hx
    exact mem_erase.2 ⟨hx.2.ne', hx.1⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem hv] at h2
  have h3 : 0 < #X := card_pos.2 ⟨v, hv⟩
  unfold dg
  omega

theorem dem_eq (h : #(U1 G A B S) ≤ #A - #B) (v : V) :
    dem G A B S v = (#A - #B - #(U1 G A B S)) + rho G A B S v := by
  have h1 := dg_add_ndg (G := G) (U1 G A B S) v
  unfold dem rho
  omega

theorem dem_le (h : #A - #B ≤ #(U1 G A B S)) (v : V) : dem G A B S v ≤ rho G A B S v := by
  have h1 := dg_add_ndg (G := G) (U1 G A B S) v
  unfold dem rho
  omega

theorem five_nuc (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V)
    {𝒥 : Finset (Finset (Nuc G A B S))} (h : IsPacking (H0 G A B S) 𝒥) (h4 : ∀ J ∈ 𝒥, #J ≤ 4)
    (hm : ∀ v, mult 𝒥 v ≤ dem G A B S v.1) :
    (cp G : ℤ) + ∑ x ∈ A, (ndg G B x : ℤ) + #(pairs G A) + #(pairs G B) + gain 𝒥
        + #(pairs G (U1 G A B S)) ≤
      #A * #B + ∑ v ∈ U0 G A B S, (dem G A B S v : ℤ)
        + ∑ v ∈ U1 G A B S, (((#A - #B : ℕ) : ℤ) + ndg G B v)
        + ∑ v ∈ Sm G A B S, ((ndg G A v : ℤ) - ndg G B v - (#A - #B : ℕ))
        + ∑ v ∈ Tb G A B S,
          ((ndg G A v : ℤ) + ndg G B v - min (ndg G A v) (ndg G B v) + sg A B S) := by
  rw [← gain_lift (Function.Embedding.subtype _) 𝒥]
  refine five G hS hn (isPacking_lift h fun a b hab => hab) ?_ ?_ ?_
  · intro J hJ v hv
    obtain ⟨L, _, rfl⟩ := mem_lift.1 hJ
    obtain ⟨a, _, rfl⟩ := mem_map.1 hv
    exact a.2
  · intro J hJ
    obtain ⟨L, hL, rfl⟩ := mem_lift.1 hJ
    rw [card_map]
    exact h4 L hL
  · intro v hv
    have := mult_lift (Function.Embedding.subtype _) 𝒥 (⟨v, hv⟩ : Nuc G A B S)
    simp only [Function.Embedding.subtype_apply] at this
    rw [this]
    exact hm _

theorem resumen (hS : Setup G A B S) (hn : 1000000 ≤ Fintype.card V) : ∃ Q0 Q1 t' : ℝ,
    (∀ 𝒥 : Finset (Finset (Nuc G A B S)), IsPacking (H0 G A B S) 𝒥 → (∀ J ∈ 𝒥, #J ≤ 4) →
      (∀ v, mult 𝒥 v ≤ dem G A B S v.1) →
      (cp G : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset
        + (∑ v ∈ U0 G A B S, (dem G A B S v : ℝ) - gain 𝒥)
        - (((#A - #B : ℕ) : ℝ) - #(U1 G A B S)) ^ 2 / 2 - #(U0 G A B S) / 2 - Q0
        - #(Sm G A B S) * ((#A - #B : ℕ) : ℝ) - 11 / 12 * Q1) ∧
    e (Fintype.card V) #(U0 G A B S) (((#A - #B : ℕ) : ℝ) - #(U1 G A B S) + #(Sm G A B S) + t') ≤
      #G.edgeFinset + Q0 + Q1 ∧
    ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) +
      (#(U0 G A B S) * (#(U0 G A B S) - 1) / 2 - #(pairs G (U0 G A B S))) ≤ Q0 ∧
    12 * ((sg A B S : ℝ) * #(Tb G A B S)) ≤ Q1 ∧ |t'| ≤ #(Tb G A B S) ∧
    ∃ D' : ℕ, Admissible (Fintype.card V) #(U0 G A B S) D' ∧
      (D' : ℝ) = |((#A - #B : ℕ) : ℝ) - #(U1 G A B S) + #(Sm G A B S) + t'| := by
  obtain ⟨tA, tB, ht, hbad⟩ := bad_sum G A B S
  have hbig := bad_big G A B S
  have hcard := split_card hS
  have hSc := card_S G A B S
  have hpS := pairs_S G A B S
  have hed := edge_count G hS
  have hle := hS.le
  have hsmall := hS.small
  have hR1 := sum_ndg_le (G := G) (U1 G A B S) B
  have hP2 := sum_ndg_le (G := G) (Sm G A B S) A
  rw [sum_S G A B S] at hed
  obtain ⟨D, hD⟩ : ∃ D, #A = #B + D := ⟨#A - #B, by omega⟩
  have hD' : #A - #B = D := by omega
  have hrho : ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) = ∑ v ∈ U0 G A B S, (ndg G B v : ℝ) +
      ((#(U0 G A B S) : ℝ) * #(U1 G A B S) - ∑ v ∈ U0 G A B S, (dg G (U1 G A B S) v : ℝ)) := by
    have h1 := sum_dg_add_sum_ndg (G := G) (U0 G A B S) (U1 G A B S)
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast at h2
    unfold rho
    push_cast
    rw [sum_add_distrib]
    linarith
  have hsum : ∀ (X : Finset V) (f : V → ℕ), 0 ≤ ∑ v ∈ X, (f v : ℝ) :=
    fun X f => sum_nonneg fun v _ => Nat.cast_nonneg _
  have hG : 12 * ((sg A B S : ℝ) * #(Tb G A B S)) ≤
      ∑ v ∈ Tb G A B S, ((min (ndg G A v) (ndg G B v) : ℕ) : ℝ) := by
    have : ((12 * sg A B S * #(Tb G A B S) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hbig
    push_cast at this ⊢
    linarith
  have hed' : _ = _ := congrArg (Nat.cast (R := ℝ)) hed
  have hbad' : ((∑ v ∈ Tb G A B S, (ndg G A v + ndg G B v) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hbad
  have hR1' : ((∑ v ∈ U1 G A B S, ndg G B v : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hR1
  have hP2' : ((∑ v ∈ Sm G A B S, ndg G A v : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hP2
  have hSc' : (#S : ℝ) = _ := congrArg (Nat.cast (R := ℝ)) hSc
  have hcard' : _ = (Fintype.card V : ℝ) := congrArg (Nat.cast (R := ℝ)) hcard
  have hDR : (#A : ℝ) = #B + D := by exact_mod_cast hD
  simp only [sum_add_distrib] at hed' hbad'
  push_cast at hed' hbad' hR1' hP2' hSc' hcard' hG
  have htR : (#(Tb G A B S) : ℝ) = tA + tB := by exact_mod_cast ht
  have hz : ∀ m : ℕ, (m : ℝ) = 0 ∨ (1 : ℝ) ≤ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  refine ⟨∑ v ∈ U0 G A B S, (ndg G A v : ℝ) + ∑ v ∈ U0 G A B S, (ndg G B v : ℝ) +
      (#S * (#S - 1) / 2 - #(pairs G S)) -
      (#(U1 G A B S) * (#(U1 G A B S) - 1) / 2 - #(pairs G (U1 G A B S))),
    ∑ x ∈ A, (ndg G B x : ℝ) + ∑ v ∈ U1 G A B S, (ndg G A v : ℝ) +
      ∑ v ∈ Sm G A B S, (ndg G B v : ℝ) +
      ∑ v ∈ Tb G A B S, (min (ndg G A v : ℝ) (ndg G B v)),
    (tA : ℝ) - tB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro 𝒥 h1 h2 h3
    have h5 := five_nuc hS hn h1 h2 h3
    have h5' : ((_ : ℤ) : ℝ) ≤ _ := Int.cast_le.2 h5
    rw [hD'] at h5' ⊢
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at h5'
    push_cast at h5'
    refine num_five (I := #(pairs G A) + #(pairs G B)) (a := #A) (b := #B) (s := #S)
      (t := #(Tb G A B S)) (σ := sg A B S)
      (R1 := ∑ v ∈ U1 G A B S, (ndg G B v : ℝ)) (P2 := ∑ v ∈ Sm G A B S, (ndg G A v : ℝ))
      (Pt := ∑ v ∈ Tb G A B S, (ndg G A v : ℝ)) (Rt := ∑ v ∈ Tb G A B S, (ndg G B v : ℝ))
      (by rw [hSc']; ring) hcard'.symm hDR (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_
      (hsum _ _) (hsum _ _) (hsum _ _) hG
    · linarith
    · linarith
  · rw [hD']
    have h6 := num_six (n := Fintype.card V) (k := #G.edgeFinset) (a := #A) (b := #B)
      (u := #(U0 G A B S)) (s₁ := #(U1 G A B S)) (s₂ := #(Sm G A B S)) (tA := tA) (tB := tB)
      (s := #S) (I := #(pairs G A) + #(pairs G B)) (M := ∑ x ∈ A, (ndg G B x : ℝ))
      (P0 := ∑ v ∈ U0 G A B S, (ndg G A v : ℝ)) (R0 := ∑ v ∈ U0 G A B S, (ndg G B v : ℝ))
      (P1 := ∑ v ∈ U1 G A B S, (ndg G A v : ℝ)) (R1 := ∑ v ∈ U1 G A B S, (ndg G B v : ℝ))
      (P2 := ∑ v ∈ Sm G A B S, (ndg G A v : ℝ)) (R2 := ∑ v ∈ Sm G A B S, (ndg G B v : ℝ))
      (Pt := ∑ v ∈ Tb G A B S, (ndg G A v : ℝ)) (Rt := ∑ v ∈ Tb G A B S, (ndg G B v : ℝ))
      (Gt := ∑ v ∈ Tb G A B S, (min (ndg G A v : ℝ) (ndg G B v)))
      (e1 := #(pairs G (U1 G A B S))) (eS := #(pairs G S))
      (by rw [hSc', htR]; ring) hcard'.symm (Nat.cast_nonneg _) (hz _) (hz _) (hz _) (by linarith)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _) (by linarith) (by linarith) (by linarith)
    have h7 : (D : ℝ) - #(U1 G A B S) + #(Sm G A B S) + (tA - tB) =
        (#A + #(Sm G A B S) + tA) - (#B + #(U1 G A B S) + tB) := by rw [hDR]; ring
    rw [h7]
    linarith
  · rw [hrho]
    have := hsum (U0 G A B S) (ndg G A)
    linarith
  · have h1 := hsum A (ndg G B)
    have h2 := hsum (U1 G A B S) (ndg G A)
    have h3 := hsum (Sm G A B S) (ndg G B)
    linarith
  · rw [htR, abs_le]
    have h1 : (0 : ℝ) ≤ tA := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ tB := Nat.cast_nonneg _
    constructor <;> linarith
  · refine ⟨((#A + #(Sm G A B S) + tA) - (#B + #(U1 G A B S) + tB)) +
      ((#B + #(U1 G A B S) + tB) - (#A + #(Sm G A B S) + tA)), ⟨by omega, by omega, ?_⟩, ?_⟩
    · unfold Nat.ModEq
      omega
    · rw [hD']
      have h7 : (D : ℝ) - #(U1 G A B S) + #(Sm G A B S) + (tA - tB) =
          ((#A + #(Sm G A B S) + tA : ℕ) : ℝ) - ((#B + #(U1 G A B S) + tB : ℕ) : ℝ) := by
        push_cast; rw [hDR]; ring
      rw [h7]
      rcases le_total (#A + #(Sm G A B S) + tA) (#B + #(U1 G A B S) + tB) with h | h
      · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos
          (sub_nonpos.2 (Nat.cast_le.2 h)), neg_sub]
      · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg
          (sub_nonneg.2 (Nat.cast_le.2 h))]

end Nucleo

end Erdos1017.Cierre

end

section

open Finset

namespace Erdos1017.Cierre

open Erdos1017.Estructura Erdos1017.LemaA

theorem defect_H0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B S : Finset V) : defect (H0 G A B S) =
      #(U0 G A B S) * (#(U0 G A B S) - 1) / 2 - #(pairs G (U0 G A B S)) := by
  unfold defect
  rw [sum_sub_distrib, sum_degree, sum_const, card_univ, card_nuc, nsmul_eq_mul]
  ring

theorem near_end {n k u D₀ s₂ D' : ℕ} {cp Dr sd g t t' σ Q0 Q1 sr e0 : ℝ}
    (h5 : cp ≤ (n : ℝ) ^ 2 / 2 - k + (sd - g) - (D₀ : ℝ) ^ 2 / 2 - u / 2 - Q0 - s₂ * Dr
      - 11 / 12 * Q1)
    (h6 : e n u ((D₀ : ℝ) + s₂ + t') ≤ k + Q0 + Q1)
    (hg : 2 * sd + 2 * e0 ≤ 6 * g + 4) (hδ : sd = u * (D₀ : ℝ) + sr)
    (hρ : 0 ≤ sr) (he0 : e0 ≤ (u : ℝ) * (u - 1) / 2)
    (hR : sr + ((u : ℝ) * (u - 1) / 2 - e0) ≤ Q0) (hQ1 : 12 * (σ * t) ≤ Q1)
    (hs2u : (s₂ : ℝ) ≤ u) (ht : 0 ≤ t) (ht' : |t'| ≤ t) (hσ : (u : ℝ) + s₂ + t ≤ σ)
    (hD0 : (D₀ : ℝ) ≤ Dr) (h2 : (D₀ : ℝ) ≤ u) (hD' : Admissible n u D')
    (hDabs : (D' : ℝ) = |(D₀ : ℝ) + s₂ + t'|) : cp ≤ W n k + 1 := by
  have h8 := num_near h5 h6 hg hδ hρ he0 hR hQ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs2u ht ht'
    hσ hD0 (Nat.cast_nonneg _) h2
  have h9 := le_W (k := k) hD'
  have h10 : (D' : ℝ) ^ 2 = ((D₀ : ℝ) + s₂ + t') ^ 2 := by rw [hDabs, sq_abs]
  have h11 : (D₀ : ℝ) + s₂ + t' ≤ D' := by rw [hDabs]; exact le_abs_self _
  have h12 : e n u D' = e n u ((D₀ : ℝ) + s₂ + t') := by
    unfold e; rw [h10]
  have h13 : j u ((D₀ : ℝ) + s₂ + t') ≤ j u D' := by
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    unfold j
    nlinarith
  rw [h12] at h9
  linarith

theorem far_end {n k u D₀ s₂ : ℕ} {cp Dr sd g t t' σ Q0 Q1 sr e0 ε₁ C₂ : ℝ}
    (h5 : cp ≤ (n : ℝ) ^ 2 / 2 - k + (sd - g) - (D₀ : ℝ) ^ 2 / 2 - u / 2 - Q0 - s₂ * Dr
      - 11 / 12 * Q1)
    (h6 : e n u ((D₀ : ℝ) + s₂ + t') ≤ k + Q0 + Q1)
    (hg : (u : ℝ) * D₀ - g ≤ (D₀ : ℝ) ^ 2 / 2 + (u : ℝ) ^ 2 / 18 - ε₁ * (u : ℝ) ^ 2
      + ((u : ℝ) * (u - 1) / 2 - e0) + C₂ * u)
    (hδ : sd = u * (D₀ : ℝ) + sr) (hρu : sr ≤ (u : ℝ) * u) (he00 : 0 ≤ e0)
    (hR : sr + ((u : ℝ) * (u - 1) / 2 - e0) ≤ Q0) (hQ1 : 12 * (σ * t) ≤ Q1)
    (hs2u : (s₂ : ℝ) ≤ u) (ht : 0 ≤ t) (ht' : |t'| ≤ t) (hσ : (u : ℝ) + s₂ + t ≤ σ)
    (hD : 0 ≤ Dr) (h2 : (D₀ : ℝ) ≤ u) (hn : 1000 ≤ n) (hk : (n : ℝ) ^ 2 / 4 ≤ k) (hε : 0 < ε₁)
    (hσn : σ ≤ min (ε₁ / 4) (1 / 1000) * n) : cp ≤ W n k + (1 + (C₂ + 1) ^ 2 / (2 * ε₁)) := by
  have hs20 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  obtain ⟨Q, hQ, h8, h9⟩ := num_far h5 h6 hg hδ hρu he00 hR hQ1 (Nat.cast_nonneg _) hs20
    hs2u ht ht' hσ hD (Nat.cast_nonneg _) h2
  have h11 := W_far hn hk hQ (min_le_left _ _) (min_le_right _ _)
    (show (u : ℝ) ≤ min (ε₁ / 4) (1 / 1000) * n by linarith) h9
  exact num_end hε h8 hQ h11

theorem upper (hK : KeevashTriangleDecomposition) (hKTS : KirkmanTripleSystems) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ) ^ 2 / 4 ≤ #G.edgeFinset →
      (#G.edgeFinset : ℝ) ≤ (1 / 4 + c) * (Fintype.card V : ℝ) ^ 2 →
      (cp G : ℝ) ≤ W (Fintype.card V) #G.edgeFinset + C := by
  obtain ⟨ε, hε, hε1, u₀, hA⟩ := lemma_A hK
  obtain ⟨ε₁, hε₁, C₂, hB⟩ := lemma_B hKTS ε hε
  obtain ⟨c, hc, n₀, hst⟩ := structure_theorem (min (ε₁ / 4) (1 / 1000)) (by positivity)
  have hC1 : (0 : ℝ) ≤ (C₂ + 1) ^ 2 / (2 * ε₁) := by positivity
  have hC2 : (0 : ℝ) ≤ (u₀ : ℝ) ^ 2 := by positivity
  refine ⟨c, hc, (u₀ : ℝ) ^ 2 + 1 + (1 + (C₂ + 1) ^ 2 / (2 * ε₁)), by linarith,
    max n₀ 1000000, ?_⟩
  intro V _ _ G _ hn hk1 hk2
  have hn1 : n₀ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn2 : 1000000 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hWge := W_ge (n := Fintype.card V) (by omega) hk1
  by_cases hcp : (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset < cp G
  swap
  · linarith [not_lt.1 hcp]
  obtain ⟨A, B, S, hS, hσ⟩ := hst V G hn1 hk1 hk2 hcp
  obtain ⟨Q0, Q1, t', h5, h6, hR, hQ1, ht', D', hD', hDabs⟩ := resumen hS hn2
  have hSc := card_S G A B S
  set u := #(U0 G A B S) with hu
  set s₁ := #(U1 G A B S) with hs₁
  set s₂ := #(Sm G A B S) with hs₂
  set t := #(Tb G A B S) with ht
  have hsg : (sg A B S : ℝ) = ((#S + (#A - #B) : ℕ) : ℝ) := rfl
  have hσ1 : (u : ℝ) + s₂ + t ≤ sg A B S := by
    have : u + s₂ + t ≤ sg A B S := by unfold sg; omega
    exact_mod_cast this
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hs20 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hs10 : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ ((#A - #B : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQ10 : 0 ≤ Q1 := by
    have : (0 : ℝ) ≤ (sg A B S : ℝ) * t := by positivity
    linarith
  have hrho0 : (0 : ℝ) ≤ ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) :=
    sum_nonneg fun v _ => Nat.cast_nonneg _
  have hpairs := card_pairs_le (G := G) (U0 G A B S)
  rw [← hu] at hpairs
  have hrhoQ : ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) ≤ Q0 := by linarith
  have hempty := h5 ∅ IsPacking.empty (by simp) (fun v => by simp [mult])
  have hgain0 : ((gain (∅ : Finset (Finset (Nuc G A B S))) : ℕ) : ℝ) = 0 := by simp [gain]
  rw [hgain0] at hempty
  have easy : ∀ C' : ℝ, 0 ≤ C' →
      ((((#A - #B : ℕ) : ℝ) - s₁ ≤ 0 ∧
        ∑ v ∈ U0 G A B S, (dem G A B S v : ℝ) ≤ ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ)) ∨
      (0 ≤ ((#A - #B : ℕ) : ℝ) - s₁ ∧
        ∑ v ∈ U0 G A B S, (dem G A B S v : ℝ) ≤
          u * (((#A - #B : ℕ) : ℝ) - s₁) + ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) ∧
        ((u : ℝ) ≤ s₂ ∨ u * (((#A - #B : ℕ) : ℝ) - s₁) ≤ C'))) →
      (cp G : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset + C' := by
    intro C' hC' h
    exact num_easy hempty hQ10 hrhoQ hu0 hs20 hD0 (by linarith) hC' h
  rcases Nat.lt_or_ge s₁ (#A - #B) with hlt | hge
  swap
  · have h1 := easy 0 le_rfl (Or.inl ⟨by
      have : ((#A - #B : ℕ) : ℝ) ≤ s₁ := by exact_mod_cast hge
      linarith, sum_le_sum fun v _ => by exact_mod_cast dem_le hge v⟩)
    linarith
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = #A - #B - s₁ := ⟨_, rfl⟩
  have hD₀1 : 1 ≤ D₀ := by omega
  have hDR : ((#A - #B : ℕ) : ℝ) - s₁ = D₀ := by
    have : #A - #B = D₀ + s₁ := by omega
    rw [this]; push_cast; ring
  have hdem : ∀ v, dem G A B S v = D₀ + rho G A B S v := by
    intro v
    rw [hD₀]
    exact dem_eq hlt.le v
  have hsd : ∑ v ∈ U0 G A B S, (dem G A B S v : ℝ) =
      u * (D₀ : ℝ) + ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) := by
    simp only [hdem]
    push_cast
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hlt2 : ∀ v ∈ U0 G A B S, D₀ + rho G A B S v + 2 ≤ u := by
    intro v hv
    have h1 := dem_lt hv (by rw [hdem]; omega)
    have h2 := dg_lt_card (G := G) hv
    rw [hdem] at h1
    omega
  rw [hDR] at h5 h6 hDabs easy
  have hD₀u : (u : ℝ) * D₀ ≤ u * u := by
    rcases (U0 G A B S).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · have : u = 0 := by rw [hu, h, card_empty]
      rw [this]; simp
    · have h1 : (D₀ : ℝ) ≤ u := by exact_mod_cast (by have := hlt2 v hv; omega : D₀ ≤ u)
      exact mul_le_mul_of_nonneg_left h1 hu0
  by_cases hs2u : u ≤ s₂
  · have h1 := easy 0 le_rfl (Or.inr ⟨Nat.cast_nonneg _, hsd.le, Or.inl (by exact_mod_cast hs2u)⟩)
    linarith
  by_cases hu₀ : u < u₀
  · have h2 : (u : ℝ) * u ≤ (u₀ : ℝ) ^ 2 := by
      have : (u : ℝ) ≤ u₀ := by exact_mod_cast hu₀.le
      nlinarith
    have h1 := easy ((u₀ : ℝ) ^ 2) hC2
      (Or.inr ⟨Nat.cast_nonneg _, hsd.le, Or.inr (hD₀u.trans h2)⟩)
    linarith
  have hs2u' : (s₂ : ℝ) ≤ u := by exact_mod_cast (not_le.1 hs2u).le
  have hu1 : 0 < u := by omega
  obtain ⟨v₀, hv₀⟩ := card_pos.1 hu1
  have hD₀u' : (D₀ : ℝ) ≤ u := by exact_mod_cast (by have := hlt2 v₀ hv₀; omega : D₀ ≤ u)
  have hD₀le : (D₀ : ℝ) ≤ ((#A - #B : ℕ) : ℝ) := by linarith
  have hcardN := card_nuc G A B S
  rw [← hu] at hcardN
  have hsrho : ∑ v : Nuc G A B S, (rho G A B S v.1 : ℝ) = ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) :=
    sum_nuc G A B S fun v => (rho G A B S v : ℝ)
  have hdef := defect_H0 G A B S
  rw [← hu] at hdef
  have hdeg := sum_degree G A B S
  by_cases hnear : (55 / 100 : ℝ) * u ≤ D₀ ∧ (D₀ : ℝ) ≤ 95 / 100 * u ∧
      ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) + defect (H0 G A B S) ≤ ε * (u : ℝ) ^ 2
  · obtain ⟨h1, h2, h3⟩ := hnear
    obtain ⟨𝒥, hJ1, hJ2, hJ3, hJ4⟩ := hA (Nuc G A B S) (H0 G A B S) D₀
      (fun v => rho G A B S v.1) (by omega) (by rw [hcardN]; exact h1) (by rw [hcardN]; exact h2)
      (by rw [hcardN, hsrho]; exact h3) (fun v => by
        rw [degree_H0, ← hdem]
        exact dem_lt v.2 (by rw [hdem]; omega))
    have h7 := h5 𝒥 hJ1 (fun J hJ => (hJ2 J hJ).trans (by norm_num))
      (fun v => by rw [hdem]; exact hJ3 v)
    have hJ4' : ((2 * ∑ v : Nuc G A B S, (D₀ + rho G A B S v.1) +
        ∑ v, (H0 G A B S).degree v : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hJ4
    push_cast at hJ4'
    rw [hdeg, sum_add_distrib, sum_const, card_univ, hcardN, nsmul_eq_mul, hsrho] at hJ4'
    have h8 := near_end h7 h6 (by rw [hsd]; linarith) hsd hrho0 hpairs hR hQ1 hs2u' ht0 ht' hσ1
      hD₀le hD₀u' hD' hDabs
    linarith
  · have hfar : (D₀ : ℝ) < 55 / 100 * u ∨ (95 / 100 : ℝ) * u < D₀ ∨
        ε * (u : ℝ) ^ 2 < ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) + defect (H0 G A B S) := by
      by_contra hcon
      rw [not_or, not_or, not_lt, not_lt, not_lt] at hcon
      exact hnear hcon
    obtain ⟨𝒥, hJ1, hJ2, hJ3, hJ4⟩ := hB (Nuc G A B S) (H0 G A B S) D₀
      (fun v => rho G A B S v.1) hD₀1 (fun v => by rw [hcardN]; exact hlt2 v.1 v.2)
      (by rw [hcardN, hsrho]; exact hfar)
    have h7 := h5 𝒥 hJ1 hJ2 (fun v => by rw [hdem]; exact hJ3 v)
    rw [hcardN, hdef] at hJ4
    have hru : ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) ≤ (u : ℝ) * u := by
      have : ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) ≤ ∑ v ∈ U0 G A B S, (u : ℝ) :=
        sum_le_sum fun v hv => by exact_mod_cast (by have := hlt2 v hv; omega : rho G A B S v ≤ u)
      rwa [sum_const, nsmul_eq_mul] at this
    have h8 := far_end h7 h6 hJ4 hsd hru (Nat.cast_nonneg _) hR hQ1 hs2u' ht0 ht' hσ1 hD0 hD₀u'
      (by omega) hk1 hε₁ hσ
    linarith

end Erdos1017.Cierre

namespace Erdos1017

theorem main_theorem (keevash : KeevashTriangleDecomposition) (kirkman : KirkmanTripleSystems) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
      (n : ℝ) ^ 2 / 4 ≤ k → (k : ℝ) ≤ (1 / 4 + c) * (n : ℝ) ^ 2 →
        W n k ≤ maxCliquePartition n k ∧ (maxCliquePartition n k : ℝ) ≤ W n k + C := by
  obtain ⟨n₁, hlow⟩ := lower_bound
  obtain ⟨c, hc, C, hC, n₂, hup⟩ := Cierre.upper keevash kirkman
  refine ⟨min c (1 / 1000), by positivity, C, max (max n₁ n₂) 100, ?_⟩
  intro n hn k hk1 hk2
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 100 ≤ n := (le_max_right _ _).trans hn
  have h1 : min c (1 / 1000) * (n : ℝ) ^ 2 ≤ c * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min c (1 / 1000) * (n : ℝ) ^ 2 ≤ 1 / 1000 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hW : 0 ≤ W n k + C := by
    have h3 := W_ge (n := n) hn3 hk1
    have h4 : (100 : ℝ) ≤ n := by exact_mod_cast hn3
    nlinarith
  refine ⟨hlow n hn1 k hk1 (by linarith), ?_⟩
  have hall : ∀ m ∈ {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ cp G = m},
      (m : ℝ) ≤ W n k + C := by
    rintro m ⟨G, hG, rfl⟩
    classical
    have hk : #G.edgeFinset = k := by
      rw [← hG, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h := hup (Fin n) G (by rw [Fintype.card_fin]; exact hn2)
      (by rw [Fintype.card_fin, hk]; exact hk1) (by rw [Fintype.card_fin, hk]; linarith)
    rwa [Fintype.card_fin, hk] at h
  have hfl : maxCliquePartition n k ≤ ⌊W n k + C⌋₊ := by
    unfold maxCliquePartition
    rcases Set.eq_empty_or_nonempty
      {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ cp G = m} with h | h
    · rw [h]; simp
    · exact csSup_le h fun m hm => Nat.le_floor (hall m hm)
  exact (Nat.cast_le.2 hfl).trans (Nat.floor_le hW)

end Erdos1017

end
