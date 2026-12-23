import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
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

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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

theorem e_zero_le {n k d : ℕ} (hk : n ^ 2 / 4 ≤ k) (hd : d % 2 = n % 2) :
    e n (0 : ℕ) d ≤ k := by
  have h1 : n ^ 2 ≤ 4 * k + d ^ 2 := by
    rcases Nat.even_or_odd' n with ⟨a, h | h⟩
    · have : n ^ 2 = 4 * (a * a) := by rw [h]; ring
      omega
    · have h3 : n ^ 2 = 4 * (a * a + a) + 1 := by rw [h]; ring
      have h4 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
  have h2 : (n : ℝ) ^ 2 ≤ 4 * k + (d : ℝ) ^ 2 := by exact_mod_cast h1
  unfold e
  push_cast
  linarith

theorem sq_le_of_div {n k : ℕ} (hk : n ^ 2 / 4 ≤ k) : (n : ℝ) ^ 2 / 4 ≤ k + 1 / 4 := by
  have h1 : n ^ 2 ≤ 4 * k + 1 := by
    rcases Nat.even_or_odd' n with ⟨a, h | h⟩
    · have : n ^ 2 = 4 * (a * a) := by rw [h]; ring
      omega
    · have h3 : n ^ 2 = 4 * (a * a + a) + 1 := by rw [h]; ring
      omega
  have h2 : (n : ℝ) ^ 2 ≤ 4 * k + 1 := by exact_mod_cast h1
  linarith

theorem W_ge {n k : ℕ} (hn : 100 ≤ n) (hk : n ^ 2 / 4 ≤ k) :
    (n : ℝ) ^ 2 / 2 - k - 1 / 2 ≤ W n k := by
  refine le_trans ?_ (le_W (k := k) (admissible_zero hn))
  have h1 : ((n % 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases n % 2 <;> norm_num
  have h2 : max (e n (0 : ℕ) (n % 2 : ℕ) - k) 0 = 0 := by
    apply max_eq_right
    linarith [e_zero_le (d := n % 2) hk (by omega)]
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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierre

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

end Erdos1017.CliquePartitionExactValue.Cierre

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Estructura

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

end Erdos1017.CliquePartitionExactValue.Estructura

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierre

open Erdos1017.CliquePartitionExactValue.Estructura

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

end Erdos1017.CliquePartitionExactValue.Cierre

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Interior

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

end Erdos1017.CliquePartitionExactValue.Interior

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Interior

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

end Erdos1017.CliquePartitionExactValue.Interior

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Extiende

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

end Erdos1017.CliquePartitionExactValue.Extiende

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierra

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

end Erdos1017.CliquePartitionExactValue.Cierra

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Paquete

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

end Erdos1017.CliquePartitionExactValue.Paquete

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Paquete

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

end Erdos1017.CliquePartitionExactValue.Paquete

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cinco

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

end Erdos1017.CliquePartitionExactValue.Cinco

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cinco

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

end Erdos1017.CliquePartitionExactValue.Cinco

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.LemaA

section Lift

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def lift (g : α ↪ β) (𝒬 : Finset (Finset α)) : Finset (Finset β) :=
  𝒬.map (Finset.mapEmbedding g).toEmbedding

theorem mem_lift {g : α ↪ β} {𝒬 : Finset (Finset α)} {K : Finset β} :
    K ∈ lift g 𝒬 ↔ ∃ L ∈ 𝒬, L.map g = K := by
  simp [lift]

theorem card_lift (g : α ↪ β) (𝒬 : Finset (Finset α)) : #(lift g 𝒬) = #𝒬 := card_map _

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

end Erdos1017.CliquePartitionExactValue.LemaA

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierre

open Erdos1017.CliquePartitionExactValue.Estructura Erdos1017.CliquePartitionExactValue.LemaA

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

end Erdos1017.CliquePartitionExactValue.Cierre

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Estructura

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

end Erdos1017.CliquePartitionExactValue.Estructura

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Estructura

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

end Erdos1017.CliquePartitionExactValue.Estructura

namespace Erdos1017.CliquePartitionExactValue

theorem structure_theorem (γ : ℝ) (hγ : 0 < γ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (#G.edgeFinset : ℝ) ≤ (1 / 4 + c) * (Fintype.card V : ℝ) ^ 2 →
      (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset < cp G →
      ∃ A B S : Finset V, Setup G A B S ∧
        ((#S + (#A - #B) : ℕ) : ℝ) ≤ γ * Fintype.card V := by
  have hδ : 0 < min γ (1 / 100000) := lt_min hγ (by norm_num)
  refine ⟨min γ (1 / 100000) ^ 2 / 1000000, by positivity, 1, ?_⟩
  intro V _ _ G _ hn hk hcp
  obtain ⟨A, B, S, h1, h2⟩ := Estructura.core G hδ (min_le_right _ _) hn hk hcp
  exact ⟨A, B, S, h1, h2.trans (by gcongr; exact min_le_left _ _)⟩

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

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
    (hk : n ^ 2 / 4 ≤ k + 1 / 4) (hk0 : u = 0 → e n u D ≤ k) (hlt : k < e n u D)
    (hv : -(1 / 2) ≤ j u D - (e n u D - k) / 3) : e n u D - b * u ≤ k := by
  by_contra hc
  rw [not_le] at hc
  have a4 : 49 / 100 * n ≤ b := by linarith
  rcases Nat.eq_zero_or_pos u with h | h
  · linarith [hk0 h]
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

theorem lower_bound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, n ^ 2 / 4 ≤ k →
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
    have h1 := room_lt (k := k) hn' (Nat.cast_nonneg D) hu' hD' hb' (sq_le_of_div hk1)
      (fun h => by
        subst h
        exact e_zero_le hk1 (by simpa [Nat.ModEq] using hm)) hc (by linarith)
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

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cambio

section Camino

variable {V : Type*} [Fintype V] [DecidableEq V]

def lin (α β : V → V) (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (α v = w ∨ β v = w)
  symm := ⟨fun v w h => ⟨h.1.symm, by
    rcases h.2 with h' | h'
    · left; rw [← h', hα]
    · right; rw [← h', hβ]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem even_moved (α : V → V) (hα : ∀ v, α (α v) = v) (P : Finset V) (hP : ∀ v ∈ P, α v ∈ P) :
    Even #{v ∈ P | α v ≠ v} := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution (fun v _ => α v) ?_ ?_ ?_ ?_
  · intro v _
    simp only [Nat.cast_one]
    decide
  · intro v hv _
    exact (mem_filter.1 hv).2
  · intro v hv
    have h := mem_filter.1 hv
    refine mem_filter.2 ⟨hP v h.1, ?_⟩
    rw [hα]
    exact h.2.symm
  · intro v _
    exact hα v

theorem comp_card (α β : V → V) (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v)
    (c : (lin α β hα hβ).ConnectedComponent) (P : Finset V) (hP : ∀ v, v ∈ P ↔ v ∈ c) :
    2 * #P ≤ #{v ∈ P | α v ≠ v} + #{v ∈ P | β v ≠ v} + 2 := by
  classical
  have h1 := (c.connected_toSimpleGraph).card_vert_le_card_edgeSet_add_one
  have h2 := (c.toSimpleGraph).sum_degrees_eq_twice_card_edges
  have h3 : Nat.card c = #P := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype P hP
  have h4 : Nat.card c.toSimpleGraph.edgeSet = #c.toSimpleGraph.edgeFinset := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have h5 : ∀ v : c, c.toSimpleGraph.degree v ≤
      (if α v.1 ≠ v.1 then 1 else 0) + (if β v.1 ≠ v.1 then 1 else 0) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h6 : (c.toSimpleGraph.neighborFinset v).map (Function.Embedding.subtype _) ⊆
        (if α v.1 ≠ v.1 then {α v.1} else ∅) ∪ (if β v.1 ≠ v.1 then {β v.1} else ∅) := by
      intro w hw
      obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
      have h7 : (lin α β hα hβ).Adj v.1 w'.1 := (SimpleGraph.mem_neighborFinset c.toSimpleGraph v w').1 hw'
      rcases h7.2 with h8 | h8
      · refine mem_union_left _ ?_
        rw [if_pos (by rw [h8]; exact h7.1.symm)]
        simp [h8]
      · refine mem_union_right _ ?_
        rw [if_pos (by rw [h8]; exact h7.1.symm)]
        simp [h8]
    have h9 := card_le_card h6
    rw [card_map] at h9
    refine h9.trans ((card_union_le _ _).trans ?_)
    gcongr <;> split_ifs <;> simp
  have h10 : ∑ v : c, c.toSimpleGraph.degree v ≤
      #{v ∈ P | α v ≠ v} + #{v ∈ P | β v ≠ v} := by
    refine (sum_le_sum fun v _ => h5 v).trans (le_of_eq ?_)
    rw [card_filter, card_filter, ← sum_add_distrib]
    exact (sum_subtype P hP fun v => (if α v ≠ v then 1 else 0) + (if β v ≠ v then 1 else 0)).symm
  rw [h3, h4] at h1
  omega

theorem camino (α β : V → V) (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) (B : Finset V)
    (h : #{v | β v ≠ v} + 2 * (#B + 1) ≤ #{v | α v ≠ v}) :
    ∃ P : Finset V, (∀ v ∈ P, α v ∈ P ∧ β v ∈ P ∧ α v ≠ v ∧ v ∉ B) ∧
      #{v ∈ P | β v ≠ v} + 2 = #P := by
  classical
  set L := lin α β hα hβ with hL
  haveI : Fintype L.ConnectedComponent := Fintype.ofFinite _
  let P : L.ConnectedComponent → Finset V := fun c => {v | L.connectedComponentMk v = c}
  have hP : ∀ c v, v ∈ P c ↔ v ∈ c.supp := by
    intro c v
    simp [P, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hcl : ∀ c, ∀ v ∈ P c, α v ∈ P c ∧ β v ∈ P c := by
    intro c v hv
    have hv' : L.connectedComponentMk v = c := (mem_filter.1 hv).2
    constructor
    · by_cases hh : v = α v
      · rw [← hh]; exact hv
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← hv']
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (show L.Adj v (α v) from ⟨hh, Or.inl rfl⟩))).symm
    · by_cases hh : v = β v
      · rw [← hh]; exact hv
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← hv']
        exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (show L.Adj v (β v) from ⟨hh, Or.inr rfl⟩))).symm
  by_contra hno
  have key : ∀ c, #{v ∈ P c | α v ≠ v} ≤ #{v ∈ P c | β v ≠ v} + 2 * #{v ∈ B | v ∈ P c} := by
    intro c
    have k1 := comp_card α β hα hβ c (P c) (hP c)
    have k2 : #{v ∈ P c | α v ≠ v} ≤ #(P c) := card_filter_le _ _
    rcases Nat.eq_zero_or_pos #{v ∈ B | v ∈ P c} with h0 | h0
    · by_contra hc
      obtain ⟨a, ha⟩ := even_moved α hα (P c) fun v hv => (hcl c v hv).1
      obtain ⟨b, hb⟩ := even_moved β hβ (P c) fun v hv => (hcl c v hv).2
      have k3 : #{v ∈ P c | α v ≠ v} = #(P c) := by omega
      refine hno ⟨P c, ?_, by omega⟩
      intro v hv
      refine ⟨(hcl c v hv).1, (hcl c v hv).2, ?_, ?_⟩
      · have k4 := eq_of_subset_of_card_le (filter_subset (fun v => α v ≠ v) (P c)) k3.ge
        rw [← k4] at hv
        exact (mem_filter.1 hv).2
      · intro hB
        have : v ∈ ({v ∈ B | v ∈ P c} : Finset V) := mem_filter.2 ⟨hB, hv⟩
        rw [card_eq_zero.1 h0] at this
        simp at this
    · omega
  have s1 : ∀ S : Finset V, #S = ∑ c : L.ConnectedComponent, #{v ∈ S | v ∈ P c} := by
    intro S
    rw [card_eq_sum_card_fiberwise (f := L.connectedComponentMk) (t := univ)
      (fun v _ => mem_coe.2 (mem_univ _))]
    refine sum_congr rfl fun c _ => ?_
    congr 1
    ext v
    simp [P]
  have s2 := s1 {v | α v ≠ v}
  have s3 := s1 {v | β v ≠ v}
  have s4 := s1 B
  have s5 := sum_le_sum fun c (_ : c ∈ (univ : Finset L.ConnectedComponent)) => key c
  rw [sum_add_distrib, ← mul_sum, ← s4] at s5
  have s6 : ∀ γ : V → V, ∑ c : L.ConnectedComponent, #{v ∈ P c | γ v ≠ v} =
      ∑ c : L.ConnectedComponent, #{v ∈ ({v | γ v ≠ v} : Finset V) | v ∈ P c} := by
    intro γ
    refine sum_congr rfl fun c _ => ?_
    congr 1
    ext v
    simp [and_comm]
  rw [s6 α, s6 β, ← s2, ← s3] at s5
  omega

end Camino

section Pareja

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}

def Rel (T : Finset (Finset V)) (x y v w : V) : Prop :=
  v ≠ x ∧ v ≠ y ∧ w ≠ x ∧ w ≠ y ∧ v ≠ w ∧ ({x, v, w} : Finset V) ∈ T

open Classical in
noncomputable def par (T : Finset (Finset V)) (x y v : V) : V :=
  if h : ∃ w, Rel T x y v w then h.choose else v

theorem rel_symm {x y v w : V} (h : Rel T x y v w) : Rel T x y w v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h3, h4, h1, h2, h5.symm, by rw [pair_comm]; exact h6⟩

theorem rel_unique (h : IsPacking G T) {x y v w w' : V} (h1 : Rel T x y v w)
    (h2 : Rel T x y v w') : w = w' := by
  have h3 := h.eq_of_mem h1.2.2.2.2.2 h2.2.2.2.2.2 (x := x) (y := v) h1.1.symm (by simp) (by simp)
    (by simp) (by simp)
  have h4 : w ∈ ({x, v, w'} : Finset V) := by rw [← h3]; simp
  simp only [mem_insert, mem_singleton] at h4
  rcases h4 with h4 | h4 | h4
  · exact absurd h4 h1.2.2.1
  · exact absurd h4.symm h1.2.2.2.2.1
  · exact h4

theorem par_of_rel (h : IsPacking G T) {x y v w : V} (h1 : Rel T x y v w) : par T x y v = w := by
  have h2 : ∃ w, Rel T x y v w := ⟨w, h1⟩
  unfold par
  rw [dif_pos h2]
  exact rel_unique h h2.choose_spec h1

theorem rel_par {x y v : V} (h : par T x y v ≠ v) : Rel T x y v (par T x y v) := by
  unfold par at h ⊢
  split_ifs at h ⊢ with h1
  · exact h1.choose_spec
  · exact absurd rfl h

theorem par_par (h : IsPacking G T) (x y v : V) : par T x y (par T x y v) = v := by
  by_cases h1 : par T x y v = v
  · rw [h1, h1]
  · exact par_of_rel h (rel_symm (rel_par h1))

theorem third (h3 : ∀ t ∈ T, #t = 3) {t : Finset V} (ht : t ∈ T) {x y u q : V} (hx : x ∈ t)
    (hy : y ∉ t) (hu : u ∈ t) (hq : q ∈ t) (hux : u ≠ x) (hqx : q ≠ x) (huq : u ≠ q) :
    Rel T x y u q := by
  refine ⟨hux, fun h => hy (h ▸ hu), hqx, fun h => hy (h ▸ hq), huq, ?_⟩
  have h1 : ({x, u, q} : Finset V) ⊆ t := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h2 : #({x, u, q} : Finset V) = 3 := card_eq_three.2 ⟨x, u, q, hux.symm, hqx.symm, huq, rfl⟩
  rw [eq_of_subset_of_card_le h1 (by rw [h2, h3 t ht])]
  exact ht

end Pareja

end Erdos1017.CliquePartitionExactValue.Cambio

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cambio

section Pareja

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}

theorem other (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {t : Finset V} (ht : t ∈ T) {x y v : V}
    (hx : x ∈ t) (hy : y ∉ t) (hv : v ∈ t) (hvx : v ≠ x) :
    par T x y v ∈ t ∧ par T x y v ≠ v ∧ ∀ u ∈ t, u ≠ x → u ≠ v → u = par T x y v := by
  have h1 : #((t.erase x).erase v) = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hvx, hv⟩), card_erase_of_mem hx, h3 t ht]
  obtain ⟨q, hq⟩ := card_eq_one.1 h1
  have h2 : q ∈ (t.erase x).erase v := by rw [hq]; simp
  simp only [mem_erase] at h2
  have h4 := par_of_rel h (third h3 ht hx hy hv h2.2.2 hvx h2.2.1 h2.1.symm)
  rw [h4]
  refine ⟨h2.2.2, h2.1, fun u hu hux huv => ?_⟩
  have h5 : u ∈ (t.erase x).erase v := mem_erase.2 ⟨huv, mem_erase.2 ⟨hux, hu⟩⟩
  rw [hq] at h5
  exact mem_singleton.1 h5

theorem closed (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {x y : V} {P : Finset V}
    (hP : ∀ v ∈ P, par T x y v ∈ P) {t : Finset V} (ht : t ∈ T) (hx : x ∈ t) (hy : y ∉ t)
    {u v : V} (hu : u ∈ P) (hut : u ∈ t) (hux : u ≠ x) (hv : v ∈ t) (hvx : v ≠ x) : v ∈ P := by
  by_cases h1 : v = u
  · rw [h1]; exact hu
  · rw [(other h h3 ht hx hy hut hux).2.2 v hv hvx h1]
    exact hP u hu

theorem count (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {x y : V} (hxy : x ≠ y) (P : Finset V)
    (hP : ∀ v ∈ P, par T x y v ∈ P) :
    #{v ∈ P | par T x y v ≠ v} =
      2 * #{t ∈ T | (∃ v ∈ P, v ∈ t ∧ v ≠ x) ∧ x ∈ t ∧ y ∉ t} := by
  have h1 : ({v ∈ P | par T x y v ≠ v} : Finset V) =
      ({t ∈ T | (∃ v ∈ P, v ∈ t ∧ v ≠ x) ∧ x ∈ t ∧ y ∉ t} : Finset (Finset V)).biUnion
        fun t => t.erase x := by
    ext v
    simp only [mem_filter, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨hv, hne⟩
      have hr := rel_par hne
      refine ⟨{x, v, par T x y v}, ⟨hr.2.2.2.2.2, ⟨v, hv, by simp, hr.1⟩, by simp, ?_⟩, hr.1, by simp⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxy.symm, hr.2.1.symm, hr.2.2.2.1.symm⟩
    · rintro ⟨t, ⟨ht, ⟨u, hu, hut, hux⟩, hx, hy⟩, hvx, hvt⟩
      exact ⟨closed h h3 hP ht hx hy hu hut hux hvt hvx, (other h h3 ht hx hy hvt hvx).2.1⟩
  rw [h1, card_biUnion]
  · rw [sum_congr rfl fun t ht => ?_, sum_const, smul_eq_mul, mul_comm]
    have h2 := mem_filter.1 ht
    rw [card_erase_of_mem h2.2.2.1, h3 t h2.1]
  · intro t ht t' ht' hne
    have h2 := mem_filter.1 ht
    have h2' := mem_filter.1 ht'
    change Disjoint (t.erase x) (t'.erase x)
    rw [disjoint_left]
    intro v hv hv'
    exact hne (h.eq_of_mem h2.1 h2'.1 (ne_of_mem_erase hv).symm h2.2.2.1 (mem_of_mem_erase hv)
      h2'.2.2.1 (mem_of_mem_erase hv'))

def sw (x y : V) (P t : Finset V) : Finset V :=
  if ∃ v ∈ P, v ∈ t then t.map (Equiv.swap x y).toEmbedding else t

theorem card_sw (x y : V) (P t : Finset V) : #(sw x y P t) = #t := by
  unfold sw
  split_ifs
  · exact card_map _
  · rfl

theorem mem_sw_pos {x y : V} {P t : Finset V} (h : ∃ v ∈ P, v ∈ t) {z : V} :
    z ∈ sw x y P t ↔ Equiv.swap x y z ∈ t := by
  unfold sw
  rw [if_pos h, mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨_, hz, by simp⟩

theorem mem_sw_neg {x y : V} {P t : Finset V} (h : ¬ ∃ v ∈ P, v ∈ t) {z : V} :
    z ∈ sw x y P t ↔ z ∈ t := by
  unfold sw
  rw [if_neg h]

theorem mem_sw_of_ne {x y : V} {P t : Finset V} {z : V} (hx : z ≠ x) (hy : z ≠ y) :
    z ∈ sw x y P t ↔ z ∈ t := by
  by_cases h : ∃ v ∈ P, v ∈ t
  · rw [mem_sw_pos h, Equiv.swap_apply_of_ne_of_ne hx hy]
  · exact mem_sw_neg h

theorem mixed (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {x y : V} {P : Finset V}
    (hx : x ∉ P) (hy : y ∉ P)
    (hP : ∀ v ∈ P, par T x y v ∈ P) (hP' : ∀ v ∈ P, par T y x v ∈ P) {t t' : Finset V} (ht : t ∈ T)
    (ht' : t' ∈ T) (hc : ∃ v ∈ P, v ∈ t) (hc' : ¬ ∃ v ∈ P, v ∈ t') {p q : V} (hpq : p ≠ q)
    (h1 : p ∈ sw x y P t) (h2 : q ∈ sw x y P t) (h1' : p ∈ t') (h2' : q ∈ t') : t = t' := by
  obtain ⟨u, hu, hut⟩ := hc
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have huy : u ≠ y := fun h => hy (h ▸ hu)
  rw [mem_sw_pos ⟨u, hu, hut⟩] at h1 h2
  have kx : ∀ q, q ≠ x → q ≠ y → x ∈ t' → y ∈ t → q ∈ t → q ∈ t' → t = t' := by
    intro q hqx hqy hxt' hyt hqt hqt'
    by_cases hxt : x ∈ t
    · exact h.eq_of_mem ht ht' hqx hqt hxt hqt' hxt'
    · exact absurd ⟨q, closed h h3 hP' ht hyt hxt hu hut huy hqt hqy, hqt'⟩ hc'
  have ky : ∀ q, q ≠ x → q ≠ y → y ∈ t' → x ∈ t → q ∈ t → q ∈ t' → t = t' := by
    intro q hqx hqy hyt' hxt hqt hqt'
    by_cases hyt : y ∈ t
    · exact h.eq_of_mem ht ht' hqy hqt hyt hqt' hyt'
    · exact absurd ⟨q, closed h h3 hP ht hxt hyt hu hut hux hqt hqx, hqt'⟩ hc'
  by_cases px : p = x
  · subst px
    rw [Equiv.swap_apply_left] at h1
    by_cases qy : q = y
    · subst qy
      rw [Equiv.swap_apply_right] at h2
      exact h.eq_of_mem ht ht' hpq h2 h1 h1' h2'
    · rw [Equiv.swap_apply_of_ne_of_ne hpq.symm qy] at h2
      exact kx q hpq.symm qy h1' h1 h2 h2'
  by_cases py : p = y
  · subst py
    rw [Equiv.swap_apply_right] at h1
    by_cases qx : q = x
    · subst qx
      rw [Equiv.swap_apply_left] at h2
      exact h.eq_of_mem ht ht' hpq h2 h1 h1' h2'
    · rw [Equiv.swap_apply_of_ne_of_ne qx hpq.symm] at h2
      exact ky q qx hpq.symm h1' h1 h2 h2'
  rw [Equiv.swap_apply_of_ne_of_ne px py] at h1
  by_cases qx : q = x
  · subst qx
    rw [Equiv.swap_apply_left] at h2
    exact kx p px py h2' h2 h1 h1'
  by_cases qy : q = y
  · subst qy
    rw [Equiv.swap_apply_right] at h2
    exact ky p px py h2' h2 h1 h1'
  rw [Equiv.swap_apply_of_ne_of_ne qx qy] at h2
  exact h.eq_of_mem ht ht' hpq h1 h2 h1' h2'

theorem sw_eq (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {x y : V} {P : Finset V}
    (hx : x ∉ P) (hy : y ∉ P)
    (hP : ∀ v ∈ P, par T x y v ∈ P) (hP' : ∀ v ∈ P, par T y x v ∈ P) {t t' : Finset V} (ht : t ∈ T)
    (ht' : t' ∈ T) {p q : V} (hpq : p ≠ q)
    (h1 : p ∈ sw x y P t) (h2 : q ∈ sw x y P t) (h1' : p ∈ sw x y P t') (h2' : q ∈ sw x y P t') :
    t = t' := by
  by_cases hc : ∃ v ∈ P, v ∈ t <;> by_cases hc' : ∃ v ∈ P, v ∈ t'
  · rw [mem_sw_pos hc] at h1 h2
    rw [mem_sw_pos hc'] at h1' h2'
    exact h.eq_of_mem ht ht' ((Equiv.swap x y).injective.ne hpq) h1 h2 h1' h2'
  · rw [mem_sw_neg hc'] at h1' h2'
    exact mixed h h3 hx hy hP hP' ht ht' hc hc' hpq h1 h2 h1' h2'
  · rw [mem_sw_neg hc] at h1 h2
    exact (mixed h h3 hx hy hP hP' ht' ht hc' hc hpq h1' h2' h1 h2).symm
  · rw [mem_sw_neg hc] at h1 h2
    rw [mem_sw_neg hc'] at h1' h2'
    exact h.eq_of_mem ht ht' hpq h1 h2 h1' h2'

theorem sw_clique (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {x y : V} {P : Finset V}
    (hx : x ∉ P) (hy : y ∉ P)
    (hP : ∀ v ∈ P, par T x y v ∈ P) (hP' : ∀ v ∈ P, par T y x v ∈ P)
    (hax : ∀ v ∈ P, G.Adj x v) (hay : ∀ v ∈ P, G.Adj y v) {t : Finset V} (ht : t ∈ T) :
    G.IsClique (sw x y P t) := by
  by_cases hc : ∃ v ∈ P, v ∈ t
  swap
  · intro p hp q hq hpq
    rw [mem_coe, mem_sw_neg hc] at hp hq
    exact h.clique t ht hp hq hpq
  obtain ⟨u, hu, hut⟩ := hc
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have huy : u ≠ y := fun h => hy (h ▸ hu)
  have kx : ∀ q, q ≠ x → q ≠ y → y ∈ t → q ∈ t → G.Adj x q := by
    intro q hqx hqy hyt hqt
    by_cases hxt : x ∈ t
    · exact h.clique t ht hxt hqt hqx.symm
    · exact hax q (closed h h3 hP' ht hyt hxt hu hut huy hqt hqy)
  have ky : ∀ q, q ≠ x → q ≠ y → x ∈ t → q ∈ t → G.Adj y q := by
    intro q hqx hqy hxt hqt
    by_cases hyt : y ∈ t
    · exact h.clique t ht hyt hqt hqy.symm
    · exact hay q (closed h h3 hP ht hxt hyt hu hut hux hqt hqx)
  intro p hp q hq hpq
  rw [mem_coe, mem_sw_pos ⟨u, hu, hut⟩] at hp hq
  by_cases px : p = x
  · subst px
    rw [Equiv.swap_apply_left] at hp
    by_cases qy : q = y
    · subst qy
      rw [Equiv.swap_apply_right] at hq
      exact h.clique t ht hq hp hpq
    · rw [Equiv.swap_apply_of_ne_of_ne hpq.symm qy] at hq
      exact kx q hpq.symm qy hp hq
  by_cases py : p = y
  · subst py
    rw [Equiv.swap_apply_right] at hp
    by_cases qx : q = x
    · subst qx
      rw [Equiv.swap_apply_left] at hq
      exact h.clique t ht hq hp hpq
    · rw [Equiv.swap_apply_of_ne_of_ne qx hpq.symm] at hq
      exact ky q qx hpq.symm hp hq
  rw [Equiv.swap_apply_of_ne_of_ne px py] at hp
  by_cases qx : q = x
  · subst qx
    rw [Equiv.swap_apply_left] at hq
    exact (kx p px py hq hp).symm
  by_cases qy : q = y
  · subst qy
    rw [Equiv.swap_apply_right] at hq
    exact (ky p px py hq hp).symm
  rw [Equiv.swap_apply_of_ne_of_ne qx qy] at hq
  exact h.clique t ht hp hq hpq

end Pareja

end Erdos1017.CliquePartitionExactValue.Cambio

namespace Erdos1017.CliquePartitionExactValue

open Cambio

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset (Finset V)}

theorem cambio (h : IsPacking G T) (h3 : ∀ t ∈ T, #t = 3) {x y : V} (hxy : x ≠ y)
    (hd : mult T y + #{w | w ≠ y ∧ ¬ G.Adj y w} + 1 ≤ mult T x) :
    ∃ T' : Finset (Finset V), IsPacking G T' ∧ (∀ t ∈ T', #t = 3) ∧ #T' = #T ∧
      mult T' x + 1 = mult T x ∧ mult T' y = mult T y + 1 ∧
      ∀ v, v ≠ x → v ≠ y → mult T' v = mult T v := by
  have ex : ∀ z z' : V, z ≠ z' → #{v ∈ (univ : Finset V) | par T z z' v ≠ v} =
      2 * #{t ∈ T | z ∈ t ∧ z' ∉ t} := by
    intro z z' hz
    rw [count h h3 hz univ fun _ _ => mem_univ _]
    congr 2
    refine filter_congr fun t ht => ?_
    constructor
    · exact fun h => h.2
    · intro hh
      refine ⟨?_, hh⟩
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by rw [h3 t ht]; norm_num : 1 < #t)
      by_cases haz : a = z
      · exact ⟨b, mem_univ _, hb, fun h => hab (haz.trans h.symm)⟩
      · exact ⟨a, mem_univ _, ha, haz⟩
  have sp : ∀ z z' : V, mult T z = #{t ∈ T | z ∈ t ∧ z' ∉ t} + #{t ∈ T | z ∈ t ∧ z' ∈ t} := by
    intro z z'
    unfold mult
    rw [← card_filter_add_card_filter_not (s := {t ∈ T | z ∈ t}) (fun t => z' ∉ t), filter_filter,
      filter_filter]
    simp
  have e1 := sp x y
  have e2 := sp y x
  have e3 : #{t ∈ T | y ∈ t ∧ x ∈ t} = #{t ∈ T | x ∈ t ∧ y ∈ t} := by
    congr 1
    exact filter_congr fun t _ => and_comm
  obtain ⟨P, hP, hcard⟩ := camino (par T x y) (par T y x) (par_par h x y) (par_par h y x)
    {w | w ≠ y ∧ ¬ G.Adj y w} (by rw [ex x y hxy, ex y x hxy.symm]; omega)
  have hc1 : ∀ v ∈ P, par T x y v ∈ P := fun v hv => (hP v hv).1
  have hc2 : ∀ v ∈ P, par T y x v ∈ P := fun v hv => (hP v hv).2.1
  have hr : ∀ v ∈ P, Rel T x y v (par T x y v) := fun v hv => rel_par (hP v hv).2.2.1
  have hxP : x ∉ P := fun hx => (hr x hx).1 rfl
  have hyP : y ∉ P := fun hy => (hr y hy).2.1 rfl
  have hax : ∀ v ∈ P, G.Adj x v := fun v hv =>
    h.clique _ (hr v hv).2.2.2.2.2 (by simp) (by simp) (hr v hv).1.symm
  have hay : ∀ v ∈ P, G.Adj y v := by
    intro v hv
    by_contra hn
    exact (hP v hv).2.2.2 (mem_filter.2 ⟨mem_univ _, (hr v hv).2.1, hn⟩)
  have c1 := count h h3 hxy P hc1
  have c2 := count h h3 hxy.symm P hc2
  have c3 : #{v ∈ P | par T x y v ≠ v} = #P := by
    rw [filter_true_of_mem fun v hv => (hP v hv).2.2.1]
  have hinj : Set.InjOn (sw x y P) T := by
    intro t ht t' ht' he
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1
      (by rw [card_sw, h3 t ht]; norm_num : 1 < #(sw x y P t))
    exact sw_eq h h3 hxP hyP hc1 hc2 ht ht' hpq hp hq (he ▸ hp) (he ▸ hq)
  have hmul : ∀ v, mult (T.image (sw x y P)) v = #{t ∈ T | v ∈ sw x y P t} := by
    intro v
    unfold mult
    rw [filter_image, card_image_of_injOn (hinj.mono fun t ht => (mem_filter.1 (mem_coe.1 ht)).1)]
  have bal : ∀ z z' : V, (z = x ∧ z' = y ∨ z = y ∧ z' = x) → #{t ∈ T | z ∈ sw x y P t} +
      #{t ∈ T | (∃ v ∈ P, v ∈ t ∧ v ≠ z) ∧ z ∈ t ∧ z' ∉ t} =
      #{t ∈ T | z ∈ t} + #{t ∈ T | (∃ v ∈ P, v ∈ t ∧ v ≠ z') ∧ z' ∈ t ∧ z ∉ t} := by
    intro z z' hz
    have hzP : z ∉ P := by rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hzP' : z' ∉ P := by rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hs : Equiv.swap x y z = z' := by
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Equiv.swap_apply_left _ _
      · exact Equiv.swap_apply_right _ _
    have hq : ∀ w ∉ P, ∀ t : Finset V, (∃ v ∈ P, v ∈ t ∧ v ≠ w) ↔ ∃ v ∈ P, v ∈ t := by
      intro w hw t
      constructor
      · rintro ⟨v, h1, h2, _⟩; exact ⟨v, h1, h2⟩
      · rintro ⟨v, h1, h2⟩; exact ⟨v, h1, h2, fun h => hw (h ▸ h1)⟩
    simp only [hq z hzP, hq z' hzP']
    simp only [card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hc : ∃ v ∈ P, v ∈ t
    · simp only [mem_sw_pos hc, hs, hc, true_and]
      by_cases a1 : z ∈ t <;> by_cases a2 : z' ∈ t <;> simp [a1, a2]
    · simp only [mem_sw_neg hc, hc, false_and]
  have b1 := bal x y (Or.inl ⟨rfl, rfl⟩)
  have b2 := bal y x (Or.inr ⟨rfl, rfl⟩)
  rw [← hmul] at b1 b2
  change _ + _ = mult T x + _ at b1
  change _ + _ = mult T y + _ at b2
  refine ⟨T.image (sw x y P), ⟨?_, ?_, ?_⟩, ?_, card_image_of_injOn hinj, by omega, by omega, ?_⟩
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    exact sw_clique h h3 hxP hyP hc1 hc2 hax hay ht
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    rw [card_sw, h3 t ht]; norm_num
  · intro K hK K' hK' hne
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hK'
    rw [card_inter_le_one_iff]
    intro p hp q hq hp' hq'
    by_contra hpq
    exact hne (by rw [sw_eq h h3 hxP hyP hc1 hc2 ht ht' hpq hp hq hp' hq'])
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    rw [card_sw, h3 t ht]
  · intro v hvx hvy
    rw [hmul]
    unfold mult
    congr 1
    exact filter_congr fun t _ => mem_sw_of_ne hvx hvy

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.LemaB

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

theorem gain_triples (h3 : ∀ T ∈ 𝓣, #T = 3) : gain 𝓣 = 2 * #𝓣 := by
  unfold gain
  rw [sum_congr rfl fun T hT => by rw [h3 T hT], sum_const, smul_eq_mul, mul_comm]

theorem sum_mult_triples (h3 : ∀ T ∈ 𝓣, #T = 3) : ∑ x, mult 𝓣 x = 3 * #𝓣 := by
  rw [sum_mult, sum_congr rfl fun T hT => h3 T hT, sum_const, smul_eq_mul, mul_comm]

end Erdos1017.CliquePartitionExactValue.LemaB

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

variable {U : Type*} [Fintype U] [DecidableEq U]

def Tri (G : SimpleGraph U) (T : Finset (Finset U)) : Prop := IsPacking G T ∧ ∀ t ∈ T, #t = 3

def HasTri (w N : ℕ) : Prop := ∃ T : Finset (Finset (Fin w)), Tri ⊤ T ∧ #T = N

theorem HasTri.mono {w N M : ℕ} (h : HasTri w N) (hM : M ≤ N) : HasTri w M := by
  obtain ⟨T, ⟨h1, h2⟩, rfl⟩ := h
  obtain ⟨T', h3, h4⟩ := exists_subset_card_eq hM
  exact ⟨T', ⟨h1.subset h3, fun t ht => h2 t (h3 ht)⟩, h4⟩

theorem Tri.sum_mult {G : SimpleGraph U} {T : Finset (Finset U)} (h : Tri G T) :
    ∑ v, mult T v = 3 * #T := LemaB.sum_mult_triples h.2

theorem Tri.mueve {T : Finset (Finset U)} (h : Tri (⊤ : SimpleGraph U) T) {x y : U}
    (hd : mult T y + 1 ≤ mult T x) :
    ∃ T' : Finset (Finset U), Tri (⊤ : SimpleGraph U) T' ∧ #T' = #T ∧
      mult T' x + 1 = mult T x ∧ mult T' y = mult T y + 1 ∧
      ∀ v, v ≠ x → v ≠ y → mult T' v = mult T v := by
  have hxy : x ≠ y := by rintro rfl; omega
  have h0 : #{w | w ≠ y ∧ ¬ (⊤ : SimpleGraph U).Adj y w} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w _ hw
    exact hw.2 hw.1.symm
  obtain ⟨T', h1, h2, h3, h4⟩ := cambio h.1 h.2 hxy (by rw [h0]; exact hd)
  exact ⟨T', ⟨h1, h2⟩, h3, h4⟩

theorem sum_two {F F' : U → ℕ} {x y : U} (hxy : x ≠ y) (h : ∀ v, v ≠ x → v ≠ y → F' v = F v) :
    ∑ v, F' v + (F x + F y) = ∑ v, F v + (F' x + F' y) := by
  have h1 : ∀ f : U → ℕ, ∑ v, f v = ∑ v ∈ univ \ {x, y}, f v + (f x + f y) := by
    intro f
    rw [← sum_pair hxy, sum_sdiff (subset_univ _)]
  have h2 : ∑ v ∈ univ \ {x, y}, F' v = ∑ v ∈ univ \ {x, y}, F v := by
    refine sum_congr rfl fun v hv => ?_
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
    exact h v hv.2.1 hv.2.2
  have h3 := h1 F
  have h4 := h1 F'
  omega

theorem exists_top (τ : U → ℕ) (w : ℕ) (hw : w ≤ Fintype.card U) :
    ∃ W : Finset U, #W = w ∧ ∀ x ∈ W, ∀ y ∉ W, τ y ≤ τ x := by
  induction w with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ w ih =>
    obtain ⟨W, h1, h2⟩ := ih (by omega)
    have h3 : (Wᶜ).Nonempty := by
      rw [← card_pos, card_compl]; omega
    obtain ⟨z, hz, hmax⟩ := exists_max_image Wᶜ τ h3
    have hz' : z ∉ W := mem_compl.1 hz
    refine ⟨insert z W, by rw [card_insert_of_notMem hz', h1], ?_⟩
    intro x hx y hy
    rw [mem_insert, not_or] at hy
    rcases mem_insert.1 hx with rfl | hx
    · exact hmax y (mem_compl.2 hy.2)
    · exact h2 x hx y hy.2

theorem parejo {T₀ : Finset (Finset U)} (h₀ : Tri (⊤ : SimpleGraph U) T₀) {W E : Finset U}
    (hE : E ⊆ W) (hs : ∀ v ∉ W, mult T₀ v = 0) {c d : ℕ} (hN : 3 * #T₀ = c * #W + d)
    (hEd : #E = d) (hd : d < #W) :
    ∃ T : Finset (Finset U), Tri (⊤ : SimpleGraph U) T ∧ #T = #T₀ ∧ (∀ v ∉ W, mult T v = 0) ∧
      (∀ v ∈ E, mult T v = c + 1) ∧ ∀ v ∈ W, v ∉ E → mult T v = c := by
  classical
  let pot : Finset (Finset U) → ℕ := fun T =>
    ∑ v, (3 * mult T v ^ 2 + if v ∈ E then 0 else mult T v)
  obtain ⟨T, hT, hmin⟩ := exists_min_image
    ({T | Tri (⊤ : SimpleGraph U) T ∧ #T = #T₀ ∧ ∀ v ∉ W, mult T v = 0} : Finset (Finset (Finset U)))
    pot ⟨T₀, mem_filter.2 ⟨mem_univ _, h₀, rfl, hs⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hT hmin
  obtain ⟨h1, h2, h3⟩ := hT
  have step : ∀ x ∈ W, ∀ y ∈ W, mult T y + 1 ≤ mult T x →
      mult T x = mult T y + 1 ∧ ¬ (x ∉ E ∧ y ∈ E) := by
    intro x hx y hy hxy
    have hne : x ≠ y := by rintro rfl; omega
    obtain ⟨T', h1', h2', a1, a2, a3⟩ := h1.mueve hxy
    have h4 := hmin T' ⟨h1', h2'.trans h2, fun v hv => by
      rw [a3 v (fun h => hv (h ▸ hx)) (fun h => hv (h ▸ hy)), h3 v hv]⟩
    have h5 := sum_two (F := fun v => 3 * mult T v ^ 2 + if v ∈ E then 0 else mult T v)
      (F' := fun v => 3 * mult T' v ^ 2 + if v ∈ E then 0 else mult T' v) hne
      (fun v hvx hvy => by simp only [a3 v hvx hvy])
    change pot T ≤ pot T' at h4
    change pot T' + _ = pot T + _ at h5
    obtain ⟨a, ha⟩ : ∃ a, mult T x = mult T y + 1 + a := ⟨mult T x - mult T y - 1, by omega⟩
    have a1' : mult T' x = mult T y + a := by omega
    rw [a1', a2, ha] at h5
    constructor
    · by_contra hc
      have ha0 : 1 ≤ a := by omega
      split_ifs at h5 <;> nlinarith
    · rintro ⟨hx', hy'⟩
      rw [if_neg hx', if_pos hy', if_neg hx', if_pos hy'] at h5
      nlinarith
  have hsum : ∑ v ∈ W, mult T v = c * #W + d := by
    rw [← hN, ← h2, ← h1.sum_mult]
    exact sum_subset (subset_univ W) fun v _ hv => h3 v hv
  have hge : ∀ v ∈ W, c ≤ mult T v := by
    intro v hv
    by_contra hc
    have h4 : ∑ x ∈ W, mult T x < ∑ x ∈ W, c := by
      refine sum_lt_sum (fun x hx => ?_) ⟨v, hv, by omega⟩
      by_contra hx'
      have := (step x hx v hv (by omega)).1
      omega
    rw [sum_const, smul_eq_mul, hsum, mul_comm] at h4
    omega
  have hE1 : ∀ v ∈ E, c + 1 ≤ mult T v := by
    intro v hv
    by_contra hc
    have hvW := hE hv
    have hvc : mult T v = c := by have := hge v hvW; omega
    have h4 : ∀ x ∈ W, mult T x ≤ c + if x ∈ E.erase v then 1 else 0 := by
      intro x hx
      by_cases hxv : mult T v + 1 ≤ mult T x
      · have h5 := step x hx v hvW hxv
        have h6 : x ∈ E := by
          by_contra h6
          exact h5.2 ⟨h6, hv⟩
        rw [if_pos (mem_erase.2 ⟨by rintro rfl; omega, h6⟩)]
        omega
      · split_ifs <;> omega
    have h5 := sum_le_sum h4
    rw [sum_add_distrib, sum_const, smul_eq_mul, hsum, ← sum_filter, sum_const, smul_eq_mul,
      mul_one, mul_comm] at h5
    have h6 : #({x ∈ W | x ∈ E.erase v} : Finset U) ≤ #(E.erase v) :=
      card_le_card fun x hx => (mem_filter.1 hx).2
    rw [card_erase_of_mem hv] at h6
    have h7 : 0 < #E := card_pos.2 ⟨v, hv⟩
    omega
  have hle : ∀ v ∈ W, mult T v = c + if v ∈ E then 1 else 0 := by
    have h4 : ∀ v ∈ W, c + (if v ∈ E then 1 else 0) ≤ mult T v := by
      intro v hv
      split_ifs with h
      · exact hE1 v h
      · exact hge v hv
    have h5 : ∑ v ∈ W, (c + if v ∈ E then 1 else 0) = ∑ v ∈ W, mult T v := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, hsum, ← sum_filter, sum_const, smul_eq_mul,
        mul_one, mul_comm, filter_mem_eq_inter, inter_eq_right.2 hE, hEd]
    exact fun v hv => ((sum_eq_sum_iff_of_le h4).1 h5 v hv).symm
  refine ⟨T, h1, h2, h3, fun v hv => ?_, fun v hv hv' => ?_⟩
  · rw [hle v (hE hv), if_pos hv]
  · rw [hle v hv, if_neg hv', add_zero]

theorem grados {w N : ℕ} (h₀ : HasTri w N) (hw0 : 0 < w) (hw : w ≤ Fintype.card U) (τ : U → ℕ)
    (hsum : ∑ v, τ v = 3 * N) (h1 : ∀ v, τ v ≤ 3 * N / w + 1)
    (h2 : #{v | τ v = 3 * N / w + 1} ≤ 3 * N % w) :
    ∃ T : Finset (Finset U), Tri (⊤ : SimpleGraph U) T ∧ #T = N ∧ ∀ v, mult T v = τ v := by
  classical
  obtain ⟨T₀, hT₀, hN⟩ := h₀
  obtain ⟨W, hW, htop⟩ := exists_top τ w hw
  set c := 3 * N / w with hc
  set d := 3 * N % w with hd
  have hdw : d < w := Nat.mod_lt _ hw0
  let g : Fin w ↪ U := ⟨fun i => ((W.equivFinOfCardEq hW).symm i).1, fun a b hab =>
    (W.equivFinOfCardEq hW).symm.injective (Subtype.ext hab)⟩
  have hg : ∀ i, g i ∈ W := fun i => ((W.equivFinOfCardEq hW).symm i).2
  have hA : ({v | τ v = c + 1} : Finset U) ⊆ W := by
    intro v hv
    by_contra hvW
    have hv' := (mem_filter.1 hv).2
    have h3 : W ⊆ ({v | τ v = c + 1} : Finset U) := by
      intro x hx
      refine mem_filter.2 ⟨mem_univ _, le_antisymm (h1 x) ?_⟩
      have := htop x hx v hvW
      omega
    have := card_le_card h3
    omega
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_subsuperset_card_eq hA h2 (by omega)
  obtain ⟨T₁, k1, k2, k3, k4, k5⟩ := parejo (T₀ := LemaA.lift g T₀) (W := W) (E := E)
    ⟨LemaA.isPacking_lift hT₀.1 fun a b hab => g.injective.ne hab, fun t ht => by
      obtain ⟨L, hL, rfl⟩ := LemaA.mem_lift.1 ht
      rw [card_map, hT₀.2 L hL]⟩ hE2
    (fun v hv => LemaA.mult_lift_of_notMem g T₀ fun a ha => hv (ha ▸ hg a)) (c := c) (d := d)
    (by rw [LemaA.card_lift, hN, hW, mul_comm c w]; exact (Nat.div_add_mod _ _).symm) hE3 (by omega)
  rw [LemaA.card_lift, hN] at k2
  have k6 : ∀ v ∈ W, τ v ≤ mult T₁ v := by
    intro v hv
    by_cases hvE : v ∈ E
    · rw [k4 v hvE]; exact h1 v
    · rw [k5 v hv hvE]
      have h3 := h1 v
      have h4 : τ v ≠ c + 1 := fun h => hvE (hE1 (mem_filter.2 ⟨mem_univ _, h⟩))
      omega
  obtain ⟨T, hT, hmin⟩ := exists_min_image
    ({T | Tri (⊤ : SimpleGraph U) T ∧ #T = N ∧ (∀ v ∈ W, τ v ≤ mult T v) ∧
      ∀ v ∉ W, mult T v ≤ τ v} : Finset (Finset (Finset U)))
    (fun T => ∑ v ∈ W, mult T v) ⟨T₁, by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨k1, k2, k6, fun v hv => by rw [k3 v hv]; exact Nat.zero_le _⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hT hmin
  obtain ⟨m1, m2, m3, m4⟩ := hT
  refine ⟨T, m1, m2, ?_⟩
  have hs : ∑ v, mult T v = ∑ v, τ v := by rw [m1.sum_mult, m2, hsum]
  by_contra hne
  rw [not_forall] at hne
  have hx : ∃ x, τ x < mult T x := by
    by_contra hc'
    push Not at hc'
    obtain ⟨v, hv⟩ := hne
    exact absurd hs (sum_lt_sum (fun x _ => hc' x) ⟨v, mem_univ _, by have := hc' v; omega⟩).ne
  have hy : ∃ y, mult T y < τ y := by
    by_contra hc'
    push Not at hc'
    obtain ⟨v, hv⟩ := hne
    exact absurd hs.symm
      (sum_lt_sum (fun x _ => hc' x) ⟨v, mem_univ _, by have := hc' v; omega⟩).ne
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  have hxW : x ∈ W := by
    by_contra h
    have := m4 x h
    omega
  have hyW : y ∉ W := by
    intro h
    have := m3 y h
    omega
  have hxy := htop x hxW y hyW
  obtain ⟨T', h1', h2', a1, a2, a3⟩ := m1.mueve (x := x) (y := y) (by omega)
  have h4 := hmin T' ⟨h1', h2'.trans m2, fun v hv => by
    by_cases hvx : v = x
    · subst hvx; omega
    · rw [a3 v hvx fun h => hyW (h ▸ hv)]; exact m3 v hv, fun v hv => by
    by_cases hvy : v = y
    · subst hvy; omega
    · rw [a3 v (fun h => hv (h ▸ hxW)) hvy]; exact m4 v hv⟩
  have h5 : ∑ v ∈ W, mult T' v < ∑ v ∈ W, mult T v := by
    refine sum_lt_sum (fun v hv => ?_) ⟨x, hxW, by omega⟩
    by_cases hvx : v = x
    · subst hvx; omega
    · rw [a3 v hvx fun h => hyW (h ▸ hv)]
  omega

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.LemaB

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

end Erdos1017.CliquePartitionExactValue.LemaB

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

variable {U : Type*} [Fintype U] [DecidableEq U]

def nd (H : SimpleGraph U) [DecidableRel H.Adj] (v : U) : ℕ := #{w | w ≠ v ∧ ¬ H.Adj v w}

theorem dg_add_nd (H : SimpleGraph U) [DecidableRel H.Adj] (v : U) :
    dg H univ v + nd H v + 1 = Fintype.card U := by
  have h := dg_add_ndg (G := H) univ v
  have h1 : ({w | ¬ H.Adj v w} : Finset U) = insert v ({w | w ≠ v ∧ ¬ H.Adj v w} : Finset U) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases hw : w = v
      · exact Or.inl hw
      · exact Or.inr ⟨hw, h⟩
    · rintro (rfl | h)
      · exact H.loopless.irrefl _
      · exact h.2
  have h2 : ndg H univ v = nd H v + 1 := by
    unfold ndg nd
    rw [h1, card_insert_of_notMem (by simp)]
  rw [h2, card_univ] at h
  omega

section Lema3

variable {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {r M : ℕ} {N : Finset U}
  {F : U → Finset U}

theorem borrar (hF1 : ∀ z, ∀ w ∈ F z, w ≠ z ∧ ¬ H.Adj z w) (hF2 : ∀ z ∉ N, F z = ∅)
    (hcov : ∀ x y, x ≠ y → ¬ H.Adj x y → y ∈ F x ∨ x ∈ F y)
    (hc : ∀ v, nd H v + ρ v + 1 ≤ r) {T₀ : Finset (Finset U)} (hT₀ : Tri (⊤ : SimpleGraph U) T₀)
    (hcard : #T₀ = M + ∑ z, #(F z)) (hdeg : ∀ z ∈ N, mult T₀ z + ρ z = r) :
    ∃ T : Finset (Finset U), Tri H T ∧ #T = M ∧ ∀ z ∈ N, mult T z + ρ z + #(F z) ≤ r := by
  have hFnd : ∀ z, #(F z) ≤ nd H z := fun z =>
    card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, hF1 z w hw⟩
  have hA : ∀ z, #{t ∈ T₀ | z ∈ t ∧ ∃ w ∈ F z, w ∈ t} ≤ #(F z) := by
    intro z
    have h1 : ({t ∈ T₀ | z ∈ t ∧ ∃ w ∈ F z, w ∈ t} : Finset (Finset U)) ⊆
        (F z).biUnion fun w => {t ∈ T₀ | z ∈ t ∧ w ∈ t} := by
      intro t ht
      obtain ⟨h1, h2, w, h3, h4⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨w, h3, mem_filter.2 ⟨h1, h2, h4⟩⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    rw [card_eq_sum_ones]
    refine sum_le_sum fun w hw => card_le_one.2 ?_
    intro t ht t' ht'
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    obtain ⟨h1', h2', h3'⟩ := mem_filter.1 ht'
    exact hT₀.1.eq_of_mem h1 h1' (hF1 z w hw).1 h3 h2 h3' h2'
  have hC : ∀ z, ∃ C ⊆ ({t ∈ T₀ | z ∈ t} : Finset (Finset U)),
      ({t ∈ T₀ | z ∈ t ∧ ∃ w ∈ F z, w ∈ t} : Finset (Finset U)) ⊆ C ∧ #C = #(F z) := by
    intro z
    have h1 : #(F z) ≤ #{t ∈ T₀ | z ∈ t} := by
      by_cases hz : z ∈ N
      · have h2 := hdeg z hz
        have h3 := hc z
        have h4 := hFnd z
        change #(F z) ≤ mult T₀ z
        omega
      · rw [hF2 z hz]; simp
    obtain ⟨C, h2, h3, h4⟩ := exists_subsuperset_card_eq
      (show ({t ∈ T₀ | z ∈ t ∧ ∃ w ∈ F z, w ∈ t} : Finset (Finset U)) ⊆ {t ∈ T₀ | z ∈ t} from
        fun t ht => mem_filter.2 ⟨(mem_filter.1 ht).1, (mem_filter.1 ht).2.1⟩) (hA z) h1
    exact ⟨C, h3, h2, h4⟩
  choose C hC1 hC2 hC3 using hC
  obtain ⟨X, hX1, hX2, hX3⟩ := exists_subsuperset_card_eq
    (show univ.biUnion C ⊆ T₀ from fun t ht => by
      obtain ⟨z, _, hz⟩ := mem_biUnion.1 ht
      exact (mem_filter.1 (hC1 z hz)).1)
    (show #(univ.biUnion C) ≤ ∑ z, #(F z) from
      card_biUnion_le.trans (sum_le_sum fun z _ => (hC3 z).le)) (by omega)
  have hCX : ∀ z, C z ⊆ X := fun z t ht => hX1 (mem_biUnion.2 ⟨z, mem_univ _, ht⟩)
  have hsub : IsPacking (⊤ : SimpleGraph U) (T₀ \ X) := hT₀.1.subset sdiff_subset
  refine ⟨T₀ \ X, ⟨⟨?_, hsub.two_le, hsub.inter⟩, fun t ht => hT₀.2 t (mem_sdiff.1 ht).1⟩, ?_, ?_⟩
  · intro t ht x hx y hy hxy
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    by_contra hn
    rcases hcov x y hxy hn with h3 | h3
    · exact h2 (hCX x (hC2 x (mem_filter.2 ⟨h1, hx, y, h3, hy⟩)))
    · exact h2 (hCX y (hC2 y (mem_filter.2 ⟨h1, hy, x, h3, hx⟩)))
  · rw [card_sdiff_of_subset hX2]; omega
  · intro z hz
    have h1 : #({t ∈ T₀ \ X | z ∈ t} ∪ C z) ≤ #{t ∈ T₀ | z ∈ t} := by
      refine card_le_card (union_subset (fun t ht => ?_) (hC1 z))
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨(mem_sdiff.1 h1).1, h2⟩
    rw [card_union_of_disjoint, hC3] at h1
    · have h2 := hdeg z hz
      unfold mult at h2 ⊢
      omega
    · rw [disjoint_left]
      intro t ht ht'
      exact (mem_sdiff.1 (mem_filter.1 ht).1).2 (hCX z ht')

theorem faltantes (hF1 : ∀ z, ∀ w ∈ F z, w ≠ z ∧ ¬ H.Adj z w) (hF2 : ∀ z ∉ N, F z = ∅)
    (hcov : ∀ x y, x ≠ y → ¬ H.Adj x y → y ∈ F x ∨ x ∈ F y) (hρ : ∀ v ∉ N, ρ v = 0)
    (hc : ∀ v, nd H v + ρ v + 1 ≤ r)
    (hM : Fintype.card U * r ≤ 3 * M + ∑ z, #(F z) + ∑ v, ρ v)
    {T₀ : Finset (Finset U)} (hT₀ : Tri (⊤ : SimpleGraph U) T₀)
    (hcard : #T₀ = M + ∑ z, #(F z)) (hdeg : ∀ z ∈ N, mult T₀ z + ρ z = r) :
    ∃ T : Finset (Finset U), Tri H T ∧ #T = M ∧ ∀ v, r ≤ mult T v + nd H v + ρ v := by
  classical
  have hFnd : ∀ z, #(F z) ≤ nd H z := fun z =>
    card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, hF1 z w hw⟩
  obtain ⟨T₁, h1, h2, h3⟩ := borrar hF1 hF2 hcov hc hT₀ hcard hdeg
  obtain ⟨T, hT, hmin⟩ := exists_min_image
    ({T | Tri H T ∧ #T = M ∧ ∀ z ∈ N, mult T z + ρ z + #(F z) ≤ r} : Finset (Finset (Finset U)))
    (fun T => ∑ v, (r - (nd H v + ρ v) - mult T v)) ⟨T₁, mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hT hmin
  obtain ⟨m1, m2, m3⟩ := hT
  refine ⟨T, m1, m2, ?_⟩
  by_contra hne
  rw [not_forall] at hne
  obtain ⟨y, hy⟩ := hne
  have hx : ∃ x ∉ N, r ≤ mult T x ∧ r + 1 ≤ mult T x + nd H x := by
    by_contra hno
    have hno' : ∀ x ∉ N, mult T x ≤ r := by
      intro x hx
      by_contra hc'
      exact hno ⟨x, hx, by omega, by omega⟩
    have h4 : ∑ v, (mult T v + ρ v + #(F v)) < ∑ _v : U, r := by
      refine sum_lt_sum (fun v _ => ?_) ⟨y, mem_univ _, ?_⟩
      · by_cases hv : v ∈ N
        · exact m3 v hv
        · rw [hρ v hv, hF2 v hv, card_empty]
          exact hno' v hv
      · have := hFnd y
        omega
    rw [sum_add_distrib, sum_add_distrib, m1.sum_mult, m2, sum_const, card_univ, smul_eq_mul] at h4
    omega
  obtain ⟨x, hxN, hx1, hx2⟩ := hx
  have hxy : x ≠ y := by rintro rfl; omega
  obtain ⟨T', a0, a0', a1, a2, a3, a4⟩ := cambio m1.1 m1.2 hxy (by
    change mult T y + nd H y + 1 ≤ mult T x
    omega)
  have h4 := hmin T' ⟨⟨a0, a0'⟩, a1.trans m2, fun z hz => by
    by_cases hzy : z = y
    · subst hzy
      have := hFnd z
      omega
    · rw [a4 z (fun h => hxN (h ▸ hz)) hzy]; exact m3 z hz⟩
  have h5 : ∑ v, (r - (nd H v + ρ v) - mult T' v) < ∑ v, (r - (nd H v + ρ v) - mult T v) := by
    refine sum_lt_sum (fun v _ => ?_) ⟨y, mem_univ _, by omega⟩
    by_cases hvx : v = x
    · subst hvx; omega
    · by_cases hvy : v = y
      · subst hvy; omega
      · rw [a4 v hvx hvy]
  omega

end Lema3

section Lema4

theorem completa {H : SimpleGraph U} [DecidableRel H.Adj] {T : Finset (Finset U)} (h : Tri H T) :
    ∃ 𝒥 : Finset (Finset U), IsPacking H 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 3) ∧
      (∀ v, mult 𝒥 v + mult T v = dg H univ v) ∧ gain 𝒥 + #T = #(pairs H univ) := by
  set P := {p ∈ pairs H univ | ¬ ∃ K ∈ T, p ⊆ K} with hP
  have h1 : IsPacking H P := (isPacking_pairs univ).subset (filter_subset _ _)
  have h2 := h.1.union h1 (by
    rintro x y hxy hu ⟨p, hp, hx, hy⟩
    obtain ⟨K, hK, hxK, hyK⟩ := hu
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    refine hp2 ⟨K, hK, ?_⟩
    obtain ⟨a, b, rfl, _, _, _⟩ := exists_of_mem_pairs hp1
    have : ({x, y} : Finset U) = {a, b} := by
      refine eq_of_subset_of_card_le ?_ (by rw [card_pair hxy]; exact card_le_two)
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [← this]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption)
  have h3 := h.1.card_used_pairs univ fun K _ => subset_univ K
  have h4 : ∑ K ∈ T, (#K).choose 2 = 3 * #T := by
    rw [sum_congr rfl fun K hK => by rw [h.2 K hK], sum_const, smul_eq_mul, mul_comm]
    rfl
  have h5 := card_filter_add_card_filter_not (s := pairs H univ) (fun p => ∃ K ∈ T, p ⊆ K)
  have h6 : gain P = #P := by
    unfold gain
    rw [sum_congr rfl fun p hp => by rw [(mem_pairs.1 (mem_filter.1 hp).1).2.1], sum_const,
      smul_eq_mul]
    simp
  refine ⟨T ∪ P, h2.1, ?_, ?_, ?_⟩
  · intro J hJ
    rcases mem_union.1 hJ with hJ | hJ
    · exact (h.2 J hJ).le
    · rw [(mem_pairs.1 (mem_filter.1 hJ).1).2.1]; norm_num
  · intro v
    have h7 := mult_union h2.2 v
    have h8 := LemaA.mult_filter_add (pairs H univ) (fun p => ∃ K ∈ T, p ⊆ K) v
    have h9 := LemaA.mult_used_pairs h.1 h.2 v
    rw [mult_pairs (mem_univ v)] at h8
    rw [← hP] at h8
    omega
  · rw [gain_union h2.2, h6, LemaB.gain_triples h.2]
    rw [← hP] at h5
    omega

def Fam (H : SimpleGraph U) [DecidableRel H.Adj] (ρ : U → ℕ) (D m : ℕ) : Prop :=
  ∃ 𝒥 : Finset (Finset U), IsPacking H 𝒥 ∧ (∀ J ∈ 𝒥, #J ≤ 4) ∧ (∀ v, mult 𝒥 v ≤ D + ρ v) ∧
    #(pairs H univ) ≤ gain 𝒥 + m

theorem card_adj (H : SimpleGraph U) [DecidableRel H.Adj] :
    #{p : U × U | H.Adj p.1 p.2} = 2 * #(pairs H univ) := by
  rw [two_mul_card_pairs, ← univ_product_univ, card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

theorem Fam.podar {H H' : SimpleGraph U} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hH : ∀ x y, H.Adj x y → H'.Adj x y) {ρ ρ' : U → ℕ} (hρ : ∀ v, ρ' v ≤ ρ v) {D m : ℕ}
    (h : Fam H' ρ' D m) : Fam H ρ D m := by
  obtain ⟨𝒥, h1, h2, h3, h4⟩ := h
  have hK : ∀ A : Finset U, ∃ K ⊆ A, H.IsClique K ∧ 2 * #A ≤ 2 * #K + #(LemaB.nadj H A) :=
    fun A => LemaB.exists_clique H _ A rfl
  choose K hK1 hK2 hK3 using hK
  have hinj : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ x ∈ K J, ∀ y ∈ K J, x ≠ y → x ∈ K J' → y ∈ K J' → J = J' :=
    fun J hJ J' hJ' x hx y hy hxy hx' hy' =>
      h1.eq_of_mem hJ hJ' hxy (hK1 J hx) (hK1 J hy) (hK1 J' hx') (hK1 J' hy')
  set 𝒥₀ := {J ∈ 𝒥 | 2 ≤ #(K J)} with h𝒥₀
  have hinj' : Set.InjOn K 𝒥₀ := by
    intro J hJ J' hJ' he
    obtain ⟨hJ1, hJ2⟩ := mem_filter.1 (mem_coe.1 hJ)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hJ2
    exact hinj J hJ1 J' (mem_filter.1 (mem_coe.1 hJ')).1 x hx y hy hxy (he ▸ hx) (he ▸ hy)
  refine ⟨𝒥₀.image K, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨J, _, rfl⟩ := mem_image.1 hL
    exact hK2 J
  · intro L hL
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hL
    exact (mem_filter.1 hJ).2
  · intro L hL L' hL' hne
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hL
    obtain ⟨J', hJ', rfl⟩ := mem_image.1 hL'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hne (by rw [hinj J (mem_filter.1 hJ).1 J' (mem_filter.1 hJ').1 x hx y hy hxy hx' hy'])
  · intro L hL
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hL
    exact (card_le_card (hK1 J)).trans (h2 J (mem_filter.1 hJ).1)
  · intro v
    refine le_trans ?_ ((h3 v).trans (Nat.add_le_add_left (hρ v) D))
    unfold mult
    rw [filter_image]
    refine card_image_le.trans (card_le_card fun J hJ => ?_)
    obtain ⟨hJ1, hJ2⟩ := mem_filter.1 hJ
    exact mem_filter.2 ⟨(mem_filter.1 hJ1).1, hK1 J hJ2⟩
  · have g1 : gain (𝒥₀.image K) = ∑ J ∈ 𝒥, if 2 ≤ #(K J) then #(K J) - 1 else 0 := by
      unfold gain
      rw [sum_image hinj', h𝒥₀, sum_filter]
    have g2 : 2 * gain 𝒥 ≤ 2 * gain (𝒥₀.image K) + ∑ J ∈ 𝒥, #(LemaB.nadj H J) := by
      rw [g1, gain, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun J _ => ?_
      have := hK3 J
      split_ifs <;> omega
    have g3 : ∑ J ∈ 𝒥, #(LemaB.nadj H J) ≤ #{p : U × U | H'.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2} := by
      rw [← card_biUnion]
      · refine card_le_card fun p hp => ?_
        obtain ⟨J, hJ, hp⟩ := mem_biUnion.1 hp
        have hp' := (LemaB.mem_nadj H).1 hp
        exact mem_filter.2 ⟨mem_univ _, h1.clique J hJ hp'.1.1 hp'.1.2 hp'.2.1, hp'.2.2⟩
      · intro J hJ J' hJ' hne
        change Disjoint (LemaB.nadj H J) (LemaB.nadj H J')
        rw [disjoint_left]
        intro p hp hp'
        have a := (LemaB.mem_nadj H).1 hp
        have a' := (LemaB.mem_nadj H).1 hp'
        exact hne (h1.eq_of_mem hJ hJ' a.2.1 a.1.1 a.1.2 a'.1.1 a'.1.2)
    have g4 : #{p : U × U | H'.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2} + #{p : U × U | H.Adj p.1 p.2} =
        #{p : U × U | H'.Adj p.1 p.2} := by
      rw [← card_filter_add_card_filter_not (s := {p : U × U | H'.Adj p.1 p.2})
        (fun p => ¬ H.Adj p.1 p.2), filter_filter, filter_filter]
      congr 2
      refine filter_congr fun p _ => ?_
      rw [not_not]
      exact ⟨fun h => ⟨hH _ _ h, h⟩, fun h => h.2⟩
    rw [card_adj, card_adj] at g4
    omega

end Lema4

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem exists_sub (N : Finset U) (ρ : U → ℕ) (q : ℕ) (hq : q ≤ ∑ z ∈ N, ρ z) :
    ∃ ρ' : U → ℕ, (∀ v, ρ' v ≤ ρ v) ∧ (∀ v ∉ N, ρ' v = 0) ∧ ∑ v, ρ' v = q := by
  induction q with
  | zero => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨ρ', h1, h2, h3⟩ := ih (by omega)
    have h4 : ∑ v ∈ N, ρ' v = q := by
      rw [← h3]
      exact sum_subset (subset_univ N) fun v _ hv => h2 v hv
    obtain ⟨v, hv, hlt⟩ := exists_lt_of_sum_lt (show ∑ z ∈ N, ρ' z < ∑ z ∈ N, ρ z by omega)
    refine ⟨Function.update ρ' v (ρ' v + 1), fun x => ?_, fun x hx => ?_, ?_⟩
    · by_cases hxv : x = v
      · subst hxv; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hxv]; exact h1 x
    · rw [Function.update_of_ne (by rintro rfl; exact hx hv)]; exact h2 x hx
    · rw [sum_update_of_mem (mem_univ v), ← h3, ← add_sum_erase univ ρ' (mem_univ v),
        sdiff_singleton_eq_erase]
      omega

theorem repartir {A : Finset U} (hA : 0 < #A) (g : ℕ) :
    ∃ f : U → ℕ, (∀ v ∉ A, f v = 0) ∧ ∑ v, f v = g ∧ (∀ v, f v ≤ g / #A + 1) ∧
      #{v | f v = g / #A + 1} ≤ g % #A := by
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (Nat.mod_lt g hA).le
  refine ⟨fun v => if v ∈ A then g / #A + (if v ∈ B then 1 else 0) else 0, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [if_neg hv]
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib, sum_const, smul_eq_mul,
      ← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_eq_right.2 hB, hBc]
    exact Nat.div_add_mod _ _
  · intro v
    generalize g / #A = c
    simp only
    split_ifs <;> omega
  · rw [← hBc]
    refine card_le_card fun v hv => ?_
    have h := (mem_filter.1 hv).2
    by_contra hvB
    simp only [if_neg hvB] at h
    split_ifs at h
    omega

def sin (X : Finset (Finset U)) : SimpleGraph U where
  Adj x y := x ≠ y ∧ ({x, y} : Finset U) ∉ X
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (X : Finset (Finset U)) : DecidableRel (sin X).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ({x, y} : Finset U) ∉ X))

def Cabe (u n₁ r Q M m : ℕ) : Prop :=
  ∃ w, 0 < w ∧ w ≤ u ∧ HasTri w (M + m) ∧
    (r + (3 * (M + m) + (Q - m) - u * r) / n₁ < 3 * (M + m) / w ∨
      r + (3 * (M + m) + (Q - m) - u * r) / n₁ = 3 * (M + m) / w ∧
      (3 * (M + m) + (Q - m) - u * r) % n₁ ≤ 3 * (M + m) % w)

theorem cerca {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D r Q M : ℕ} {N : Finset U}
    (hr : D + r + 1 = Fintype.card U) (hc : ∀ v, nd H v + ρ v + 1 ≤ r)
    (hQ : Q ≤ #{p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} + ∑ z ∈ N, ρ z) (hN : #N < Fintype.card U)
    (hM : Fintype.card U * r ≤ 3 * M + Q)
    (hnum : ∀ m ≤ Q, Cabe (Fintype.card U) (Fintype.card U - #N) r Q M m) : Fam H ρ D M := by
  classical
  obtain ⟨X, hX1, hX2⟩ := exists_subset_card_eq
    (show min Q #{p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} ≤ #{p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} from
      min_le_right _ _)
  obtain ⟨ρ', hρ1, hρ2, hρ3⟩ := exists_sub N ρ (Q - #X) (by omega)
  have hXQ : #X ≤ Q := by omega
  have ha : ∀ p : Finset U, ∃ z, p ∈ X → z ∈ N ∧ z ∈ p := by
    intro p
    by_cases hp : p ∈ X
    · obtain ⟨z, hz⟩ := (mem_filter.1 (hX1 hp)).2
      exact ⟨z, fun _ => hz⟩
    · obtain ⟨z⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
      exact ⟨z, fun h => absurd h hp⟩
  choose a ha using ha
  let F : U → Finset U := fun z => {w | w ≠ z ∧ ({z, w} : Finset U) ∈ X ∧ a {z, w} = z}
  have hle : ∀ x y, H.Adj x y → (sin X).Adj x y := by
    intro x y hxy
    refine ⟨hxy.ne, fun h => ?_⟩
    have := (pair_mem_pairs.1 (mem_filter.1 (hX1 h)).1).2.2
    exact ((SimpleGraph.compl_adj _ _ _).1 this).2 hxy
  have hnd : ∀ v, nd (sin X) v ≤ nd H v := by
    intro v
    refine card_le_card fun w hw => ?_
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨mem_univ _, h1, fun h => h2 (hle v w h)⟩
  have hF1 : ∀ z, ∀ w ∈ F z, w ≠ z ∧ ¬ (sin X).Adj z w := by
    intro z w hw
    obtain ⟨_, h1, h2, _⟩ := mem_filter.1 hw
    exact ⟨h1, fun h => h.2 h2⟩
  have hF2 : ∀ z ∉ N, F z = ∅ := by
    intro z hz
    refine filter_eq_empty_iff.2 fun w _ h => hz ?_
    rw [← h.2.2]
    exact (ha _ h.2.1).1
  have hF3 : ∑ z, #(F z) = #X := by
    rw [card_eq_sum_card_fiberwise (f := a) (t := univ) (s := X) (fun _ _ => mem_coe.2 (mem_univ _))]
    refine sum_congr rfl fun z _ => ?_
    refine card_bij (fun w _ => {z, w}) ?_ ?_ ?_
    · intro w hw
      obtain ⟨_, _, h2, h3⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨h2, h3⟩
    · intro w hw w' hw' h
      have h1 := (mem_filter.1 hw).2.1
      have h2 : w ∈ ({z, w'} : Finset U) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 h1
      · exact h2
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h3 := (ha p h1).2
      rw [h2] at h3
      obtain ⟨x, y, rfl, _, _, hxy⟩ := exists_of_mem_pairs (mem_filter.1 (hX1 h1)).1
      simp only [mem_insert, mem_singleton] at h3
      rcases h3 with h3 | h3
      · subst h3
        exact ⟨y, mem_filter.2 ⟨mem_univ _, hxy.ne', h1, h2⟩, rfl⟩
      · subst h3
        refine ⟨x, mem_filter.2 ⟨mem_univ _, hxy.ne, ?_, ?_⟩, pair_comm _ _⟩
        · rw [pair_comm]; exact h1
        · rw [pair_comm]; exact h2
  have hcov : ∀ x y, x ≠ y → ¬ (sin X).Adj x y → y ∈ F x ∨ x ∈ F y := by
    intro x y hxy h
    have h1 : ({x, y} : Finset U) ∈ X := by
      by_contra h1
      exact h ⟨hxy, h1⟩
    have h2 := (ha _ h1).2
    have h3 := mem_insert.1 h2
    rw [mem_singleton] at h3
    rcases h3 with h3 | h3
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, hxy.symm, h1, h3⟩)
    · refine Or.inr (mem_filter.2 ⟨mem_univ _, hxy, ?_, ?_⟩)
      · rw [pair_comm]; exact h1
      · rw [pair_comm]; exact h3
  obtain ⟨w, hw0, hwu, htri, hcab⟩ := hnum #X hXQ
  have hAc : #Nᶜ = Fintype.card U - #N := card_compl N
  have hApos : 0 < #Nᶜ := by omega
  set g := 3 * (M + #X) + (Q - #X) - Fintype.card U * r with hg
  obtain ⟨f, f1, f2, f3, f4⟩ := repartir hApos g
  rw [hAc] at f3 f4
  have hρr : ∀ v, ρ' v ≤ r := fun v => by have := hρ1 v; have := hc v; omega
  have hsum : ∑ v, (r - ρ' v + f v) = 3 * (M + #X) := by
    have h1 : ∑ v, (r - ρ' v + f v) + ∑ v, ρ' v = ∑ _v : U, r + ∑ v, f v := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by have := hρr v; omega
    rw [f2, hρ3, sum_const, card_univ, smul_eq_mul] at h1
    omega
  obtain ⟨T₀, t1, t2, t3⟩ := grados htri hw0 hwu (fun v => r - ρ' v + f v) hsum
    (fun v => by have := f3 v; omega) (by
      rcases hcab with h | ⟨h, h'⟩
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ hv => ?_)]
        · exact Nat.zero_le _
        · have := f3 v
          omega
      · refine le_trans (card_le_card fun v hv => ?_) (f4.trans h')
        have h1 := (mem_filter.1 hv).2
        have := f3 v
        exact mem_filter.2 ⟨mem_univ _, by omega⟩)
  obtain ⟨T, s1, s2, s3⟩ := faltantes (H := sin X) (ρ := ρ') (r := r) (M := M) (N := N) (F := F)
    hF1 hF2 hcov hρ2 (fun v => by have := hnd v; have := hρ1 v; have := hc v; omega)
    (by rw [hF3, hρ3]; omega) t1 (by rw [t2, hF3]) (fun z hz => by
      have h1 := hρr z
      have h2 := f1 z (by simp [hz])
      rw [t3 z, h2]
      omega)
  obtain ⟨𝒥, j1, j2, j3, j4⟩ := completa s1
  refine Fam.podar hle hρ1 ⟨𝒥, j1, fun J hJ => (j2 J hJ).trans (by norm_num), fun v => ?_, ?_⟩
  · have h1 := j3 v
    have h2 := s3 v
    have h3 := dg_add_nd (sin X) v
    omega
  · omega

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.LemaB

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

end Erdos1017.CliquePartitionExactValue.LemaB

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem Fam.de_top {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D m : ℕ}
    (h : Fam (⊤ : SimpleGraph U) (fun _ => 0) D m) : Fam H ρ D m :=
  Fam.podar (fun _ _ h => h.ne) (fun _ => Nat.zero_le _) h

theorem Fam.mono {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D m m' : ℕ}
    (h : Fam H ρ D m) (hm : m ≤ m') : Fam H ρ D m' := by
  obtain ⟨𝒥, h1, h2, h3, h4⟩ := h
  exact ⟨𝒥, h1, h2, h3, h4.trans (Nat.add_le_add_left hm _)⟩

theorem card_pairs_top : #(pairs (⊤ : SimpleGraph U) univ) = (Fintype.card U).choose 2 := by
  rw [card_pairs_of_clique (by intro x _ y _ h; exact h), card_univ]

theorem balance {N : ℕ} (h : HasTri (Fintype.card U) N) :
    ∃ T : Finset (Finset U), Tri (⊤ : SimpleGraph U) T ∧ #T = N ∧
      ∀ k, 3 * N ≤ Fintype.card U * k → ∀ v, mult T v ≤ k := by
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | h0
  · haveI := Fintype.card_eq_zero_iff.1 h0
    obtain ⟨T₀, h1, h2⟩ := h
    refine ⟨∅, ⟨IsPacking.empty, by simp⟩, ?_, fun k _ v => isEmptyElim v⟩
    have h3 := h1.sum_mult
    have h4 : ∑ v, mult T₀ v = 0 := by
      refine sum_eq_zero fun v _ => ?_
      exact absurd v.2 (by omega)
    rw [card_empty]; omega
  · obtain ⟨f, f1, f2, f3, f4⟩ := repartir (U := U) (A := univ) (by rw [card_univ]; exact h0) (3 * N)
    rw [card_univ] at f3 f4
    obtain ⟨T, t1, t2, t3⟩ := grados h h0 le_rfl f f2 f3 f4
    refine ⟨T, t1, t2, fun k hk v => ?_⟩
    rw [t3 v]
    by_contra hc
    have h5 := f3 v
    have h6 : 3 * N / Fintype.card U ≤ k := Nat.div_le_of_le_mul hk
    have h7 : 3 * N / Fintype.card U = k := by omega
    have h8 : 0 < #{v | f v = 3 * N / Fintype.card U + 1} :=
      card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
    have h9 := Nat.div_add_mod (3 * N) (Fintype.card U)
    rw [h7] at h9
    omega

theorem lejos1 {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D N m : ℕ}
    (h : HasTri (Fintype.card U) N) (hD : 3 * N ≤ Fintype.card U * D)
    (hm : (Fintype.card U).choose 2 ≤ 2 * N + m) : Fam H ρ D m := by
  obtain ⟨T, h1, h2, h3⟩ := balance (U := U) h
  refine Fam.de_top ⟨T, h1.1, fun J hJ => by rw [h1.2 J hJ]; norm_num,
    fun v => (h3 D hD v).trans (Nat.le_add_right _ _), ?_⟩
  rw [card_pairs_top, LemaB.gain_triples h1.2, h2]
  exact hm

theorem lejos2 {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D r N m : ℕ}
    (hr : D + r + 1 = Fintype.card U)
    (h : HasTri (Fintype.card U) N) (hD : 3 * N ≤ Fintype.card U * D)
    (hN : 3 * N ≤ Fintype.card U * r) (hm : Fintype.card U * r ≤ 2 * N + m) : Fam H ρ D m := by
  obtain ⟨T, h1, h2, h3⟩ := balance (U := U) h
  obtain ⟨𝒥, j1, j2, j3, j4⟩ := completa h1
  have h4 : ∀ v, mult 𝒥 v + mult T v + 1 = Fintype.card U := by
    intro v
    have h5 := dg_add_nd (⊤ : SimpleGraph U) v
    have h6 : nd (⊤ : SimpleGraph U) v = 0 := by
      unfold nd
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hw
      exact hw.2 hw.1.symm
    have := j3 v
    omega
  have h5 : ∑ v, (mult 𝒥 v - D) + 3 * N = Fintype.card U * r := by
    rw [← h2, ← h1.sum_mult, ← sum_add_distrib, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun v _ => ?_
    have := h4 v
    have := h3 r hN v
    have := h3 D hD v
    omega
  obtain ⟨𝒬, q1, q2, q3, q4, _⟩ := Cinco.poda (fun _ => D) _ 𝒥 j1 le_rfl
  refine Fam.de_top ⟨𝒬, q1, fun J hJ => ?_, fun v => (q3 v).trans (Nat.le_add_right _ _), ?_⟩
  · obtain ⟨K, hK, hJK⟩ := q2 J hJ
    exact (card_le_card hJK).trans ((j2 K hK).trans (by norm_num))
  · omega

theorem lejos3 {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {q t m : ℕ} (a : ℕ)
    (hq : q = 6 * a + 1) (ht : t ≤ q) (hu : Fintype.card U ≤ 4 * q)
    (hm : (Fintype.card U).choose 2 + (4 * q - Fintype.card U) * (q + t) + 2 * q ≤
      3 * q ^ 2 + 2 * q * t + m) : Fam H ρ (q + t) m := by
  subst hq
  obtain ⟨𝓑, b1, b2, b3, b4⟩ := LemaB.quad a ht
  obtain ⟨ι⟩ : Nonempty (U ↪ LemaB.Pt a) :=
    Function.Embedding.nonempty_of_card_le (by rw [LemaB.card_Pt]; exact hu)
  obtain ⟨𝒥, j1, j2, j3, j4⟩ := LemaB.restrict (⊤ : SimpleGraph U) b1 b2 ι.injective
    (empty_subset 𝓑) (by simp)
  refine Fam.de_top ⟨𝒥, j1, j2, fun v => ((j3 v).trans (b3 _)).trans (Nat.le_add_right _ _), ?_⟩
  have h1 : defect (⊤ : SimpleGraph U) = 0 := by
    have h2 := LemaB.card_nadj_univ (⊤ : SimpleGraph U)
    have h3 : LemaB.nadj (⊤ : SimpleGraph U) univ = ∅ := by
      refine filter_eq_empty_iff.2 fun p _ hp => hp.2 hp.1
    rw [h3, card_empty, Nat.cast_zero] at h2
    linarith
  have h4 : ∑ p ∈ univ \ univ.image ι, mult 𝓑 p ≤
      (4 * (6 * a + 1) - Fintype.card U) * (6 * a + 1 + t) := by
    refine (sum_le_sum fun p _ => b3 p).trans ?_
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ,
      card_image_of_injective _ ι.injective, card_univ, LemaB.card_Pt]
  have h5 : gain 𝓑 ≤ gain 𝒥 + ∑ p ∈ univ \ univ.image ι, mult 𝓑 p := by
    rw [h1, card_empty, Nat.cast_zero, add_zero, add_zero] at j4
    exact_mod_cast j4
  rw [card_pairs_top]
  omega

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

def SteinerTripleSystems : Prop :=
  ∀ N : ℕ, N % 6 = 1 ∨ N % 6 = 3 → ∃ 𝓣 : Finset (Finset (Fin N)),
    (∀ T ∈ 𝓣, #T = 3) ∧ ∀ x y, x ≠ y → ∃! T, T ∈ 𝓣 ∧ x ∈ T ∧ y ∈ T

theorem HasTri.de_parte {V : Type*} [Fintype V] [DecidableEq V] {T : Finset (Finset V)}
    (h : Tri (⊤ : SimpleGraph V) T) {B : Finset V} (hB : ∀ t ∈ T, t ⊆ B) : HasTri #B #T := by
  let g : Fin #B ↪ V := ⟨fun i => (B.equivFin.symm i).1, fun a b hab =>
    B.equivFin.symm.injective (Subtype.ext hab)⟩
  have hg : ∀ v ∈ B, ∃ i, g i = v := fun v hv => ⟨B.equivFin ⟨v, hv⟩, by
    change (B.equivFin.symm (B.equivFin ⟨v, hv⟩)).1 = v
    rw [Equiv.symm_apply_apply]⟩
  have hm : ∀ t ∈ T, (LemaB.pre g t).map g = t := by
    intro t ht
    ext v
    simp only [mem_map, LemaB.mem_pre]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv
      obtain ⟨i, rfl⟩ := hg v (hB t ht hv)
      exact ⟨i, hv, rfl⟩
  have hinj : Set.InjOn (LemaB.pre g) T := by
    intro t ht t' ht' he
    rw [← hm t ht, ← hm t' ht', he]
  have h3 : ∀ t ∈ T, #(LemaB.pre g t) = 3 := by
    intro t ht
    rw [← h.2 t ht, ← card_map g, hm t ht]
  refine ⟨T.image (LemaB.pre g), ⟨⟨fun K _ x _ y _ hxy => hxy, ?_, ?_⟩, ?_⟩, card_image_of_injOn hinj⟩
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    rw [h3 t ht]; norm_num
  · intro K hK K' hK' hne
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hK'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    rw [LemaB.mem_pre] at hx hy hx' hy'
    exact hne (by rw [h.1.eq_of_mem ht ht' (g.injective.ne hxy) hx hy hx' hy'])
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    exact h3 t ht

theorem HasTri.quitar {w N k : ℕ} (h : HasTri (w + 1) N) (hk : 3 * N < (w + 1) * (k + 1)) :
    HasTri w (N - k) := by
  obtain ⟨T, hT, rfl⟩ := h
  have h1 : ∑ v, mult T v < ∑ _v : Fin (w + 1), (k + 1) := by
    rw [hT.sum_mult, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; exact hk
  obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt h1
  have h2 : Tri (⊤ : SimpleGraph (Fin (w + 1))) {t ∈ T | x ∉ t} :=
    ⟨hT.1.subset (filter_subset _ _), fun t ht => hT.2 t (mem_filter.1 ht).1⟩
  have h3 := HasTri.de_parte h2 (B := univ.erase x) (fun t ht v hv =>
    mem_erase.2 ⟨fun h => (mem_filter.1 ht).2 (h ▸ hv), mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h3
  refine h3.mono ?_
  have h4 := card_filter_add_card_filter_not (s := T) (fun t => x ∈ t)
  change mult T x + _ = _ at h4
  omega

theorem HasTri.subir {w w' N : ℕ} (h : HasTri w N) (hw : w ≤ w') : HasTri w' N := by
  obtain ⟨T, hT, rfl⟩ := h
  refine ⟨LemaA.lift (Fin.castLEEmb hw) T, ⟨LemaA.isPacking_lift hT.1 fun a b hab =>
    (Fin.castLEEmb hw).injective.ne hab, fun t ht => ?_⟩, LemaA.card_lift _ _⟩
  obtain ⟨L, hL, rfl⟩ := LemaA.mem_lift.1 ht
  rw [card_map, hT.2 L hL]

theorem hasTri_steiner (hs : SteinerTripleSystems) {w : ℕ} (hw : w % 6 = 1 ∨ w % 6 = 3) :
    HasTri w (w * (w - 1) / 6) := by
  obtain ⟨T, h3, hu⟩ := hs w hw
  have h1 : IsPacking (⊤ : SimpleGraph (Fin w)) T := by
    refine ⟨fun K _ x _ y _ hxy => hxy, fun K hK => by rw [h3 K hK]; norm_num, ?_⟩
    intro K hK K' hK' hne
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hne ((hu x y hxy).unique ⟨hK, hx, hy⟩ ⟨hK', hx', hy'⟩)
  refine ⟨T, ⟨h1, h3⟩, ?_⟩
  have h2 := h1.card_used_pairs univ fun K _ => subset_univ K
  have h4 : ∑ K ∈ T, (#K).choose 2 = 3 * #T := by
    rw [sum_congr rfl fun K hK => by rw [h3 K hK], sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [filter_true_of_mem, card_pairs_top, Fintype.card_fin, h4, Nat.choose_two_right] at h2
  · have h5 : 2 ∣ w * (w - 1) := by
      rcases Nat.even_or_odd w with h | h
      · exact Dvd.dvd.mul_right h.two_dvd _
      · exact Dvd.dvd.mul_left (by have := h; omega) _
    omega
  · intro p hp
    obtain ⟨x, y, rfl, _, _, hxy⟩ := exists_of_mem_pairs hp
    obtain ⟨K, ⟨hK, hx, hy⟩, _⟩ := hu x y hxy
    refine ⟨K, hK, ?_⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

section Explicito

def cod (v a b : ℕ) : ℕ := max a b * v + min a b

def cods (v : ℕ) (t : ℕ × ℕ × ℕ) : List ℕ := [cod v t.1 t.2.1, cod v t.1 t.2.2, cod v t.2.1 t.2.2]

def libre : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: l, m => !(m.testBit c) && libre l (m ||| (1 <<< c))

def sano (v : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2 && Nat.blt t.1 v && Nat.blt t.2.1 v &&
    Nat.blt t.2.2 v

theorem libre_nodup : ∀ (l : List ℕ) (m : ℕ), libre l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => by simp
  | c :: l, m, h => by
    simp only [libre, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := libre_nodup l _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun hc => ?_, h1⟩, ?_⟩
    · have := h2 c hc
      simp [Nat.testBit_or, Nat.testBit_shiftLeft] at this
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact h.1
      · have := h2 c' hc'
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem hasTri_lista {v : ℕ} (L : List (ℕ × ℕ × ℕ)) (h1 : L.all (sano v) = true)
    (h2 : libre (L.flatMap (cods v)) 0 = true) : HasTri v L.length := by
  have h3 := (libre_nodup _ _ h2).1
  rw [List.nodup_flatMap] at h3
  obtain ⟨_, h4⟩ := h3
  have hs : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.1 < v ∧ t.2.1 < v ∧ t.2.2 < v := by
    intro t ht
    have := List.all_eq_true.1 h1 t ht
    simp only [sano, Bool.and_eq_true, bne_iff_ne, Nat.blt_eq] at this
    tauto
  have hnd : L.Nodup := by
    refine h4.imp fun {a b} hab hne => ?_
    subst hne
    exact hab (a := cod v a.1 a.2.1) (by simp [cods]) (by simp [cods])
  have hdis : ∀ t ∈ L, ∀ t' ∈ L, ∀ c, c ∈ cods v t → c ∈ cods v t' → t = t' := by
    intro t ht t' ht' c hc hc'
    by_contra hne
    have p1 : L.Pairwise fun a b => a ≠ b → List.Disjoint (cods v a) (cods v b) :=
      h4.imp (by intro a b h _; exact h)
    have p2 : L.Pairwise (flip fun a b => a ≠ b → List.Disjoint (cods v a) (cods v b)) :=
      h4.imp (by intro a b h _; exact List.Disjoint.symm h)
    exact List.Pairwise.forall_of_forall_of_flip (fun a _ h => absurd rfl h) p1 p2 ht ht' hne hc hc'
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have : L = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro t ht
      have := (hs t ht).2.2.2.1
      omega
    subst this
    exact ⟨∅, ⟨IsPacking.empty, by simp⟩, rfl⟩
  let f : ℕ → Fin v := fun a => ⟨a % v, Nat.mod_lt _ hv⟩
  have hf : ∀ a b, a < v → b < v → f a = f b → a = b := by
    intro a b ha hb h
    have := congrArg Fin.val h
    simp only [f, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  let F : ℕ × ℕ × ℕ → Finset (Fin v) := fun t => {f t.1, f t.2.1, f t.2.2}
  have hF3 : ∀ t ∈ L, #(F t) = 3 := by
    intro t ht
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs t ht
    exact card_eq_three.2 ⟨_, _, _, fun h => a1 (hf _ _ a4 a5 h), fun h => a2 (hf _ _ a4 a6 h),
      fun h => a3 (hf _ _ a5 a6 h), rfl⟩
  have hcod : ∀ t ∈ L, ∀ x ∈ F t, ∀ y ∈ F t, x ≠ y → cod v x.1 y.1 ∈ cods v t := by
    intro t ht x hx y hy hxy
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs t ht
    have hv : ∀ a, a < v → (f a).1 = a := fun a ha => Nat.mod_eq_of_lt ha
    simp only [F, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | simp [cods, hv _ a4, hv _ a5, hv _ a6, cod, max_comm, min_comm]
  have huniq : ∀ t ∈ L, ∀ t' ∈ L, ∀ x ∈ F t, ∀ y ∈ F t, x ≠ y → x ∈ F t' → y ∈ F t' → t = t' :=
    fun t ht t' ht' x hx y hy hxy hx' hy' =>
      hdis t ht t' ht' _ (hcod t ht x hx y hy hxy) (hcod t' ht' x hx' y hy' hxy)
  have hinj : Set.InjOn F L.toFinset := by
    intro t ht t' ht' he
    rw [mem_coe, List.mem_toFinset] at ht ht'
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [hF3 t ht]; norm_num : 1 < #(F t))
    exact huniq t ht t' ht' x hx y hy hxy (he ▸ hx) (he ▸ hy)
  refine ⟨L.toFinset.image F, ⟨⟨fun K _ x _ y _ hxy => hxy, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    rw [hF3 t (List.mem_toFinset.1 ht)]; norm_num
  · intro K hK K' hK' hne
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hK'
    rw [card_inter_le_one_iff]
    intro x hx y hy hx' hy'
    by_contra hxy
    exact hne (by rw [huniq t (List.mem_toFinset.1 ht) t' (List.mem_toFinset.1 ht') x hx y hy hxy
      hx' hy'])
  · intro K hK
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
    exact hF3 t (List.mem_toFinset.1 ht)
  · rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]

def alfa (n x : ℕ) : ℕ := if x = 0 then 0 else x % (2 * n) + 1

def cinco (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 6 * n + 3), (2, 6 * n + 3, 6 * n + 4)] ++
  (List.range n).flatMap (fun i =>
    let x := 2 * i + 1
    let y := alfa n x
    let z := alfa n y
    [(3 * x, 3 * x + 1, 6 * n + 3), (3 * x + 2, 3 * y, 6 * n + 3),
      (3 * y + 1, 3 * y + 2, 6 * n + 3), (3 * x + 1, 3 * x + 2, 6 * n + 4),
      (3 * y, 3 * y + 1, 6 * n + 4), (3 * y + 2, 3 * z, 6 * n + 4)]) ++
  (List.range (2 * n + 1)).flatMap fun a => (List.range a).flatMap fun b =>
    let c := (a + b) * (n + 1) % (2 * n + 1)
    [(3 * a, 3 * b, 3 * c + 1), (3 * a + 1, 3 * b + 1, 3 * c + 2),
      (3 * a + 2, 3 * b + 2, 3 * alfa n c)]

theorem cinco_ok : ∀ n < 8, (cinco n).all (sano (6 * n + 5)) = true ∧
    libre ((cinco n).flatMap (cods (6 * n + 5))) 0 = true ∧
    (cinco n).length = ((6 * n + 5) * (6 * n + 5) - (6 * n + 5) - 8) / 6 := by
  decide +kernel

end Explicito

def S₀ (w : ℕ) : ℕ :=
  if w % 6 = 1 ∨ w % 6 = 3 then w * (w - 1) / 6
  else if w % 6 = 0 ∨ w % 6 = 2 then w * (w - 2) / 6 else (w - 1) * (w - 2) / 6

def S (w : ℕ) : ℕ :=
  if w < 48 ∧ w % 6 = 5 then (w * w - w - 8) / 6
  else if w < 48 ∧ w % 6 = 4 then (w * w - 2 * w - 2) / 6 else S₀ w

theorem S_cinco {w : ℕ} (hw : w < 48) (h : w % 6 = 5) : HasTri w ((w * w - w - 8) / 6) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = 6 * n + 5 := ⟨w / 6, by omega⟩
  obtain ⟨h1, h2, h3⟩ := cinco_ok n (by omega)
  rw [← h3]
  exact hasTri_lista _ h1 h2

theorem S₀_par (hs : SteinerTripleSystems) {w : ℕ} (h : w % 6 = 0 ∨ w % 6 = 2) :
    HasTri w (w * (w - 2) / 6) := by
  have h1 := hasTri_steiner hs (w := w + 1) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, w = 2 * m := ⟨w / 2, by omega⟩
  rcases h with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a := ⟨m / 3, by omega⟩
    have h2 : (2 * (3 * a) + 1) * (2 * (3 * a) + 1 - 1) / 6 = (6 * a + 1) * a := by
      rw [Nat.add_sub_cancel]
      refine Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    rw [h2] at h1
    refine (h1.quitar (k := 3 * a) (by nlinarith)).mono ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have h3 : 2 * (3 * (b + 1)) * (2 * (3 * (b + 1)) - 2) / 6 = (b + 1) * (6 * b + 4) := by
        rw [show 2 * (3 * (b + 1)) - 2 = 6 * b + 4 by omega]
        exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [h3]
      refine Nat.le_sub_of_add_le (le_of_eq (by ring))
  · obtain ⟨a, rfl⟩ : ∃ a, m = 3 * a + 1 := ⟨m / 3, by omega⟩
    have h2 : (2 * (3 * a + 1) + 1) * (2 * (3 * a + 1) + 1 - 1) / 6 = (2 * a + 1) * (3 * a + 1) := by
      rw [Nat.add_sub_cancel]
      refine Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    rw [h2] at h1
    refine (h1.quitar (k := 3 * a + 1) (by nlinarith)).mono ?_
    have h3 : 2 * (3 * a + 1) * (2 * (3 * a + 1) - 2) / 6 = (3 * a + 1) * (2 * a) := by
      rw [show 2 * (3 * a + 1) - 2 = 6 * a by omega]
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    rw [h3]
    refine Nat.le_sub_of_add_le (le_of_eq (by ring))

theorem hasTri_S₀ (hs : SteinerTripleSystems) (w : ℕ) : HasTri w (S₀ w) := by
  unfold S₀
  split_ifs with h1 h2
  · exact hasTri_steiner hs h1
  · exact S₀_par hs h2
  · have h3 : w % 6 = 4 ∨ w % 6 = 5 := by omega
    rcases h3 with h3 | h3
    · have h4 := (hasTri_steiner hs (w := w - 1) (by omega)).subir (Nat.sub_le w 1)
      exact h4
    · obtain ⟨a, rfl⟩ : ∃ a, w = 6 * a + 5 := ⟨w / 6, by omega⟩
      have h4 := S₀_par hs (w := 6 * a + 5 + 1) (by omega)
      have h5 : (6 * a + 5 + 1) * (6 * a + 5 + 1 - 2) / 6 = (a + 1) * (6 * a + 4) := by
        rw [show 6 * a + 5 + 1 - 2 = 6 * a + 4 by omega]
        exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [h5] at h4
      refine (h4.quitar (k := 3 * a + 2) (by nlinarith)).mono ?_
      have h6 : (6 * a + 5 - 1) * (6 * a + 5 - 2) / 6 = (3 * a + 2) * (2 * a + 1) := by
        rw [show 6 * a + 5 - 1 = 6 * a + 4 by omega, show 6 * a + 5 - 2 = 6 * a + 3 by omega]
        exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [h6]
      refine Nat.le_sub_of_add_le (le_of_eq (by ring))

theorem hasTri_S (hs : SteinerTripleSystems) (w : ℕ) : HasTri w (S w) := by
  unfold S
  split_ifs with h1 h2
  · exact S_cinco h1.1 h1.2
  · obtain ⟨a, rfl⟩ : ∃ a, w = 6 * a + 4 := ⟨w / 6, by omega⟩
    have h4 := S_cinco (w := 6 * a + 4 + 1) (by omega) (by omega)
    have h5 : ((6 * a + 4 + 1) * (6 * a + 4 + 1) - (6 * a + 4 + 1) - 8) / 6 =
        6 * a * a + 9 * a + 2 := by
      have h7 : (6 * a + 4 + 1) * (6 * a + 4 + 1) =
          (6 * a * a + 9 * a + 2) * 6 + 8 + (6 * a + 4 + 1) := by ring
      omega
    rw [h5] at h4
    refine (h4.quitar (k := 3 * a + 1) (by nlinarith)).mono ?_
    have h6 : ((6 * a + 4) * (6 * a + 4) - 2 * (6 * a + 4) - 2) / 6 = 6 * a * a + 6 * a + 1 := by
      have h7 : (6 * a + 4) * (6 * a + 4) = (6 * a * a + 6 * a + 1) * 6 + 2 + 2 * (6 * a + 4) := by
        ring
      omega
    rw [h6]
    omega
  · exact hasTri_S₀ hs w

theorem le_S₀ (w : ℕ) : w * w ≤ 6 * S₀ w + 3 * w := by
  unfold S₀
  rcases Nat.lt_or_ge w 6 with h | h
  · interval_cases w <;> simp
  obtain ⟨b, rfl⟩ : ∃ b, w = b + 2 := ⟨w - 2, by omega⟩
  have e1 : b + 2 - 1 = b + 1 := by omega
  have e2 : b + 2 - 2 = b := by omega
  rw [e1, e2]
  have k4 : (b + 2) * (b + 2) = b * b + 4 * b + 4 := by ring
  split_ifs with h1 h2
  · have k1 : (b + 2) * (b + 1) = b * b + 3 * b + 2 := by ring
    rw [k1, k4]; omega
  · have k2 : (b + 2) * b = b * b + 2 * b := by ring
    rw [k2, k4]; omega
  · have h3 : (b + 1) * b / 6 * 6 = b * b + b := by
      have h4 : b % 6 = 2 ∨ b % 6 = 3 := by omega
      rcases h4 with h4 | h4
      · obtain ⟨a, rfl⟩ : ∃ a, b = 6 * a + 2 := ⟨b / 6, by omega⟩
        rw [show (6 * a + 2 + 1) * (6 * a + 2) = 6 * (6 * a * a + 5 * a + 1) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
        ring
      · obtain ⟨a, rfl⟩ : ∃ a, b = 6 * a + 3 := ⟨b / 6, by omega⟩
        rw [show (6 * a + 3 + 1) * (6 * a + 3) = 6 * (6 * a * a + 7 * a + 2) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
        ring
    rw [k4]; omega

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

def sq (a b : ℕ) : ℕ := (a - b) * (a - b) + (b - a) * (b - a)

def simple (u r : ℕ) : Bool :=
  [1, 2].any fun k => Nat.ble (2 * r + 2) (k * (u - r)) &&
    (List.range 4).any fun i =>
      let w := min u ((u * r - r) / (r + k)) - i
      Nat.blt 0 w && Nat.ble (u * r + 2 * r + 2) (3 * S w)

def comp (u D r m v d x : ℕ) : Bool :=
  Nat.blt (u * u + 18 * m + sq (3 * d) (2 * v) + 6 * v)
    (18 + v * v + 6 * u + sq (3 * D) (2 * u) + 6 * u * r + 18 * x)

def par (u D r m q x : ℕ) : Bool :=
  [0, u - 1].any fun v => (List.range 4).any fun i =>
    let d := 2 * v / 3 - 1 + i
    Nat.beq (d % 2) ((q + v) % 2) && comp u D r m v d x

def fuerte (u D r m : ℕ) : Bool :=
  par u D r m 0 D && (par u D r m 1 D && par u D r m ((u + D) % 2) 0)

def debil (u D r Q m : ℕ) : Bool :=
  Nat.blt Q r && (par u D r m 0 D && (par u D r m 1 D && (List.range (u + 2)).any fun d =>
    Nat.beq (d % 2) (D % 2) &&
      Nat.blt (2 * (18 * m + sq (3 * d) (2 * u)) + 3 * (4 * Q + D * D - d * d))
        (2 * (18 + sq (3 * D) (2 * u) + 6 * u * r))))

def capa (u r Q M m w : ℕ) : Bool :=
  let g := 3 * (M + m) + (Q - m) - u * r
  Nat.blt 0 w && (Nat.ble (M + m) (S w) &&
    (Nat.blt (r + g / (u - Q)) (3 * (M + m) / w) ||
      (Nat.beq (r + g / (u - Q)) (3 * (M + m) / w) && Nat.ble (g % (u - Q)) (3 * (M + m) % w))))

def coste (u r Q : ℕ) : ℕ := (u * r - Q + 2) / 3

def okm (u r Q m : ℕ) : Bool :=
  let M := coste u r Q
  let g := 3 * (M + m) + (Q - m) - u * r
  let w := min u (3 * (M + m) / (r + g / (u - Q)))
  capa u r Q M m w || capa u r Q M m (w - 1)

def okN (u r Q : ℕ) : Bool := (List.range (Q + 1)).all fun m => okm u r Q m

def lej (u D r : ℕ) : ℕ :=
  min (u * (u - 1) / 2 - 2 * min (u * D / 3) (S u))
    (u * r - 2 * min (min (u * r / 3) (u * D / 3)) (S u))

def bien (u D r Q m : ℕ) : Bool := fuerte u D r m || debil u D r Q m

def exc (u D Q : ℕ) : Bool :=
  (Nat.beq u 5 && Nat.beq D 2) || ((Nat.beq u 7 && (Nat.beq D 2 && Nat.beq Q 4)) ||
    ((Nat.beq u 7 && (Nat.beq D 4 && Nat.beq Q 2)) || (Nat.beq u 11 && (Nat.beq D 5 && Nat.beq Q 5))))

def fila (u D : ℕ) : Bool :=
  let r := u - 1 - D
  let l := lej u D r
  simple u r || (fuerte u D r l || (List.range (r + 1)).all fun Q =>
    okN u r Q || (bien u D r Q l || (exc u D Q || (List.range Q).any fun q =>
      bien u D r Q (coste u r q) && okN u r q)))

theorem tabla : (List.range 93).all (fun i => (List.range (i + 1)).all fun k =>
    fila (i + 3) (k + 1)) = true := by
  decide +kernel

theorem fila_ok {u D : ℕ} (hu : 3 ≤ u) (hu' : u < 96) (hD : 1 ≤ D) (hD' : D + 2 ≤ u) :
    fila u D = true := by
  have h := List.all_eq_true.1 tabla (u - 3) (List.mem_range.2 (by omega))
  have h1 := List.all_eq_true.1 h (D - 1) (List.mem_range.2 (by omega))
  rw [show u - 3 + 3 = u by omega, show D - 1 + 1 = D by omega] at h1
  exact h1

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem Fam.de_lista {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D m n : ℕ}
    (hn : Fintype.card U = n) (𝒬 : Finset (Finset (Fin n)))
    (h2 : ∀ K ∈ 𝒬, 2 ≤ #K) (hi : ∀ K ∈ 𝒬, ∀ K' ∈ 𝒬, K ≠ K' → #(K ∩ K') ≤ 1)
    (h4 : ∀ K ∈ 𝒬, #K ≤ 4) (hD : ∀ v, mult 𝒬 v ≤ D) (hg : n.choose 2 ≤ gain 𝒬 + m) :
    Fam H ρ D m := by
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq hn).symm
  have h1 : IsPacking (⊤ : SimpleGraph (Fin n)) 𝒬 := ⟨fun K _ x _ y _ hxy => hxy, h2, hi⟩
  refine Fam.de_top ⟨LemaA.lift e.toEmbedding 𝒬, LemaA.isPacking_lift h1 fun a b hab =>
    e.injective.ne hab, fun J hJ => ?_, fun v => ?_, ?_⟩
  · obtain ⟨L, hL, rfl⟩ := LemaA.mem_lift.1 hJ
    rw [card_map]; exact h4 L hL
  · obtain ⟨i, rfl⟩ := e.surjective v
    have := LemaA.mult_lift e.toEmbedding 𝒬 i
    simp only [Equiv.coe_toEmbedding] at this
    rw [this]
    exact (hD i).trans (Nat.le_add_right _ _)
  · have h5 : gain (LemaA.lift e.toEmbedding 𝒬) = gain 𝒬 := by
      unfold gain LemaA.lift
      rw [sum_map]
      exact sum_congr rfl fun L _ => by simp
    rw [card_pairs_top, hn, h5]; exact hg

theorem fam_cinco {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} (hn : Fintype.card U = 5) :
    Fam H ρ 2 4 :=
  Fam.de_lista hn {{0, 1, 2}, {0, 3, 4}, {1, 3}, {2, 4}} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fam_siete {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} (hn : Fintype.card U = 7) :
    Fam H ρ 2 12 :=
  Fam.de_lista hn {{0, 1, 2, 3}, {0, 4, 5, 6}, {1, 4}, {2, 5}, {3, 6}} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fam_once {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} (hn : Fintype.card U = 11) :
    Fam H ρ 5 19 := by
  classical
  obtain ⟨T, h1, h2, _⟩ := balance (U := U) (N := 17) (by
    rw [hn]; exact S_cinco (w := 11) (by norm_num) (by norm_num))
  have h3 : ∀ x, dg (LemaB.rest T) univ x + 2 * mult T x = 10 := by
    intro x
    have := LemaB.dg_rest h1.1 h1.2 x
    omega
  set P := pairs (LemaB.rest T) univ with hP
  have h4 : #P = 4 := by
    have h5 := two_mul_card_pairs (G := LemaB.rest T) univ
    rw [← hP] at h5
    have h6 := h1.sum_mult
    have h7 : ∑ x, dg (LemaB.rest T) univ x + 2 * ∑ x, mult T x = 110 := by
      rw [mul_sum, ← sum_add_distrib, sum_congr rfl fun x _ => h3 x, sum_const, card_univ, hn]
      rfl
    omega
  obtain ⟨p, hp⟩ := card_pos.1 (by rw [h4]; norm_num : 0 < #P)
  obtain ⟨x, y, rfl, _, _, hxy⟩ := exists_of_mem_pairs hp
  obtain ⟨q, hq, hxq, hyq⟩ : ∃ q ∈ P, x ∉ q ∧ y ∉ q := by
    by_contra hno
    have h5 : P = {q ∈ P | x ∈ q} ∪ {q ∈ P | y ∈ q} := by
      ext q
      simp only [mem_union, mem_filter]
      constructor
      · intro hq
        by_cases hx : x ∈ q
        · exact Or.inl ⟨hq, hx⟩
        · by_cases hy : y ∈ q
          · exact Or.inr ⟨hq, hy⟩
          · exact absurd ⟨q, hq, hx, hy⟩ hno
      · rintro (h | h) <;> exact h.1
    have h6 : {q ∈ P | x ∈ q} ∩ {q ∈ P | y ∈ q} = {{x, y}} := by
      ext q
      simp only [mem_inter, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hq, hx⟩, _, hy⟩
        symm
        refine eq_of_subset_of_card_le ?_ (by rw [(mem_pairs.1 hq).2.1, card_pair hxy.ne])
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rintro rfl
        exact ⟨⟨hp, by simp⟩, hp, by simp⟩
    have h7 := card_union_add_card_inter {q ∈ P | x ∈ q} {q ∈ P | y ∈ q}
    rw [← h5, h6, card_singleton, h4] at h7
    have h8 := mult_pairs (G := LemaB.rest T) (mem_univ x)
    have h9 := mult_pairs (G := LemaB.rest T) (mem_univ y)
    have h10 := h3 x
    have h11 := h3 y
    change #{q ∈ P | x ∈ q} = _ at h8
    change #{q ∈ P | y ∈ q} = _ at h9
    omega
  have hsub : ({{x, y}, q} : Finset (Finset U)) ⊆ P := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hne : ({x, y} : Finset U) ≠ q := by
    rintro rfl
    exact hxq (by simp)
  have f1 := LemaB.fam_packing h1.1
  have f2 : Disjoint T {{x, y}, q} := f1.2.mono_right hsub
  refine Fam.de_top ⟨T ∪ {{x, y}, q}, f1.1.subset (union_subset_union_right hsub), ?_, ?_, ?_⟩
  · intro J hJ
    rcases mem_union.1 hJ with hJ | hJ
    · rw [h1.2 J hJ]; norm_num
    · rw [(mem_pairs.1 (hsub hJ)).2.1]; norm_num
  · intro v
    rw [mult_union f2]
    have h5 := h3 v
    have h6 := mult_pairs (G := LemaB.rest T) (mem_univ v)
    have h7 : mult {{x, y}, q} v ≤ mult P v := card_le_card (filter_subset_filter _ hsub)
    have h8 : mult {{x, y}, q} v ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      simp only [mem_insert, mem_singleton] at ha1 hb1
      have key : v ∈ ({x, y} : Finset U) → v ∉ q := by
        intro h
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
      · rfl
      · exact absurd hb2 (key ha2)
      · exact absurd ha2 (key hb2)
      · rfl
    change mult P v = _ at h6
    omega
  · rw [card_pairs_top, hn, gain_union f2, LemaB.gain_triples h1.2, h2]
    have h5 : gain {{x, y}, q} = 2 := by
      unfold gain
      rw [sum_pair hne, card_pair hxy.ne, (mem_pairs.1 hq).2.1]
    rw [h5]
    decide

theorem fam_cuatro {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} (hn : Fintype.card U = 7)
    (hc : ∀ v, nd H v + ρ v + 1 ≤ 2) (hR : 2 ≤ #(pairs Hᶜ univ) + ∑ v, ρ v) : Fam H ρ 4 4 := by
  classical
  have key : ∀ a b : U, a ≠ b → ∃ T : Finset (Finset U), Tri (sin {{a, b}}) T ∧ #T = 4 ∧
      mult T a = 1 ∧ mult T b = 1 ∧ ∀ v, v ≠ a → v ≠ b → mult T v = 2 := by
    intro a b hab
    obtain ⟨e, he0, he1⟩ : ∃ e : Fin 7 ≃ U, e 0 = a ∧ e 1 = b := by
      let e₀ : Fin 7 ≃ U := (Fintype.equivFinOfCardEq hn).symm
      let e₁ : Fin 7 ≃ U := e₀.trans (Equiv.swap (e₀ 0) a)
      have h1 : e₁ 0 = a := by simp [e₁]
      refine ⟨e₁.trans (Equiv.swap (e₁ 1) b), ?_, by simp⟩
      rw [Equiv.trans_apply, h1]
      refine Equiv.swap_apply_of_ne_of_ne ?_ hab
      rw [← h1]
      exact e₁.injective.ne (by decide)
    let 𝒬 : Finset (Finset (Fin 7)) := {{0, 2, 3}, {1, 4, 5}, {2, 4, 6}, {3, 5, 6}}
    have q1 : IsPacking (sin ({{0, 1}} : Finset (Finset (Fin 7)))) 𝒬 := by
      refine ⟨?_, by decide +kernel, by decide +kernel⟩
      have : ∀ K ∈ 𝒬, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x ≠ y ∧ ({x, y} : Finset (Fin 7)) ∉
          ({{0, 1}} : Finset (Finset (Fin 7))) := by decide +kernel
      exact fun K hK x hx y hy hxy => this K hK x hx y hy hxy
    have q2 : ∀ K ∈ 𝒬, #K = 3 := by decide +kernel
    have q3 : ∀ i : Fin 7, mult 𝒬 i = if i = 0 ∨ i = 1 then 1 else 2 := by decide +kernel
    have q4 : ∀ i, mult (LemaA.lift e.toEmbedding 𝒬) (e i) = mult 𝒬 i :=
      fun i => LemaA.mult_lift e.toEmbedding 𝒬 i
    refine ⟨LemaA.lift e.toEmbedding 𝒬, ⟨LemaA.isPacking_lift q1 fun x y hxy => ?_, ?_⟩, ?_, ?_, ?_,
      ?_⟩
    · refine ⟨e.injective.ne hxy.1, fun h => hxy.2 ?_⟩
      rw [mem_singleton] at h ⊢
      have h' : ({x, y} : Finset (Fin 7)).map e.toEmbedding =
          ({0, 1} : Finset (Fin 7)).map e.toEmbedding := by
        rw [map_insert, map_singleton, map_insert, map_singleton]
        simp only [Equiv.coe_toEmbedding, he0, he1]
        exact h
      exact map_injective _ h'
    · intro K hK
      obtain ⟨L, hL, rfl⟩ := LemaA.mem_lift.1 hK
      rw [card_map]; exact q2 L hL
    · rw [LemaA.card_lift]; decide
    · rw [← he0, q4, q3]; decide
    · rw [← he1, q4, q3]; decide
    · intro v hva hvb
      obtain ⟨i, rfl⟩ := e.surjective v
      rw [q4, q3, if_neg]
      rintro (rfl | rfl)
      · exact hva he0
      · exact hvb he1
  by_cases h1 : ∃ a b, a ≠ b ∧ ¬ H.Adj a b
  · obtain ⟨a, b, hab, hn1⟩ := h1
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := key a b hab
    obtain ⟨𝒥, j1, j2, j3, j4⟩ := completa t1
    have hle : ∀ x y, H.Adj x y → (sin ({{a, b}} : Finset (Finset U))).Adj x y := by
      intro x y hxy
      refine ⟨hxy.ne, fun h => hn1 ?_⟩
      rw [mem_singleton] at h
      have hx : a ∈ ({x, y} : Finset U) := by rw [h]; simp
      have hy : b ∈ ({x, y} : Finset U) := by rw [h]; simp
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hab
      · exact hxy
      · exact hxy.symm
      · exact absurd rfl hab
    refine Fam.podar hle (ρ' := fun _ => 0) (fun _ => Nat.zero_le _)
      ⟨𝒥, j1, fun J hJ => (j2 J hJ).trans (by norm_num), fun v => ?_, by omega⟩
    have h2 := j3 v
    have h3 := dg_add_nd (sin ({{a, b}} : Finset (Finset U))) v
    have h4 : ∀ x y : U, ({x, y} : Finset U) = {a, b} → x ≠ y →
        1 ≤ nd (sin ({{a, b}} : Finset (Finset U))) x := by
      intro x y hxy hne
      refine card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, hne.symm, fun h => h.2 ?_⟩⟩
      rw [mem_singleton]; exact hxy
    by_cases hva : v = a
    · have := h4 a b rfl hab
      subst hva
      omega
    by_cases hvb : v = b
    · have := h4 b a (pair_comm _ _) hab.symm
      subst hvb
      omega
    have := t5 v hva hvb
    omega
  · have hadj : ∀ a b, a ≠ b → H.Adj a b := by
      intro a b hab
      by_contra h
      exact h1 ⟨a, b, hab, h⟩
    have hp0 : #(pairs Hᶜ univ) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨x, y, rfl, _, _, hxy⟩ := exists_of_mem_pairs hp
      have := (SimpleGraph.compl_adj _ _ _).1 hxy
      exact this.2 (hadj x y this.1)
    rw [hp0, zero_add] at hR
    have hle1 : ∀ v, ρ v ≤ if 0 < ρ v then 1 else 0 := by
      intro v
      have := hc v
      split_ifs <;> omega
    have hpos : 1 < #{v | 0 < ρ v} := by
      rw [card_filter]
      have := sum_le_sum fun v (_ : v ∈ (univ : Finset U)) => hle1 v
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hpos
    have ha := (mem_filter.1 ha).2
    have hb := (mem_filter.1 hb).2
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := key a b hab
    have t1' : Tri H T := ⟨⟨fun K _ x _ y _ hxy => hadj x y hxy, t1.1.two_le, t1.1.inter⟩, t1.2⟩
    obtain ⟨𝒥, j1, j2, j3, j4⟩ := completa t1'
    refine ⟨𝒥, j1, fun J hJ => (j2 J hJ).trans (by norm_num), fun v => ?_, by omega⟩
    have h2 := j3 v
    have h3 := dg_add_nd H v
    by_cases hva : v = a
    · subst hva; omega
    by_cases hvb : v = b
    · subst hvb; omega
    have := t5 v hva hvb
    omega

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

variable {U : Type*} [Fintype U] [DecidableEq U]

section Unidades

def uni (H : SimpleGraph U) [DecidableRel H.Adj] (ρ : U → ℕ) (N : Finset U) : ℕ :=
  #{p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} + ∑ z ∈ N, ρ z

variable (H : SimpleGraph U) [DecidableRel H.Adj] (ρ : U → ℕ)

theorem uni_mono {N N' : Finset U} (h : N ⊆ N') : uni H ρ N ≤ uni H ρ N' := by
  unfold uni
  refine Nat.add_le_add (card_le_card fun p hp => ?_) (sum_le_sum_of_subset h)
  obtain ⟨h1, z, h2, h3⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨h1, z, h h2, h3⟩

theorem uni_insert {N : Finset U} {v : U} (hv : v ∉ N) :
    uni H ρ N + #{p ∈ pairs Hᶜ univ | v ∈ p ∧ ¬ ∃ z ∈ N, z ∈ p} + ρ v ≤ uni H ρ (insert v N) := by
  unfold uni
  rw [sum_insert hv]
  have h1 : #({p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} ∪
      {p ∈ pairs Hᶜ univ | v ∈ p ∧ ¬ ∃ z ∈ N, z ∈ p}) ≤
      #{p ∈ pairs Hᶜ univ | ∃ z ∈ insert v N, z ∈ p} := by
    refine card_le_card (union_subset (fun p hp => ?_) fun p hp => ?_)
    · obtain ⟨h1, z, h2, h3⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨h1, z, mem_insert_of_mem h2, h3⟩
    · obtain ⟨h1, h2, _⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨h1, v, mem_insert_self _ _, h2⟩
  rw [card_union_of_disjoint] at h1
  · omega
  · rw [disjoint_left]
    intro p hp hp'
    exact (mem_filter.1 hp').2.2 (mem_filter.1 hp).2

theorem exists_N {Q : ℕ} (hQ : Q ≤ #(pairs Hᶜ univ) + ∑ v, ρ v) (hu : Q ≤ Fintype.card U) :
    ∃ N : Finset U, #N = Q ∧ Q ≤ uni H ρ N := by
  have h1 : ∀ Q, Q ≤ #(pairs Hᶜ univ) + ∑ v, ρ v → ∃ N : Finset U, #N ≤ Q ∧ Q ≤ uni H ρ N := by
    intro Q
    induction Q with
    | zero => intro _; exact ⟨∅, by simp, Nat.zero_le _⟩
    | succ Q ih =>
      intro hQ
      obtain ⟨N, h1, h2⟩ := ih (by omega)
      by_cases h3 : Q + 1 ≤ uni H ρ N
      · exact ⟨N, by omega, h3⟩
      by_cases h4 : ∃ v ∉ N, 0 < ρ v
      · obtain ⟨v, hv, hρ⟩ := h4
        have := uni_insert H ρ hv
        exact ⟨insert v N, by rw [card_insert_of_notMem hv]; omega, by omega⟩
      by_cases h5 : ∃ p ∈ pairs Hᶜ univ, ¬ ∃ z ∈ N, z ∈ p
      · obtain ⟨p, hp, hpN⟩ := h5
        obtain ⟨x, y, rfl, _, _, _⟩ := exists_of_mem_pairs hp
        have hx : x ∉ N := fun hx => hpN ⟨x, hx, by simp⟩
        have h6 := uni_insert H ρ hx
        have h7 : 0 < #{p ∈ pairs Hᶜ univ | x ∈ p ∧ ¬ ∃ z ∈ N, z ∈ p} :=
          card_pos.2 ⟨{x, y}, mem_filter.2 ⟨hp, by simp, hpN⟩⟩
        exact ⟨insert x N, by rw [card_insert_of_notMem hx]; omega, by omega⟩
      · exfalso
        apply h3
        have h6 : #{p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} = #(pairs Hᶜ univ) := by
          rw [filter_true_of_mem]
          intro p hp
          by_contra h
          exact h5 ⟨p, hp, h⟩
        have h7 : ∑ z ∈ N, ρ z = ∑ v, ρ v := by
          refine sum_subset (subset_univ N) fun v _ hv => ?_
          by_contra h
          exact h4 ⟨v, hv, by omega⟩
        unfold uni
        omega
  obtain ⟨N, h2, h3⟩ := h1 Q hQ
  obtain ⟨N', h4, h5⟩ := exists_superset_card_eq h2 hu
  exact ⟨N', h5, h3.trans (uni_mono H ρ h4)⟩

end Unidades

section Aritmetica

theorem coste_le (u r Q : ℕ) : 3 * coste u r Q ≤ u * r - Q + 2 := by
  unfold coste; omega

theorem le_coste (u r Q : ℕ) : u * r - Q ≤ 3 * coste u r Q := by
  unfold coste; omega

theorem simple_num (hs : SteinerTripleSystems) {u r k w : ℕ} (hr : r + 1 ≤ u)
    (h1 : 2 * r + 2 ≤ k * (u - r)) (hw : 0 < w) (hwu : w ≤ u)
    (h2 : (r + k) * w ≤ u * r - r) {s : ℕ} (h3 : u * r + 2 * r + 2 ≤ 3 * s) (hsw : HasTri w s)
    {Q m : ℕ} (hQ : Q ≤ r) (hm : m ≤ Q) : Cabe u (u - Q) r Q (coste u r Q) m := by
  have c1 := coste_le u r Q
  have c2 := le_coste u r Q
  have h0 : r ≤ u * r := Nat.le_mul_of_pos_left r (by omega)
  refine ⟨w, hw, hwu, hsw.mono (by omega), ?_⟩
  set M := coste u r Q
  set g := 3 * (M + m) + (Q - m) - u * r with hg
  have hn : 0 < u - Q := by omega
  have h4 : g ≤ k * (u - Q) :=
    (show g ≤ 2 * r + 2 by omega).trans (h1.trans (Nat.mul_le_mul_left k (by omega)))
  have h5 : r + k ≤ 3 * (M + m) / w := by
    rw [Nat.le_div_iff_mul_le hw]
    omega
  have h6 : g / (u - Q) ≤ k := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h4)
  rcases Nat.lt_or_ge (g / (u - Q)) k with h7 | h7
  · left; omega
  · have h8 : g / (u - Q) = k := le_antisymm h6 h7
    have h9 := Nat.div_add_mod g (u - Q)
    rw [h8, Nat.mul_comm] at h9
    have h10 : g % (u - Q) = 0 := by omega
    rw [h8, h10]
    rcases Nat.lt_or_ge (r + k) (3 * (M + m) / w) with h11 | h11
    · exact Or.inl h11
    · exact Or.inr ⟨le_antisymm h5 h11, Nat.zero_le _⟩

theorem simple_ok (hs : SteinerTripleSystems) {u r : ℕ} (hr : r + 1 ≤ u) (h : simple u r = true)
    {Q m : ℕ} (hQ : Q ≤ r) (hm : m ≤ Q) : Cabe u (u - Q) r Q (coste u r Q) m := by
  obtain ⟨k, hk, h1⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  obtain ⟨i, _, h3⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, Nat.blt_eq] at h3
  have h4 := Nat.le_of_ble_eq_true h1
  have h5 := Nat.le_of_ble_eq_true h3.2
  have hk0 : 0 < r + k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  refine simple_num hs hr h4 h3.1 (by omega) ?_ h5 (hasTri_S hs _) hQ hm
  refine le_trans (Nat.mul_le_mul_left (r + k) (show _ ≤ (u * r - r) / (r + k) by omega)) ?_
  exact Nat.mul_div_le _ _

theorem capa_ok (hs : SteinerTripleSystems) {u r Q M m w : ℕ} (hw : w ≤ u)
    (h : capa u r Q M m w = true) : Cabe u (u - Q) r Q M m := by
  simp only [capa, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  exact ⟨w, h.1, hw, (hasTri_S hs w).mono h.2.1, h.2.2⟩

theorem okN_ok (hs : SteinerTripleSystems) {u r Q : ℕ} (h : okN u r Q = true) {m : ℕ}
    (hm : m ≤ Q) : Cabe u (u - Q) r Q (coste u r Q) m := by
  have h1 := List.all_eq_true.1 h m (List.mem_range.2 (by omega))
  simp only [okm, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact capa_ok hs (min_le_left _ _) h1
  · exact capa_ok hs ((Nat.sub_le _ _).trans (min_le_left _ _)) h1

end Aritmetica

section Casos

theorem cercaQ {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D r Q : ℕ}
    (hr : D + r + 1 = Fintype.card U) (hc : ∀ v, nd H v + ρ v + 1 ≤ r)
    (hR : Q ≤ #(pairs Hᶜ univ) + ∑ v, ρ v) (hQ : Q ≤ r)
    (h : ∀ m ≤ Q, Cabe (Fintype.card U) (Fintype.card U - Q) r Q (coste (Fintype.card U) r Q) m) :
    Fam H ρ D (coste (Fintype.card U) r Q) := by
  obtain ⟨N, h1, h2⟩ := exists_N H ρ hR (by omega)
  have h3 := le_coste (Fintype.card U) r Q
  exact cerca hr hc h2 (by omega) (by omega) (by rw [h1]; exact h)

theorem lej_fam (hs : SteinerTripleSystems) {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D r : ℕ} (hr : D + r + 1 = Fintype.card U) : Fam H ρ D (lej (Fintype.card U) D r) := by
  have h1 := hasTri_S hs (Fintype.card U)
  set u := Fintype.card U with hu
  unfold lej
  have a1 := Nat.mul_div_le (u * D) 3
  have a2 := Nat.mul_div_le (u * r) 3
  rcases min_choice (u * (u - 1) / 2 - 2 * min (u * D / 3) (S u))
    (u * r - 2 * min (min (u * r / 3) (u * D / 3)) (S u)) with h | h
  · rw [h]
    refine lejos1 (h1.mono (min_le_right (u * D / 3) _)) (by rw [← hu]; omega) ?_
    rw [← hu, Nat.choose_two_right]
    omega
  · rw [h]
    exact lejos2 hr (h1.mono (min_le_right (min (u * r / 3) (u * D / 3)) _)) (by rw [← hu]; omega)
      (by rw [← hu]; omega) (by rw [← hu]; omega)

theorem chico (hs : SteinerTripleSystems) {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D r : ℕ} (hr : D + r + 1 = Fintype.card U) (hu : Fintype.card U < 96) (hD : 1 ≤ D)
    (hr1 : 1 ≤ r) (hc : ∀ v, nd H v + ρ v + 1 ≤ r) :
    ∃ m, Fam H ρ D m ∧ (3 * m + min (#(pairs Hᶜ univ) + ∑ v, ρ v) r ≤ Fintype.card U * r + 2 ∨
      bien (Fintype.card U) D r (min (#(pairs Hᶜ univ) + ∑ v, ρ v) r) m = true) := by
  set R := #(pairs Hᶜ univ) + ∑ v, ρ v with hR
  set Q := min R r with hQ
  have hur : r ≤ Fintype.card U * r := Nat.le_mul_of_pos_left r (by omega)
  have near : (∀ m ≤ Q, Cabe (Fintype.card U) (Fintype.card U - Q) r Q
      (coste (Fintype.card U) r Q) m) → ∃ m, Fam H ρ D m ∧
      (3 * m + Q ≤ Fintype.card U * r + 2 ∨ bien (Fintype.card U) D r Q m = true) := by
    intro h
    have := coste_le (Fintype.card U) r Q
    exact ⟨coste (Fintype.card U) r Q, cercaQ hr hc (min_le_left _ _) (min_le_right _ _) h,
      Or.inl (by omega)⟩
  have h1 := fila_ok (u := Fintype.card U) (D := D) (by omega) hu hD (by omega)
  have hl := lej_fam hs (H := H) (ρ := ρ) hr
  have hr' : Fintype.card U - 1 - D = r := by omega
  simp only [fila, hr', Bool.or_eq_true] at h1
  rcases h1 with h1 | h1 | h1
  · exact near fun m hm => simple_ok hs (by omega) h1 (min_le_right _ _) hm
  · refine ⟨_, hl, Or.inr ?_⟩
    simp only [bien, Bool.or_eq_true]
    exact Or.inl h1
  · have h2 := List.all_eq_true.1 h1 Q (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2 | h2 | h2
    · exact near fun m hm => okN_ok hs h2 hm
    · exact ⟨_, hl, Or.inr h2⟩
    · simp only [exc, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h2
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · subst h4
        obtain rfl : r = 2 := by omega
        refine ⟨4, fam_cinco h3, Or.inr ?_⟩
        rw [h3, bien, Bool.or_eq_true]
        left; decide +kernel
      · subst h4
        obtain rfl : r = 4 := by omega
        refine ⟨12, fam_siete h3, Or.inr ?_⟩
        rw [h3, bien, Bool.or_eq_true]
        left; decide +kernel
      · subst h4
        obtain rfl : r = 2 := by omega
        refine ⟨4, fam_cuatro h3 hc (by omega), Or.inl ?_⟩
        rw [h3, h5]
        norm_num
      · subst h4
        obtain rfl : r = 5 := by omega
        refine ⟨19, fam_once h3, Or.inr ?_⟩
        rw [h3, bien, Bool.or_eq_true]
        left; decide +kernel
    · obtain ⟨q, hq, h3⟩ := List.any_eq_true.1 h2
      rw [Bool.and_eq_true] at h3
      have hqQ := List.mem_range.1 hq
      exact ⟨_, cercaQ hr hc (by omega) (by omega) fun m hm => okN_ok hs h3.2 hm, Or.inr h3.1⟩

end Casos

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierre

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

end Erdos1017.CliquePartitionExactValue.Cierre

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierre

noncomputable def fi (u D m : ℝ) : ℝ := u * D - u ^ 2 / 2 - D ^ 2 / 2 + m

theorem j_eq (u D : ℝ) : j u D = 2 / 3 * (u * D) - u ^ 2 / 6 - u / 3 - D ^ 2 / 2 := by
  unfold j; ring

theorem comp9 {u D s t t' σ Dr Q1 : ℝ} (hs0 : 0 ≤ s) (hsu : s ≤ u) (ht : 0 ≤ t) (ht' : |t'| ≤ t)
    (hσ : u + s + t ≤ σ) (h0 : 0 ≤ D) (h2 : D ≤ u) (hDr : D ≤ Dr) (hQ1 : 12 * (σ * t) ≤ Q1) :
    j u D - s * Dr ≤ j u (D + s + t') + Q1 / 6 := by
  have hu : 0 ≤ u := h0.trans h2
  have a2 : -t ≤ t' ∧ t' ≤ t := abs_le.1 ht'
  have a3 : t' ^ 2 ≤ t ^ 2 := by nlinarith
  have a4 : t' * (D - 2 * u / 3) ≤ t * (2 * u / 3) := by
    have : |t' * (D - 2 * u / 3)| ≤ t * (2 * u / 3) := by
      rw [abs_mul]
      apply mul_le_mul ht' _ (abs_nonneg _) ht
      rw [abs_le]; constructor <;> linarith
    exact (le_abs_self _).trans this
  have a5 : s * t' ≤ s * t := mul_le_mul_of_nonneg_left a2.2 hs0
  have a6 : s * D ≤ s * Dr := mul_le_mul_of_nonneg_left hDr hs0
  have a7 : s * s ≤ s * u := mul_le_mul_of_nonneg_left hsu hs0
  have a8 : t * (u + s + t) ≤ t * σ := mul_le_mul_of_nonneg_left hσ ht
  unfold j
  linarith [mul_nonneg hs0 hu, mul_nonneg ht hu, sq_nonneg t, mul_nonneg ht hs0]

structure Datos (n k u D r R s₂ D' t : ℕ) (cp Dr t' σ Q0 Q1 : ℝ) (F : ℕ → Prop) : Prop where
  h8 : ∀ m : ℕ, F m →
    cp ≤ (n : ℝ) ^ 2 / 2 - k + fi u D m - (Q0 - R) - s₂ * Dr - 11 / 12 * Q1
  h6 : e n u ((D : ℝ) + s₂ + t') ≤ k + Q0 + Q1
  hR : (R : ℝ) ≤ Q0
  hRu : R ≤ u * r
  hQ1 : 12 * (σ * t) ≤ Q1
  hs2u : s₂ < u
  ht' : |t'| ≤ t
  hσ : (u : ℝ) + s₂ + t ≤ σ
  hσn : 100000 * σ ≤ n
  hDr : (D : ℝ) ≤ Dr
  hr : D + r + 1 = u
  hr1 : 1 ≤ r
  hD1 : 1 ≤ D
  hD' : Admissible n u D'
  hDabs : (D' : ℝ) = |(D : ℝ) + s₂ + t'|
  hk : n ^ 2 / 4 ≤ k

variable {n k u D r R s₂ D' t : ℕ} {cp Dr t' σ Q0 Q1 : ℝ} {F : ℕ → Prop}

theorem cerca_fin (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F)
    (hF1 : ∃ m, F m ∧ 3 * m + min R r ≤ u * r + 2)
    (hF2 : ∀ i, 2 ≤ i → 10000 * u * i ≤ R → ∃ m, F m ∧ 3 * m + i * r ≤ u * r + 2) :
    cp ≤ W n k + 2 / 3 := by
  obtain ⟨h8, h6, hR, hRu, hQ1, hs2u, ht', hσ, hσn, hDr, hr, hr1, hD1, hD', hDabs, hk⟩ := d
  have hru : (r : ℝ) = u - 1 - D := by
    have : (D : ℝ) + r + 1 = u := by exact_mod_cast hr
    linarith
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have r0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs2u' : (s₂ : ℝ) ≤ u := by exact_mod_cast hs2u.le
  have hσ0 : 0 ≤ σ * t := mul_nonneg (by linarith) t0
  have h9 := comp9 s0 hs2u' t0 ht' hσ D0 (by linarith) hDr hQ1
  have hw0 : (n : ℝ) ^ 2 / 2 - k + (j u ((D : ℝ) + s₂ + t') -
      max (e n u ((D : ℝ) + s₂ + t') - k) 0 / 3) ≤ W n k := by
    have h := le_W (k := k) hD'
    have e1 : (D' : ℝ) ^ 2 = ((D : ℝ) + s₂ + t') ^ 2 := by rw [hDabs, sq_abs]
    have e2 : (D : ℝ) + s₂ + t' ≤ D' := by rw [hDabs]; exact le_abs_self _
    have e3 : e n u D' = e n u ((D : ℝ) + s₂ + t') := by unfold e; rw [e1]
    have e4 : j u ((D : ℝ) + s₂ + t') ≤ j u D' := by
      rw [j_eq, j_eq, e1]
      linarith [mul_le_mul_of_nonneg_left e2 u0]
    rw [e3] at h
    linarith
  have hmax : max (e n u ((D : ℝ) + s₂ + t') - k) 0 ≤ Q0 + Q1 :=
    max_le (by linarith) (by linarith)
  have hfi : ∀ m : ℝ, fi u D m = j u D + m - u * r / 3 := by
    intro m
    unfold fi; rw [j_eq, hru]; ring
  set D₁ : ℝ := (D : ℝ) + s₂ + t' with hD₁
  have ht2 := abs_le.1 ht'
  by_cases hA : R ≤ r ∨ (R : ℝ) ≤ Q0 - R + Q1
  · obtain ⟨m, hm, hm1⟩ := hF1
    have h := h8 m hm
    rw [hfi] at h
    rcases hA with hA | hA
    · rw [min_eq_left hA] at hm1
      have : (3 * m + R : ℝ) ≤ u * r + 2 := by exact_mod_cast hm1
      linarith
    · have : (3 * m : ℝ) ≤ u * r + 2 := by exact_mod_cast (by omega : 3 * m ≤ u * r + 2)
      linarith
  rw [not_or, not_le, not_le] at hA
  obtain ⟨hA1, hA2⟩ := hA
  have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast (by omega : 3 ≤ u)
  have hnp : (0 : ℝ) < 4 / 10 * n := by linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 4 / 10 * n * x = Q0 + Q1 :=
    ⟨(Q0 + Q1) / (4 / 10 * n), by rw [mul_div_assoc', mul_div_cancel_left₀ _ hnp.ne']⟩
  have hxpos : 0 < x := by
    by_contra hc
    linarith [mul_nonneg hnp.le (by linarith : 0 ≤ -x)]
  obtain ⟨i, hi⟩ : ∃ i, i = ⌈x⌉₊ := ⟨_, rfl⟩
  have hi1 : x ≤ i := hi ▸ Nat.le_ceil x
  have hi2 : (i : ℝ) < x + 1 := hi ▸ Nat.ceil_lt_add_one hxpos.le
  have hi0 : 1 ≤ i := by rw [hi]; exact Nat.ceil_pos.2 hxpos
  have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  obtain ⟨m, hm, hm1, hiu⟩ : ∃ m, F m ∧ 3 * m + i * r ≤ u * r + 2 ∧ i ≤ u := by
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl : i = 1 := by omega
      obtain ⟨m, a, b⟩ := hF1
      rw [min_eq_right hA1.le] at b
      exact ⟨m, a, by rw [one_mul]; exact b, by omega⟩
    · have h3 : (2 : ℝ) ≤ i := by exact_mod_cast h
      have h4 : (10000 * u * i : ℝ) ≤ R := by
        have b1 : 4 / 10 * (n : ℝ) * (i / 2) ≤ 4 / 10 * n * x :=
          mul_le_mul_of_nonneg_left (by linarith) hnp.le
        have b2 : (100000 * u : ℝ) * i ≤ n * i := mul_le_mul_of_nonneg_right (by linarith) hiR
        linarith
      have h5 : 10000 * u * i ≤ R := by exact_mod_cast h4
      obtain ⟨m, a, b⟩ := hF2 i h h5
      refine ⟨m, a, b, ?_⟩
      have h6 : u * (10000 * i) ≤ u * r := by
        calc u * (10000 * i) = 10000 * u * i := by ring
          _ ≤ u * r := h5.trans hRu
      have h7 := Nat.le_of_mul_le_mul_left h6 (by omega)
      omega
  obtain ⟨u', hu'⟩ : ∃ u', u = u' + i := ⟨u - i, by omega⟩
  have hu'R : (u' : ℝ) = u - i := by
    have : (u : ℝ) = u' + i := by exact_mod_cast hu'
    linarith
  have hiu' : (i : ℝ) ≤ u := by exact_mod_cast hiu
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℤ, (s : ℝ) = D₁ ∧ (s = D' ∨ s = -D') := by
    rcases le_total 0 D₁ with h | h
    · exact ⟨D', by rw [abs_of_nonneg h] at hDabs; exact_mod_cast hDabs, Or.inl rfl⟩
    · exact ⟨-D', by rw [abs_of_nonpos h] at hDabs; push_cast; linarith, Or.inr rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, s - i = E ∨ s - i = -E := ⟨_, Int.natAbs_eq (s - i)⟩
  have hEsq : (E : ℝ) ^ 2 = (D₁ - i) ^ 2 ∧ D₁ - i ≤ E := by
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    rcases hE with h | h
    · have h1 : D₁ - i = E := by rw [← hs1]; exact_mod_cast h
      rw [h1]; exact ⟨rfl, le_rfl⟩
    · have h1 : D₁ - i = -E := by rw [← hs1]; exact_mod_cast h
      rw [h1]; exact ⟨by ring, by linarith⟩
  have hD'b : (D' : ℝ) ≤ D + s₂ + t := by
    rw [hDabs, abs_le]; constructor <;> linarith
  have hD'n : 100 * (D' + i) ≤ n := by
    have : (100 * (D' + i) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hadm : Admissible n u' E := by
    obtain ⟨c1, c2, c3⟩ := hD'
    unfold Nat.ModEq at c3
    refine ⟨by omega, ?_, ?_⟩
    · rcases hE with h | h <;> rcases hs2 with h' | h' <;> omega
    · unfold Nat.ModEq
      rcases hE with h | h <;> rcases hs2 with h' | h' <;> omega
  have hW := le_W (k := k) hadm
  have he : e n u' E ≤ k := by
    have e1 : e n u' E = e n u D₁ - i * ((n - 1 - u - D₁ + i) / 2) := by
      unfold e
      rw [hEsq.1, hu'R]; ring
    have e2 : (i : ℝ) * (4 / 10 * n) ≤ i * ((n - 1 - u - D₁ + i) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hiR
    have e3 : 4 / 10 * n * x ≤ 4 / 10 * n * i := mul_le_mul_of_nonneg_left hi1 hnp.le
    linarith
  rw [max_eq_right (by linarith)] at hW
  have hj : j u D₁ - i * (u - 1 - D₁) / 3 ≤ j u' E := by
    have e1 : j u D₁ - i * (u - 1 - D₁) / 3 = j u' (D₁ - i) := by
      rw [j_eq, j_eq, hu'R]; ring
    rw [e1, j_eq, j_eq, hEsq.1]
    linarith [mul_le_mul_of_nonneg_left hEsq.2 (Nat.cast_nonneg u' : (0 : ℝ) ≤ u')]
  have k1 : (i : ℝ) * (u - 1 - D₁) ≤ i * (r + t) := mul_le_mul_of_nonneg_left (by linarith) hiR
  have k2 : (i : ℝ) * t ≤ σ * t := mul_le_mul_of_nonneg_right (by linarith) t0
  have k3 : (3 * m + i * r : ℝ) ≤ u * r + 2 := by exact_mod_cast hm1
  have h := h8 m hm
  rw [hfi] at h
  linarith

theorem baja {n k u : ℕ} {Y i : ℝ} (hn : 1000 ≤ n) (hun : 100000 * (u : ℝ) ≤ n)
    (hE : (n : ℝ) ^ 2 / 4 + n * u / 2 - (u : ℝ) ^ 2 / 4 - u / 2 ≤ k + Y)
    (hi0 : 0 ≤ i) (hi : Y ≤ 4 / 10 * n * i) (d : ℝ) : e n (u - i) d ≤ k := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 / 10 * n) * i ≤ (n / 2 - (2 * u - i) / 4 - 1 / 2) * i :=
    mul_le_mul_of_nonneg_right (by linarith) hi0
  unfold e
  linarith [sq_nonneg d]

theorem W_baja {n k u i : ℕ} {Y : ℝ} (hn : 1000 ≤ n) (hun : 100000 * (u : ℝ) ≤ n)
    (hE : (n : ℝ) ^ 2 / 4 + n * u / 2 - (u : ℝ) ^ 2 / 4 - u / 2 ≤ k + Y)
    (hi : Y ≤ 4 / 10 * n * i) (hiu : i ≤ u) :
    (n : ℝ) ^ 2 / 2 - k + ((u : ℝ) - i) ^ 2 / 18 - ((u : ℝ) - i) / 3 - 1 / 2 ≤ W n k := by
  obtain ⟨u', hu'⟩ : ∃ u', u = u' + i := ⟨u - i, by omega⟩
  have hu'R : (u' : ℝ) = u - i := by
    have : (u : ℝ) = u' + i := by exact_mod_cast hu'
    linarith
  have hun' : 100000 * u ≤ n := by exact_mod_cast hun
  obtain ⟨d, hd, hd1⟩ := exists_parity n u' (by omega) hn
  have h := le_W (k := k) hd
  have h1 := baja hn hun hE (Nat.cast_nonneg i) hi d
  rw [← hu'R] at h1 ⊢
  rw [max_eq_right (by linarith)] at h
  have h7 : ((d : ℝ) - 2 * u' / 3) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have := abs_nonneg ((d : ℝ) - 2 * u' / 3)
    nlinarith
  unfold j at h
  linarith

theorem Datos.energia (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F) :
    (n : ℝ) ^ 2 / 4 + n * u / 2 - (u : ℝ) ^ 2 / 4 - u / 2 ≤
      k + (3 * (u : ℝ) ^ 2 + 2 * (Q0 - R + Q1)) := by
  obtain ⟨h8, h6, hR, hRu, hQ1, hs2u, ht', hσ, hσn, hDr, hr, hr1, hD1, hD', hDabs, hk⟩ := d
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hs2u' : (s₂ : ℝ) ≤ u := by exact_mod_cast hs2u.le
  have hDu : (D : ℝ) ≤ u := by exact_mod_cast (by omega : D ≤ u)
  have hru : (r : ℝ) ≤ u := by exact_mod_cast (by omega : r ≤ u)
  have hRu' : (R : ℝ) ≤ u * r := by exact_mod_cast hRu
  have a1 : (u : ℝ) * r ≤ u * u := mul_le_mul_of_nonneg_left hru u0
  have a2 := abs_le.1 ht'
  have b1 : ((D : ℝ) + s₂ + t') ^ 2 ≤ (2 * u + t) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have a8 : (t : ℝ) * (u + s₂ + t) ≤ t * σ := mul_le_mul_of_nonneg_left hσ t0
  have a9 : (0 : ℝ) ≤ t * u := mul_nonneg t0 u0
  have a10 : (0 : ℝ) ≤ t * s₂ := mul_nonneg t0 s0
  unfold e at h6
  linarith [sq_nonneg (t : ℝ), sq_nonneg (u : ℝ)]

theorem Datos.cota (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F) {m : ℕ} (hm : F m) :
    cp ≤ (n : ℝ) ^ 2 / 2 - k + fi u D m - 11 / 12 * (Q0 - R + Q1) := by
  have h := d.h8 m hm
  have h1 := d.hR
  have h2 : (0 : ℝ) ≤ s₂ * Dr :=
    mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans d.hDr)
  linarith

theorem Datos.Q1_nonneg (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F) : 0 ≤ Q1 := by
  have h1 := d.hQ1
  have h2 := d.hσ
  have h3 : (0 : ℝ) ≤ σ * t := mul_nonneg
    ((by positivity : (0 : ℝ) ≤ u + s₂ + t).trans h2) (Nat.cast_nonneg _)
  linarith

theorem Datos.hun (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F) :
    100000 * (u : ℝ) ≤ n := by
  have h1 := d.hσ
  have h2 := d.hσn
  have h3 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  linarith

theorem lejos_fin (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F) {C : ℝ} (hC : 0 ≤ C)
    (hn0 : 3 * (2000 * (C + 1)) ^ 2 + 4 * ((C + 1) * (2000 * (C + 1))) ≤ 4 / 10 * n)
    (hF1 : ∃ m : ℕ, F m ∧ fi u D m ≤ ((u : ℝ) - 1) ^ 2 / 18 - ((u : ℝ) - 1) / 3 + 1 / 6)
    (hF2 : ∃ m : ℕ, F m ∧ fi u D m ≤ (u : ℝ) ^ 2 / 18 - (u : ℝ) ^ 2 / 1800 + C * u) :
    cp < W n k + 1 := by
  have hE := d.energia
  have hQ1 := d.Q1_nonneg
  have hun := d.hun
  have hR := d.hR
  have hu3 : 3 ≤ u := by have := d.hr; have := d.hr1; have := d.hD1; omega
  have u0 : (3 : ℝ) ≤ u := by exact_mod_cast hu3
  have hn : 1000 ≤ n := by
    have : (1000 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hcota := fun m hm => d.cota (m := m) hm
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q0 - R + Q1 := ⟨_, rfl⟩
  rw [← hZ] at hE
  simp only [← hZ] at hcota
  have hZ0 : 0 ≤ Z := by linarith
  by_cases h1 : 3 * (u : ℝ) ^ 2 + 2 * Z ≤ 4 / 10 * n
  · obtain ⟨m, hm, hm1⟩ := hF1
    have h2 := W_baja (i := 1) hn hun hE (by push_cast; linarith) (by omega)
    have h3 := hcota m hm
    push_cast at h2
    linarith
  rw [not_le] at h1
  obtain ⟨m, hm, hm1⟩ := hF2
  have h3 := hcota m hm
  have hnp : (0 : ℝ) < 4 / 10 * n := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 4 / 10 * n * x = 3 * (u : ℝ) ^ 2 + 2 * Z :=
    ⟨(3 * (u : ℝ) ^ 2 + 2 * Z) / (4 / 10 * n), by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hnp.ne']⟩
  have hx0 : 0 ≤ x := by
    by_contra hc
    linarith [mul_pos hnp (by linarith : 0 < -x), sq_nonneg (u : ℝ)]
  have hux : 40000 * ((u : ℝ) * x) ≤ 3 * (u : ℝ) ^ 2 + 2 * Z := by
    have := mul_le_mul_of_nonneg_right hun hx0
    linarith
  have hW : (n : ℝ) ^ 2 / 2 - k + (u : ℝ) ^ 2 / 18 - u * (x + 1) / 9 - u / 3 - 1 / 2 ≤ W n k := by
    have hi1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
    have hi2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    by_cases hiu : ⌈x⌉₊ ≤ u
    · have h2 := W_baja (i := ⌈x⌉₊) hn hun hE
        (by rw [← hx]; exact mul_le_mul_of_nonneg_left hi1 hnp.le) hiu
      have h4 : (u : ℝ) * ⌈x⌉₊ ≤ u * (x + 1) := mul_le_mul_of_nonneg_left hi2.le (by linarith)
      have h5 : (0 : ℝ) ≤ (⌈x⌉₊ : ℝ) := Nat.cast_nonneg _
      linarith [sq_nonneg (⌈x⌉₊ : ℝ)]
    · have h2 := W_ge (n := n) (by omega) d.hk
      have h4 : (u : ℝ) < (⌈x⌉₊ : ℝ) := by exact_mod_cast not_le.1 hiu
      have h5 : (u : ℝ) * u ≤ u * (x + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [sq_nonneg (u : ℝ)]
  by_cases hu : 2000 * (C + 1) ≤ u
  · have h4 : 2000 * (C + 1) * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    linarith
  · rw [not_le] at hu
    have h4 : (u : ℝ) ^ 2 ≤ (2000 * (C + 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le 2
    have h5 : (C + 1) * u ≤ (C + 1) * (2000 * (C + 1)) :=
      mul_le_mul_of_nonneg_left hu.le (by linarith)
    linarith [sq_nonneg (u : ℝ)]

theorem sq_cast (a b : ℕ) : ((sq a b : ℕ) : ℝ) = ((a : ℝ) - b) ^ 2 := by
  unfold sq
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]; ring

theorem par_ok {u D r m q x : ℕ} (hr : D + r + 1 = u) (h : par u D r m q x = true) :
    ∃ v d : ℕ, (v = 0 ∨ v = u - 1) ∧ d % 2 = (q + v) % 2 ∧ d ≤ u + 3 ∧
      fi u D m < 1 + j v d + x := by
  obtain ⟨v, hv, h1⟩ := List.any_eq_true.1 h
  obtain ⟨i, hi, h2⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, Nat.beq_eq, comp, Nat.blt_eq] at h2
  obtain ⟨h3, h4⟩ := h2
  have hv' : v = 0 ∨ v = u - 1 := by simpa using hv
  have hi' := List.mem_range.1 hi
  refine ⟨v, 2 * v / 3 - 1 + i, hv', h3, by omega, ?_⟩
  generalize 2 * v / 3 - 1 + i = d at h4
  have h5 := (Nat.cast_lt (α := ℝ)).2 h4
  push_cast [sq_cast] at h5
  have hru : (r : ℝ) = u - 1 - D := by
    have : (D : ℝ) + r + 1 = u := by exact_mod_cast hr
    linarith
  rw [hru] at h5
  unfold fi j
  linarith

theorem chico_fin (d : Datos n k u D r R s₂ D' t cp Dr t' σ Q0 Q1 F) (hu : u < 96)
    (hn : 1000000 ≤ n) {m : ℕ} (hm : F m) (hb : bien u D r (min R r) m = true) :
    cp < W n k + 1 := by
  have hE := d.energia
  have hQ1 := d.Q1_nonneg
  have hun := d.hun
  have hR := d.hR
  have hr := d.hr
  have hr1 := d.hr1
  have hD1 := d.hD1
  have hcota := d.cota hm
  have h8 := d.h8 m hm
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q0 - R + Q1 := ⟨_, rfl⟩
  rw [← hZ] at hE hcota
  have hZ0 : 0 ≤ Z := by linarith
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hu' : (u : ℝ) ≤ 96 := by exact_mod_cast hu.le
  have hDu : (D : ℝ) ≤ u := by exact_mod_cast (by omega : D ≤ u)
  simp only [bien, Bool.or_eq_true, fuerte, debil, Bool.and_eq_true, Nat.blt_eq] at hb
  have hp0 : par u D r m 0 D = true ∧ par u D r m 1 D = true := by
    rcases hb with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.1, h.2.2.1⟩
  by_cases hY : 3 * (u : ℝ) ^ 2 + 2 * Z ≤ 4 / 10 * n
  swap
  · obtain ⟨v, d', h1, h2, h3, h4⟩ := par_ok hr hp0.1
    have hW := W_ge (n := n) (by omega) d.hk
    have h5 : (v : ℝ) ≤ 96 := by exact_mod_cast (by omega : v ≤ 96)
    have h6 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have h7 : j v d' ≤ 96 ^ 2 / 18 := by
      unfold j
      nlinarith [sq_nonneg ((d' : ℝ) - 2 * v / 3)]
    have h9 : (u : ℝ) ^ 2 ≤ 96 ^ 2 := pow_le_pow_left₀ u0 hu' 2
    rw [not_le] at hY
    linarith
  have hvd : ∀ v d' : ℕ, (v = 0 ∨ v = u - 1) → (v + d') % 2 = n % 2 → d' ≤ u + 3 →
      (n : ℝ) ^ 2 / 2 - k + j v d' ≤ W n k := by
    intro v d' h1 h2 h3
    have h4 : Admissible n v d' := by
      refine ⟨by omega, by omega, ?_⟩
      unfold Nat.ModEq
      omega
    have h5 : e n v d' ≤ k := by
      rcases h1 with rfl | h1
      · exact e_zero_le d.hk (by omega)
      · have h6 := baja (i := 1) (by omega) hun hE (by norm_num) (by linarith) (d' : ℝ)
        have h7 : (v : ℝ) = u - 1 := by
          have : (v : ℝ) + 1 = u := by exact_mod_cast (by omega : v + 1 = u)
          linarith
        rw [h7]; exact h6
    have h6 := le_W (k := k) h4
    rw [max_eq_right (by linarith)] at h6
    linarith
  by_cases hs : s₂ = 0 ∧ t = 0
  swap
  · have hsD : (D : ℝ) ≤ s₂ * Dr + 11 / 12 * Q1 := by
      have a1 := d.hDr
      have a2 := d.hσ
      have a3 := d.hQ1
      have s0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
      have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      by_cases h : s₂ = 0
      · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
        have h2 : σ * 1 ≤ σ * t := mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : 0 ≤ (s₂ : ℝ) * Dr := mul_nonneg s0 (by linarith)
        linarith
      · have h1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast (by omega : 1 ≤ s₂)
        have h2 : 1 * Dr ≤ s₂ * Dr := mul_le_mul_of_nonneg_right h1 (by linarith)
        linarith
    obtain ⟨q, hq, hp⟩ : ∃ q, q = n % 2 ∧ par u D r m q D = true := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact ⟨0, h.symm, hp0.1⟩
      · exact ⟨1, h.symm, hp0.2⟩
    obtain ⟨v, d', h1, h2, h3, h4⟩ := par_ok hr hp
    have h5 := hvd v d' h1 (by omega) h3
    linarith
  obtain ⟨hs1, hs2⟩ := hs
  have ht' : t' = 0 := by
    have := d.ht'
    rw [hs2] at this
    simpa using this
  have h6 := d.h6
  have hDabs := d.hDabs
  rw [ht', hs1] at h6 hDabs
  simp only [Nat.cast_zero, add_zero, Nat.abs_cast, Nat.cast_inj] at h6 hDabs
  obtain ⟨c1, c2, c3⟩ := d.hD'
  rw [hDabs] at c3
  unfold Nat.ModEq at c3
  rcases hb with h | h
  · obtain ⟨v, d', h1, h2, h3, h4⟩ := par_ok hr h.2.2
    have h5 := hvd v d' h1 (by omega) h3
    push_cast at h4
    linarith
  · obtain ⟨h1, -, -, h2⟩ := h
    obtain ⟨d', hd, h3⟩ := List.any_eq_true.1 h2
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h3
    obtain ⟨h4, h5⟩ := h3
    have hd' := List.mem_range.1 hd
    have hQ : min R r = R := by omega
    rw [hQ] at h5
    have h7 : Admissible n u d' := by
      refine ⟨c1, by omega, ?_⟩
      unfold Nat.ModEq
      omega
    have h9 := le_W (k := k) h7
    obtain ⟨P, hP⟩ : ∃ P, P = 4 * R + D * D - d' * d' := ⟨_, rfl⟩
    have hP1 : 4 * R + D * D ≤ P + d' * d' := by omega
    rw [← hP] at h5
    have hP2 : (4 * R + D * D : ℝ) ≤ P + d' * d' := by exact_mod_cast hP1
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h10 := (Nat.cast_lt (α := ℝ)).2 h5
    push_cast [sq_cast] at h10
    have hru : (r : ℝ) = u - 1 - D := by
      have : (D : ℝ) + r + 1 = u := by exact_mod_cast hr
      linarith
    rw [hru] at h10
    have h11 : max (e n u d' - k) 0 ≤ P / 4 + Z := by
      refine max_le ?_ (by linarith)
      unfold e at h6 ⊢
      linarith
    have h12 : fi u D m < 1 + j u d' - P / 12 := by
      unfold fi j
      linarith
    linarith

end Erdos1017.CliquePartitionExactValue.Cierre

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue

open Cierre

variable {U : Type*} [Fintype U] [DecidableEq U]

section Unidades

theorem exists_prom (f : U → ℕ) (s : ℕ) : ∀ (k : ℕ) (A : Finset U), #A = k → s ≤ k →
    ∃ N ⊆ A, #N = s ∧ s * ∑ v ∈ A, f v ≤ k * ∑ v ∈ N, f v := by
  intro k
  induction k with
  | zero =>
    intro A hA hs
    exact ⟨∅, empty_subset _, by rw [card_empty]; omega, by simp [Nat.le_zero.1 hs]⟩
  | succ k ih =>
    intro A hA hs
    rcases Nat.lt_or_ge k s with h | h
    · obtain rfl : s = k + 1 := by omega
      exact ⟨A, Subset.rfl, hA, le_rfl⟩
    · obtain ⟨a, ha, hmin⟩ := exists_min_image A f (card_pos.1 (by omega))
      have h1 : (k + 1) * f a ≤ ∑ v ∈ A, f v := by
        have := card_nsmul_le_sum A f (f a) hmin
        rwa [hA, smul_eq_mul] at this
      have h2 := add_sum_erase A f ha
      obtain ⟨N, hN, hNs, hN2⟩ := ih (A.erase a) (by rw [card_erase_of_mem ha, hA]; rfl) h
      refine ⟨N, hN.trans (erase_subset _ _), hNs, ?_⟩
      rw [← h2] at h1 ⊢
      generalize ∑ v ∈ A.erase a, f v = x at *
      generalize ∑ v ∈ N, f v = y at *
      generalize f a = z at *
      rcases Nat.eq_zero_or_pos k with h3 | h3
      · obtain rfl : s = 0 := by omega
        simp
      · refine Nat.le_of_mul_le_mul_left (c := k) ?_ h3
        have h4 : k * z ≤ x := by linarith
        have h5 : s * (k * z) ≤ s * x := Nat.mul_le_mul_left s h4
        have h6 : (k + 1) * (s * x) ≤ (k + 1) * (k * y) := Nat.mul_le_mul_left _ hN2
        linarith

variable (H : SimpleGraph U) [DecidableRel H.Adj] (ρ : U → ℕ)

theorem mult_compl (v : U) : mult (pairs Hᶜ univ) v = nd H v := by
  rw [mult_pairs (mem_univ v)]
  unfold dg nd
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj, ne_comm]

theorem sum_nd : ∑ v, nd H v = 2 * #(pairs Hᶜ univ) := by
  rw [two_mul_card_pairs]
  exact sum_congr rfl fun v _ => by rw [← mult_compl, mult_pairs (mem_univ v)]

theorem sum_le_uni (N : Finset U) : ∑ z ∈ N, (nd H z + ρ z) ≤ 2 * uni H ρ N := by
  have h1 : ∑ z ∈ N, nd H z ≤ 2 * #{p ∈ pairs Hᶜ univ | ∃ z ∈ N, z ∈ p} := by
    rw [sum_congr rfl fun z _ => (mult_compl H z).symm]
    change ∑ z ∈ N, #{p ∈ pairs Hᶜ univ | z ∈ p} ≤ _
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun p hp => ?_
    split_ifs with h
    · rw [← card_filter]
      have h2 : #{z ∈ N | z ∈ p} ≤ #p := card_le_card fun z hz => (mem_filter.1 hz).2
      rw [(mem_pairs.1 hp).2.1] at h2
      exact h2
    · refine le_of_eq (sum_eq_zero fun z hz => ?_)
      rw [if_neg fun h' => h ⟨z, hz, h'⟩]
  rw [sum_add_distrib]
  unfold uni
  omega

end Unidades

section Cerca

theorem num_w {u r : ℕ} (hu : 96 ≤ u) (h38 : 100 * r ≤ 38 * u) (hr1 : 1 ≤ r) :
    0 < (u * r - r) / (r + 2) ∧ (u * r - r) / (r + 2) ≤ u ∧
      u * r + 2 * r + 2 ≤ 3 * S₀ ((u * r - r) / (r + 2)) := by
  have hur : r ≤ u * r := Nat.le_mul_of_pos_left r (by omega)
  have h1 := Nat.mul_div_le (u * r - r) (r + 2)
  have h2 := Nat.lt_mul_div_succ (u * r - r) (by omega : 0 < r + 2)
  set w := (u * r - r) / (r + 2) with hw
  have hwu : w ≤ u := by
    refine Nat.le_of_mul_le_mul_left (h1.trans ?_) (by omega : 0 < r + 2)
    calc u * r - r ≤ u * r := Nat.sub_le _ _
      _ ≤ (r + 2) * u := by linarith
  have hS := le_S₀ w
  have h3 : u * r ≤ (r + 2) * w + 2 * r + 1 := by
    rw [Nat.mul_add] at h2
    omega
  have h3' : (u * r : ℝ) ≤ (r + 2) * w + 2 * r + 1 := by exact_mod_cast h3
  have hS' : (w * w : ℝ) ≤ 6 * S₀ w + 3 * w := by exact_mod_cast hS
  have u1 : (96 : ℝ) ≤ u := by exact_mod_cast hu
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hh : (100 * r : ℝ) ≤ 38 * u := by exact_mod_cast h38
  have f0 : (0 : ℝ) ≤ u ^ 2 * r - 2 * u * r ^ 2 - 15 * (u * r) - 16 * u - 4 * r ^ 2 - 16 * r - 16 := by
    have g0 : r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
    rcases g0 with g0 | g0 | g0
    · rw [g0]; push_cast; nlinarith
    · rw [g0]; push_cast; nlinarith
    · have r3 : (3 : ℝ) ≤ r := by exact_mod_cast g0
      have ur0 : (0 : ℝ) ≤ u * r := by positivity
      linarith [mul_nonneg ur0 (by linarith : (0 : ℝ) ≤ 38 * u - 100 * r),
        mul_nonneg ur0 (by linarith : (0 : ℝ) ≤ u - 96),
        mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ r - 3),
        mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ 38 * u - 100 * r),
        mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ u - 96)]
  have key : (u * r + 2 * r + 2 : ℝ) ≤ 3 * S₀ w := by
    by_contra hc
    rw [not_le] at hc
    have c1 : (w * w - 3 * w : ℝ) < 2 * (u * r) + 4 * r + 4 := by linarith
    have c2 : ((r : ℝ) + 2) ^ 2 * (w * w - 3 * w) < (r + 2) ^ 2 * (2 * (u * r) + 4 * r + 4) :=
      mul_lt_mul_of_pos_left c1 (by positivity)
    have c3 : (0 : ℝ) ≤ ((r + 2) * w - (u * r - 2 * r - 1)) *
        ((r + 2) * w + (u * r - 2 * r - 1) - 3 * (r + 2)) := by
      have : (96 * r : ℝ) ≤ u * r := mul_le_mul_of_nonneg_right u1 (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
    have c4 := mul_nonneg (by linarith : (0 : ℝ) ≤ r) f0
    have c5 : (0 : ℝ) ≤ 6 * r ^ 2 + 3 * r - 9 := by nlinarith
    linarith
  have key' : u * r + 2 * r + 2 ≤ 3 * S₀ w := by exact_mod_cast key
  refine ⟨?_, hwu, key'⟩
  rcases Nat.eq_zero_or_pos w with h | h
  · rw [h] at key'
    have : S₀ 0 = 0 := rfl
    omega
  · exact h

theorem cerca1 (hs : SteinerTripleSystems) {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D r : ℕ} (hr : D + r + 1 = Fintype.card U) (hu : 96 ≤ Fintype.card U)
    (h38 : 100 * r ≤ 38 * Fintype.card U) (hr1 : 1 ≤ r) (hc : ∀ v, nd H v + ρ v + 1 ≤ r) :
    ∃ m, Fam H ρ D m ∧
      3 * m + min (#(pairs Hᶜ univ) + ∑ v, ρ v) r ≤ Fintype.card U * r + 2 := by
  obtain ⟨w1, w2, w3⟩ := num_w hu h38 hr1
  have hur : r ≤ Fintype.card U * r := Nat.le_mul_of_pos_left r (by omega)
  have h1 := coste_le (Fintype.card U) r (min (#(pairs Hᶜ univ) + ∑ v, ρ v) r)
  have h2 : min (#(pairs Hᶜ univ) + ∑ v, ρ v) r ≤ r := min_le_right _ _
  refine ⟨_, cercaQ hr hc (min_le_left _ _) h2 fun m hm => simple_num (k := 2) hs (by omega)
    (by omega) w1 w2 (Nat.mul_div_le _ _) w3 (hasTri_S₀ hs _) h2 hm, ?_⟩
  omega

theorem num_w2 {u r i s m M w : ℕ} (hi : 1 ≤ i) (hir : 10000 * i ≤ r)
    (h38 : 100 * r ≤ 38 * u) (hs : s = (u + 19) / 20) (hw : w = 9 * u / 10)
    (hM1 : 3 * M ≤ u * r - i * r + 2) (hM2 : u * r - i * r ≤ 3 * M) (hm : m ≤ i * r) :
    0 < w ∧ w ≤ u ∧ M + m ≤ S₀ w ∧
      r + (3 * (M + m) + (i * r - m) - u * r) / (u - s) < 3 * (M + m) / w := by
  have hw0 : 0 < w := by omega
  have hle : i * r ≤ u * r := Nat.mul_le_mul_right r (by omega)
  have a1 : 10000 * (i * r) ≤ u * r := by
    calc 10000 * (i * r) = (10000 * i) * r := by ring
      _ ≤ u * r := Nat.mul_le_mul_right r (by omega)
  have a2 : 10000 * u ≤ u * r := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left u (by omega)
  refine ⟨hw0, by omega, ?_, ?_⟩
  · have hS := le_S₀ w
    have hS' : (w * w : ℝ) ≤ 6 * S₀ w + 3 * w := by exact_mod_cast hS
    have b1 : 6 * (M + m) ≤ 2 * (u * r) + 4 * (i * r) + 4 := by omega
    have b1' : (6 * (M + m) : ℝ) ≤ 2 * (u * r) + 4 * (i * r) + 4 := by exact_mod_cast b1
    have a1' : (10000 * (i * r) : ℝ) ≤ u * r := by exact_mod_cast a1
    have b2 : (9 * u : ℝ) ≤ 10 * w + 9 := by exact_mod_cast (by omega : 9 * u ≤ 10 * w + 9)
    have b3 : (10 * w : ℝ) ≤ 9 * u := by exact_mod_cast (by omega : 10 * w ≤ 9 * u)
    have b4 : (10000 : ℝ) ≤ u := by exact_mod_cast (by omega : 10000 ≤ u)
    have b5 : (100 * r : ℝ) ≤ 38 * u := by exact_mod_cast h38
    have b6 : (100 * r : ℝ) * u ≤ 38 * u * u := mul_le_mul_of_nonneg_right b5 (by linarith)
    have b7 : ((9 * u - 9) / 10 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b8 : (10000 * u : ℝ) ≤ u * u := mul_le_mul_of_nonneg_right b4 (by linarith)
    have key : (M + m : ℝ) ≤ S₀ w := by linarith
    exact_mod_cast key
  · set g := 3 * (M + m) + (i * r - m) - u * r with hg
    have h1 : g / (u - s) * (u - s) ≤ g := Nat.div_mul_le_self _ _
    have h2 : g / (u - s) * w ≤ g / (u - s) * (u - s) := Nat.mul_le_mul_left _ (by omega)
    have h3 : g ≤ 2 * (i * r) + 2 := by omega
    have h4 : 10 * (w * r) ≤ 9 * (u * r) := by
      calc 10 * (w * r) = (10 * w) * r := by ring
        _ ≤ (9 * u) * r := Nat.mul_le_mul_right r (by omega)
        _ = 9 * (u * r) := by ring
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hw0).2 ?_)
    have h5 : (r + g / (u - s)).succ * w = w * r + g / (u - s) * w + w := by
      rw [Nat.succ_eq_add_one]; ring
    rw [h5]
    omega

theorem cerca2 (hs : SteinerTripleSystems) {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D r i : ℕ} (hr : D + r + 1 = Fintype.card U) (h38 : 100 * r ≤ 38 * Fintype.card U)
    (hr1 : 1 ≤ r) (hc : ∀ v, nd H v + ρ v + 1 ≤ r) (hi : 1 ≤ i)
    (hR : 10000 * Fintype.card U * i ≤ #(pairs Hᶜ univ) + ∑ v, ρ v)
    (hRu : #(pairs Hᶜ univ) + ∑ v, ρ v ≤ Fintype.card U * r) :
    ∃ m, Fam H ρ D m ∧ 3 * m + i * r ≤ Fintype.card U * r + 2 := by
  set u := Fintype.card U with hu
  have hu0 : 0 < u := by omega
  have hir : 10000 * i ≤ r := by
    refine Nat.le_of_mul_le_mul_left (c := u) ?_ hu0
    calc u * (10000 * i) = 10000 * u * i := by ring
      _ ≤ u * r := hR.trans hRu
  obtain ⟨N, -, hN, hN2⟩ := exists_prom (fun v => nd H v + ρ v) ((u + 19) / 20) u univ
    (by rw [card_univ]) (by omega)
  have h1 := sum_le_uni H ρ N
  have h2 : #(pairs Hᶜ univ) + ∑ v, ρ v ≤ ∑ v, (nd H v + ρ v) := by
    rw [sum_add_distrib, sum_nd]; omega
  have h3 : i * r ≤ uni H ρ N := by
    generalize ∑ v, (nd H v + ρ v) = x at *
    generalize ∑ v ∈ N, (nd H v + ρ v) = y at *
    have k1 : u * x ≤ u * (20 * y) := by
      calc u * x ≤ (20 * ((u + 19) / 20)) * x := Nat.mul_le_mul_right x (by omega)
        _ = 20 * ((u + 19) / 20 * x) := by ring
        _ ≤ 20 * (u * y) := Nat.mul_le_mul_left 20 hN2
        _ = u * (20 * y) := by ring
    have k2 := Nat.le_of_mul_le_mul_left k1 hu0
    have k3 : i * r ≤ u * i := by
      rw [Nat.mul_comm u i]; exact Nat.mul_le_mul_left i (by omega)
    have k4 : 10000 * u * i = 10000 * (u * i) := by ring
    omega
  have hle : i * r ≤ u * r := Nat.mul_le_mul_right r (by omega)
  have c1 := coste_le u r (i * r)
  have c2 := le_coste u r (i * r)
  refine ⟨coste u r (i * r), cerca hr hc h3 (by omega) (by rw [← hu]; omega) fun m hm => ?_, by omega⟩
  obtain ⟨d1, d2, d3, d4⟩ := num_w2 hi hir h38 rfl rfl c1 c2 hm
  refine ⟨9 * u / 10, d1, d2, (hasTri_S₀ hs _).mono d3, Or.inl ?_⟩
  rw [← hu, hN]
  exact d4

end Cerca

section Lejos

theorem lejos_i (hs : SteinerTripleSystems) {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D : ℕ} (hD : 2 * D + 3 ≤ Fintype.card U) : ∃ m : ℕ, Fam H ρ D m ∧
      fi (Fintype.card U) D m ≤ (Fintype.card U : ℝ) * D / 3 - (D : ℝ) ^ 2 / 2
        - (Fintype.card U : ℝ) / 2 + 4 / 3 := by
  have h1 := hasTri_S₀ hs (Fintype.card U)
  set u := Fintype.card U with hu
  have h2 := le_S₀ u
  have h3 : u * (2 * D + 3) ≤ u * u := Nat.mul_le_mul_left u hD
  have h4 : u * (2 * D + 3) = 2 * (u * D) + 3 * u := by ring
  obtain ⟨N, hN⟩ : ∃ N, N = u * D / 3 := ⟨_, rfl⟩
  have h5 : 3 * N ≤ u * D := by omega
  have h6 : u * D ≤ 3 * N + 2 := by omega
  have hC : ((u.choose 2 : ℕ) : ℝ) = u * (u - 1) / 2 := Nat.cast_choose_two ℝ u
  have h5' : (3 * N : ℝ) ≤ u * D := by exact_mod_cast h5
  have h6' : (u * D : ℝ) ≤ 3 * N + 2 := by exact_mod_cast h6
  have h3' : (2 * (u * D) + 3 * u : ℝ) ≤ u * u := by exact_mod_cast (h4 ▸ h3)
  have h7 : 2 * N ≤ u.choose 2 := by
    have : (2 * N : ℝ) ≤ (u.choose 2 : ℕ) := by
      rw [hC]
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  refine ⟨u.choose 2 - 2 * N, lejos1 (h1.mono (by omega : N ≤ S₀ u)) h5 (by rw [← hu]; omega), ?_⟩
  rw [Nat.cast_sub h7, hC]
  unfold fi
  push_cast
  linarith

theorem lejos_ii (hs : SteinerTripleSystems) {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D r : ℕ} (hr : D + r + 1 = Fintype.card U) (hD : Fintype.card U ≤ 2 * D + 2)
    (hu96 : 96 ≤ Fintype.card U) : ∃ m : ℕ, Fam H ρ D m ∧
      (fi (Fintype.card U) D m ≤ j (Fintype.card U) D + 4 / 3 ∨
        fi (Fintype.card U) D m ≤ (Fintype.card U : ℝ) ^ 2 / 24 + (Fintype.card U : ℝ) / 2) := by
  have h1 := hasTri_S₀ hs (Fintype.card U)
  set u := Fintype.card U with hu
  have h2 := le_S₀ u
  obtain ⟨N, hN⟩ : ∃ N, N = min (min (u * r / 3) (u * D / 3)) (S₀ u) := ⟨_, rfl⟩
  have h3 : 3 * N ≤ u * r := by omega
  have h4 : 3 * N ≤ u * D := by omega
  refine ⟨u * r - 2 * N, lejos2 hr (h1.mono (by omega : N ≤ S₀ u)) h4 h3 (by rw [← hu]; omega), ?_⟩
  have hru : (r : ℝ) = u - 1 - D := by
    have : (D : ℝ) + r + 1 = u := by exact_mod_cast hr
    linarith
  have hcast : ((u * r - 2 * N : ℕ) : ℝ) = u * r - 2 * N := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have u1 : (96 : ℝ) ≤ u := by exact_mod_cast hu96
  have hD' : (u : ℝ) ≤ 2 * D + 2 := by exact_mod_cast hD
  have hcase : N = u * r / 3 ∨ (N = u * D / 3 ∧ D < r) ∨ N = S₀ u := by
    rcases Nat.lt_or_ge D r with h | h
    · omega
    · have : u * r ≤ u * D := Nat.mul_le_mul_left u h
      omega
  rcases hcase with h | ⟨h, h'⟩ | h
  · left
    have h5 : (u * r : ℝ) ≤ 3 * N + 2 := by exact_mod_cast (by omega : u * r ≤ 3 * N + 2)
    unfold fi
    rw [j_eq]
    rw [hru] at h5 ⊢
    linarith
  · right
    have h5 : (u * D : ℝ) ≤ 3 * N + 2 := by exact_mod_cast (by omega : u * D ≤ 3 * N + 2)
    have h6 : (D : ℝ) = u / 2 - 1 := by
      have : (u : ℝ) = 2 * D + 2 := by exact_mod_cast (by omega : u = 2 * D + 2)
      linarith
    unfold fi
    rw [hru]
    rw [h6] at h5 ⊢
    linarith
  · right
    have h5 : (u * u : ℝ) ≤ 6 * N + 3 * u := by rw [h]; exact_mod_cast h2
    have h6 : ((u - 2) / 2 : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    unfold fi
    rw [hru]
    linarith

theorem lejos_iii {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ}
    {D : ℕ} (hu : 1000 ≤ Fintype.card U) (h1 : 9 * Fintype.card U ≤ 30 * D)
    (h2 : 30 * D ≤ 11 * Fintype.card U) : ∃ m : ℕ, Fam H ρ D m ∧
      fi (Fintype.card U) D m ≤ (Fintype.card U : ℝ) ^ 2 / 18 - (Fintype.card U : ℝ) ^ 2 / 1800
        + 1000 * (Fintype.card U : ℝ) := by
  set u := Fintype.card U with hu'
  obtain ⟨a, ha⟩ : ∃ a, a = (u + 19) / 24 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 6 * a + 1 := ⟨_, rfl⟩
  have q1 : u ≤ 4 * q := by omega
  have q2 : 4 * q ≤ u + 23 := by omega
  obtain ⟨t, ht⟩ : ∃ t, D = q + t := ⟨D - q, by omega⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m, u.choose 2 + (4 * q - u) * (q + t) + 2 * q ≤
      3 * q ^ 2 + 2 * q * t + m ∧ (m = 0 ∨ u.choose 2 + (4 * q - u) * (q + t) + 2 * q =
      3 * q ^ 2 + 2 * q * t + m) := by
    generalize u.choose 2 + (4 * q - u) * (q + t) + 2 * q = x
    generalize 3 * q ^ 2 + 2 * q * t = y
    exact ⟨x - y, by omega, by omega⟩
  refine ⟨m, ht ▸ lejos3 a hq (by omega) q1 hm, ?_⟩
  have u0 : (1000 : ℝ) ≤ u := by exact_mod_cast hu
  rcases hm' with rfl | hm'
  · unfold fi
    push_cast
    linarith [sq_nonneg ((u : ℝ) - D), sq_nonneg (u : ℝ)]
  · have hC : ((u.choose 2 : ℕ) : ℝ) = u * (u - 1) / 2 := Nat.cast_choose_two ℝ u
    have e1 := congrArg (Nat.cast (R := ℝ)) hm'
    rw [← ht] at e1
    push_cast [Nat.cast_sub q1] at e1
    rw [hC] at e1
    have ht' : (t : ℝ) = D - q := by
      have : (D : ℝ) = q + t := by exact_mod_cast ht
      linarith
    rw [ht'] at e1
    have q1' : (u : ℝ) ≤ 4 * q := by exact_mod_cast q1
    have q2' : (4 * q : ℝ) ≤ u + 23 := by exact_mod_cast q2
    have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have h1' : (9 * u : ℝ) ≤ 30 * D := by exact_mod_cast h1
    have h2' : (30 * D : ℝ) ≤ 11 * u := by exact_mod_cast h2
    have f1 : (4 * q - u : ℝ) * D ≤ 23 * D := mul_le_mul_of_nonneg_right (by linarith) D0
    have f2 : (u / 4 : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have f3 : (u / 4 : ℝ) * D ≤ q * D := mul_le_mul_of_nonneg_right (by linarith) D0
    have f4 : (2 * u / 15 : ℝ) ^ 2 ≤ (u / 2 - D) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    unfold fi
    linarith [sq_nonneg (u : ℝ)]

variable {H : SimpleGraph U} [DecidableRel H.Adj] {ρ : U → ℕ} {D r : ℕ}

theorem lejos_a (hs : SteinerTripleSystems) (hr : D + r + 1 = Fintype.card U)
    (hu : 96 ≤ Fintype.card U) (h38 : 38 * Fintype.card U < 100 * r) :
    ∃ m : ℕ, Fam H ρ D m ∧ fi (Fintype.card U) D m ≤
      ((Fintype.card U : ℝ) - 1) ^ 2 / 18 - ((Fintype.card U : ℝ) - 1) / 3 + 1 / 6 := by
  have u1 : (96 : ℝ) ≤ Fintype.card U := by exact_mod_cast hu
  rcases Nat.lt_or_ge (Fintype.card U) (2 * D + 3) with h | h
  · obtain ⟨m, h1, h2⟩ := lejos_ii hs (H := H) (ρ := ρ) hr (by omega) hu
    refine ⟨m, h1, ?_⟩
    have h3 : (100 * D + 100 : ℝ) ≤ 62 * Fintype.card U := by
      exact_mod_cast (by omega : 100 * D + 100 ≤ 62 * Fintype.card U)
    generalize (Fintype.card U : ℝ) = u at *
    rcases h2 with h2 | h2
    · have h4 : (7 * u / 150 + 1) ^ 2 ≤ (2 * u / 3 - D) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 : 96 * u ≤ u * u := mul_le_mul_of_nonneg_right u1 (by linarith)
      unfold j at h2
      linarith
    · have h5 : 96 * u ≤ u * u := mul_le_mul_of_nonneg_right u1 (by linarith)
      linarith
  · obtain ⟨m, h1, h2⟩ := lejos_i hs (H := H) (ρ := ρ) h
    refine ⟨m, h1, ?_⟩
    generalize (Fintype.card U : ℝ) = u at *
    linarith [sq_nonneg ((D : ℝ) - u / 3)]

theorem lejos_b (hs : SteinerTripleSystems) (hr : D + r + 1 = Fintype.card U)
    (hu : 96 ≤ Fintype.card U) (h38 : 38 * Fintype.card U < 100 * r) :
    ∃ m : ℕ, Fam H ρ D m ∧ fi (Fintype.card U) D m ≤
      (Fintype.card U : ℝ) ^ 2 / 18 - (Fintype.card U : ℝ) ^ 2 / 1800
        + 1000 * (Fintype.card U : ℝ) := by
  have u1 : (96 : ℝ) ≤ Fintype.card U := by exact_mod_cast hu
  rcases Nat.lt_or_ge (Fintype.card U) 1000 with hu2 | hu2
  · obtain ⟨m, h1, h2⟩ := lejos_a hs (H := H) (ρ := ρ) hr hu h38
    refine ⟨m, h1, ?_⟩
    have u2 : (Fintype.card U : ℝ) ≤ 1000 := by exact_mod_cast hu2.le
    generalize (Fintype.card U : ℝ) = u at *
    have h5 : u * u ≤ 1000 * u := mul_le_mul_of_nonneg_right u2 (by linarith)
    linarith
  rcases Nat.lt_or_ge (Fintype.card U) (2 * D + 3) with h | h
  · obtain ⟨m, h1, h2⟩ := lejos_ii hs (H := H) (ρ := ρ) hr (by omega) hu
    refine ⟨m, h1, ?_⟩
    have h3 : (100 * D + 100 : ℝ) ≤ 62 * Fintype.card U := by
      exact_mod_cast (by omega : 100 * D + 100 ≤ 62 * Fintype.card U)
    generalize (Fintype.card U : ℝ) = u at *
    rcases h2 with h2 | h2
    · have h4 : (7 * u / 150 + 1) ^ 2 ≤ (2 * u / 3 - D) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      unfold j at h2
      linarith [sq_nonneg u]
    · linarith [sq_nonneg u]
  by_cases h3 : 9 * Fintype.card U ≤ 30 * D ∧ 30 * D ≤ 11 * Fintype.card U
  · exact lejos_iii hu2 h3.1 h3.2
  · obtain ⟨m, h1, h2⟩ := lejos_i hs (H := H) (ρ := ρ) h
    refine ⟨m, h1, ?_⟩
    have h4 : ((Fintype.card U : ℝ) / 30) ^ 2 ≤ ((D : ℝ) - (Fintype.card U : ℝ) / 3) ^ 2 := by
      by_cases h5 : 9 * Fintype.card U ≤ 30 * D
      · have h6 : (11 * Fintype.card U : ℝ) ≤ 30 * D := by
          exact_mod_cast (by omega : 11 * Fintype.card U ≤ 30 * D)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · have h6 : (30 * D : ℝ) ≤ 9 * Fintype.card U := by
          exact_mod_cast (by omega : 30 * D ≤ 9 * Fintype.card U)
        have h7 : ((Fintype.card U : ℝ) / 30) ^ 2 ≤ ((Fintype.card U : ℝ) / 3 - D) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
    generalize (Fintype.card U : ℝ) = u at *
    linarith

end Lejos

end Erdos1017.CliquePartitionExactValue

end

section

open Finset

namespace Erdos1017.CliquePartitionExactValue.Cierre

open Erdos1017.CliquePartitionExactValue.Estructura Erdos1017.CliquePartitionExactValue.LemaA

theorem card_pairs_compl {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] : (#(pairs Hᶜ univ) : ℝ) =
      (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 - #(pairs H univ) := by
  have h1 := sum_nd H
  have h2 := two_mul_card_pairs (G := H) univ
  have h3 : ∑ v, (dg H univ v + nd H v + 1) = Fintype.card U * Fintype.card U := by
    rw [sum_congr rfl fun v _ => dg_add_nd H v, sum_const, card_univ, smul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, ← h2, h1, sum_const, card_univ, smul_eq_mul, mul_one] at h3
  have h4 : (2 * #(pairs H univ) + 2 * #(pairs Hᶜ univ) + Fintype.card U : ℝ) =
      Fintype.card U * Fintype.card U := by exact_mod_cast h3
  linarith

theorem card_pairs_H0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B S : Finset V) :
    #(pairs (H0 G A B S) univ) = #(pairs G (U0 G A B S)) := by
  have h1 := two_mul_card_pairs (G := H0 G A B S) univ
  have h2 := sum_degree G A B S
  have h3 : ((2 * #(pairs (H0 G A B S) univ) : ℕ) : ℝ) = 2 * #(pairs G (U0 G A B S)) := by
    rw [h1, ← h2]
    push_cast
    exact sum_congr rfl fun v _ => by rw [degree_eq_dg]
  have h4 : 2 * #(pairs (H0 G A B S) univ) = 2 * #(pairs G (U0 G A B S)) := by exact_mod_cast h3
  omega

theorem upper (hs : SteinerTripleSystems) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      Fintype.card V ^ 2 / 4 ≤ #G.edgeFinset →
      (#G.edgeFinset : ℝ) ≤ (1 / 4 + c) * (Fintype.card V : ℝ) ^ 2 →
      (cp G : ℝ) < W (Fintype.card V) #G.edgeFinset + 1 := by
  obtain ⟨c, hc, n₀, hst⟩ := structure_theorem (1 / 100000) (by norm_num)
  refine ⟨c, hc, max n₀ 100000000000000, ?_⟩
  intro V _ _ G _ hn hk1 hk2
  have hn1 : n₀ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn2 : 100000000000000 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hWge := W_ge (n := Fintype.card V) (by omega) hk1
  by_cases hcp : (Fintype.card V : ℝ) ^ 2 / 2 - #G.edgeFinset < cp G
  swap
  · linarith [not_lt.1 hcp]
  obtain ⟨A, B, S, hS, hσ⟩ := hst V G hn1 hk2 hcp
  obtain ⟨Q0, Q1, t', h5, h6, hR, hQ1, ht', D', hD', hDabs⟩ := resumen hS (by omega)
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
  have hcardN : Fintype.card (Nuc G A B S) = u := card_nuc G A B S
  have hcompl := card_pairs_compl (H0 G A B S)
  rw [hcardN, card_pairs_H0] at hcompl
  have hcompl0 : (0 : ℝ) ≤ #(pairs (H0 G A B S)ᶜ univ) := Nat.cast_nonneg _
  have hrhoQ : ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) ≤ Q0 := by linarith
  have hempty := h5 ∅ IsPacking.empty (by simp) (fun v => by simp [mult])
  have hgain0 : ((gain (∅ : Finset (Finset (Nuc G A B S))) : ℕ) : ℝ) = 0 := by simp [gain]
  rw [hgain0] at hempty
  rcases Nat.lt_or_ge s₁ (#A - #B) with hlt | hge
  swap
  · have h1 := num_easy (C := 0) hempty hQ10 hrhoQ hu0 hs20 hD0 (by linarith) le_rfl (Or.inl ⟨by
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
  by_cases hs2u : u ≤ s₂
  · have h1 := num_easy (C := 0) hempty hQ10 hrhoQ hu0 hs20 hD0 (by linarith) le_rfl (Or.inr ⟨by
      rw [hDR]; exact Nat.cast_nonneg _, by rw [hDR]; exact hsd.le,
      Or.inl (by exact_mod_cast hs2u)⟩)
    linarith
  rw [not_le] at hs2u
  rw [hDR] at h5 h6 hDabs
  have hdl : ∀ v : Nuc G A B S, D₀ + rho G A B S v.1 < dg (H0 G A B S) univ v := by
    intro v
    rw [← degree_eq_dg, degree_H0, ← hdem]
    exact dem_lt v.2 (by rw [hdem]; omega)
  obtain ⟨v₀, hv₀⟩ := card_pos.1 (by omega : 0 < #(U0 G A B S))
  have hsum : ∀ v : Nuc G A B S, dg (H0 G A B S) univ v + nd (H0 G A B S) v + 1 = u :=
    fun v => (dg_add_nd (H0 G A B S) v).trans hcardN
  obtain ⟨r, hr⟩ : ∃ r, D₀ + r + 1 = u := by
    refine ⟨u - 1 - D₀, ?_⟩
    have h1 := hdl ⟨v₀, hv₀⟩
    have h2 := hsum ⟨v₀, hv₀⟩
    omega
  have hcv : ∀ v : Nuc G A B S, nd (H0 G A B S) v + rho G A B S v.1 + 1 ≤ r := by
    intro v
    have h1 := hdl v
    have h2 := hsum v
    omega
  have hr1 : 1 ≤ r := by
    have := hcv ⟨v₀, hv₀⟩
    omega
  have hsrho : ((∑ v : Nuc G A B S, rho G A B S v.1 : ℕ) : ℝ) =
      ∑ v ∈ U0 G A B S, (rho G A B S v : ℝ) := by
    push_cast
    exact sum_nuc G A B S fun v => (rho G A B S v : ℝ)
  have hr' : D₀ + r + 1 = Fintype.card (Nuc G A B S) := hr.trans hcardN.symm
  have hRu : #(pairs (H0 G A B S)ᶜ univ) + ∑ v : Nuc G A B S, rho G A B S v.1 ≤ u * r := by
    have h1 := sum_nd (H0 G A B S)
    have h2 : ∑ v : Nuc G A B S, (nd (H0 G A B S) v + rho G A B S v.1) ≤ ∑ _v : Nuc G A B S, r :=
      sum_le_sum fun v _ => by have := hcv v; omega
    rw [sum_add_distrib, sum_const, card_univ, hcardN, smul_eq_mul] at h2
    omega
  have d : Datos (Fintype.card V) #G.edgeFinset u D₀ r
      (#(pairs (H0 G A B S)ᶜ univ) + ∑ v : Nuc G A B S, rho G A B S v.1) s₂ D' t (cp G)
      ((#A - #B : ℕ) : ℝ) t' (sg A B S) Q0 Q1
      (fun m => Fam (H0 G A B S) (fun v => rho G A B S v.1) D₀ m) := by
    refine ⟨?_, h6, ?_, hRu, hQ1, hs2u, ht', hσ1, ?_, by linarith, hr, hr1, hD₀1, hD', hDabs, hk1⟩
    · rintro m ⟨𝒥, j1, j2, j3, j4⟩
      have h7 := h5 𝒥 j1 j2 (fun v => by rw [hdem]; exact j3 v)
      rw [card_pairs_H0] at j4
      have j4' : (#(pairs G (U0 G A B S)) : ℝ) ≤ gain 𝒥 + m := by exact_mod_cast j4
      rw [hsd] at h7
      rw [Nat.cast_add, hsrho, hcompl]
      unfold fi
      linarith
    · rw [Nat.cast_add, hsrho, hcompl]
      linarith
    · rw [hsg]; linarith
  rcases Nat.lt_or_ge u 96 with hu96 | hu96
  · obtain ⟨m, hm, hm1 | hm1⟩ := chico hs hr' (by omega) hD₀1 hr1 hcv
    · rw [hcardN] at hm1
      have h7 := cerca_fin d ⟨m, hm, hm1⟩ fun i hi hiR => by
        exfalso
        have k1 : 10000 * u * i ≤ u * r := hiR.trans hRu
        have k2 : u * r ≤ u * 96 := Nat.mul_le_mul_left u (by omega)
        have k3 : 10000 * u * 1 ≤ 10000 * u * i := Nat.mul_le_mul_left _ (by omega)
        omega
      linarith
    · rw [hcardN] at hm1
      exact chico_fin d hu96 (by omega) hm hm1
  have hu96' : 96 ≤ Fintype.card (Nuc G A B S) := by omega
  rcases Nat.lt_or_ge (38 * u) (100 * r) with h38 | h38
  · have h1 := lejos_a hs (H := H0 G A B S) (ρ := fun v => rho G A B S v.1) hr' hu96' (by omega)
    have h2 := lejos_b hs (H := H0 G A B S) (ρ := fun v => rho G A B S v.1) hr' hu96' (by omega)
    rw [hcardN] at h1 h2
    refine lejos_fin d (C := 1000) (by norm_num) ?_ h1 h2
    have : (100000000000000 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
    norm_num
    linarith
  · have h1 := cerca1 hs hr' hu96' (by omega) hr1 hcv
    rw [hcardN] at h1
    have h7 := cerca_fin d h1 fun i hi hiR => by
      have h2 := cerca2 hs hr' (by omega) hr1 hcv (by omega : 1 ≤ i) (by rw [hcardN]; exact hiR)
        (by rw [hcardN]; exact hRu)
      rwa [hcardN] at h2
    linarith

end Erdos1017.CliquePartitionExactValue.Cierre

namespace Erdos1017.CliquePartitionExactValue

theorem cp_set_ok {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    {m | ∃ P : Finset (Finset V), IsCliquePartition G P ∧ #P = m}.Nonempty := by
  obtain ⟨P, hP⟩ := exists_partition G
  exact ⟨_, P, hP⟩

theorem max_set_bddAbove (n k : ℕ) :
    BddAbove {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ cp G = m} := by
  classical
  refine ⟨k, ?_⟩
  rintro m ⟨H, h1, rfl⟩
  have h2 := cp_le_card (G := H)
  rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, h1] at h2

theorem max_set_nonempty {n k : ℕ} (h : k ≤ n.choose 2) :
    {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ cp G = m}.Nonempty := by
  classical
  obtain ⟨E, h1, h2⟩ := exists_subset_card_eq
    (s := (⊤ : SimpleGraph (Fin n)).edgeFinset) (n := k)
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; exact h)
  refine ⟨_, SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))), ?_, rfl⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.2, Set.ncard_coe_finset, h2]
  rw [Set.disjoint_left]
  intro x hx hx'
  have h3 := SimpleGraph.mem_edgeFinset.1 (h1 hx)
  exact SimpleGraph.not_isDiag_of_mem_edgeSet _ h3 hx'

theorem W_set_ok {n : ℕ} (hn : 100 ≤ n) (k : ℕ) :
    {x : ℝ | ∃ u D : ℕ, Admissible n u D ∧ x = j u D - max (e n u D - k) 0 / 3}.Nonempty ∧
      BddAbove {x : ℝ | ∃ u D : ℕ, Admissible n u D ∧ x = j u D - max (e n u D - k) 0 / 3} :=
  ⟨⟨_, 0, n % 2, admissible_zero hn, rfl⟩, (W_set_finite n k).bddAbove⟩

theorem exact_value (steiner : SteinerTripleSystems) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
      n ^ 2 / 4 ≤ k → (k : ℝ) ≤ (1 / 4 + c) * (n : ℝ) ^ 2 →
        (maxCliquePartition n k : ℤ) = ⌈W n k⌉ := by
  obtain ⟨n₁, hlow⟩ := lower_bound
  obtain ⟨c, hc, n₂, hup⟩ := Cierre.upper steiner
  refine ⟨min c (1 / 1000), by positivity, max (max n₁ n₂) 100, ?_⟩
  intro n hn k hk1 hk2
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 100 ≤ n := (le_max_right _ _).trans hn
  have h1 : min c (1 / 1000) * (n : ℝ) ^ 2 ≤ c * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min c (1 / 1000) * (n : ℝ) ^ 2 ≤ 1 / 1000 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h3 : W n k ≤ maxCliquePartition n k := hlow n hn1 k hk1 (by linarith)
  have hn4 : (100 : ℝ) ≤ n := by exact_mod_cast hn3
  have hne : {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ cp G = m}.Nonempty := by
    refine max_set_nonempty ?_
    have h4 : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
    have h5 : (k : ℝ) ≤ (n.choose 2 : ℕ) := by
      rw [h4]
      nlinarith
    exact_mod_cast h5
  obtain ⟨G, hG, hcp⟩ := Nat.sSup_mem hne (max_set_bddAbove n k)
  have h6 : (maxCliquePartition n k : ℝ) < W n k + 1 := by
    classical
    have hk : #G.edgeFinset = k := by
      rw [← hG, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h := hup (Fin n) G (by rw [Fintype.card_fin]; exact hn2)
      (by rw [Fintype.card_fin, hk]; exact hk1) (by rw [Fintype.card_fin, hk]; linarith)
    rw [Fintype.card_fin, hk, hcp] at h
    exact h
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  exact ⟨by linarith, h3⟩

end Erdos1017.CliquePartitionExactValue

end
