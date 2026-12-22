import Mathlib

open Finset SimpleGraph

namespace Erdos766

noncomputable def minExtremalNumber (n k l : ℕ) : ℕ∞ :=
  ⨅ (G : SimpleGraph (Fin k)) (_ : G.edgeSet.ncard = l), (extremalNumber n G : ℕ∞)

def W : SimpleGraph (Fin 7) :=
  fromEdgeSet {s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 3), s(1, 4), s(1, 5),
    s(6, 2), s(6, 3)}

theorem W_edges : W.edgeSet.ncard = 10 := by
  have h : W.edgeSet = ↑({s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 3), s(1, 4), s(1, 5),
      s(6, 2), s(6, 3)} : Finset (Sym2 (Fin 7))) := by
    rw [W, edgeSet_fromEdgeSet, sdiff_eq_left.2]
    · push_cast; rfl
    · simp [Set.disjoint_left]
  rw [h, Set.ncard_coe_finset]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def N (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  {v | ∀ u ∈ S, G.Adj u v}

theorem mem_N {S : Finset V} {v : V} : v ∈ N G S ↔ ∀ u ∈ S, G.Adj u v := by simp [N]

theorem subset_N {S T : Finset V} (h : S ⊆ N G T) : T ⊆ N G S :=
  fun _ ht ↦ mem_N.2 fun _ hs ↦ (mem_N.1 (h hs) _ ht).symm

theorem W_copy (hG : W.Free G) {p q : Finset V} {c : V} (hp : #p = 2) (hq : #q = 2)
    (hqp : q ⊆ N G p) (hc : c ∈ N G q) (hcp : c ∉ p) : #(N G p \ insert c q) ≤ 1 := by
  by_contra! h
  obtain ⟨d, hd, e, he, hde⟩ := one_lt_card.1 h
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hp
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hq
  clear h hp hq
  simp only [insert_subset_iff, singleton_subset_iff, mem_N, mem_insert, mem_singleton,
    forall_eq_or_imp, forall_eq, not_or, mem_sdiff] at *
  have hn : [x, y, a, b, d, e, c].Nodup := by
    have := hqp.1.1.ne
    have := hqp.1.2.ne
    have := hqp.2.1.ne
    have := hqp.2.2.ne
    have := hd.1.1.ne
    have := hd.1.2.ne
    have := he.1.1.ne
    have := he.1.2.ne
    have := hc.1.ne
    have := hc.2.ne
    grind
  refine hG (isContained_iff_exists_le_comap.2 ⟨⟨_, List.nodup_iff_injective_get.1 hn⟩, ?_⟩)
  rw [W, fromEdgeSet_le]
  rintro z ⟨hz, -⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hqp.1.1, hqp.2.1, hd.1.1, he.1.1, hqp.1.2, hqp.2.2, hd.1.2, he.1.2, hc.1.symm, hc.2.symm]

theorem N_eq (hG : W.Free G) {p q : Finset V} (hp : #p = 2) (hs : 5 ≤ #(N G p)) (hq : #q = 2)
    (hqp : q ⊆ N G p) : N G q = p := by
  refine Subset.antisymm (fun c hc ↦ by_contra fun hcp ↦ ?_) (subset_N hqp)
  have := W_copy hG hp hq hqp hc hcp
  have := le_card_sdiff (insert c q) (N G p)
  have := card_insert_le c q
  omega

def exceptional (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  ({e | G.Adj e.1 e.2 ∧ #(N G {e.1, e.2}) ≤ 4} : Finset (V × V)).biUnion
    fun e ↦ powersetCard 2 (N G {e.1, e.2})

theorem card_exceptional_le : #(exceptional G) ≤ (∑ v, G.degree v) * 6 := by
  have h : #({e | G.Adj e.1 e.2} : Finset (V × V)) = ∑ v, G.degree v := by
    rw [← univ_product_univ, card_filter, sum_product]
    simp [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rw [← h]
  refine (card_biUnion_le_card_mul _ _ 6 fun e he ↦ ?_).trans
    (Nat.mul_le_mul_right 6 (card_le_card fun e he ↦ ?_))
  · rw [card_powersetCard]
    exact Nat.choose_le_choose 2 (mem_filter.1 he).2.2
  · simp_all

theorem pair_le (hG : W.Free G) {p : Finset V} (hp : #p = 2) :
    #(N G p) + (if #(N G p) = 2 then 1 else 0) ≤
      3 + #{q ∈ powersetCard 2 univ | N G q = p} + (if p ∈ exceptional G then 1 else 0) := by
  rcases le_or_gt #(N G p) 3 with h3 | h3
  · split_ifs <;> omega
  rw [ite_eq_right (by omega)]
  rcases le_or_gt 5 #(N G p) with h5 | h5
  · have h : powersetCard 2 (N G p) ⊆ {q ∈ powersetCard 2 (univ : Finset V) | N G q = p} := by
      intro q hq
      rw [mem_powersetCard] at hq
      simp [hq.2, N_eq hG hp h5 hq.2 hq.1]
    have h := card_le_card h
    have : #(N G p) ≤ (#(N G p)).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [card_powersetCard] at h
    omega
  obtain ⟨q, hqp, hq⟩ := exists_subset_card_eq (show 2 ≤ #(N G p) by omega)
  by_cases hN : N G q = p
  · have : 0 < #{q ∈ powersetCard 2 univ | N G q = p} := card_pos.2 ⟨q, by simp [hq, hN]⟩
    omega
  suffices p ∈ exceptional G by rw [ite_eq_left this]; omega
  obtain ⟨c, hc, hcp⟩ : ∃ c ∈ N G q, c ∉ p := by
    by_contra! h
    exact hN (Subset.antisymm h (subset_N hqp))
  have hcM : c ∈ N G p := by
    by_contra hcM
    have := W_copy hG hp hq hqp hc hcp
    rw [sdiff_insert_of_notMem hcM, card_sdiff_of_subset hqp] at this
    omega
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #q by omega)
  have hpac : p ⊆ N G {a, c} := subset_N (by simp [insert_subset_iff, hqp ha, hcM])
  refine mem_biUnion.2 ⟨(a, c), ?_, mem_powersetCard.2 ⟨hpac, hp⟩⟩
  simp only [mem_filter_univ]
  have hac := mem_N.1 hc a ha
  refine ⟨hac, ?_⟩
  by_contra! h
  have := N_eq hG (card_pair hac.ne) h hp hpac
  rw [this, card_pair hac.ne] at h3
  omega

theorem count (hG : W.Free G) :
    ∑ v, (G.degree v).choose 2 ≤ 3 * (Fintype.card V).choose 2 + 6 * ∑ v, G.degree v := by
  have h1 := sum_le_sum fun p (hp : p ∈ powersetCard 2 (univ : Finset V)) ↦
    pair_le hG (mem_powersetCard.1 hp).2
  have h2 : ∑ p ∈ powersetCard 2 univ, #(N G p) = ∑ v, (G.degree v).choose 2 := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun p v ↦ ∀ u ∈ p, G.Adj u v).trans
      (sum_congr rfl fun v _ ↦ ?_)
    rw [← card_neighborFinset_eq_degree, ← card_powersetCard]
    congr 1
    ext p
    simp [bipartiteBelow, mem_powersetCard, subset_iff, G.adj_comm, and_comm]
  have h3 : ∑ p ∈ powersetCard 2 (univ : Finset V), #{q ∈ powersetCard 2 univ | N G q = p} =
      ∑ p ∈ powersetCard 2 (univ : Finset V), if #(N G p) = 2 then 1 else 0 := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp [mem_powersetCard]
  have h4 : ∑ p ∈ powersetCard 2 (univ : Finset V),
      (if p ∈ exceptional G then 1 else 0) ≤ #(exceptional G) := by
    rw [← card_filter]
    exact card_le_card fun p hp ↦ (mem_filter.1 hp).2
  have h5 := card_exceptional_le (G := G)
  simp only [sum_add_distrib, h2, h3, sum_const, card_powersetCard, card_univ, smul_eq_mul] at h1
  omega

theorem edges_le (hG : W.Free G) : (#G.edgeFinset : ℝ) ≤
    √3 / 2 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) + 13 / 2 * Fintype.card V := by
  have h := (Nat.cast_le (α := ℝ)).2 (count hG)
  have hD := congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ (G.degree v : ℝ))
  push_cast [Nat.cast_choose_two, ← sum_div, mul_sub, sum_sub_distrib, ← sq, mul_one] at h hD cs
  rw [hD] at h cs
  rw [card_univ] at cs
  set n : ℝ := (Fintype.card V : ℝ)
  set e : ℝ := (#G.edgeFinset : ℝ)
  set S : ℝ := ∑ v, (G.degree v : ℝ) ^ 2
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr : (n ^ (3 / 2 : ℝ)) ^ 2 = n ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn, ← Real.rpow_natCast]
    norm_num
  have hr0 : 0 ≤ √3 * n ^ (3 / 2 : ℝ) := by positivity
  have hr3 : (√3 * n ^ (3 / 2 : ℝ)) ^ 2 = 3 * n ^ 3 := by
    rw [mul_pow, hr, Real.sq_sqrt (by norm_num)]
  by_contra! hlt
  have hS : n * S ≤ n * (3 * n ^ 2 + 26 * e) := mul_le_mul_of_nonneg_left (by linarith) hn
  nlinarith [mul_lt_mul'' (show √3 * n ^ (3 / 2 : ℝ) < 2 * e by linarith)
    (show √3 * n ^ (3 / 2 : ℝ) < 2 * e - 13 * n by linarith) hr0 hr0]

theorem extremalNumber_W_le (n : ℕ) :
    (extremalNumber n W : ℝ) ≤ √3 / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + 13 / 2 * n := by
  have h := (extremalNumber_le_iff_of_nonneg (V := Fin n) W
    (m := √3 / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + 13 / 2 * n) (by positivity)).2
    fun G _ hG ↦ by simpa using edges_le hG
  simpa using h

theorem upper_bound : ∃ C : ℝ, ∀ n : ℕ,
    (extremalNumber n W : ℝ) ≤ √3 / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + C * n ∧
    minExtremalNumber n 7 10 ≠ ⊤ ∧
    ((minExtremalNumber n 7 10).toNat : ℝ) ≤ √3 / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + C * n := by
  refine ⟨13 / 2, fun n ↦ ?_⟩
  have h : minExtremalNumber n 7 10 ≤ extremalNumber n W := iInf₂_le W W_edges
  exact ⟨extremalNumber_W_le n, ne_top_of_le_ne_top (ENat.natCast_ne_top _) h,
    (Nat.cast_le.2 (ENat.toNat_le_of_le_natCast h)).trans (extremalNumber_W_le n)⟩

end Erdos766
