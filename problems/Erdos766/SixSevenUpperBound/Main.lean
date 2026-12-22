import Mathlib

open Finset SimpleGraph Matrix

namespace Erdos766B2

noncomputable def minExtremalNumber (n k l : ℕ) : ℕ∞ :=
  ⨅ (G : SimpleGraph (Fin k)) (_ : G.edgeSet.ncard = l), (extremalNumber n G : ℕ∞)

def B₂ : SimpleGraph (Fin 6) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 4), s(4, 5), s(5, 0)}

theorem B₂_edges : B₂.edgeSet.ncard = 7 := by
  have h : B₂.edgeSet = ↑({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 4), s(4, 5), s(5, 0)} :
      Finset (Sym2 (Fin 6))) := by
    rw [B₂, edgeSet_fromEdgeSet, sdiff_eq_left.2]
    · push_cast; rfl
    · simp [Set.disjoint_left]
  rw [h, Set.ncard_coe_finset]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℝ}

theorem copy (hG : B₂.Free G) {v u w x w' x' : V} (h1 : G.Adj v u) (h2 : G.Adj u w)
    (h3 : G.Adj w x) (h4 : G.Adj x v) (h5 : G.Adj u w') (h6 : G.Adj w' x') (h7 : G.Adj x' v)
    (a1 : v ≠ w) (a2 : v ≠ w') (a3 : u ≠ x) (a4 : u ≠ x') (a5 : w ≠ w') (a6 : w ≠ x')
    (a7 : x ≠ w') (a8 : x ≠ x') : False := by
  have hn : [v, u, w, x, w', x'].Nodup := by
    have := h1.ne
    have := h2.ne
    have := h3.ne
    have := h4.ne
    have := h5.ne
    have := h6.ne
    have := h7.ne
    grind
  refine hG (isContained_iff_exists_le_comap.2 ⟨⟨_, List.nodup_iff_injective_get.1 hn⟩, ?_⟩)
  rw [B₂, fromEdgeSet_le]
  rintro z ⟨hz, -⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6, h7]

def c (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  {u | G.Adj v u ∧ G.Adj w u}

theorem mem_c {u v w : V} : u ∈ c G v w ↔ G.Adj v u ∧ G.Adj w u := by simp [c]

theorem c_comm (v w : V) : c G v w = c G w v := by ext; simp [mem_c, and_comm]

noncomputable def base (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (u : V) : Finset V :=
  {x | u ≠ x ∧ K ≤ #(c G u x)}

theorem mem_base {u x : V} : x ∈ base G K u ↔ u ≠ x ∧ K ≤ #(c G u x) := by simp [base]

noncomputable def O (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (u : V) : Finset V :=
  (base G K u).biUnion (c G u)

theorem O_subset (u : V) : O G K u ⊆ G.neighborFinset u := by
  intro v hv
  obtain ⟨x, -, hx⟩ := mem_biUnion.1 hv
  simpa using (mem_c.1 hx).1

theorem extra (hK : 4 ≤ K) {u x : V} (h : x ∈ base G K u) (S : Finset V) (hS : #S ≤ 3) :
    ∃ w, G.Adj u w ∧ G.Adj x w ∧ w ∉ S := by
  have : 4 ≤ #(c G u x) := by exact_mod_cast hK.trans (mem_base.1 h).2
  obtain ⟨w, hw, hwS⟩ := exists_mem_notMem_of_card_lt_card (show #S < #(c G u x) by omega)
  exact ⟨w, (mem_c.1 hw).1, (mem_c.1 hw).2, hwS⟩

theorem base_disjoint (hG : B₂.Free G) (hK : 4 ≤ K) {u x x' : V} (hx : x ∈ base G K u)
    (hx' : x' ∈ base G K u) (hne : x ≠ x') : Disjoint (c G u x) (c G u x') := by
  refine disjoint_left.2 fun v hv hv' ↦ ?_
  rw [mem_c] at hv hv'
  obtain ⟨w, h1, h2, h3⟩ := extra hK hx {v, x'} (card_le_two.trans (by simp))
  obtain ⟨w', k1, k2, k3⟩ := extra hK hx' {v, x, w} card_le_three
  simp only [mem_insert, mem_singleton, not_or] at h3 k3
  exact copy hG hv.1.symm h1 h2.symm hv.2 k1 k2.symm hv'.2 (Ne.symm h3.1) (Ne.symm k3.1)
    (mem_base.1 hx).1 (mem_base.1 hx').1 (Ne.symm k3.2.2) h3.2 (Ne.symm k3.2.1) hne

theorem card_O (hG : B₂.Free G) (hK : 4 ≤ K) (u : V) :
    ∑ x ∈ base G K u, #(c G u x) ≤ G.degree u := by
  rw [← card_biUnion fun x hx x' hx' h ↦ base_disjoint hG hK hx hx' h,
    ← card_neighborFinset_eq_degree]
  exact card_le_card (O_subset u)

theorem double_le (hG : B₂.Free G) (hK : 4 ≤ K) (u : V) :
    K * #{v ∈ O G K u | u ∈ O G K v} ≤ G.degree u := by
  have h1 : #{v ∈ O G K u | u ∈ O G K v} ≤ #(base G K u) := by
    refine card_le_card_of_forall_subsingleton
      (fun v x ↦ v ∈ base G K x ∧ u ∈ c G x v) (fun v hv ↦ ?_) ?_
    · obtain ⟨hv, hv'⟩ := mem_filter.1 hv
      obtain ⟨x, hx, hvx⟩ := mem_biUnion.1 hv
      obtain ⟨x', hx', hvx'⟩ := mem_biUnion.1 hv'
      suffices x = x' by
        subst this
        have := mem_base.1 hx'
        exact ⟨x, hx, mem_base.2 ⟨this.1.symm, by rw [c_comm]; exact this.2⟩, by rwa [c_comm]⟩
      by_contra hne
      rw [mem_c] at hvx hvx'
      obtain ⟨w, h1, h2, h3⟩ := extra hK hx {v, x'} (card_le_two.trans (by simp))
      obtain ⟨w', k1, k2, k3⟩ := extra hK hx' {u, x, w} card_le_three
      simp only [mem_insert, mem_singleton, not_or] at h3 k3
      exact copy hG hvx.1 hvx.2.symm h2 h1.symm k1 k2.symm hvx'.2 (mem_base.1 hx).1
        (Ne.symm k3.1) (Ne.symm h3.1) (mem_base.1 hx').1 (Ne.symm k3.2.1) hne (Ne.symm k3.2.2) h3.2
    · rintro x - v ⟨-, hv, hu⟩ v' ⟨-, hv', hu'⟩
      by_contra hne
      exact disjoint_left.1 (base_disjoint hG hK hv hv' hne) hu hu'
  have h2 : ∑ x ∈ base G K u, K ≤ (G.degree u : ℝ) :=
    (sum_le_sum fun x hx ↦ (mem_base.1 hx).2).trans (by exact_mod_cast card_O hG hK u)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h2
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) (by linarith)).trans h2

noncomputable def bad (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (v : V) : Finset V :=
  {w | v ≠ w ∧ 2 ≤ #(c G v w) ∧ ∀ u x, c G v w = {u, x} → #(c G u x) < K}

theorem fiber_le (hG : B₂.Free G) (hK : 4 ≤ K) (v u : V) (hu : G.Adj v u) :
    (#{w ∈ {w ∈ bad G K v | ¬ G.Adj v w} | G.Adj w u} : ℝ) ≤ K := by
  set F : Finset V := {w ∈ {w ∈ bad G K v | ¬ G.Adj v w} | G.Adj w u} with hF
  by_contra! h
  have key : ∀ w ∈ F, ∀ w' ∈ F, w ≠ w' → ∀ x ∈ c G v w, ∀ x' ∈ c G v w', x ≠ u → x' ≠ u →
      x = x' := by
    intro w hw w' hw' hne x hx x' hx' hxu hxu'
    by_contra hxx
    simp only [hF, bad, mem_filter, mem_univ, true_and, mem_c] at hw hw' hx hx'
    exact copy hG hu hw.2.symm hx.2 hx.1.symm hw'.2.symm hx'.2 hx'.1.symm hw.1.1.1 hw'.1.1.1
      hxu.symm hxu'.symm hne (fun h ↦ hw.1.2 (h ▸ hx'.1)) (fun h ↦ hw'.1.2 (h ▸ hx.1)) hxx
  have two : ∀ w ∈ F, ∃ x ∈ c G v w, x ≠ u := fun w hw ↦
    exists_mem_ne (by simp only [hF, bad, mem_filter] at hw; omega) u
  obtain ⟨w, hw, w', hw', hne⟩ := one_lt_card.1 (show 1 < #F by
    have : (1 : ℝ) < #F := by linarith
    exact_mod_cast this)
  obtain ⟨x, hx, hxu⟩ := two w hw
  obtain ⟨x', hx', hxu'⟩ := two w' hw'
  have hsub : F ⊆ c G u x := fun z hz ↦ by
    have hzx : x ∈ c G v z := by
      by_cases hzw : z = w
      · rwa [hzw]
      obtain ⟨y, hy, hyu⟩ := two z hz
      rwa [key w hw z hz (Ne.symm hzw) x hx y hy hxu hyu]
    exact mem_c.2 ⟨(mem_filter.1 hz).2.symm, (mem_c.1 hzx).2.symm⟩
  have hc : c G v w = {u, x} := by
    refine Subset.antisymm (fun y hy ↦ ?_) ?_
    · rw [mem_insert, mem_singleton, or_iff_not_imp_left]
      intro hyu
      rw [key w hw w' hw' hne y hy x' hx' hyu hxu', key w hw w' hw' hne x hx x' hx' hxu hxu']
    · simp [insert_subset_iff, hx, mem_c, hu, (mem_filter.1 hw).2]
  have h1 := (mem_filter.1 (mem_filter.1 (mem_filter.1 hw).1).1).2.2.2 u x hc
  have h2 : (#F : ℝ) ≤ #(c G u x) := by exact_mod_cast card_le_card hsub
  linarith

noncomputable def E (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (v w : V) : ℝ :=
  if v = w ∨ w ∈ bad G K v then #(c G v w) else 0

theorem E_row (hG : B₂.Free G) (hK : 4 ≤ K) (v : V) :
    ∑ w, E G K v w ≤ (2 * K + 2) * G.degree v := by
  have h1 : ∑ w ∈ base G K v, (#(c G v w) : ℝ) ≤ G.degree v := by exact_mod_cast card_O hG hK v
  have h2 : ∑ w ∈ {w ∈ bad G K v | ¬ G.Adj v w}, (#(c G v w) : ℝ) ≤ K * G.degree v := by
    have h : ∀ w, #(c G v w) = #{u ∈ G.neighborFinset v | G.Adj w u} := fun w ↦ by
      congr 1; ext; simp [mem_c]
    have h' := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := {w ∈ bad G K v | ¬ G.Adj v w})
      (t := G.neighborFinset v) fun w u ↦ G.Adj w u
    simp only [bipartiteAbove, bipartiteBelow, ← h] at h'
    rw [← Nat.cast_sum, h', Nat.cast_sum, ← card_neighborFinset_eq_degree, mul_comm,
      ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun u hu ↦ fiber_le hG hK v u (by simpa using hu)
  have h3 : ∀ w, E G K v w ≤ (if v = w then (G.degree v : ℝ) else 0) +
      (if w ∈ base G K v then (#(c G v w) : ℝ) else 0) + (if w ∈ G.neighborFinset v then K else 0) +
      (if w ∈ ({w ∈ bad G K v | ¬ G.Adj v w} : Finset V) then (#(c G v w) : ℝ) else 0) := by
    intro w
    have hd : v = w → (#(c G v w) : ℝ) = G.degree v := by
      rintro rfl
      rw [← card_neighborFinset_eq_degree]
      congr 2
      ext
      simp [mem_c]
    have hs : (0 : ℝ) ≤ #(c G v w) := Nat.cast_nonneg _
    have hd' : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
    by_cases hvw : v = w
    · rw [E, ite_eq_left (Or.inl hvw), ite_eq_left hvw, hd hvw]
      split_ifs <;> linarith
    by_cases hb : w ∈ bad G K v
    · have hw : w ∈ base G K v ∨ (#(c G v w) : ℝ) < K := by
        rw [mem_base]
        by_contra! h
        exact (h.1 hvw).not_ge h.2
      simp only [E, hvw, hb, mem_filter, mem_neighborFinset, false_or, true_and, ite_true,
        ite_false]
      split_ifs <;> first | linarith | simp_all; linarith
    · simp only [E, hvw, hb, mem_filter, false_or, false_and, ite_false]
      split_ifs <;> linarith
  refine (sum_le_sum fun w _ ↦ h3 w).trans ?_
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_neighborFinset_eq_degree, nsmul_eq_mul]
  linarith

theorem schur (F : V → V → ℝ) (h0 : ∀ v w, 0 ≤ F v w) (hs : ∀ v w, F v w = F w v) (y : V → ℝ) :
    ∑ v, ∑ w, F v w * (y v * y w) ≤ ∑ v, (∑ w, F v w) * y v ^ 2 := by
  have h1 : ∑ v, ∑ w, F v w * (y v * y w) ≤
      ∑ v, ∑ w, (F v w * y v ^ 2 / 2 + F v w * y w ^ 2 / 2) :=
    sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ by
      nlinarith [mul_nonneg (h0 v w) (sq_nonneg (y v - y w))]
  have h2 : ∑ v, ∑ w, F v w * y w ^ 2 / 2 = ∑ v, ∑ w, F v w * y v ^ 2 / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ by rw [hs]
  simp only [sum_add_distrib, h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_div, sum_mul]
  ring

theorem sum_sq_eq {ι : Type*} (I : Finset ι) (S : ι → Finset V) (y : V → ℝ) :
    ∑ i ∈ I, (∑ v ∈ S i, y v) ^ 2 =
      ∑ v, ∑ w, (#{i ∈ I | v ∈ S i ∧ w ∈ S i} : ℝ) * (y v * y w) := by
  have h : ∀ i, (∑ v ∈ S i, y v) ^ 2 =
      ∑ v, ∑ w, (if v ∈ S i ∧ w ∈ S i then 1 else 0) * (y v * y w) := fun i ↦ by
    rw [sq, sum_mul_sum, ← sum_subset (subset_univ (S i)) fun v _ hv ↦ by simp [hv]]
    refine sum_congr rfl fun v hv ↦ ?_
    simp [hv, ite_mul]
  simp_rw [h, card_filter, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  simp

noncomputable def pairs (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) : Finset (Σ _ : V, V) :=
  univ.sigma (base G K)

theorem pointwise (v w : V) : (#(c G v w) : ℝ) ≤
    1 + (#{i ∈ pairs G K | v ∈ c G i.1 i.2 ∧ w ∈ c G i.1 i.2} : ℝ) / 2 + E G K v w := by
  have h0 : (0 : ℝ) ≤ #{i ∈ pairs G K | v ∈ c G i.1 i.2 ∧ w ∈ c G i.1 i.2} := Nat.cast_nonneg _
  rw [E]
  split_ifs with h
  · linarith
  rw [not_or] at h
  rcases le_or_gt #(c G v w) 1 with h1 | h1
  · have : (#(c G v w) : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  obtain ⟨u, x, hux, hK⟩ : ∃ u x, c G v w = {u, x} ∧ K ≤ #(c G u x) := by
    by_contra! h2
    exact h.2 (by simpa [bad, h.1] using ⟨h1, h2⟩)
  have hne : u ≠ x := by
    rintro rfl
    simp [hux] at h1
  have h3 : ({⟨u, x⟩, ⟨x, u⟩} : Finset (Σ _ : V, V)) ⊆
      {i ∈ pairs G K | v ∈ c G i.1 i.2 ∧ w ∈ c G i.1 i.2} := by
    have hu : u ∈ c G v w := by simp [hux]
    have hx : x ∈ c G v w := by simp [hux]
    rw [mem_c] at hu hx
    simp [insert_subset_iff, pairs, mem_base, mem_c, hne, hne.symm, hK, c_comm x u, hu.1.symm,
      hu.2.symm, hx.1.symm, hx.2.symm]
  have h4 := card_le_card h3
  rw [card_pair (by simp [hne])] at h4
  have h5 : (#(c G v w) : ℝ) ≤ 2 := by rw [hux]; exact_mod_cast card_le_two
  have h6 : (2 : ℝ) ≤ #{i ∈ pairs G K | v ∈ c G i.1 i.2 ∧ w ∈ c G i.1 i.2} := by exact_mod_cast h4
  linarith

theorem main_ineq (hG : B₂.Free G) (hK : 4 ≤ K) (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) :
    ∑ x, (∑ v ∈ G.neighborFinset x, y v) ^ 2 ≤ (∑ v, y v) ^ 2 +
      (∑ u, (∑ v ∈ O G K u, y v) ^ 2) / 2 + ∑ v, (2 * K + 2) * G.degree v * y v ^ 2 := by
  have h1 : ∑ i ∈ pairs G K, (∑ v ∈ c G i.1 i.2, y v) ^ 2 ≤ ∑ u, (∑ v ∈ O G K u, y v) ^ 2 := by
    rw [pairs, sum_sigma]
    refine sum_le_sum fun u _ ↦ ?_
    rw [O, sum_biUnion fun x hx x' hx' h ↦ base_disjoint hG hK hx hx' h]
    exact sum_sq_le_sq_sum_of_nonneg fun x _ ↦ sum_nonneg fun v _ ↦ hy v
  have h2 := schur (E G K) (fun v w ↦ by rw [E]; positivity)
    (fun v w ↦ by simp [E, bad, c_comm v w, eq_comm (a := v)]) y
  have h3 : ∑ v, (∑ w, E G K v w) * y v ^ 2 ≤ ∑ v, (2 * K + 2) * G.degree v * y v ^ 2 :=
    sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (E_row hG hK v) (sq_nonneg _)
  have h4 : ∑ x, (∑ v ∈ G.neighborFinset x, y v) ^ 2 =
      ∑ v, ∑ w, (#(c G v w) : ℝ) * (y v * y w) := by
    rw [sum_sq_eq]
    simp [c, G.adj_comm]
  have h5 : (∑ v, y v) ^ 2 = ∑ v, ∑ w, y v * y w := by rw [sq, sum_mul_sum]
  rw [h4, h5]
  rw [sum_sq_eq] at h1
  have h6 := sum_le_sum fun v (_ : v ∈ univ) ↦ sum_le_sum fun w (_ : w ∈ univ) ↦
    mul_le_mul_of_nonneg_right (pointwise (G := G) (K := K) v w) (mul_nonneg (hy v) (hy w))
  simp only [add_mul, one_mul, sum_add_distrib, div_mul_eq_mul_div, ← sum_div] at h6
  linarith

theorem exists_eigen [Nonempty V] : ∃ (l : ℝ) (z : V → ℝ), (∀ v, 0 ≤ z v) ∧ ∑ v, z v ^ 2 = 1 ∧
    (∀ u, ∑ v ∈ G.neighborFinset u, z v = l * z u) ∧
    ∑ v, (G.degree v : ℝ) ≤ l * Fintype.card V := by
  set A := G.adjMatrix ℝ
  have hc : IsCompact {x : V → ℝ | x ⬝ᵥ x = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const) ?_
    refine Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1) |>.subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
    exact (single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (mem_univ i)).trans_eq hx
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn (f := fun x ↦ x ⬝ᵥ A *ᵥ x)
    ⟨Pi.single (Classical.arbitrary V) 1, by simp⟩
    (Continuous.continuousOn (by unfold dotProduct mulVec dotProduct; fun_prop))
  set l := (|z|) ⬝ᵥ A *ᵥ |z|
  have hz1 : (|z|) ⬝ᵥ |z| = 1 := by
    rw [← hz.out]; simp [dotProduct]
  have hle : z ⬝ᵥ A *ᵥ z ≤ l := by
    simp only [l, dotProduct, mulVec, mul_sum]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    have h : 0 ≤ A i j := by simp only [A, adjMatrix_apply]; positivity
    calc z i * (A i j * z j) ≤ |z i * (A i j * z j)| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg h]; rfl
  have hq : ∀ x : V → ℝ, x ⬝ᵥ A *ᵥ x ≤ l * (x ⬝ᵥ x) := by
    intro x
    rcases (show 0 ≤ x ⬝ᵥ x from sum_nonneg fun _ _ ↦ mul_self_nonneg _).eq_or_lt with h | h
    · rw [dotProduct_self_eq_zero.1 h.symm]; simp
    have hr := Real.sqrt_pos.2 h
    have hs : (√(x ⬝ᵥ x))⁻¹ * (√(x ⬝ᵥ x))⁻¹ = (x ⬝ᵥ x)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h.le]
    have h1 := (hmax (a := (√(x ⬝ᵥ x))⁻¹ • x) (by
      simp only [Set.mem_setOf_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, hs, inv_mul_cancel₀ h.ne'])).out.trans hle
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
    rwa [← mul_assoc, hs, inv_mul_le_iff₀ h, mul_comm] at h1
  have hM : (l • (1 : Matrix V V ℝ) - A).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; simp [A, adjMatrix_apply, G.adj_comm, one_apply, eq_comm]
    · have := hq x
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      linarith
  have hz2 := (hM.dotProduct_mulVec_zero_iff (x := |z|)).1 (by
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hz1]
    simp [l])
  refine ⟨l, |z|, fun v ↦ abs_nonneg _, by simpa [dotProduct, sq] using hz1, fun u ↦ ?_, ?_⟩
  · have := congrFun hz2 u
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A,
      adjMatrix_mulVec_apply, Pi.zero_apply] at this
    linarith
  · have := hq fun _ ↦ 1
    simpa [A, dotProduct, adjMatrix_mulVec_const_apply] using this

theorem bounded (hG : B₂.Free G) {t : ℝ} (ht : 1 ≤ t) (hn : (Fintype.card V : ℝ) = t ^ 8)
    (hd : ∀ v, (G.degree v : ℝ) ≤ t ^ 5) :
    ∑ v, (G.degree v : ℝ) ≤ (2 / √3 * t ^ 4 + 7 * t ^ 3) * t ^ 8 := by
  have : Nonempty V := by
    rw [← Fintype.card_pos_iff, ← Nat.cast_pos (α := ℝ), hn]; positivity
  obtain ⟨l, z, hz, hz1, hl, hle⟩ := exists_eigen (G := G)
  rw [hn] at hle
  have hl0 : 0 ≤ l := by
    by_contra! h
    have : (0 : ℝ) ≤ ∑ v, (G.degree v : ℝ) := by positivity
    have : l * t ^ 8 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hK : 4 ≤ 4 * t ^ 2 := by nlinarith
  set a : V → ℝ := fun u ↦ ∑ v ∈ O G (4 * t ^ 2) u, z v
  have ha0 : ∀ u, 0 ≤ a u := fun u ↦ sum_nonneg fun v _ ↦ hz v
  have ha : ∀ u, a u ≤ l * z u := fun u ↦ by
    rw [← hl]; exact sum_le_sum_of_subset_of_nonneg (O_subset u) fun v _ _ ↦ hz v
  have h1 := main_ineq hG hK z hz
  simp only [hl, mul_pow, ← mul_sum, hz1, mul_one] at h1
  have h2 : (∑ v, z v) ^ 2 ≤ t ^ 8 := by
    simpa [hz1, hn] using sq_sum_le_card_mul_sum_sq (s := univ) (f := z)
  have h3 : ∑ v, (2 * (4 * t ^ 2) + 2) * G.degree v * z v ^ 2 ≤ (2 * (4 * t ^ 2) + 2) * t ^ 5 := by
    rw [← mul_one ((2 * (4 * t ^ 2) + 2) * t ^ 5), ← hz1, mul_sum]
    exact sum_le_sum fun v _ ↦ by gcongr; exact hd v
  have h4 : ∑ u, a u ^ 2 ≤ l ^ 2 := by
    rw [← mul_one (l ^ 2), ← hz1, mul_sum]
    exact sum_le_sum fun u _ ↦ by rw [← mul_pow]; exact pow_le_pow_left₀ (ha0 u) (ha u) 2
  have h5 : ∑ u, a u ^ 2 ≤ l * ∑ u, z u * a u := by
    rw [mul_sum]
    exact sum_le_sum fun u _ ↦ by nlinarith [mul_le_mul_of_nonneg_right (ha u) (ha0 u)]
  have h6 : 2 * ∑ u, z u * a u ≤ l + t ^ 3 / 4 := by
    set D : V → V → ℝ := fun u v ↦
      if v ∈ O G (4 * t ^ 2) u ∧ u ∈ O G (4 * t ^ 2) v then 1 else 0
    have e1 : ∑ u, z u * a u = ∑ u, ∑ v, (if v ∈ O G (4 * t ^ 2) u then 1 else 0) * (z u * z v) := by
      simp only [a, mul_sum, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    have e2 : ∑ u, z u * a u = ∑ u, ∑ v, (if u ∈ O G (4 * t ^ 2) v then 1 else 0) * (z u * z v) := by
      rw [e1, sum_comm]
      exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by rw [mul_comm (z v)]
    have e3 : l = ∑ u, ∑ v, (if v ∈ G.neighborFinset u then 1 else 0) * (z u * z v) := by
      have : ∑ u, z u * (l * z u) = l := by
        rw [← mul_one l]
        nth_rw 2 [← hz1]
        rw [mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring
      rw [← this]
      exact sum_congr rfl fun u _ ↦ by
        rw [← hl]; simp only [mul_sum, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    have e4 := schur D (fun u v ↦ by simp only [D]; positivity)
      (fun u v ↦ by simp only [D, and_comm]) z
    have e5 : ∑ u, (∑ v, D u v) * z u ^ 2 ≤ t ^ 3 / 4 := by
      rw [← mul_one (t ^ 3 / 4), ← hz1, mul_sum]
      refine sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e6 := (double_le hG hK u).trans (hd u)
      have e7 : ∑ v, D u v = #{v ∈ O G (4 * t ^ 2) u | u ∈ O G (4 * t ^ 2) v} := by
        simp only [D, ite_and, sum_ite_mem, univ_inter, sum_boole]
      rw [e7]
      refine le_of_mul_le_mul_left (e6.trans_eq ?_) (show 0 < 4 * t ^ 2 by positivity)
      ring
    have e8 : ∑ u, ∑ v, ((if v ∈ O G (4 * t ^ 2) u then 1 else 0) * (z u * z v) +
        (if u ∈ O G (4 * t ^ 2) v then 1 else 0) * (z u * z v)) ≤
        ∑ u, ∑ v, ((if v ∈ G.neighborFinset u then 1 else 0) * (z u * z v) + D u v * (z u * z v)) := by
      refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
      rw [← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hz u) (hz v))
      have o1 : v ∈ O G (4 * t ^ 2) u → v ∈ G.neighborFinset u := fun h ↦ O_subset u h
      have o2 : u ∈ O G (4 * t ^ 2) v → v ∈ G.neighborFinset u := fun h ↦ by
        simpa [G.adj_comm] using O_subset v h
      simp only [D]
      split_ifs <;> first | (norm_num; done) | (exfalso; tauto)
    simp only [sum_add_distrib, ← e1, ← e2, ← e3] at e8
    linarith
  have p : 0 ≤ t ^ 7 * (t - 1) := mul_nonneg (by positivity) (by linarith)
  have p5 : 0 ≤ t ^ 5 * (t ^ 2 - 1) := mul_nonneg (by positivity) (by nlinarith)
  have h7 : l ≤ 5 * t ^ 4 := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have h8 : l ^ 2 ≤ 4 / 3 * t ^ 8 + 14 * t ^ 7 := by
    have := mul_le_mul_of_nonneg_left h6 hl0
    have := mul_le_mul_of_nonneg_right h7 (show 0 ≤ t ^ 3 by positivity)
    nlinarith
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have g2 : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have g1 : 1 ≤ 2 / √3 := by
    rw [one_le_div (by positivity), Real.sqrt_le_left (by norm_num)]; norm_num
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have : (2 / √3 * t ^ 4 + 7 * t ^ 3) ^ 2 =
      (2 / √3) ^ 2 * t ^ 8 + 14 * (2 / √3) * t ^ 7 + 49 * t ^ 6 := by ring
  rw [this, g2]
  have : 14 * t ^ 7 ≤ 14 * (2 / √3) * t ^ 7 := by gcongr; linarith
  have : 0 ≤ t ^ 6 := by positivity
  linarith

theorem sum_sq_degree (hG : B₂.Free G) :
    ∑ v, (G.degree v : ℝ) ^ 2 ≤ 22 * (Fintype.card V : ℝ) ^ 2 := by
  have h1 := main_ineq hG le_rfl (fun _ ↦ 1) fun _ ↦ zero_le_one
  have h2 : ∑ u, (#(O G 4 u) : ℝ) ^ 2 ≤ ∑ v, (G.degree v : ℝ) ^ 2 := by
    refine sum_le_sum fun u _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    gcongr
    exact O_subset u
  have h3 : ∑ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [sq, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ ↦ by exact_mod_cast (G.degree_lt_card_verts v).le
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, one_pow,
    ← mul_sum] at h1
  linarith

theorem edges_le (hG : B₂.Free G) {t : ℝ} (ht : 1 ≤ t) (hn : (Fintype.card V : ℝ) = t ^ 8) :
    (#G.edgeFinset : ℝ) ≤ t ^ 12 / √3 + 26 * t ^ 11 := by
  classical
  set G' := G.deleteEdges {e | ∃ v ∈ e, t ^ 5 < G.degree v}
  have hadj : ∀ v w, G'.Adj v w ↔ G.Adj v w ∧ (G.degree v : ℝ) ≤ t ^ 5 ∧ (G.degree w : ℝ) ≤ t ^ 5 := by
    intro v w; simp [G', deleteEdges_adj]
  have h1 := bounded (G := G') (fun h ↦ hG (h.mono_right (deleteEdges_le _))) ht hn fun v ↦ by
    by_cases hv : (G.degree v : ℝ) ≤ t ^ 5
    · refine le_trans ?_ hv
      exact_mod_cast degree_le_of_le (deleteEdges_le _)
    · have : G'.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero]
        ext w
        simp [hadj, hv]
      rw [this]; simp; positivity
  have hdeg : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (v : V),
      (H.degree v : ℝ) = ∑ w, if H.Adj v w then 1 else 0 := fun H _ v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; simp
  have h2 : ∑ v, (if t ^ 5 < G.degree v then (G.degree v : ℝ) else 0) ≤ 22 * t ^ 11 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < t ^ 5 by positivity)
    have := sum_sq_degree hG
    rw [hn] at this
    refine le_trans ?_ (this.trans_eq (by ring))
    rw [sum_mul]
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · rw [sq]; gcongr
    · rw [zero_mul]; positivity
  have h3 : ∑ v, (G.degree v : ℝ) ≤ ∑ v, (G'.degree v : ℝ) +
      2 * ∑ v, (if t ^ 5 < G.degree v then (G.degree v : ℝ) else 0) := by
    have e1 : ∑ v, (if t ^ 5 < G.degree v then (G.degree v : ℝ) else 0) =
        ∑ v, ∑ w, if G.Adj v w ∧ t ^ 5 < G.degree v then 1 else 0 :=
      sum_congr rfl fun v _ ↦ by
        split_ifs with h
        · simp only [h, and_true]; exact hdeg G v
        · simp [h]
    have e2 : ∑ v, (if t ^ 5 < G.degree v then (G.degree v : ℝ) else 0) =
        ∑ v, ∑ w, if G.Adj v w ∧ t ^ 5 < G.degree w then 1 else 0 := by
      rw [e1, sum_comm]; simp only [G.adj_comm]
    rw [two_mul]
    nth_rw 1 [e1]
    rw [e2]
    simp_rw [hdeg, ← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ ?_
    simp only [hadj, ← hdeg, ← not_lt]
    split_ifs <;> first | (norm_num; done) | (exfalso; tauto)
  have h4 := congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
  push_cast at h4
  have h5 : (2 / √3 * t ^ 4 + 7 * t ^ 3) * t ^ 8 = 2 * (t ^ 12 / √3) + 7 * t ^ 11 := by ring
  have : 0 ≤ t ^ 11 := by positivity
  linarith

theorem extremalNumber_B₂_le (n : ℕ) : (extremalNumber n B₂ : ℝ) ≤
    (n : ℝ) ^ (3 / 2 : ℝ) / √3 + 26 * (n : ℝ) ^ (11 / 8 : ℝ) := by
  have h := (extremalNumber_le_iff_of_nonneg (V := Fin n) B₂
    (m := (n : ℝ) ^ (3 / 2 : ℝ) / √3 + 26 * (n : ℝ) ^ (11 / 8 : ℝ)) (by positivity)).2
    fun G _ hG ↦ by
      rcases n.eq_zero_or_pos with rfl | hn
      · have := G.card_edgeFinset_le_card_choose_two
        simp_all
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hp : ∀ k : ℕ, ((n : ℝ) ^ (1 / 8 : ℝ)) ^ k = (n : ℝ) ^ (k / 8 : ℝ) := fun k ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have := edges_le hG (Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 8)) (by rw [hp, Fintype.card_fin]; norm_num)
      rw [hp, hp] at this
      convert this using 4; norm_num
  simpa using h

theorem upper_bound : ∃ C : ℝ, ∀ n : ℕ,
    (extremalNumber n B₂ : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / √3 + C * (n : ℝ) ^ (11 / 8 : ℝ) ∧
    minExtremalNumber n 6 7 ≠ ⊤ ∧ ((minExtremalNumber n 6 7).toNat : ℝ) ≤
      (n : ℝ) ^ (3 / 2 : ℝ) / √3 + C * (n : ℝ) ^ (11 / 8 : ℝ) := by
  refine ⟨26, fun n ↦ ?_⟩
  have h : minExtremalNumber n 6 7 ≤ extremalNumber n B₂ := iInf₂_le B₂ B₂_edges
  exact ⟨extremalNumber_B₂_le n, ne_top_of_le_ne_top (ENat.natCast_ne_top _) h,
    (Nat.cast_le.2 (ENat.toNat_le_of_le_natCast h)).trans (extremalNumber_B₂_le n)⟩

end Erdos766B2
