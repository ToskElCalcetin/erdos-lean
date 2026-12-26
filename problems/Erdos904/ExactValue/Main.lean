import Mathlib

namespace Erdos904.ExactValue

open Finset SimpleGraph

open Classical in
noncomputable def cliqueDegreeSum {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : ℕ :=
  (G.cliqueFinset r).sup fun R => ∑ u ∈ R, G.degree u

open Classical in
noncomputable def minCliqueDegreeSum (r n m : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧ cliqueDegreeSum G r = d}

lemma two_choose (u : ℕ) : 2 * u.choose 2 + u = u ^ 2 := by
  rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self u)]
  cases u with
  | zero => rfl
  | succ v => simp only [Nat.add_sub_cancel]; ring

lemma turan_count (r u c : ℕ) (hu : u < r) :
    2 * #(turanGraph (r * c + u) r).edgeFinset + (2 * c + 1) * (r * c + u) =
      (r * c + u) ^ 2 + r * c * (c + 1) := by
  induction c with
  | zero =>
    have h := turanNumber_eq (n := u) (r := r)
    rw [Nat.mod_eq_of_lt hu, Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.zero_add] at h
    have h2 := two_choose u
    have e : r * 0 + u = u := by simp
    change 2 * turanNumber (r * 0 + u) r + _ = _
    rw [e, h]
    linarith
  | succ c ih =>
    have e : r * (c + 1) + u = (r * c + u) + r := by ring
    have h := turanNumber_add (n := r * c + u) (r := r)
    have h2 := two_choose r
    change 2 * turanNumber _ r + _ = _ at ih
    change 2 * turanNumber _ r + _ = _
    rw [e, h]
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    zify at ih h2 ⊢
    linear_combination ih + h2

lemma quad (x c : ℤ) : 0 ≤ (x - c) * (x - c - 1) := by
  rcases le_or_gt x c with h | h
  · nlinarith
  · exact mul_nonneg (by linarith) (by linarith)

section Lower

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def codeg (x : Fin n) : ℤ := (n : ℤ) - G.degree x

structure State (K R : Finset (Fin n)) : Prop where
  clique : G.IsClique (K : Set (Fin n))
  adj : ∀ x ∈ K, ∀ y ∈ R, G.Adj y x
  mono : ∀ x ∈ K, ∀ y ∈ R, codeg G x ≤ codeg G y
  size : (n : ℤ) - #R ≤ ∑ x ∈ K, codeg G x
  bound : ∀ l : ℤ, (∀ x ∈ K, codeg G x ≤ l) →
    ∑ x ∈ K, codeg G x ^ 2 - l * (∑ x ∈ K, codeg G x - n + #R) + ∑ x ∈ R, codeg G x ≤
      ∑ x, codeg G x

lemma state_empty : State G ∅ univ := by
  constructor <;> simp

lemma nonadj_card (v : Fin n) (R : Finset (Fin n)) :
    (#(R.filter fun y => ¬ G.Adj v y) : ℤ) ≤ codeg G v := by
  have h : #(R.filter fun y => ¬ G.Adj v y) ≤ #(G.neighborFinset v)ᶜ := by
    apply card_le_card
    intro y hy
    simp only [mem_filter] at hy
    simp [hy.2]
  have h2 := card_compl_add_card (G.neighborFinset v)
  rw [card_neighborFinset_eq_degree, Fintype.card_fin] at h2
  unfold codeg
  omega

lemma State.step {K R : Finset (Fin n)} (h : State G K R) {v : Fin n} (hv : v ∈ R)
    (hmin : ∀ y ∈ R, codeg G v ≤ codeg G y) :
    v ∉ K ∧ State G (insert v K) (R.filter fun y => G.Adj v y) := by
  have hvK : v ∉ K := fun hK => (h.adj v hK v hv).ne rfl
  have hc : (#(R.filter fun y => G.Adj v y) : ℤ) + #(R.filter fun y => ¬ G.Adj v y) = #R := by
    exact_mod_cast card_filter_add_card_filter_not (s := R) (fun y => G.Adj v y)
  have hB := nonadj_card G v R
  refine ⟨hvK, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_insert]
    exact h.clique.insert fun b hb _ => h.adj b hb v hv
  · intro x hx y hy
    rw [mem_filter] at hy
    rcases mem_insert.1 hx with rfl | hx
    · exact hy.2.symm
    · exact h.adj x hx y hy.1
  · intro x hx y hy
    rw [mem_filter] at hy
    rcases mem_insert.1 hx with rfl | hx
    · exact hmin y hy.1
    · exact h.mono x hx y hy.1
  · rw [sum_insert hvK]
    have := h.size
    linarith
  · intro l hl
    have h1 := h.bound l fun x hx => hl x (mem_insert_of_mem hx)
    have h2 := hl v (mem_insert_self v K)
    have h3 : (#(R.filter fun y => ¬ G.Adj v y) : ℤ) * codeg G v ≤
        ∑ x ∈ R.filter (fun y => ¬ G.Adj v y), codeg G x := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun y hy => hmin y (mem_filter.1 hy).1
    have h4 := sum_filter_add_sum_filter_not R (fun y => G.Adj v y) (codeg G)
    have h5 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hB)
    rw [sum_insert hvK, sum_insert hvK]
    rw [← hc, ← h4] at h1
    nlinarith

lemma State.total {K R : Finset (Fin n)} (h : State G K R) {v : Fin n} (hv : v ∈ R)
    (hmin : ∀ y ∈ R, codeg G v ≤ codeg G y) :
    ∑ x ∈ K, codeg G x ^ 2 + codeg G v * (n - ∑ x ∈ K, codeg G x) ≤ ∑ x, codeg G x := by
  have h1 := h.bound _ fun x hx => h.mono x hx v hv
  have h2 : (#R : ℤ) * codeg G v ≤ ∑ x ∈ R, codeg G x := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hmin
  linarith

lemma State.next {r u c : ℕ} (hc : 1 ≤ c) (hn : n = r * c + u)
    (hT : ∑ x, codeg G x ≤ (2 * c + 1) * n - r * c * (c + 1))
    {K R : Finset (Fin n)} (h : State G K R) (hK : #K < r) (hA : ∑ x ∈ K, codeg G x < n) :
    ∃ v ∈ R, (∀ y ∈ R, codeg G v ≤ codeg G y) ∧ ∑ x ∈ K, codeg G x + codeg G v ≤ n ∧
      (#K + 1 < r → ∑ x ∈ K, codeg G x + codeg G v < n) := by
  have hR : R.Nonempty := by
    rw [← card_pos]
    have := h.size
    omega
  obtain ⟨v, hv, hmin⟩ := exists_min_image R (codeg G) hR
  have h1 := h.total G hv hmin
  have h2 : (2 * c + 1) * ∑ x ∈ K, codeg G x - #K * (c * (c + 1)) ≤
      ∑ x ∈ K, codeg G x ^ 2 := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have := quad (codeg G x) c
    nlinarith
  have h3 := quad (n - ∑ x ∈ K, codeg G x) c
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have h4 : (0 : ℤ) < c * (c + 1) := by positivity
  refine ⟨v, hv, hmin, ?_, ?_⟩
  · by_contra hcon
    have hK' : (#K : ℤ) + 1 ≤ r := by exact_mod_cast hK
    nlinarith [mul_nonneg (sub_nonneg.2 hK') h4.le]
  · intro hK2
    by_contra hcon
    have hK' : (#K : ℤ) + 1 + 1 ≤ r := by exact_mod_cast hK2
    nlinarith [mul_nonneg (sub_nonneg.2 hK') h4.le]

lemma exists_state {r u c : ℕ} (hc : 1 ≤ c) (hn : n = r * c + u) (hr : 1 ≤ r)
    (hT : ∑ x, codeg G x ≤ (2 * c + 1) * n - r * c * (c + 1)) (j : ℕ) (hj : j < r) :
    ∃ K R, State G K R ∧ #K = j ∧ ∑ x ∈ K, codeg G x < n := by
  induction j with
  | zero =>
    refine ⟨∅, univ, state_empty G, rfl, ?_⟩
    have : 1 ≤ r * c := Nat.mul_pos hr hc
    simp only [sum_empty]
    omega
  | succ j ih =>
    obtain ⟨K, R, h, hK, hA⟩ := ih (by omega)
    obtain ⟨v, hv, hmin, -, h2⟩ := h.next G hc hn hT (by omega) hA
    obtain ⟨hvK, h'⟩ := h.step G hv hmin
    refine ⟨_, _, h', ?_, ?_⟩
    · rw [card_insert_of_notMem hvK, hK]
    · rw [sum_insert hvK, add_comm]
      exact h2 (by omega)

lemma exists_clique {r u c : ℕ} (hc : 1 ≤ c) (hn : n = r * c + u) (hr : 1 ≤ r)
    (hT : ∑ x, codeg G x ≤ (2 * c + 1) * n - r * c * (c + 1)) (D : ℤ) (hD : 0 ≤ D) :
    ∃ S, G.IsNClique r S ∧
      min (D * r) ((D + 1) * n - ∑ x, codeg G x) ≤ D * ∑ x ∈ S, (D + 1 - codeg G x) := by
  obtain ⟨K, R, h, hK, hA⟩ := exists_state G hc hn hr hT (r - 1) (by omega)
  obtain ⟨v, hv, hmin, hle, -⟩ := h.next G hc hn hT (by omega) hA
  obtain ⟨hvK, h'⟩ := h.step G hv hmin
  have hcard : #(insert v K) = r := by rw [card_insert_of_notMem hvK]; omega
  refine ⟨insert v K, ⟨h'.clique, hcard⟩, ?_⟩
  rcases le_or_gt (codeg G v) D with hvD | hvD
  · refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [← hcard, ← mul_one (#(insert v K) : ℤ), ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    · linarith
    · linarith [h.mono x hx v hv]
  · refine (min_le_right _ _).trans ?_
    have h1 := h.total G hv hmin
    have h2 : ∑ x ∈ K, ((D + 1) * codeg G x - codeg G x ^ 2) ≤
        ∑ x ∈ K, D * (D + 1 - codeg G x) := by
      refine sum_le_sum fun x _ => ?_
      have := quad (codeg G x) D
      nlinarith
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h2
    rw [sum_insert hvK]
    nlinarith [mul_nonneg (show 0 ≤ codeg G v - D - 1 by linarith)
      (show 0 ≤ n - ∑ x ∈ K, codeg G x - D by linarith)]

lemma ceil_iff (s D w : ℕ) (hD : 1 ≤ D) : ⌈(s : ℚ) / D⌉₊ ≤ w ↔ s ≤ D * w := by
  have : (0 : ℚ) < D := by exact_mod_cast hD
  rw [Nat.ceil_le, div_le_iff₀ this, mul_comm]
  exact_mod_cast Iff.rfl

lemma lower {r m k s D : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm : #(turanGraph n r).edgeFinset ≤ m) (hG : #G.edgeFinset = m)
    (hks : 2 * m = n * k + s) (hD : 1 ≤ D) (hn : n = k + D + 1) :
    ∃ S, G.IsNClique r S ∧ r * k + min r ⌈(s : ℚ) / D⌉₊ ≤ ∑ x ∈ S, G.degree x := by
  have hd := Nat.div_add_mod n r
  have ht := turan_count r (n % r) (n / r) (Nat.mod_lt _ hr)
  rw [hd] at ht
  have hsum : ∑ x, codeg G x = (n : ℤ) ^ 2 - 2 * m := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [hG] at this
    unfold codeg
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    zify at this
    rw [this]
    ring
  have hT : ∑ x, codeg G x ≤ (2 * (n / r : ℕ) + 1) * n - r * (n / r : ℕ) * ((n / r : ℕ) + 1) := by
    rw [hsum]
    zify at ht hm
    push_cast at ht ⊢
    linarith
  obtain ⟨S, hS, h⟩ := exists_clique G (Nat.div_pos hrn hr) hd.symm hr hT D (by omega)
  refine ⟨S, hS, ?_⟩
  have h1 : ∑ x ∈ S, ((D : ℤ) + 1 - codeg G x) = ∑ x ∈ S, (G.degree x : ℤ) - r * k := by
    have : ∀ x ∈ S, (D : ℤ) + 1 - codeg G x = G.degree x - k := by
      intro x _
      unfold codeg
      omega
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, hS.card_eq, nsmul_eq_mul]
  have h2 : ((D : ℤ) + 1) * n - ∑ x, codeg G x = s := by
    rw [hsum]
    zify at hks hn
    rw [hks]
    linear_combination (-n : ℤ) * hn
  rw [h1, h2] at h
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have h3 : (0 : ℤ) ≤ ∑ x ∈ S, (G.degree x : ℤ) - r * k := by
    by_contra hneg
    have h4 : (0 : ℤ) ≤ min ((D : ℤ) * r) s := by positivity
    nlinarith
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h3
  rw [hw] at h
  have h5 : min r ⌈(s : ℚ) / D⌉₊ ≤ w := by
    rcases min_le_iff.1 h with h | h
    · refine (min_le_left _ _).trans ?_
      exact_mod_cast le_of_mul_le_mul_left h hD'
    · refine (min_le_right _ _).trans ((ceil_iff s D w hD).2 ?_)
      exact_mod_cast h
  zify at h5 ⊢
  linarith

end Lower

variable {n : ℕ}

open Classical in
lemma switch (G : SimpleGraph (Fin n)) {w v : Fin n} (h : G.degree v + 2 ≤ G.degree w) :
    ∃ H : SimpleGraph (Fin n),
      (∀ x y, x ≠ w → y ≠ w → G.Adj x y → H.Adj x y) ∧
      ∀ z, (H.degree z : ℤ) =
        G.degree z + (if z = v then 1 else 0) - (if z = w then 1 else 0) := by
  have hvw : v ≠ w := by
    rintro rfl
    omega
  obtain ⟨x, hx, hx'⟩ : ∃ x, x ∈ G.neighborFinset w ∧ x ∉ insert v (G.neighborFinset v) := by
    apply exists_mem_notMem_of_card_lt_card
    refine (card_insert_le _ _).trans_lt ?_
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
    omega
  rw [mem_neighborFinset] at hx
  rw [mem_insert, mem_neighborFinset, not_or] at hx'
  obtain ⟨hxv, hvx⟩ := hx'
  have hxw : x ≠ w := hx.ne'
  obtain ⟨H, hadj⟩ : ∃ H : SimpleGraph (Fin n), ∀ a b, H.Adj a b ↔
      (G.Adj a b ∧ ¬ (a = x ∧ b = w) ∧ ¬ (a = w ∧ b = x)) ∨
      (a = x ∧ b = v) ∨ (a = v ∧ b = x) := by
    refine ⟨G.deleteEdges {s(x, w)} ⊔ edge x v, fun a b => ?_⟩
    simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · exact Or.inl ⟨h1, fun h3 => h2 (Or.inl h3), fun h3 => h2 (Or.inr h3)⟩
      · exact Or.inr h1
    · rintro (⟨h1, h2, h3⟩ | h1)
      · exact Or.inl ⟨h1, fun h4 => h4.elim h2 h3⟩
      · refine Or.inr ⟨h1, ?_⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxv
        · exact Ne.symm hxv
  refine ⟨H, fun a b ha hb hab => (hadj a b).2 (Or.inl ⟨hab, fun h1 => hb h1.2, fun h1 => ha h1.1⟩),
    fun z => ?_⟩
  by_cases hzw : z = w
  · subst hzw
    have e : H.neighborFinset z = (G.neighborFinset z).erase x := by
      ext b
      rw [mem_neighborFinset, hadj, mem_erase, mem_neighborFinset]
      grind
    have c := card_erase_add_one ((G.mem_neighborFinset z x).2 hx)
    rw [← e, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at c
    rw [ite_eq_right (Ne.symm hvw), ite_eq_left rfl]
    omega
  by_cases hzv : z = v
  · subst hzv
    have e : H.neighborFinset z = insert x (G.neighborFinset z) := by
      ext b
      rw [mem_neighborFinset, hadj, mem_insert, mem_neighborFinset]
      grind
    have c := card_insert_of_notMem (mt (G.mem_neighborFinset z x).1 hvx)
    rw [← e, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at c
    rw [ite_eq_right hvw, ite_eq_left rfl]
    omega
  rw [ite_eq_right hzw, ite_eq_right hzv]
  by_cases hzx : z = x
  · subst hzx
    have e : H.neighborFinset z = insert v ((G.neighborFinset z).erase w) := by
      ext b
      rw [mem_neighborFinset, hadj, mem_insert, mem_erase, mem_neighborFinset]
      grind
    have c := card_erase_add_one ((G.mem_neighborFinset z w).2 hx.symm)
    have c2 : v ∉ (G.neighborFinset z).erase w := fun h1 =>
      hvx ((G.mem_neighborFinset z v).1 (mem_of_mem_erase h1)).symm
    have c3 := card_insert_of_notMem c2
    rw [← e, card_neighborFinset_eq_degree] at c3
    rw [card_neighborFinset_eq_degree] at c
    omega
  · have e : H.neighborFinset z = G.neighborFinset z := by
      ext b
      rw [mem_neighborFinset, hadj, mem_neighborFinset]
      grind
    rw [← card_neighborFinset_eq_degree, e, card_neighborFinset_eq_degree]
    omega

open Classical in
lemma balance (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    ∃ H : SimpleGraph (Fin n), (∀ x y, x ∉ W → y ∉ W → G.Adj x y → H.Adj x y) ∧
      (∀ x, x ∉ W → H.degree x = G.degree x) ∧ ∑ x, H.degree x = ∑ x, G.degree x ∧
      ∀ w ∈ W, ∀ v ∈ W, H.degree w ≤ H.degree v + 1 := by
  obtain ⟨H, ⟨h1, h2, h3⟩, hmin⟩ := Set.exists_min_image
    {H : SimpleGraph (Fin n) | (∀ x y, x ∉ W → y ∉ W → G.Adj x y → H.Adj x y) ∧
      (∀ x, x ∉ W → H.degree x = G.degree x) ∧ ∑ x, H.degree x = ∑ x, G.degree x}
    (fun H => ∑ x ∈ W, (H.degree x : ℤ) ^ 2) (Set.toFinite _)
    ⟨G, fun _ _ _ _ h => h, fun _ _ => rfl, rfl⟩
  refine ⟨H, h1, h2, h3, fun w hw v hv => ?_⟩
  by_contra hcon
  have hvw : v ≠ w := by
    rintro rfl
    omega
  obtain ⟨H', h4, h5⟩ := switch H (w := w) (v := v) (by omega)
  have key := hmin H' ⟨fun x y hx hy hxy => h4 x y (fun h => hx (h ▸ hw)) (fun h => hy (h ▸ hw))
    (h1 x y hx hy hxy), ?_, ?_⟩
  · have e : ∀ z, (H'.degree z : ℤ) ^ 2 = (H.degree z : ℤ) ^ 2 +
        (if z = v then 2 * (H.degree v : ℤ) + 1 else 0) +
        (if z = w then 1 - 2 * (H.degree w : ℤ) else 0) := by
      intro z
      rw [h5]
      by_cases hz : z = v
      · subst hz
        rw [ite_eq_left rfl, ite_eq_right hvw, ite_eq_left rfl, ite_eq_right hvw]
        ring
      · by_cases hz2 : z = w
        · subst hz2
          rw [ite_eq_right hz, ite_eq_left rfl, ite_eq_right hz, ite_eq_left rfl]
          ring
        · rw [ite_eq_right hz, ite_eq_right hz2, ite_eq_right hz, ite_eq_right hz2]
          ring
    simp only [e, sum_add_distrib, sum_ite_eq', ite_eq_left hv, ite_eq_left hw] at key
    omega
  · intro x hx
    have hxv : x ≠ v := by
      rintro rfl
      exact hx hv
    have hxw : x ≠ w := by
      rintro rfl
      exact hx hw
    have := h5 x
    rw [ite_eq_right hxv, ite_eq_right hxw] at this
    rw [← h2 x hx]
    omega
  · rw [← h3]
    zify
    simp [h5, sum_add_distrib, sum_sub_distrib]

lemma ge_of_balanced (W : Finset (Fin n)) (f : Fin n → ℕ) (t : ℕ)
    (hf : ∀ w ∈ W, ∀ v ∈ W, f w ≤ f v + 1) (h : #W * t ≤ ∑ x ∈ W, f x) :
    ∀ v ∈ W, t ≤ f v := by
  intro v hv
  by_contra hcon
  have : ∑ x ∈ W, f x < ∑ x ∈ W, t :=
    sum_lt_sum (fun w hw => by have := hf w hw v hv; omega) ⟨v, hv, by omega⟩
  rw [sum_const, smul_eq_mul] at this
  omega

open Classical in
lemma exists_between {A B : SimpleGraph (Fin n)} (hAB : A ≤ B) {h : ℕ}
    (hA : ∑ x, A.degree x ≤ 2 * h) (hB : 2 * h ≤ ∑ x, B.degree x) :
    ∃ H, A ≤ H ∧ H ≤ B ∧ ∑ x, H.degree x = 2 * h := by
  rw [sum_degrees_eq_twice_card_edges] at hA hB
  obtain ⟨E, h1, h2, h3⟩ := exists_subsuperset_card_eq (edgeFinset_subset_edgeFinset.2 hAB)
    (show #A.edgeFinset ≤ h by omega) (show h ≤ #B.edgeFinset by omega)
  have h4 : (E : Set (Sym2 (Fin n))) ⊆ B.edgeSet := by
    rw [← coe_edgeFinset]
    exact_mod_cast h2
  have h5 : (fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet = E := by
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.2 (Set.disjoint_left.2 fun e he hd =>
      B.not_isDiag_of_mem_edgeSet (h4 he) hd)
  refine ⟨fromEdgeSet E, ?_, ?_, ?_⟩
  · rw [← edgeSet_subset_edgeSet, h5, ← coe_edgeFinset]
    exact_mod_cast h1
  · rw [← edgeSet_subset_edgeSet, h5]
    exact h4
  · rw [sum_degrees_eq_twice_card_edges, ← h3]
    congr 2
    apply coe_injective
    rw [coe_edgeFinset, h5]

open Classical in
lemma top_degrees (B : SimpleGraph (Fin n)) (hB : B = ⊤) :
    ∑ x, B.degree x = 2 * n.choose 2 := by
  rw [sum_degrees_eq_twice_card_edges]
  congr 1
  subst hB
  convert card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  simp

lemma block_map (q D : ℕ) (hD : 1 ≤ D) :
    (univ.filter fun y : Fin n => (y : ℕ) / D = q).map Fin.valEmbedding =
      (Finset.Ico (q * D) ((q + 1) * D)).filter (· < n) := by
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Finset.mem_Ico, Fin.valEmbedding_apply]
  have key : y / D = q ↔ q * D ≤ y ∧ y < (q + 1) * D := by
    constructor
    · rintro rfl
      exact ⟨Nat.div_mul_le_self y D, (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_succ_self _)⟩
    · rintro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 h2
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨key.1 hx, x.2⟩
  · rintro ⟨hy, hyn⟩
    exact ⟨⟨y, hyn⟩, key.2 hy, rfl⟩

lemma block_le (q D : ℕ) (hD : 1 ≤ D) : #(univ.filter fun y : Fin n => (y : ℕ) / D = q) ≤ D := by
  rw [← card_map Fin.valEmbedding, block_map q D hD]
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ico, Nat.succ_mul]
  omega

lemma block_eq (q D : ℕ) (hD : 1 ≤ D) (h : (q + 1) * D ≤ n) :
    #(univ.filter fun y : Fin n => (y : ℕ) / D = q) = D := by
  rw [← card_map Fin.valEmbedding, block_map q D hD, filter_true_of_mem, Nat.card_Ico,
    Nat.succ_mul]
  · omega
  · intro y hy
    rw [Finset.mem_Ico] at hy
    omega

def lo (n D s : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x : ℕ) / D = y / D ∧ ((x : ℕ) < s ∨ (y : ℕ) < s)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def hi (n D s : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x : ℕ) / D = y / D ∧ ((x : ℕ) < s ∨ (y : ℕ) < s) ∨
    s ≤ (x : ℕ) ∧ s ≤ (y : ℕ))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
lemma degree_block {D s j : ℕ} (hD : 1 ≤ D) (hs : s ≤ D * j) (hj : D * j ≤ n)
    {H : SimpleGraph (Fin n)} (h1 : lo n D s ≤ H) (h2 : H ≤ hi n D s) {x : Fin n}
    (hx : (x : ℕ) < s) : H.degree x + 1 = D := by
  have e : H.neighborFinset x = (univ.filter fun y : Fin n => (y : ℕ) / D = x / D).erase x := by
    ext y
    rw [mem_neighborFinset, mem_erase, mem_filter]
    constructor
    · intro h
      have h3 := h2 h
      refine ⟨h3.1.symm, mem_univ _, ?_⟩
      rcases h3.2 with h4 | h4
      · exact h4.1.symm
      · omega
    · intro h
      exact h1 ⟨h.1.symm, h.2.2.symm, Or.inl hx⟩
  have hq : (x : ℕ) / D < j := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    rw [mul_comm]
    omega)
  have h3 : ((x : ℕ) / D + 1) * D ≤ n := by
    refine (Nat.mul_le_mul_right D hq).trans ?_
    rw [mul_comm]
    exact hj
  have c := card_erase_add_one (s := univ.filter fun y : Fin n => (y : ℕ) / D = x / D) (a := x)
    (by simp)
  rw [← e, card_neighborFinset_eq_degree, block_eq _ D hD h3] at c
  exact c

open Classical in
lemma degree_lo {D : ℕ} (s : ℕ) (hD : 1 ≤ D) (x : Fin n) :
    (lo n D s).degree x ≤ D := by
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card fun y hy => ?_).trans (block_le (n := n) ((x : ℕ) / D) D hD)
  rw [mem_neighborFinset] at hy
  exact mem_filter.2 ⟨mem_univ _, hy.2.1.symm⟩

open Classical in
lemma degree_hi {D s : ℕ} (hsn : D + 1 + s ≤ n) {x : Fin n} (hx : s ≤ (x : ℕ)) :
    D ≤ (hi n D s).degree x := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun y => (y : ℕ) < s)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin, min_eq_right (by omega)] at h1
  have h2 := card_erase_add_one (s := univ.filter fun y : Fin n => ¬ (y : ℕ) < s) (a := x)
    (by simpa using hx)
  have h3 : (univ.filter fun y : Fin n => ¬ (y : ℕ) < s).erase x ⊆
      (hi n D s).neighborFinset x := by
    intro y hy
    rw [mem_erase, mem_filter] at hy
    rw [mem_neighborFinset]
    exact ⟨hy.1.symm, Or.inr ⟨hx, not_lt.1 hy.2.2⟩⟩
  have h4 := card_le_card h3
  rw [card_neighborFinset_eq_degree] at h4
  omega

lemma sum_target {D s : ℕ} (hD : 1 ≤ D) (hsn : s ≤ n) :
    ∑ x : Fin n, (if (x : ℕ) < s then D - 1 else D) + s = n * D := by
  have h1 : ∑ x : Fin n, (if (x : ℕ) < s then 1 else 0) = s := by
    rw [← card_filter, Fin.card_filter_val_lt, min_eq_right hsn]
  have h2 : ∑ x : Fin n, ((if (x : ℕ) < s then D - 1 else D) + if (x : ℕ) < s then 1 else 0) =
      n * D := by
    rw [sum_congr rfl fun x _ => show _ = D by split_ifs <;> omega]
    simp
  rw [sum_add_distrib, h1] at h2
  exact h2

open Classical in
lemma exists_blocks {D s j h : ℕ} (hD : 1 ≤ D) (hs : s ≤ D * j) (hj : D * j ≤ n)
    (hsn : D + 1 + s ≤ n) (hh : 2 * h + s = n * D) :
    ∃ H : SimpleGraph (Fin n), ∑ x, H.degree x = 2 * h ∧
      (∀ x y : Fin n, x ≠ y → (x : ℕ) < s → (y : ℕ) < s → (x : ℕ) / D = y / D → H.Adj x y) ∧
      ∀ x : Fin n, (if (x : ℕ) < s then D - 1 else D) ≤ H.degree x := by
  have hlh : lo n D s ≤ hi n D s := fun x y h => ⟨h.1, Or.inl h.2⟩
  have ht := sum_target (n := n) hD (show s ≤ n by omega)
  obtain ⟨H₀, h1, h2, h3⟩ := exists_between hlh (h := h)
    (by
      refine (sum_le_sum (g := fun x : Fin n => if (x : ℕ) < s then D - 1 else D)
        fun x _ => ?_).trans (by omega)
      split_ifs with hx
      · have := degree_block hD hs hj le_rfl hlh hx
        omega
      · exact degree_lo s hD x)
    (by
      refine le_trans (by omega) (sum_le_sum
        (f := fun x : Fin n => if (x : ℕ) < s then D - 1 else D) fun x _ => ?_)
      split_ifs with hx
      · have := degree_block hD hs hj hlh le_rfl hx
        omega
      · exact degree_hi hsn (not_lt.1 hx))
  obtain ⟨H, h4, h5, h6, h7⟩ := balance H₀ (univ.filter fun x : Fin n => ¬ (x : ℕ) < s)
  have hS : ∀ x : Fin n, (x : ℕ) < s → H.degree x = D - 1 := by
    intro x hx
    rw [h5 x (by simpa using hx)]
    have := degree_block hD hs hj h1 h2 hx
    omega
  refine ⟨H, h6.trans h3, ?_, ?_⟩
  · intro x y hxy hx hy hq
    exact h4 x y (by simpa using hx) (by simpa using hy) (h1 ⟨hxy, hq, Or.inl hx⟩)
  · have hsum : #(univ.filter fun x : Fin n => ¬ (x : ℕ) < s) * D ≤
        ∑ x ∈ univ.filter (fun x : Fin n => ¬ (x : ℕ) < s), H.degree x := by
      have e1 := sum_filter_add_sum_filter_not univ (fun x : Fin n => (x : ℕ) < s)
        (fun x => H.degree x)
      have e2 := sum_filter_add_sum_filter_not univ (fun x : Fin n => (x : ℕ) < s)
        (fun x : Fin n => if (x : ℕ) < s then D - 1 else D)
      have e3 : ∑ x ∈ univ.filter (fun x : Fin n => (x : ℕ) < s), H.degree x =
          ∑ x ∈ univ.filter (fun x : Fin n => (x : ℕ) < s),
            (if (x : ℕ) < s then D - 1 else D) :=
        sum_congr rfl fun x hx => by
          rw [ite_eq_left (mem_filter.1 hx).2]
          exact hS x (mem_filter.1 hx).2
      have e4 : ∑ x ∈ univ.filter (fun x : Fin n => ¬ (x : ℕ) < s),
          (if (x : ℕ) < s then D - 1 else D) = #(univ.filter fun x : Fin n => ¬ (x : ℕ) < s) * D := by
        rw [sum_congr rfl fun x hx => ite_eq_right (mem_filter.1 hx).2, sum_const, smul_eq_mul]
      rw [h6, h3] at e1
      omega
    have hge := ge_of_balanced _ _ D h7 hsum
    intro x
    split_ifs with hx
    · exact (hS x hx).ge
    · exact hge x (by simpa using hx)

lemma room {r u c D s j : ℕ} (hc : 1 ≤ c) (hD : 1 ≤ D) (hn : n = r * c + u) (hu : u < r)
    (hs : s < n) (hj : s ≤ D * j) (hjr : j < r)
    (hT : n * (D + 1) + r * c * (c + 1) ≤ (2 * c + 1) * n + s) :
    D + 1 + s ≤ n ∧ D * j ≤ n := by
  have hDc : D < c + 1 := by
    by_contra hcon
    have h1 : c + 1 ≤ D := by omega
    zify at *
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ n by omega) (sub_nonneg.2 h1),
      mul_pos (show (0 : ℤ) < c by omega) (sub_pos.2 hu)]
  have h2 : D * j + D ≤ D * r := by
    have := Nat.mul_le_mul_left D hjr
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    exact this
  have h3 : D * r ≤ r * c := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left r (by omega)
  refine ⟨?_, by omega⟩
  rcases Nat.lt_or_ge D c with h | h
  · have h4 : r * (D + 1) ≤ r * c := Nat.mul_le_mul_left r h
    have h5 : r * (D + 1) = D * r + r := by ring
    omega
  · have hDe : D = c := by omega
    subst hDe
    have h4 : D * r ≤ D * (u + j) := by
      rw [hn] at hT
      nlinarith
    have h5 : r ≤ u + j := Nat.le_of_mul_le_mul_left h4 hD
    have h6 : r * D = D * r := mul_comm _ _
    omega

open Classical in
lemma upper {r m k s D : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm : #(turanGraph n r).edgeFinset ≤ m) (hm' : m < n.choose 2)
    (hks : 2 * m = n * k + s) (hs : s < n) (hD : 1 ≤ D) (hn : n = k + D + 1) :
    ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ S, G.IsNClique r S → ∑ x ∈ S, G.degree x ≤ r * k + min r ⌈(s : ℚ) / D⌉₊ := by
  obtain ⟨h, hh⟩ : ∃ h, m + h = n.choose 2 := ⟨n.choose 2 - m, by omega⟩
  have hc := two_choose n
  have hnn : n * n = n * k + n * D + n := by
    nth_rw 2 [hn]
    ring
  have h2h : 2 * h + s = n * D := by
    rw [sq] at hc
    omega
  have hdeg : ∀ (H G : SimpleGraph (Fin n)), Hᶜ = G → ∀ x : Fin n,
      G.degree x + H.degree x = k + D := by
    rintro H _ rfl x
    have h2 := H.degree_lt_card_verts x
    rw [Fintype.card_fin] at h2
    rw [degree_compl, Fintype.card_fin]
    omega
  have hedge : ∀ H G : SimpleGraph (Fin n), Hᶜ = G → ∑ x, H.degree x = 2 * h →
      #G.edgeFinset = m := by
    intro H G hG hH
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ x, (G.degree x + H.degree x) = n * (k + D) := by
      rw [sum_congr rfl fun x _ => hdeg H G hG x]
      simp
    rw [sum_add_distrib, h1, hH, Nat.mul_add] at h2
    omega
  rcases le_or_gt r ⌈(s : ℚ) / D⌉₊ with hj | hj
  · obtain ⟨H₀, -, -, h0⟩ := exists_between (n := n) (A := ⊥) (B := ⊤) bot_le (h := h) (by simp) (by
      rw [top_degrees _ rfl]
      omega)
    obtain ⟨H, -, -, h1, h2⟩ := balance H₀ univ
    have hge := ge_of_balanced univ (fun x => H.degree x) (D - 1) h2 (by
      rw [h1, h0, card_univ, Fintype.card_fin, Nat.mul_sub, Nat.mul_one]
      omega)
    obtain ⟨G, hG⟩ : ∃ G, Hᶜ = G := ⟨_, rfl⟩
    refine ⟨G, hedge H G hG (h1.trans h0), fun S hS => ?_⟩
    rw [min_eq_left hj]
    have := sum_le_card_nsmul S (fun x => G.degree x) (k + 1) fun x _ => by
      have h3 := hdeg H G hG x
      have h4 := hge x (mem_univ x)
      omega
    rw [hS.card_eq, smul_eq_mul, Nat.mul_add, Nat.mul_one] at this
    exact this
  · have hd := Nat.div_add_mod n r
    have ht := turan_count r (n % r) (n / r) (Nat.mod_lt _ hr)
    rw [hd] at ht
    have hj' := (ceil_iff s D _ hD).1 le_rfl
    obtain ⟨hsn, hjn⟩ := room (Nat.div_pos hrn hr) hD hd.symm (Nat.mod_lt _ hr) hs hj' hj (by
      rw [Nat.mul_add, Nat.mul_one]
      rw [sq] at ht
      omega)
    obtain ⟨H, h1, h2, h3⟩ := exists_blocks hD hj' hjn hsn h2h
    obtain ⟨G, hG⟩ : ∃ G, Hᶜ = G := ⟨_, rfl⟩
    refine ⟨G, hedge H G hG h1, fun S hS => ?_⟩
    rw [min_eq_right hj.le]
    have hle : ∑ x ∈ S, G.degree x ≤ ∑ x ∈ S, (k + if (x : ℕ) < s then 1 else 0) := by
      refine sum_le_sum fun x _ => ?_
      have h4 := hdeg H G hG x
      have h5 := h3 x
      split_ifs at h5 ⊢ <;> omega
    refine hle.trans ?_
    rw [sum_add_distrib, sum_const, hS.card_eq, smul_eq_mul, ← card_filter]
    refine Nat.add_le_add_left ?_ _
    rw [← card_range ⌈(s : ℚ) / D⌉₊]
    refine card_le_card_of_injOn (fun x => (x : ℕ) / D) ?_ ?_
    · intro x hx
      have hx' := (mem_filter.1 (mem_coe.1 hx)).2
      rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul (by omega), mul_comm]
      omega
    · intro x hx y hy hxy
      have hx' := mem_filter.1 (mem_coe.1 hx)
      have hy' := mem_filter.1 (mem_coe.1 hy)
      by_contra hne
      have hadj := hS.isClique hx'.1 hy'.1 hne
      rw [← hG, compl_adj] at hadj
      exact hadj.2 (h2 x y hne hx'.2 hy'.2 hxy)

theorem minCliqueDegreeSum_eq (r n m k s : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hm : #(turanGraph n r).edgeFinset ≤ m) (hm' : m < n.choose 2)
    (hks : 2 * m = n * k + s) (hs : s < n) :
    minCliqueDegreeSum r n m = r * k + min r ⌈(s : ℚ) / ((n : ℚ) - 1 - k)⌉₊ := by
  classical
  have hk : k + 1 < n := by
    have hc := two_choose n
    by_contra hcon
    have h1 : n * n ≤ n * (k + 1) := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [sq] at hc
    omega
  obtain ⟨D, hD⟩ : ∃ D, n = k + D + 1 := ⟨n - k - 1, by omega⟩
  have hD1 : 1 ≤ D := by omega
  have hcast : (n : ℚ) - 1 - k = D := by
    rw [hD]
    push_cast
    ring
  rw [hcast]
  obtain ⟨G, hG, hup⟩ := upper hr hrn hm hm' hks hs hD1 hD
  unfold minCliqueDegreeSum
  apply le_antisymm
  · refine (Nat.sInf_le (m := cliqueDegreeSum G r) ?_).trans (Finset.sup_le fun S hS => ?_)
    · refine ⟨G, ?_, rfl⟩
      convert hG
    · convert hup S ((mem_cliqueFinset_iff).1 hS)
  · refine le_csInf ?_ ?_
    · refine ⟨_, G, ?_, rfl⟩
      convert hG
    · rintro d ⟨G', hG', rfl⟩
      obtain ⟨S, hS, h⟩ := lower G' hr hrn hm (by convert hG') hks hD1 hD
      refine h.trans ?_
      unfold cliqueDegreeSum
      convert Finset.le_sup (f := fun R => ∑ u ∈ R, G'.degree u) ((mem_cliqueFinset_iff).2 hS)

end Erdos904.ExactValue
