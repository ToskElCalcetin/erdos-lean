import Mathlib

open Finset

namespace Erdos161.AlmostMonochromatic

lemma block_step {W K : Type*} [DecidableEq W] [Fintype K] [DecidableEq K] [Nonempty K]
    (φ : W → W → W → K) (m X : ℕ) (U D : Finset W)
    (hD : m * Fintype.card K ^ #U +
      (m * Fintype.card K ^ #U) ^ m * Fintype.card K ^ #U * X ≤ #D) :
    ∃ A E : Finset W, ∃ f : W → K, A ⊆ D ∧ E ⊆ D ∧ Disjoint A E ∧ #A = m ∧ X ≤ #E ∧
      ∀ x ∈ U, ∀ y ∈ A, ∀ z ∈ E, φ x y z = f x := by
  classical
  have hP : 0 < Fintype.card K ^ #U := pow_pos Fintype.card_pos _
  obtain ⟨Q, hQD, hQ⟩ := exists_subset_card_eq (le_trans (Nat.le_add_right _ _) hD)
  have h1 : ∀ z ∈ D \ Q, ∃ p : Finset W × (U → K),
      p ∈ Q.powersetCard m ×ˢ (univ : Finset (U → K)) ∧
        ∀ x : U, ∀ y ∈ p.1, φ x y z = p.2 x := by
    intro z _
    obtain ⟨g, -, hg⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Q)
      (t := (univ : Finset (U → K))) (f := fun y x => φ x y z) (n := m)
      (fun _ _ => mem_univ _) univ_nonempty (by
        rw [hQ, card_univ, Fintype.card_fun, Fintype.card_coe, mul_comm])
    obtain ⟨A, hA, hAm⟩ := exists_subset_card_eq hg
    refine ⟨(A, g), ?_, ?_⟩
    · simp only [mem_product, mem_powersetCard, mem_univ, and_true]
      exact ⟨hA.trans (filter_subset _ _), hAm⟩
    · intro x y hy
      exact congrFun (mem_filter.1 (hA hy)).2 x
  choose! p hp hφ using h1
  have hmQ : m ≤ #Q := by rw [hQ]; exact Nat.le_mul_of_pos_right _ hP
  obtain ⟨q, hq, hqX⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := D \ Q)
    (t := Q.powersetCard m ×ˢ (univ : Finset (U → K))) (f := p) (n := X) hp
    ((powersetCard_nonempty.2 hmQ).product univ_nonempty) (by
      rw [card_product, card_powersetCard, card_univ, Fintype.card_fun, Fintype.card_coe,
        card_sdiff_of_subset hQD, hQ]
      have := Nat.choose_le_pow (m * Fintype.card K ^ #U) m
      have h2 : (m * Fintype.card K ^ #U).choose m * Fintype.card K ^ #U * X ≤
          (m * Fintype.card K ^ #U) ^ m * Fintype.card K ^ #U * X := by gcongr
      omega)
  simp only [mem_product, mem_powersetCard, mem_univ, and_true] at hq
  refine ⟨q.1, (D \ Q).filter (fun z => p z = q),
    fun x => if h : x ∈ U then q.2 ⟨x, h⟩ else Classical.arbitrary K,
    hq.1.trans hQD, (filter_subset _ _).trans sdiff_subset, ?_, hq.2, hqX, ?_⟩
  · refine disjoint_left.2 fun a ha hb => ?_
    exact (mem_sdiff.1 (mem_filter.1 hb).1).2 (hq.1 ha)
  · intro x hx y hy z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    have := hφ z hz1 ⟨x, hx⟩ y (by rw [hz2]; exact hy)
    simp only [hx, dite_eq_left, this, hz2]

lemma exponent_step (l m s v X : ℕ) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hX : X = l ^ (s ^ 2 * m ^ 2 + s * (v + m) * (m + 1))) :
    m * l ^ v + (m * l ^ v) ^ m * l ^ v * X ≤
      l ^ ((s + 1) ^ 2 * m ^ 2 + (s + 1) * v * (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : k + 1 ≤ l ^ k := le_trans (Nat.lt_two_pow_self (n := k)) (Nat.pow_le_pow_left hl k)
  have h2 : (k + 1) * l ^ v ≤ l ^ (k + v) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ h1
  set a := (k + v) * (k + 1) + v + (s ^ 2 * (k + 1) ^ 2 + s * (v + (k + 1)) * (k + 1 + 1))
    with ha
  have h3 : ((k + 1) * l ^ v) ^ (k + 1) * l ^ v * X ≤ l ^ a := calc
    _ ≤ (l ^ (k + v)) ^ (k + 1) * l ^ v * X := by gcongr
    _ = l ^ a := by rw [hX, ha, ← pow_mul, ← pow_add, ← pow_add]
  have h4 : (k + 1) * l ^ v ≤ l ^ a := by
    refine h2.trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [ha]
    nlinarith [Nat.zero_le (k * v + k * k + v),
      Nat.zero_le (s ^ 2 * (k + 1) ^ 2 + s * (v + (k + 1)) * (k + 1 + 1))]
  calc _ ≤ l ^ a + l ^ a := Nat.add_le_add h4 h3
    _ = 2 * l ^ a := by ring
    _ ≤ l * l ^ a := Nat.mul_le_mul_right _ hl
    _ = l ^ (a + 1) := by ring
    _ ≤ _ := by
      refine Nat.pow_le_pow_right (by omega) ?_
      rw [ha]
      nlinarith [Nat.zero_le (s * k * k), Nat.zero_le (s * k), Nat.zero_le k]

lemma exists_blocks {W K : Type*} [DecidableEq W] [Fintype K] [DecidableEq K]
    (hK : 2 ≤ Fintype.card K) (φ : W → W → W → K) (m : ℕ) (hm : 1 ≤ m) (s : ℕ) :
    ∀ U D : Finset W,
      Fintype.card K ^ (s ^ 2 * m ^ 2 + s * #U * (m + 1)) ≤ #D →
      ∃ A : ℕ → Finset W, ∃ f : ℕ → W → K, (∀ i < s, A i ⊆ D ∧ #(A i) = m) ∧
        (∀ j < s, ∀ i < j, Disjoint (A i) (A j)) ∧
        ∀ k < s, ∀ j < k, ∀ y ∈ A j, ∀ z ∈ A k,
          (∀ x ∈ U, φ x y z = f j x) ∧ ∀ i < j, ∀ x ∈ A i, φ x y z = f j x := by
  have : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  induction s with
  | zero =>
    intro U D _
    exact ⟨fun _ => ∅, fun _ _ => Classical.arbitrary K, by simp, by simp, by simp⟩
  | succ s ih =>
    intro U D hD
    obtain ⟨A₀, E, f₀, hA, hE, hAE, hAm, hEX, hf⟩ := block_step φ m _ U D
      ((exponent_step (Fintype.card K) m s #U _ hK hm rfl).trans hD)
    obtain ⟨A, f, h1, h2, h3⟩ := ih (U ∪ A₀) E (by
      refine le_trans (Nat.pow_le_pow_right (by omega) ?_) hEX
      have := card_union_le U A₀
      rw [hAm] at this
      gcongr)
    refine ⟨fun i => Nat.casesOn i A₀ A, fun i => Nat.casesOn i f₀ f, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact ⟨hA, hAm⟩
      · exact ⟨(h1 i (by omega)).1.trans hE, (h1 i (by omega)).2⟩
    · rintro (_ | j) hj (_ | i) hi
      · omega
      · omega
      · exact hAE.mono_right (h1 j (by omega)).1
      · exact h2 j (by omega) i (by omega)
    · rintro (_ | k) hk (_ | j) hj y hy z hz
      · omega
      · omega
      · refine ⟨fun x hx => hf x hx y hy z ((h1 k (by omega)).1 hz), fun i hi => by omega⟩
      · obtain ⟨h4, h5⟩ := h3 k (by omega) j (by omega) y hy z hz
        refine ⟨fun x hx => h4 x (mem_union_left _ hx), ?_⟩
        rintro (_ | i) hi x hx
        · exact h4 x (mem_union_right _ hx)
        · exact h5 i (by omega) x hx

lemma exists_chain {W K : Type*} [DecidableEq W] [Fintype K] [DecidableEq K]
    (hK : 2 ≤ Fintype.card K) (f : ℕ → W → K) (n k : ℕ) :
    ∀ (I : Finset ℕ) (A : ℕ → Finset W), Fintype.card K ^ k ≤ #I →
      (∀ i ∈ I, n * Fintype.card K ^ k ≤ #(A i)) →
      ∃ J ⊆ I, ∃ B : ℕ → Finset W, ∃ g : ℕ → K, #J = k + 1 ∧
        (∀ i ∈ J, B i ⊆ A i ∧ n ≤ #(B i)) ∧
        ∀ j ∈ J, ∀ i ∈ J, i < j → ∀ x ∈ B i, f j x = g j := by
  have : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  induction k with
  | zero =>
    intro I A hI hA
    obtain ⟨i, hi⟩ : I.Nonempty := card_pos.1 (by simpa using hI)
    refine ⟨{i}, by simpa using hi, A, fun _ => Classical.arbitrary K, by simp, ?_, ?_⟩
    · intro j hj
      rw [mem_singleton.1 hj]
      exact ⟨Subset.rfl, by simpa using hA i hi⟩
    · intro j hj i' hi' hlt
      rw [mem_singleton.1 hj, mem_singleton.1 hi'] at hlt
      omega
  | succ k ih =>
    intro I A hI hA
    have hl : 0 < Fintype.card K ^ k := pow_pos (by omega) _
    have hne : I.Nonempty := card_pos.1 (lt_of_lt_of_le (pow_pos (by omega) _) hI)
    set v := I.max' hne with hv
    have hvI : v ∈ I := I.max'_mem hne
    have h1 : ∀ i ∈ I.erase v, ∃ c : K, n * Fintype.card K ^ k ≤ #{x ∈ A i | f v x = c} := by
      intro i hi
      obtain ⟨c, -, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := A i)
        (t := (univ : Finset K)) (f := f v) (n := n * Fintype.card K ^ k)
        (fun _ _ => mem_univ _) univ_nonempty (by
          have := hA i (mem_of_mem_erase hi)
          rw [card_univ]
          calc _ = n * Fintype.card K ^ (k + 1) := by ring
            _ ≤ _ := this)
      exact ⟨c, hc⟩
    choose! c hc using h1
    obtain ⟨a, -, ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := I.erase v)
      (t := (univ : Finset K)) (f := c) (n := Fintype.card K ^ k - 1)
      (fun _ _ => mem_univ _) (by
        rw [card_univ, card_erase_of_mem hvI, Nat.mul_sub, mul_one]
        have : Fintype.card K * Fintype.card K ^ k ≤ #I := by rw [← pow_succ']; exact hI
        have := Nat.le_mul_of_pos_right (Fintype.card K) hl
        omega)
    obtain ⟨J, hJ, B, g, hJk, hB, hg⟩ := ih {i ∈ I.erase v | c i = a}
      (fun i => {x ∈ A i | f v x = c i}) (by omega) (fun i hi => hc i (mem_filter.1 hi).1)
    have hJ1 : ∀ i ∈ J, i ∈ I ∧ i < v ∧ c i = a := fun i hi => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (hJ hi)
      exact ⟨mem_of_mem_erase h1, lt_of_le_of_ne (I.le_max' i (mem_of_mem_erase h1))
        (ne_of_mem_erase h1), h2⟩
    have hvJ : v ∉ J := fun h => lt_irrefl _ (hJ1 v h).2.1
    refine ⟨insert v J, ?_, Function.update B v (A v), Function.update g v a, ?_, ?_, ?_⟩
    · exact insert_subset hvI fun i hi => (hJ1 i hi).1
    · rw [card_insert_of_notMem hvJ, hJk]
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨Subset.rfl, le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)) (hA _ hvI)⟩
      · rw [Function.update_of_ne (hJ1 i hi).2.1.ne]
        exact ⟨(hB i hi).1.trans (filter_subset _ _), (hB i hi).2⟩
    · intro j hj i hi hij x hx
      rcases mem_insert.1 hi with rfl | hi
      · rcases mem_insert.1 hj with rfl | hj
        · omega
        · exact absurd (hJ1 j hj).2.1 (by omega)
      · rw [Function.update_of_ne (hJ1 i hi).2.1.ne] at hx
        rcases mem_insert.1 hj with rfl | hj
        · rw [Function.update_self, ← (hJ1 i hi).2.2]
          exact (mem_filter.1 ((hB i hi).1 hx)).2
        · rw [Function.update_of_ne (hJ1 j hj).2.1.ne]
          exact hg j hj i hi hij x hx

theorem exists_transversal_blocks {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] (hK : 2 ≤ Fintype.card K) (h n : ℕ) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (χ : Finset V → K)
    (hV : Fintype.card K ^ (n ^ 2 * Fintype.card K ^ (4 * Fintype.card K * (h - 2) + 4)) ≤
      Fintype.card V) :
    ∃ c : K, ∃ B : Fin h → Finset V, (∀ i, #(B i) = n) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, χ {x, y, z} = c := by
  set l := Fintype.card K with hl
  set k := l * (h - 2) + 1 with hk
  have hlk : 0 < l ^ k := pow_pos (by omega) _
  obtain ⟨A, f, hA, hdisj, hφ⟩ := exists_blocks hK (fun x y z => χ {x, y, z}) (n * l ^ k)
    (Nat.mul_pos hn hlk) (l ^ k) ∅ univ (by
      rw [card_univ, card_empty]
      refine le_trans (le_of_eq ?_) hV
      rw [← hl]
      congr 1
      simp only [mul_zero, zero_mul, add_zero, hk]
      ring)
  obtain ⟨J, hJ, B, g, hJk, hB, hg⟩ := exists_chain hK f n k (range (l ^ k)) A
    (by rw [card_range]) (fun i hi => by rw [(hA i (mem_range.1 hi)).2])
  have hne : J.Nonempty := card_pos.1 (by omega)
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := J.erase (J.min' hne)) (t := (univ : Finset K)) (f := g) (n := h - 2)
    (fun _ _ => mem_univ _) (by
      rw [card_univ, card_erase_of_mem (J.min'_mem hne), hJk, ← hl]
      omega)
  obtain ⟨H, hH, hHh⟩ := exists_subset_card_eq
    (s := insert (J.min' hne) {j ∈ J.erase (J.min' hne) | g j = c}) (n := h) (by
      rw [card_insert_of_notMem (by simp)]
      omega)
  have hHJ : ∀ i ∈ H, i ∈ J := fun i hi => by
    rcases mem_insert.1 (hH hi) with rfl | hi
    · exact J.min'_mem hne
    · exact mem_of_mem_erase (mem_filter.1 hi).1
  have hHg : ∀ i ∈ H, ∀ j ∈ H, i < j → g j = c := fun i hi j hj hij => by
    rcases mem_insert.1 (hH hj) with rfl | hj
    · exact absurd (J.min'_le i (hHJ i hi)) (by omega)
    · exact (mem_filter.1 hj).2
  have hBn : ∀ i ∈ J, ∃ C ⊆ B i, #C = n := fun i hi => exists_subset_card_eq (hB i hi).2
  choose! C hC using hBn
  have hr : ∀ i ∈ J, i < l ^ k := fun i hi => mem_range.1 (hJ hi)
  have key : ∀ i ∈ H, ∀ j ∈ H, ∀ m ∈ H, i < j → j < m → ∀ x ∈ C i, ∀ y ∈ C j, ∀ z ∈ C m,
      χ {x, y, z} = c := by
    intro i hi j hj m hm hij hjm x hx y hy z hz
    have hx' := (hC i (hHJ i hi)).1 hx
    rw [(hφ m (hr m (hHJ m hm)) j hjm y ((hB j (hHJ j hj)).1 ((hC j (hHJ j hj)).1 hy)) z
      ((hB m (hHJ m hm)).1 ((hC m (hHJ m hm)).1 hz))).2 i hij x ((hB i (hHJ i hi)).1 hx'),
      hg j (hHJ j hj) i (hHJ i hi) hij x hx', hHg i hi j hj hij]
  have hm := fun i => hHJ _ (H.orderEmbOfFin_mem hHh i)
  refine ⟨c, fun i => C (H.orderEmbOfFin hHh i), fun i => (hC _ (hm i)).2, fun i j hij => ?_, ?_⟩
  · have hlt : ∀ i j : Fin h, i < j →
        Disjoint (C (H.orderEmbOfFin hHh i)) (C (H.orderEmbOfFin hHh j)) := fun i j hij =>
      (hdisj _ (hr _ (hm j)) _ ((H.orderEmbOfFin hHh).lt_iff_lt.2 hij)).mono
        ((hC _ (hm i)).1.trans (hB _ (hm i)).1) ((hC _ (hm j)).1.trans (hB _ (hm j)).1)
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hlt i j h1
    · exact (hlt j i h1).symm
  · intro i j m hij hjm him x hx y hy z hz
    have key' : ∀ i j m : Fin h, i < j → j < m → ∀ x ∈ C (H.orderEmbOfFin hHh i),
        ∀ y ∈ C (H.orderEmbOfFin hHh j), ∀ z ∈ C (H.orderEmbOfFin hHh m), χ {x, y, z} = c :=
      fun i j m h1 h2 => key _ (orderEmbOfFin_mem _ _ _) _ (orderEmbOfFin_mem _ _ _) _
        (orderEmbOfFin_mem _ _ _) ((H.orderEmbOfFin hHh).lt_iff_lt.2 h1)
        ((H.orderEmbOfFin hHh).lt_iff_lt.2 h2)
    rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjm with h2 | h2 <;>
      rcases lt_or_gt_of_ne him with h3 | h3
    · exact key' i j m h1 h2 x hx y hy z hz
    · omega
    · rw [pair_comm y z]; exact key' i m j h3 h2 x hx z hz y hy
    · rw [pair_comm y z, insert_comm]; exact key' m i j h3 h1 z hz x hx y hy
    · rw [insert_comm]; exact key' j i m h1 h3 y hy x hx z hz
    · rw [insert_comm, pair_comm x z]; exact key' j m i h2 h3 y hy z hz x hx
    · omega
    · rw [insert_comm, pair_comm x z, insert_comm]; exact key' m j i h2 h1 z hz y hy x hx

lemma card_not_transversal {W ι : Type*} [DecidableEq W] [Fintype ι] (B : ι → Finset W) (n : ℕ)
    (hB : ∀ i, #(B i) = n) (S : Finset W) (T : Finset (Finset W))
    (hT : ∀ e ∈ T, e ⊆ S ∧ #e = 3 ∧ ∃ i, 1 < #(e ∩ B i)) (hBS : ∀ i, B i ⊆ S) :
    #T ≤ Fintype.card ι * (n.choose 2 * (#S - 2)) := by
  classical
  have h1 : T ⊆ univ.biUnion fun i => ((B i).powersetCard 2).biUnion fun p =>
      (S \ p).image fun z => insert z p := by
    intro e he
    obtain ⟨heS, he3, i, hi⟩ := hT e he
    obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hi)
    have hpe : p ⊆ e := hp.trans inter_subset_left
    obtain ⟨z, hz⟩ := card_eq_one.1 (show #(e \ p) = 1 by
      rw [card_sdiff_of_subset hpe, he3, hp2])
    have hz' : z ∈ e \ p := by rw [hz]; exact mem_singleton_self z
    simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard, mem_image, mem_sdiff]
    refine ⟨i, p, ⟨hp.trans inter_subset_right, hp2⟩, z,
      ⟨heS (mem_sdiff.1 hz').1, (mem_sdiff.1 hz').2⟩, ?_⟩
    rw [insert_eq, ← hz, sdiff_union_of_subset hpe]
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun i _ => ?_).trans_eq
    (by rw [card_univ]))
  refine (card_biUnion_le_card_mul _ _ (#S - 2) fun p hp => ?_).trans_eq
    (by rw [card_powersetCard, hB])
  rw [mem_powersetCard] at hp
  exact card_image_le.trans_eq (by rw [card_sdiff_of_subset (hp.1.trans (hBS i)), hp.2])

lemma choose_bound (h n : ℕ) (hh : 2 ≤ h) (hn : 1 ≤ n) (h3 : 3 ≤ h * n) :
    h * (h * (n.choose 2 * (h * n - 2))) < 3 * (h * n).choose 3 := by
  have e1 := Nat.choose_succ_right_eq (h * n) 2
  have e2 := Nat.choose_succ_right_eq (h * n) 1
  have e3 := Nat.choose_succ_right_eq n 1
  simp only [Nat.choose_one_right, Nat.reduceAdd] at e1 e2 e3
  have key : h * (h * n.choose 2) < (h * n).choose 2 := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, h * (a + 1) = b + 1 := ⟨h * (a + 1) - 1, by omega⟩
    rw [hb] at e2 ⊢
    simp only [Nat.add_sub_cancel] at e2 e3
    have : h * a < b := by nlinarith
    have : (h * (h * (a + 1).choose 2)) * 2 < (b + 1).choose 2 * 2 := by
      calc (h * (h * (a + 1).choose 2)) * 2 = h * h * ((a + 1).choose 2 * 2) := by ring
        _ = (h * (a + 1)) * (h * a) := by rw [e3]; ring
        _ = (b + 1) * (h * a) := by rw [hb]
        _ < (b + 1) * b := by gcongr
        _ = _ := e2.symm
    omega
  calc _ = h * (h * n.choose 2) * (h * n - 2) := by ring
    _ < (h * n).choose 2 * (h * n - 2) := Nat.mul_lt_mul_of_pos_right key (by omega)
    _ = _ := by rw [← e1]; ring

lemma exists_dense_union {V K : Type*} [DecidableEq V] [DecidableEq K] (χ : Finset V → K) (c : K)
    (h n : ℕ) (hh : 2 ≤ h) (hn : 1 ≤ n) (B : Fin h → Finset V) (hB : ∀ i, #(B i) = n)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, χ {x, y, z} = c)
    (ε : ℝ) (hε : 3 / (h : ℝ) ≤ ε) :
    ∃ S : Finset V, #S = h * n ∧
      (3 ≤ #S → (1 - ε) * (#S).choose 3 < #{e ∈ S.powersetCard 3 | χ e = c}) := by
  have hS : #(univ.biUnion B) = h * n := by
    rw [card_biUnion fun i _ j _ hij => hd i j hij]
    simp [hB]
  refine ⟨univ.biUnion B, hS, fun h3 => ?_⟩
  have h1 := card_not_transversal B n hB (univ.biUnion B)
    {e ∈ (univ.biUnion B).powersetCard 3 | χ e ≠ c} (by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      obtain ⟨he3, he4⟩ := mem_powersetCard.1 he1
      refine ⟨he3, he4, ?_⟩
      by_contra! hcon
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 he4
      have hu : ∀ a ∈ ({x, y, z} : Finset V), ∃ i, a ∈ B i := fun a ha => by
        simpa using he3 ha
      obtain ⟨i, hi⟩ := hu x (by simp)
      obtain ⟨j, hj⟩ := hu y (by simp)
      obtain ⟨k, hk⟩ := hu z (by simp)
      have hne : ∀ a ∈ ({x, y, z} : Finset V), ∀ b ∈ ({x, y, z} : Finset V), a ≠ b →
          ∀ i j, a ∈ B i → b ∈ B j → i ≠ j := by
        rintro a ha b hb hab i _ hai hbi rfl
        have := card_le_one.1 (hcon i) a (mem_inter.2 ⟨ha, hai⟩) b (mem_inter.2 ⟨hb, hbi⟩)
        exact hab this
      exact he2 (hc i j k (hne x (by simp) y (by simp) hxy i j hi hj)
        (hne y (by simp) z (by simp) hyz j k hj hk)
        (hne x (by simp) z (by simp) hxz i k hi hk) x hi y hj z hk))
    (fun i => subset_biUnion_of_mem B (mem_univ i))
  rw [Fintype.card_fin, hS] at h1
  have h2 := choose_bound h n hh hn (hS ▸ h3)
  have h4 := card_filter_add_card_filter_not (s := (univ.biUnion B).powersetCard 3)
    (fun e => χ e = c)
  rw [card_powersetCard] at h4
  rw [hS] at h4 ⊢
  have h5 : h * #{e ∈ (univ.biUnion B).powersetCard 3 | χ e ≠ c} < 3 * (h * n).choose 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left h h1) h2
  have h6 : (h : ℝ) * #{e ∈ (univ.biUnion B).powersetCard 3 | χ e ≠ c} <
      3 * (h * n).choose 3 := by exact_mod_cast h5
  have h7 : (#{e ∈ (univ.biUnion B).powersetCard 3 | χ e = c} : ℝ) +
      #{e ∈ (univ.biUnion B).powersetCard 3 | χ e ≠ c} = (h * n).choose 3 := by exact_mod_cast h4
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have h8 : (#{e ∈ (univ.biUnion B).powersetCard 3 | χ e ≠ c} : ℝ) < ε * (h * n).choose 3 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, lt_div_iff₀ hh0]
    linarith
  linarith

lemma constant_bound (l h N : ℕ) (hl : 2 ≤ l) (hh : 2 ≤ h) (ε : ℝ) (hε : 0 < ε)
    (hhε : (h : ℝ) < 3 / ε + 1) :
    (l : ℝ) ^ (-(6 * l / ε)) * √(Real.logb 2 N) ≤
      √(Real.logb l N) / (l : ℝ) ^ (2 * l * (h - 2) + 2) := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 : Real.logb 2 N = Real.logb 2 l * Real.logb l N :=
    (Real.mul_logb hl0.ne' hl1.ne' (by linarith)).symm
  have h2 : 0 ≤ Real.logb 2 (l : ℝ) := Real.logb_nonneg (by norm_num) hl1.le
  have h3 : √(Real.logb 2 (l : ℝ)) ≤ l := by
    refine Real.sqrt_le_iff.2 ⟨hl0.le, ?_⟩
    have h4 : Real.logb 2 (l : ℝ) ≤ l := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hl0, Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
    nlinarith
  have h5 : (l : ℝ) ^ (-(6 * l / ε)) * ((l : ℝ) ^ (2 * l * (h - 2) + 2) * l) ≤ 1 := by
    rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add hl0]
    refine Real.rpow_le_one_of_one_le_of_nonpos hl1.le ?_
    push_cast [Nat.cast_sub hh]
    have h6 : (2 * l : ℝ) * (h - 2) ≤ 2 * l * (3 / ε - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h7 : (2 * l : ℝ) * (3 / ε - 1) = 6 * l / ε - 2 * l := by field_simp; ring
    have h8 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  rw [h1, Real.sqrt_mul h2, le_div_iff₀ (by positivity)]
  calc (l : ℝ) ^ (-(6 * l / ε)) * (√(Real.logb 2 l) * √(Real.logb l N)) *
        (l : ℝ) ^ (2 * l * (h - 2) + 2)
      ≤ (l : ℝ) ^ (-(6 * l / ε)) * (l * √(Real.logb l N)) * (l : ℝ) ^ (2 * l * (h - 2) + 2) := by
        gcongr
    _ = (l : ℝ) ^ (-(6 * l / ε)) * ((l : ℝ) ^ (2 * l * (h - 2) + 2) * l) * √(Real.logb l N) := by
        ring
    _ ≤ 1 * √(Real.logb l N) := by gcongr
    _ = _ := one_mul _

lemma exists_strict {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (hK : 2 ≤ Fintype.card K) (χ : Finset V → K) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : K, ∃ S : Finset V,
      (Fintype.card K : ℝ) ^ (-(6 * Fintype.card K / ε)) *
        √(Real.logb 2 (Fintype.card V)) ≤ #S ∧
      (3 ≤ #S → (1 - ε) * (#S).choose 3 < #{e ∈ S.powersetCard 3 | χ e = c}) := by
  have : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  set l := Fintype.card K
  set h := ⌈3 / ε⌉₊
  have h3ε : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε]; linarith
  have hh1 : 3 / ε ≤ h := Nat.le_ceil _
  have hh3 : 3 ≤ h := by exact_mod_cast h3ε.trans hh1
  have hh2 : (h : ℝ) < 3 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hb := constant_bound l h (Fintype.card V) hK (by omega) ε hε hh2
  set x := √(Real.logb l (Fintype.card V)) with hx
  have hT0 : (0 : ℝ) < (l : ℝ) ^ (2 * l * (h - 2) + 2) := by positivity
  rcases Nat.eq_zero_or_pos ⌊x / (l : ℝ) ^ (2 * l * (h - 2) + 2)⌋₊ with h0 | hpos
  · have h1 := (Nat.floor_eq_zero.1 h0).le
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · exact ⟨Classical.arbitrary K, ∅, by simp, by simp⟩
    · exact ⟨Classical.arbitrary K, {v}, by simpa using hb.trans h1, by simp⟩
  · set n := ⌊x / (l : ℝ) ^ (2 * l * (h - 2) + 2)⌋₊ with hn
    have h1 : (n : ℝ) * (l : ℝ) ^ (2 * l * (h - 2) + 2) ≤ x := by
      rw [← le_div_iff₀ hT0]
      exact Nat.floor_le (by positivity)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) h1
    have hV0 : (0 : ℝ) < Fintype.card V := by
      rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
      · rw [hx, h0] at hx0
        simp at hx0
      · exact_mod_cast h0
    have h2 : ((n : ℝ) * (l : ℝ) ^ (2 * l * (h - 2) + 2)) ^ 2 ≤ Real.logb l (Fintype.card V) :=
      (Real.le_sqrt (by positivity) (Real.sqrt_pos.1 hx0).le).1 h1
    have h3 : l ^ (n ^ 2 * l ^ (4 * l * (h - 2) + 4)) ≤ Fintype.card V := by
      rw [Real.le_logb_iff_rpow_le (by exact_mod_cast (show 1 < l by omega)) hV0] at h2
      have h4 : ((n : ℝ) * (l : ℝ) ^ (2 * l * (h - 2) + 2)) ^ 2 =
          ((n ^ 2 * l ^ (4 * l * (h - 2) + 4) : ℕ) : ℝ) := by
        push_cast
        rw [mul_pow, ← pow_mul]
        congr 2
        ring
      rw [h4, Real.rpow_natCast] at h2
      exact_mod_cast h2
    obtain ⟨c, B, hB1, hB2, hB3⟩ := exists_transversal_blocks hK h n (by omega) hpos χ h3
    obtain ⟨S, hS, hS'⟩ := exists_dense_union χ c h n (by omega) hpos B hB1 hB2 hB3 ε (by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < h by omega))]
      rwa [div_le_iff₀ hε, mul_comm] at hh1)
    refine ⟨c, S, hb.trans ((Nat.lt_floor_add_one _).le.trans ?_), hS'⟩
    rw [← hn]
    rw [hS]
    exact_mod_cast (show n + 1 ≤ h * n by nlinarith)

open scoped Classical in
noncomputable def balancedColoringThreshold (n r : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard r).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose r : ℝ) ≤ count}

lemma threshold_mem (n r : ℕ) (α : ℝ) : ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n),
    balancedColoringThreshold n r α ≤ #X → ∀ b : Bool,
      0 < #{e ∈ X.powersetCard r | c e = b} ∧
      α * (#X).choose r ≤ #{e ∈ X.powersetCard r | c e = b} := by
  have h := Nat.sInf_mem (s := {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ #X →
    ∀ b : Bool, 0 < #{e ∈ X.powersetCard r | c e = b} ∧
      α * (#X).choose r ≤ #{e ∈ X.powersetCard r | c e = b}})
    ⟨n + 1, fun _ => true, fun X hX => by
      have := card_le_univ X
      rw [Fintype.card_fin] at this
      omega⟩
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun X hX b => hc X (le_trans (le_of_eq ?_) hX) b⟩
  unfold balancedColoringThreshold
  congr!

theorem lt_threshold (n : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    (2 : ℝ) ^ (-(12 / α)) * √(Real.logb 2 n) < balancedColoringThreshold n 3 α := by
  obtain ⟨c, hc⟩ := threshold_mem n 3 α
  obtain ⟨b, S, hS, hS'⟩ := exists_strict (K := Bool) (by simp) c α hα hα1
  rw [Fintype.card_bool, Fintype.card_fin] at hS
  norm_num at hS
  refine lt_of_le_of_lt hS ?_
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hc S (by exact_mod_cast hcon) (!b)
  have h3 : 3 ≤ #S := by
    by_contra! h3
    rw [powersetCard_eq_empty.2 h3] at h1
    simp at h1
  have h4 := card_filter_add_card_filter_not (s := S.powersetCard 3) (fun e => c e = b)
  rw [card_powersetCard] at h4
  have h5 : ({e ∈ S.powersetCard 3 | ¬c e = b} : Finset _) = {e ∈ S.powersetCard 3 | c e = !b} := by
    refine filter_congr fun e _ => ?_
    cases c e <;> cases b <;> simp
  rw [h5] at h4
  have h6 : (#{e ∈ S.powersetCard 3 | c e = b} : ℝ) + #{e ∈ S.powersetCard 3 | c e = !b} =
      (#S).choose 3 := by exact_mod_cast h4
  have := hS' h3
  linarith

lemma card_constant_colorings {E : Type*} [Fintype E] [DecidableEq E] (P : Finset E) (b : Bool) :
    #{c : E → Bool | ∀ e ∈ P, c e = b} * 2 ^ #P = 2 ^ Fintype.card E := by
  have h1 : ({c : E → Bool | ∀ e ∈ P, c e = b} : Finset (E → Bool)) =
      Fintype.piFinset fun e => if e ∈ P then {b} else univ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    by_cases he : e ∈ P <;> simp [he]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ e : E, #(if e ∈ P then ({b} : Finset Bool) else univ) = if e ∈ P then 1 else 2 := by
    intro e
    split_ifs <;> simp
  simp only [h2]
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset E)) (fun e => e ∈ P)
  rw [card_univ] at this
  simp only [filter_mem_eq_inter, univ_inter] at this ⊢
  omega

lemma exists_two_coloring (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : Finset (Fin (2 ^ k)) → Bool, ∀ A : Finset (Fin (2 ^ k)), #A = 2 * k + 1 → ∀ b : Bool,
      ∃ e ∈ A.powersetCard 2, c e ≠ b := by
  classical
  by_contra! hcon
  set E := Finset (Fin (2 ^ k))
  set M : E × Bool → Finset (E → Bool) :=
    fun p => {c : E → Bool | ∀ e ∈ p.1.powersetCard 2, c e = p.2}
  set I := (univ : Finset (Fin (2 ^ k))).powersetCard (2 * k + 1) ×ˢ (univ : Finset Bool) with hI
  have h1 : (univ : Finset (E → Bool)) ⊆ I.biUnion M := by
    intro c _
    obtain ⟨A, hA, b, hb⟩ := hcon c
    exact mem_biUnion.2 ⟨(A, b), mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hA⟩,
      mem_univ _⟩, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  have hpair : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have h2 : ∀ p ∈ I, #(M p) * 2 ^ (k * (2 * k + 1)) = 2 ^ Fintype.card E := by
    intro p hp
    have := card_constant_colorings (p.1.powersetCard 2) p.2
    rwa [card_powersetCard, (mem_powersetCard.1 (mem_product.1 hp).1).2, hpair] at this
  have h4 : 2 ^ Fintype.card E * 2 ^ (k * (2 * k + 1)) ≤
      (2 ^ k).choose (2 * k + 1) * 2 * 2 ^ Fintype.card E := by
    calc _ = #(univ : Finset (E → Bool)) * 2 ^ (k * (2 * k + 1)) := by simp
      _ ≤ (∑ p ∈ I, #(M p)) * 2 ^ (k * (2 * k + 1)) :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
      _ = _ := by
        rw [sum_mul, sum_congr rfl h2, sum_const, hI, card_product, card_powersetCard]
        simp
  have h5 : 2 ^ (k * (2 * k + 1)) ≤ (2 ^ k).choose (2 * k + 1) * 2 := by
    refine Nat.le_of_mul_le_mul_left (?_ : 2 ^ Fintype.card E * _ ≤ 2 ^ Fintype.card E * _)
      (by positivity)
    linarith
  have h6 := Nat.descFactorial_eq_factorial_mul_choose (2 ^ k) (2 * k + 1)
  have h7 := Nat.descFactorial_le_pow (2 ^ k) (2 * k + 1)
  rw [← pow_mul, h6] at h7
  have h8 : 3 * 2 ≤ (2 * k + 1).factorial :=
    Nat.factorial_le (show 3 ≤ 2 * k + 1 by omega)
  have h9 : 0 < (2 ^ k).choose (2 * k + 1) := by
    have : 0 < 2 ^ (k * (2 * k + 1)) := by positivity
    omega
  nlinarith

lemma exists_graph (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 ^ k)), G.CliqueFree (2 * k + 1) ∧ Gᶜ.CliqueFree (2 * k + 1) := by
  obtain ⟨c, hc⟩ := exists_two_coloring k hk
  refine ⟨SimpleGraph.fromRel fun x y => c {x, y} = true, fun A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨e, he, hce⟩ := hc A hA.card_eq true
    obtain ⟨heA, he2⟩ := mem_powersetCard.1 he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he2
    have := hA.isClique (heA (mem_insert_self x _)) (heA (by simp)) hxy
    rw [SimpleGraph.fromRel_adj, pair_comm y x, or_self] at this
    exact hce this.2
  · obtain ⟨e, he, hce⟩ := hc A hA.card_eq false
    obtain ⟨heA, he2⟩ := mem_powersetCard.1 he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he2
    have := hA.isClique (heA (mem_insert_self x _)) (heA (by simp)) hxy
    rw [SimpleGraph.compl_adj, SimpleGraph.fromRel_adj, pair_comm y x, or_self] at this
    refine this.2 ⟨hxy, ?_⟩
    simpa using hce

lemma card_pairs_le {W β : Type*} [DecidableEq W] (G : SimpleGraph β) (r : ℕ)
    (hG : G.CliqueFree (r + 1)) (Y : Finset W) (d : W → β) (P : Finset (Finset W))
    (hP : ∀ p ∈ P, ∃ y ∈ Y, ∃ z ∈ Y, p = {y, z} ∧ G.Adj (d y) (d z)) :
    2 * r * #P ≤ (r - 1) * #Y ^ 2 := by
  classical
  set H : SimpleGraph Y := G.comap fun y => d y with hH
  have h1 : H.CliqueFree (r + 1) := by
    intro A hA
    have hinj : Set.InjOn (fun y : Y => d y) A := by
      intro a ha b hb hab
      by_contra hne
      have := hA.isClique ha hb hne
      rw [hH, SimpleGraph.comap_adj] at this
      exact G.ne_of_adj this hab
    refine hG (A.image fun y : Y => d y) ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [coe_image, Set.mem_image] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact hA.isClique ha hb (fun h => huv (by rw [h]))
    · rw [card_image_of_injOn hinj, hA.card_eq]
  have h2 := h1.card_edgeFinset_le
  rw [Fintype.card_coe] at h2
  have h3 : #P ≤ #H.edgeFinset := by
    refine card_le_card_of_surjOn (fun e : Sym2 Y => (e.map Subtype.val).toFinset) ?_
    intro p hp
    obtain ⟨y, hy, z, hz, rfl, hyz⟩ := hP p hp
    refine ⟨s(⟨y, hy⟩, ⟨z, hz⟩), ?_, ?_⟩
    · rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hyz
    · ext w
      simp [Sym2.mem_toFinset]
  calc 2 * r * #P ≤ 2 * r * SimpleGraph.turanNumber (#Y) r := Nat.mul_le_mul_left _ (h3.trans h2)
    _ ≤ _ := SimpleGraph.mul_turanNumber_le

lemma card_triples_le {W β : Type*} [DecidableEq W] (G : SimpleGraph β) (r : ℕ)
    (hG : G.CliqueFree (r + 1)) (S : Finset W) (Y : W → Finset W) (d : W → W → β)
    (T : Finset (Finset W)) (hT : ∀ e ∈ T, ∃ x ∈ S, ∃ y ∈ Y x, ∃ z ∈ Y x,
      e = {x, y, z} ∧ G.Adj (d x y) (d x z)) :
    2 * r * #T ≤ (r - 1) * ∑ x ∈ S, #(Y x) ^ 2 := by
  classical
  set P : W → Finset (Finset W) := fun x =>
    {p ∈ (Y x).powerset | ∃ y ∈ Y x, ∃ z ∈ Y x, p = {y, z} ∧ G.Adj (d x y) (d x z)} with hP
  have h1 : T ⊆ S.biUnion fun x => (P x).image (insert x) := by
    intro e he
    obtain ⟨x, hx, y, hy, z, hz, rfl, hyz⟩ := hT e he
    simp only [mem_biUnion, mem_image]
    refine ⟨x, hx, {y, z}, ?_, rfl⟩
    rw [hP, mem_filter, mem_powerset]
    exact ⟨insert_subset hy (singleton_subset_iff.2 hz), y, hy, z, hz, rfl, hyz⟩
  calc 2 * r * #T ≤ 2 * r * ∑ x ∈ S, #(P x) := by
        refine Nat.mul_le_mul_left _ (((card_le_card h1).trans card_biUnion_le).trans ?_)
        exact sum_le_sum fun x _ => card_image_le
    _ = ∑ x ∈ S, 2 * r * #(P x) := mul_sum _ _ _
    _ ≤ ∑ x ∈ S, (r - 1) * #(Y x) ^ 2 := sum_le_sum fun x _ =>
        card_pairs_le G r hG (Y x) (d x) (P x) fun p hp => (mem_filter.1 hp).2
    _ = _ := (mul_sum _ _ _).symm

lemma sum_above {N : ℕ} (S : Finset (Fin N)) :
    ∑ x ∈ S, #{y ∈ S | x < y} ^ 2 = ∑ j ∈ range #S, j ^ 2 := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (has a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      rw [filter_insert, ite_eq_right (not_lt.2 (has x hx).le)]
    · rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem has]

lemma sum_below {N : ℕ} (S : Finset (Fin N)) :
    ∑ x ∈ S, #{y ∈ S | y < x} ^ 2 = ∑ j ∈ range #S, j ^ 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (has a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      rw [filter_insert, ite_eq_right (not_lt.2 (has x hx).le)]
    · rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem has]

noncomputable def lev (x y : ℕ) : ℕ := sInf {d | x / 2 ^ (d + 1) = y / 2 ^ (d + 1)}

lemma lev_spec (x y : ℕ) : x / 2 ^ (lev x y + 1) = y / 2 ^ (lev x y + 1) := by
  refine Nat.sInf_mem (s := {d | x / 2 ^ (d + 1) = y / 2 ^ (d + 1)}) ⟨x + y, ?_⟩
  have h : x + y < 2 ^ (x + y + 1) :=
    (Nat.lt_two_pow_self (n := x + y)).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [Set.mem_ofPred_eq, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

lemma lev_le (x y d : ℕ) (h : x / 2 ^ (d + 1) = y / 2 ^ (d + 1)) : lev x y ≤ d := Nat.sInf_le h

lemma lev_mono (x y d : ℕ) (h : lev x y ≤ d) : x / 2 ^ (d + 1) = y / 2 ^ (d + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show lev x y + t + 1 = lev x y + 1 + t by ring, pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, lev_spec]

lemma lev_ne (x y z : ℕ) (hxy : x < y) (hyz : y < z) : lev x y ≠ lev y z := by
  intro h
  have h1 := lev_spec x y
  have h2 := lev_spec y z
  rw [← h] at h2
  have h0 : ∀ a b, a < b → lev a b = lev x y → a / 2 ^ lev x y ≠ b / 2 ^ lev x y := by
    intro a b hab hl
    rcases Nat.eq_zero_or_pos (lev x y) with h0 | h0
    · rw [h0, pow_zero, Nat.div_one, Nat.div_one]; omega
    · intro h4
      have := lev_le a b (lev x y - 1) (by rwa [Nat.sub_add_cancel h0])
      omega
  have h3 := h0 x y hxy rfl
  have h4 := h0 y z hyz h.symm
  have h5 := Nat.div_le_div_right (c := 2 ^ lev x y) hxy.le
  have h6 := Nat.div_le_div_right (c := 2 ^ lev x y) hyz.le
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1 h2
  omega

lemma lev_max (x y z : ℕ) (hxy : x < y) (hyz : y < z) :
    lev x z = max (lev x y) (lev y z) := by
  have h1 := lev_spec x z
  have h2 := Nat.div_le_div_right (c := 2 ^ (lev x z + 1)) hxy.le
  have h3 := Nat.div_le_div_right (c := 2 ^ (lev x z + 1)) hyz.le
  refine le_antisymm (lev_le _ _ _ ?_)
    (max_le (lev_le _ _ _ (by omega)) (lev_le _ _ _ (by omega)))
  rw [lev_mono x y _ (le_max_left _ _), lev_mono y z _ (le_max_right _ _)]

lemma lev_lt (x y D : ℕ) (hD : 1 ≤ D) (hx : x < 2 ^ D) (hy : y < 2 ^ D) : lev x y < D := by
  have := lev_le x y (D - 1) (by
    rw [Nat.sub_add_cancel hD, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy])
  omega

lemma sort_triple {N : ℕ} (x y z : Fin N) (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Finset (Fin N)).sort (· ≤ ·) = [x, y, z] := by
  rw [sort_insert, sort_insert, sort_singleton]
  · simpa using hyz.le
  · simpa using hyz.ne
  · simpa using ⟨hxy.le, (hxy.trans hyz).le⟩
  · simpa using ⟨hxy.ne, (hxy.trans hyz).ne⟩

lemma exists_sorted {N : ℕ} (e : Finset (Fin N)) (he : #e = 3) :
    ∃ x y z, x < y ∧ y < z ∧ e = {x, y, z} := by
  have h := image_orderEmbOfFin_univ e he
  refine ⟨e.orderEmbOfFin he 0, e.orderEmbOfFin he 1, e.orderEmbOfFin he 2,
    (e.orderEmbOfFin he).lt_iff_lt.2 (by decide), (e.orderEmbOfFin he).lt_iff_lt.2 (by decide), ?_⟩
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl, image_insert, image_insert,
    image_singleton] at h
  exact h.symm

lemma exists_coloring (l K N : ℕ) (hl : 4 ≤ l) (hK : 1 ≤ K) (hN : N ≤ 2 ^ 2 ^ K) :
    ∃ χ : Finset (Fin N) → Fin l, ∀ (i : Fin l) (S : Finset (Fin N)),
      2 * (2 * K) * #{e ∈ S.powersetCard 3 | χ e = i} ≤
        (2 * K - 1) * ∑ j ∈ range #S, j ^ 2 := by
  classical
  obtain ⟨G, hG, hG'⟩ := exists_graph K hK
  have hM : 0 < 2 ^ K := by positivity
  set d : Fin N → Fin N → Fin (2 ^ K) := fun x y => ⟨lev x y % 2 ^ K, Nat.mod_lt _ hM⟩ with hd
  have hd' : ∀ x y : Fin N, (d x y : ℕ) = lev x y := fun x y =>
    Nat.mod_eq_of_lt (lev_lt x y _ hM (x.2.trans_le hN) (y.2.trans_le hN))
  set code : Bool → Bool → Fin l := fun a b =>
    ⟨2 * a.toNat + b.toNat, by cases a <;> cases b <;> simp <;> omega⟩ with hcode
  have hinj : ∀ a b a' b', code a b = code a' b' → a = a' ∧ b = b' := by
    intro a b a' b' h
    have := congrArg Fin.val h
    revert this
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp [hcode]
  set χ : Finset (Fin N) → Fin l := fun e => match e.sort (· ≤ ·) with
    | [x, y, z] => code (decide (d x y < d y z)) (decide (G.Adj (d x y) (d y z)))
    | _ => code true true with hχ
  have hval : ∀ x y z : Fin N, x < y → y < z → χ {x, y, z} =
      code (decide (d x y < d y z)) (decide (G.Adj (d x y) (d y z))) := by
    intro x y z h1 h2
    simp only [hχ, sort_triple x y z h1 h2]
  have hgraph : ∀ b : Bool, ∃ H : SimpleGraph (Fin (2 ^ K)), H.CliqueFree (2 * K + 1) ∧
      ∀ u v, u ≠ v → decide (G.Adj u v) = b → H.Adj u v := by
    rintro (_ | _)
    · exact ⟨Gᶜ, hG', fun u v huv h => ⟨huv, by simpa using h⟩⟩
    · exact ⟨G, hG, fun u v _ h => by simpa using h⟩
  refine ⟨χ, fun i S => ?_⟩
  by_cases hi : ∃ a b, i = code a b
  · obtain ⟨a, b, rfl⟩ := hi
    obtain ⟨H, hH, hHG⟩ := hgraph b
    have hT : ∀ e ∈ ({e ∈ S.powersetCard 3 | χ e = code a b} : Finset _), ∃ x y z,
        x < y ∧ y < z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ e = {x, y, z} ∧
        decide (d x y < d y z) = a ∧ decide (G.Adj (d x y) (d y z)) = b := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      obtain ⟨heS, he3⟩ := mem_powersetCard.1 he1
      obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_sorted e he3
      rw [hval x y z hxy hyz] at he2
      exact ⟨x, y, z, hxy, hyz, heS (by simp), heS (by simp), heS (by simp), rfl, hinj _ _ _ _ he2⟩
    have hmax : ∀ x y z : Fin N, x < y → y < z → (d x z : ℕ) = max (d x y : ℕ) (d y z) ∧
        d x y ≠ d y z := fun x y z h1 h2 =>
      ⟨by rw [hd', hd', hd', lev_max x y z h1 h2],
        fun h => lev_ne x y z h1 h2 (by rw [← hd', ← hd', h])⟩
    cases a
    · rw [← sum_below S]
      refine card_triples_le H (2 * K) hH S (fun z => {y ∈ S | y < z}) (fun z y => d y z) _ ?_
      intro e he
      obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl, h1, h2⟩ := hT e he
      obtain ⟨h3, h4⟩ := hmax x y z hxy hyz
      have h5 : d x z = d x y := Fin.ext (by
        rw [h3]; exact max_eq_left (not_lt.1 (of_decide_eq_false h1)))
      refine ⟨z, hz, x, by simp [hx, hxy.trans hyz], y, by simp [hy, hyz], ?_, ?_⟩
      · rw [insert_comm z x, pair_comm z y]
      · rw [h5]; exact hHG _ _ h4 h2
    · rw [← sum_above S]
      refine card_triples_le H (2 * K) hH S (fun x => {y ∈ S | x < y}) d _ ?_
      intro e he
      obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl, h1, h2⟩ := hT e he
      obtain ⟨h3, h4⟩ := hmax x y z hxy hyz
      have h5 : d x z = d y z := Fin.ext (by
        rw [h3]; exact max_eq_right (of_decide_eq_true h1).le)
      refine ⟨x, hx, y, by simp [hy, hxy], z, by simp [hz, hxy.trans hyz], rfl, ?_⟩
      rw [h5]; exact hHG _ _ h4 h2
  · rw [filter_false_of_mem, card_empty, mul_zero]
    · exact Nat.zero_le _
    · intro e he hei
      obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_sorted e (mem_powersetCard.1 he).2
      exact hi ⟨_, _, by rw [← hei, hval x y z hxy hyz]⟩

lemma size_bound (K s t : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / (4 * K))
    (h1 : 2 * (2 * K) * t ≤ (2 * K - 1) * ∑ j ∈ range s, j ^ 2)
    (h2 : (1 - ε) * s.choose 3 ≤ t) : (s : ℝ) ≤ 3 / (2 * ε) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [le_div_iff₀ (by positivity)] at hεK
  rw [le_div_iff₀ (by positivity)]
  rcases lt_or_ge s 3 with hs | hs
  · have : (s : ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    nlinarith
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hsum : ∀ n : ℕ, (∑ j ∈ range n, (j : ℝ) ^ 2) = (n - 1) * n * (2 * n - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h3 : 2 * (2 * K : ℝ) * t ≤ (2 * K - 1) * ((a + 1) * (a + 2) * (2 * a + 3) / 6) := by
    have h4 : ((2 * (2 * K) * t : ℕ) : ℝ) ≤ ((2 * K - 1) * ∑ j ∈ range (a + 2), j ^ 2 : ℕ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub (show 1 ≤ 2 * K by omega)] at h4
    rw [hsum] at h4
    push_cast at h4
    linarith
  have e1 := Nat.choose_succ_right_eq (a + 2) 2
  have e2 := Nat.choose_succ_right_eq (a + 2) 1
  simp only [Nat.choose_one_right, Nat.reduceAdd, Nat.add_sub_cancel,
    show a + 2 - 1 = a + 1 by omega] at e1 e2
  have e3 : ((a + 2).choose 3 : ℝ) = (a + 2) * (a + 1) * a / 6 := by
    have e1' : ((a + 2).choose 3 : ℝ) * 3 = (a + 2).choose 2 * a := by exact_mod_cast e1
    have e2' : ((a + 2).choose 2 : ℝ) * 2 = (a + 2) * (a + 1) := by exact_mod_cast e2
    nlinarith
  rw [e3] at h2
  have h5 : (2 * K - 1 : ℝ) ≤ 2 * K * (1 - 2 * ε) := by linarith
  have h6 : (0 : ℝ) < 2 * K * ((a + 2) * (a + 1) / 6) := by positivity
  have h7 : 2 * K * ((a + 2) * (a + 1) / 6 : ℝ) * (2 * (1 - ε) * a) ≤
      2 * K * ((a + 2) * (a + 1) / 6) * ((1 - 2 * ε) * (2 * a + 3)) := by
    calc _ = 2 * (2 * K : ℝ) * ((1 - ε) * ((a + 2) * (a + 1) * a / 6)) := by ring
      _ ≤ 2 * (2 * K : ℝ) * t := by gcongr
      _ ≤ _ := h3
      _ ≤ 2 * K * (1 - 2 * ε) * ((a + 1) * (a + 2) * (2 * a + 3) / 6) := by gcongr
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_left h7 h6
  push_cast
  linarith

def AdmissibleConstant (l : ℕ) (ε c : ℝ) : Prop :=
  ∀ (N : ℕ) (χ : Finset (Fin N) → Fin l), ∃ (i : Fin l) (S : Finset (Fin N)),
    c * √(Real.logb 2 N) ≤ #S ∧
      (1 - ε) * (#S).choose 3 ≤ #{e ∈ S.powersetCard 3 | χ e = i}

lemma admissible_exp (l : ℕ) (hl : 2 ≤ l) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AdmissibleConstant l ε ((l : ℝ) ^ (-(6 * l / ε))) := by
  intro N χ
  obtain ⟨c, S, h1, h2⟩ := exists_strict (by simpa using hl) χ ε hε hε1
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  refine ⟨c, S, h1, ?_⟩
  rcases lt_or_ge #S 3 with h3 | h3
  · simp [Nat.choose_eq_zero_of_lt h3]
  · exact (h2 h3).le

lemma admissible_le (l : ℕ) (hl : 4 ≤ l) (ε c : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : AdmissibleConstant l ε c) : c ≤ 3 / ε * (2 : ℝ) ^ (-(1 / (8 * ε))) := by
  rcases le_or_gt ε (1 / 4) with h | h
  · set K := ⌊1 / (4 * ε)⌋₊ with hK
    have hK1 : 1 ≤ K := by
      rw [hK, Nat.one_le_floor_iff, le_div_iff₀ (by positivity)]
      linarith
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
    have hK2 : (K : ℝ) ≤ 1 / (4 * ε) := Nat.floor_le (by positivity)
    have hK3 : 1 / (4 * ε) < K + 1 := Nat.lt_floor_add_one _
    obtain ⟨χ, hχ⟩ := exists_coloring l K (2 ^ 2 ^ K) hl hK1 le_rfl
    obtain ⟨i, S, h1, h2⟩ := hc _ χ
    have h3 := size_bound K _ _ hK1 ε hε (by
      rw [le_div_iff₀ (by positivity)] at hK2 ⊢
      linarith) (hχ i S) h2
    have h4 : Real.logb 2 ((2 ^ 2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ (K : ℝ) := by
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.rpow_natCast]
      norm_num
    rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)] at h1
    have h5 : (2 : ℝ) ^ (1 / (8 * ε)) ≤ 2 * (2 : ℝ) ^ ((K : ℝ) * (1 / 2)) := by
      calc _ ≤ (2 : ℝ) ^ (1 + (K : ℝ) * (1 / 2)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : 1 / (8 * ε) = 1 / (4 * ε) / 2 := by field_simp; norm_num
            linarith
        _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases le_or_gt c 0 with hc0 | hc0
    · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)).trans (by positivity)
    · calc _ ≤ c * (2 * (2 : ℝ) ^ ((K : ℝ) * (1 / 2))) := by gcongr
        _ = 2 * (c * (2 : ℝ) ^ ((K : ℝ) * (1 / 2))) := by ring
        _ ≤ 2 * (3 / (2 * ε)) := by linarith
        _ = _ := by field_simp
  · obtain ⟨i, S, h1, -⟩ := hc 2 fun _ => ⟨0, by omega⟩
    have h2 : #S ≤ 2 := by simpa using card_le_univ S
    have h3 : (#S : ℝ) ≤ 2 := by exact_mod_cast h2
    norm_num at h1
    have h4 : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (8 * ε))) := by
      calc (2 / 3 : ℝ) ≤ (√2)⁻¹ := by
            rw [div_le_iff₀ (by norm_num), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
        _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
          rw [div_le_iff₀ (by positivity)]
          linarith
    have h5 : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε]; linarith
    nlinarith

lemma threshold_pred (n : ℕ) (hn : 1 ≤ n) (c : Finset (Fin n) → Bool) :
    ∃ (X : Finset (Fin n)) (b : Bool), balancedColoringThreshold n 3 0 ≤ 2 * #X ∧
      ∀ e ∈ X.powersetCard 3, c e = b := by
  have h1 : ∀ m < balancedColoringThreshold n 3 0, ∃ (X : Finset (Fin n)) (b : Bool), m ≤ #X ∧
      ∀ e ∈ X.powersetCard 3, c e = b := by
    intro m hm
    have h2 := Nat.notMem_of_lt_sInf hm
    simp only [Set.mem_ofPred_eq, not_exists] at h2
    have h3 := h2 c
    push Not at h3
    obtain ⟨X, hX, b, hb⟩ := h3
    refine ⟨X, !b, hX, fun e he => ?_⟩
    by_contra hne
    have : c e = b := by revert hne; cases c e <;> cases b <;> simp
    have h4 := hb (card_pos.2 ⟨e, mem_filter.2 ⟨he, this⟩⟩)
    rw [zero_mul] at h4
    exact absurd h4 (not_lt.2 (Nat.cast_nonneg _))
  rcases le_or_gt (balancedColoringThreshold n 3 0) 2 with h | h
  · exact ⟨{⟨0, hn⟩}, true, by simpa using h, by simp⟩
  · obtain ⟨X, b, hX, hb⟩ := h1 (balancedColoringThreshold n 3 0 - 1) (by omega)
    exact ⟨X, b, by omega, hb⟩

lemma no_jump_iff : (∃ a : ℝ, 0 < a ∧ ∀ n : ℕ,
      a * √(Real.logb 2 n) ≤ balancedColoringThreshold n 3 0) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → AdmissibleConstant 2 ε c := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a / 2, by positivity, fun ε hε N χ => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, ∅, by simp, by simp⟩
    · obtain ⟨X, b, h1, h2⟩ := threshold_pred N hN fun e => finTwoEquiv (χ e)
      refine ⟨finTwoEquiv.symm b, X, ?_, ?_⟩
      · have h3 : (balancedColoringThreshold N 3 0 : ℝ) ≤ 2 * #X := by exact_mod_cast h1
        linarith [h N]
      · rw [filter_true_of_mem fun e he => by rw [← h2 e he, Equiv.symm_apply_apply],
          card_powersetCard]
        nlinarith [Nat.cast_nonneg (α := ℝ) ((#X).choose 3)]
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n => ?_⟩
    obtain ⟨g, hg⟩ := threshold_mem n 3 0
    obtain ⟨i, S, h1, h2⟩ := h (1 / (n.choose 3 + 1)) (by positivity) n
      fun e => finTwoEquiv.symm (g e)
    refine h1.trans ?_
    by_contra! hcon
    obtain ⟨h3, -⟩ := hg S (by exact_mod_cast hcon.le) (!finTwoEquiv i)
    have h4 := card_filter_add_card_filter_not (s := S.powersetCard 3)
      (fun e => finTwoEquiv.symm (g e) = i)
    rw [card_powersetCard] at h4
    have h5 : ({e ∈ S.powersetCard 3 | ¬finTwoEquiv.symm (g e) = i} : Finset _) =
        {e ∈ S.powersetCard 3 | g e = !finTwoEquiv i} := by
      refine filter_congr fun e _ => ?_
      rw [Equiv.symm_apply_eq]
      cases g e <;> cases finTwoEquiv i <;> simp
    rw [h5] at h4
    have h6 : (#{e ∈ S.powersetCard 3 | finTwoEquiv.symm (g e) = i} : ℝ) +
        #{e ∈ S.powersetCard 3 | g e = !finTwoEquiv i} = (#S).choose 3 := by exact_mod_cast h4
    have h7 : (1 : ℝ) ≤ #{e ∈ S.powersetCard 3 | g e = !finTwoEquiv i} := by exact_mod_cast h3
    have h8 : ((#S).choose 3 : ℝ) ≤ n.choose 3 := by
      exact_mod_cast Nat.choose_le_choose 3 (by simpa using card_le_univ S)
    have h9 : 1 / ((n.choose 3 : ℝ) + 1) * (#S).choose 3 < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    linarith

theorem almost_monochromatic :
    (∀ l h n N : ℕ, 2 ≤ l → 2 ≤ h → 1 ≤ n → l ^ (n ^ 2 * l ^ (4 * l * (h - 2) + 4)) ≤ N →
      ∀ χ : Finset (Fin N) → Fin l, ∃ (c : Fin l) (B : Fin h → Finset (Fin N)),
        (∀ i, #(B i) = n) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
          ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, χ {x, y, z} = c) ∧
    (∀ (l : ℕ) (ε : ℝ), 2 ≤ l → 0 < ε → ε ≤ 1 →
      AdmissibleConstant l ε ((l : ℝ) ^ (-(6 * l / ε)))) ∧
    (∀ (n : ℕ) (α : ℝ), 0 < α → α ≤ 1 →
      (2 : ℝ) ^ (-(12 / α)) * √(Real.logb 2 n) < balancedColoringThreshold n 3 α) ∧
    (∀ l K N : ℕ, 4 ≤ l → 1 ≤ K → N ≤ 2 ^ 2 ^ K → ∃ χ : Finset (Fin N) → Fin l,
      ∀ (i : Fin l) (S : Finset (Fin N)) (ε : ℝ), 0 < ε → ε ≤ 1 / (4 * K) →
        (1 - ε) * (#S).choose 3 ≤ #{e ∈ S.powersetCard 3 | χ e = i} →
        (#S : ℝ) ≤ 3 / (2 * ε)) ∧
    (∀ (l : ℕ) (ε c : ℝ), 4 ≤ l → 0 < ε → ε ≤ 1 → AdmissibleConstant l ε c →
      c ≤ 3 / ε * (2 : ℝ) ^ (-(1 / (8 * ε)))) ∧
    ((∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, a * √(Real.logb 2 n) ≤ balancedColoringThreshold n 3 0) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → AdmissibleConstant 2 ε c) := by
  refine ⟨fun l h n N hl hh hn hN χ => ?_, fun l ε hl hε hε1 => admissible_exp l hl ε hε hε1,
    lt_threshold, fun l K N hl hK hN => ?_,
    fun l ε c hl hε hε1 hc => admissible_le l hl ε c hε hε1 hc, no_jump_iff⟩
  · exact exists_transversal_blocks (by simpa using hl) h n hh hn χ (by simpa using hN)
  · obtain ⟨χ, hχ⟩ := exists_coloring l K N hl hK hN
    exact ⟨χ, fun i S ε hε hεK h => size_bound K _ _ hK ε hε hεK (hχ i S) h⟩

end Erdos161.AlmostMonochromatic
