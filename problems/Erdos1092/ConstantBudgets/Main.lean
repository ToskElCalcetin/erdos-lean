import Mathlib

namespace Erdos1092.ConstantBudgets

universe u

open SimpleGraph
open Finset
open Filter

open scoped Classical in
def IsAdmissible (r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ H : Subgraph G,
      ∃ E : Finset (Sym2 H.verts),
        E ⊆ H.coe.edgeFinset ∧ E.card ≤ g (Fintype.card H.verts) ∧
        chromaticNumber (H.coe.deleteEdges E) ≤ (r : ℕ∞)) →
    chromaticNumber G ≤ (r + 1 : ℕ∞)

def ColorableUpTo {V : Type u} (r N : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card ≤ N → (G.induce (S : Set V)).Colorable r

def ColorableAfterDeleting {V : Type u} (r t : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ t ∧ (G.deleteEdges (F : Set (Sym2 V))).Colorable r

def pairsTogether {r m : ℕ} (κ : Fin r → Fin m) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ κ p.1 = κ p.2).card

noncomputable def leastParts (r t : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ κ : Fin r → Fin m, pairsTogether κ ≤ t}

theorem leastParts_spec {r : ℕ} (t : ℕ) (hr : 1 ≤ r) :
    1 ≤ leastParts r t ∧ ∃ κ : Fin r → Fin (leastParts r t), pairsTogether κ ≤ t := by
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ κ : Fin r → Fin m, pairsTogether κ ≤ t}.Nonempty := by
    refine ⟨r, hr, id, ?_⟩
    have h0 : pairsTogether (id : Fin r → Fin r) = 0 := by
      unfold pairsTogether
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p - ⟨h1, h2⟩
      exact absurd h2 (ne_of_lt h1)
    omega
  exact Nat.sInf_mem hne

theorem leastParts_le {r t m : ℕ} (hm : 1 ≤ m) (κ : Fin r → Fin m) (h : pairsTogether κ ≤ t) :
    leastParts r t ≤ m :=
  Nat.sInf_le ⟨hm, κ, h⟩

theorem leastParts_le_self {r : ℕ} (t : ℕ) (hr : 1 ≤ r) : leastParts r t ≤ r := by
  refine leastParts_le hr id ?_
  have h0 : pairsTogether (id : Fin r → Fin r) = 0 := by
    unfold pairsTogether
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨h1, h2⟩
    exact absurd h2 (ne_of_lt h1)
  omega

def Cross {r K : ℕ} (c c' : Fin r → Fin r → Fin K) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' → c i j ≠ c' i' j'

def RowsRepeat {r K : ℕ} (c : Fin r → Fin r → Fin K) : Prop :=
  ∀ i, ∃ j j', j ≠ j' ∧ c i j = c i j'

theorem Cross.flip {r K : ℕ} {c c' : Fin r → Fin r → Fin K} (h : Cross c c') :
    Cross (fun i j => c j i) (fun i j => c' j i) :=
  fun i i' j j' hi hj => h j j' i i' hj hi

theorem repeated_stays_in_row {r K : ℕ} {c c' : Fin r → Fin r → Fin K} (h : Cross c c')
    {i j₁ j₂ : Fin r} (hj : j₁ ≠ j₂) (he : c i j₁ = c i j₂) {i' : Fin r} (hi : i ≠ i')
    (j' : Fin r) : c i j₁ ≠ c' i' j' := by
  by_cases h1 : j₁ = j'
  · rw [he]
    exact h i i' j₂ j' hi (fun h2 => hj (h1.trans h2.symm))
  · exact h i i' j₁ j' hi h1

theorem rows_or_columns {r K : ℕ} {c : Fin r → Fin r → Fin K} (h : Cross c c)
    (hK : K + 2 ≤ 2 * r) : RowsRepeat c ∨ RowsRepeat (fun i j => c j i) := by
  by_contra hno
  simp only [RowsRepeat, not_or, not_forall, not_exists, not_and] at hno
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hno
  let f : Fin r ⊕ {i : Fin r // i ≠ i₀} → Fin K := Sum.elim (fun j => c i₀ j) (fun i => c i.1 j₀)
  have mixed : ∀ (j : Fin r) (i : {i : Fin r // i ≠ i₀}), c i₀ j ≠ c i.1 j₀ := by
    intro j i he
    by_cases hj : j = j₀
    · subst hj
      exact hj₀ i₀ i.1 (Ne.symm i.2) he
    · exact h i₀ i.1 j j₀ (Ne.symm i.2) hj he
  have hf : Function.Injective f := by
    rintro (j | i) (j' | i') he
    · by_contra hne
      exact hi₀ j j' (fun hj => hne (by rw [hj])) he
    · exact absurd he (mixed j i')
    · exact absurd he.symm (mixed j' i)
    · by_contra hne
      exact hj₀ i.1 i'.1 (fun hi => hne (by rw [Subtype.ext hi])) he
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_subtype_eq] at hcard
  omega

theorem rows_and_columns {r K : ℕ} {c c' : Fin r → Fin r → Fin K} (h : Cross c c)
    (h' : Cross c' c') (hm : Cross c c') (hrow : RowsRepeat c)
    (hcol : RowsRepeat (fun i j => c' j i)) : 2 * r ≤ K := by
  choose a b hab hrab using hrow
  choose p q hpq hcpq using hcol
  let f : Fin r ⊕ Fin r → Fin K := Sum.elim (fun i => c i (a i)) (fun j => c' (p j) j)
  have mixed : ∀ i j : Fin r, c i (a i) ≠ c' (p j) j := by
    intro i j he
    by_cases hi : i = p j
    · have hq : i ≠ q j := fun h2 => hpq j (hi.symm.trans h2)
      exact repeated_stays_in_row hm (hab i) (hrab i) hq j (he.trans (hcpq j))
    · exact repeated_stays_in_row hm (hab i) (hrab i) hi j he
  have hf : Function.Injective f := by
    rintro (i | j) (i' | j') he
    · by_contra hne
      exact repeated_stays_in_row h (hab i) (hrab i) (fun hi => hne (by rw [hi])) (a i') he
    · exact absurd he (mixed i j')
    · exact absurd he.symm (mixed i' j)
    · by_contra hne
      exact repeated_stays_in_row h'.flip (hpq j) (hcpq j) (fun hj => hne (by rw [hj])) (p j') he
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

theorem clique_outside_rows {r K : ℕ} {c : Fin r → Fin r → Fin K} (h : Cross c c)
    (hrow : RowsRepeat c) (x y : Fin r → Fin r) (hinj : Function.Injective fun p => c (x p) (y p))
    (J : Finset (Fin r)) (hJ : ∀ p, x p ∉ J) : r + J.card ≤ K := by
  choose a b hab hrab using hrow
  let f : Fin r ⊕ J → Fin K := Sum.elim (fun p => c (x p) (y p)) (fun i => c i.1 (a i.1))
  have mixed : ∀ (p : Fin r) (i : J), c (x p) (y p) ≠ c i.1 (a i.1) := by
    intro p i he
    have hi : i.1 ≠ x p := fun hx => hJ p (hx ▸ i.2)
    exact repeated_stays_in_row h (hab i.1) (hrab i.1) hi (y p) he.symm
  have hf : Function.Injective f := by
    rintro (p | i) (p' | i') he
    · rw [hinj he]
    · exact absurd he (mixed p i')
    · exact absurd he.symm (mixed p' i)
    · by_contra hne
      exact repeated_stays_in_row h (hab i.1) (hrab i.1)
        (fun hi => hne (by rw [Subtype.ext hi])) (a i'.1) he
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard

def layered (r N : ℕ) (κ : Fin r → Fin r) : SimpleGraph (Fin r × Fin r × Fin (N + 1)) where
  Adj u v :=
    (u.1 ≠ v.1 ∧ u.2.1 ≠ v.2.1 ∧ (u.2.2 : ℕ) ≤ v.2.2 + 1 ∧ (v.2.2 : ℕ) ≤ u.2.2 + 1) ∨
    (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2 : ℕ) = 0 ∧ (v.2.2 : ℕ) = 0 ∧
      u.2.1 = κ u.1 ∧ v.2.1 = κ v.1) ∨
    (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ (u.1 : ℕ) = 0 ∧ (u.2.2 : ℕ) = N ∧ (v.2.2 : ℕ) = N)
  symm := ⟨by
    rintro u v (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨h1.symm, h2.symm, h4, h3⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h4, h3, h6, h5⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h1 ▸ h3, h5, h4⟩)⟩
  loopless := ⟨by
    rintro u (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩) <;> exact h1 rfl⟩

theorem layered_not_colorable {r N m : ℕ} {κ : Fin r → Fin r} (hm : 1 ≤ m) (hmr : m ≤ r)
    (hκ : ∀ p, (κ p : ℕ) < m) : ¬ (layered r N κ).Colorable (2 * r - m - 1) := by
  rintro ⟨C⟩
  have hK : 2 * r - m - 1 + 2 ≤ 2 * r := by omega
  let c : Fin (N + 1) → Fin r → Fin r → Fin (2 * r - m - 1) := fun h i j => C (i, j, h)
  have cross : ∀ h h' : Fin (N + 1), (h : ℕ) ≤ h' + 1 → (h' : ℕ) ≤ h + 1 →
      Cross (c h) (c h') := by
    intro h h' h1 h2 i i' j j' hi hj
    exact C.valid (Or.inl ⟨hi, hj, h1, h2⟩)
  have self : ∀ h, Cross (c h) (c h) := fun h => cross h h (by omega) (by omega)
  have rows : ∀ (k : ℕ) (hk : k < N + 1), RowsRepeat (c ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine (rows_or_columns (self _) hK).resolve_right fun hcol => ?_
      have hcard := clique_outside_rows (self ⟨0, hk⟩).flip hcol κ id
        (by
          intro p q he
          by_contra hne
          by_cases hc : κ p = κ q
          · exact C.valid (v := (p, κ p, ⟨0, hk⟩)) (w := (q, κ q, ⟨0, hk⟩))
              (Or.inr (Or.inl ⟨hne, hc, rfl, rfl, rfl, rfl⟩)) he
          · exact C.valid (v := (p, κ p, ⟨0, hk⟩)) (w := (q, κ q, ⟨0, hk⟩))
              (Or.inl ⟨hne, hc, by simp, by simp⟩) he)
        (Finset.univ.filter fun j : Fin r => ¬ (j : ℕ) < m)
        (by
          intro p hp
          exact (Finset.mem_filter.mp hp).2 (hκ p))
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin r))) (fun j : Fin r => (j : ℕ) < m)
      rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h1
      omega
    | succ k ih =>
      intro hk
      refine (rows_or_columns (self _) hK).resolve_right fun hcol => ?_
      have h2 := rows_and_columns (self _) (self _)
        (cross ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp; omega) (by simp)) (ih (by omega)) hcol
      omega
  have hr : 0 < r := by omega
  have hcard := clique_outside_rows (self ⟨N, by omega⟩) (rows N (by omega))
    (fun _ => ⟨0, hr⟩) id
    (by
      intro p q he
      by_contra hne
      exact C.valid (v := (⟨0, hr⟩, p, ⟨N, by omega⟩)) (w := (⟨0, hr⟩, q, ⟨N, by omega⟩))
        (Or.inr (Or.inr ⟨rfl, hne, rfl, rfl, rfl⟩)) he)
    (Finset.univ.erase ⟨0, hr⟩) (by simp)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem layered_colorableUpTo (r N : ℕ) (κ : Fin r → Fin r) :
    ColorableUpTo r N (layered r N κ) := by
  intro S hS
  obtain ⟨h₀, -, hh⟩ : ∃ h ∈ (Finset.univ : Finset (Fin (N + 1))),
      h ∉ S.image fun v => v.2.2 := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have := Finset.card_image_le (s := S) (f := fun v => v.2.2)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : ∀ v ∈ S, (v.2.2 : ℕ) ≠ h₀ := by
    intro v hv he
    exact hh (Finset.mem_image.mpr ⟨v, hv, Fin.ext he⟩)
  have hle : (h₀ : ℕ) < N + 1 := h₀.2
  refine ⟨Coloring.mk (fun v => if (v.1.2.2 : ℕ) < h₀ then v.1.1 else v.1.2.1) ?_⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hu' := hne u hu
  have hv' := hne v hv
  have huv' : (layered r N κ).Adj u v := huv
  dsimp only
  rcases huv' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩
  · by_cases hcu : (u.2.2 : ℕ) < h₀
    · rw [ite_eq_left hcu, ite_eq_left (by omega)]
      exact h1
    · rw [ite_eq_right hcu, ite_eq_right (by omega)]
      exact h2
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact h1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h2

theorem layered_colorableAfterDeleting {r t : ℕ} (N : ℕ) (κ : Fin r → Fin r)
    (hκ : pairsTogether κ ≤ t) : ColorableAfterDeleting r t (layered r N κ) := by
  let y : Fin r → Fin r × Fin r × Fin (N + 1) := fun p => (p, κ p, 0)
  refine ⟨(Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ κ p.1 = κ p.2).image
    fun p => s(y p.1, y p.2), Finset.card_image_le.trans hκ, ⟨Coloring.mk (fun v => v.2.1) ?_⟩⟩
  intro u v huv
  rw [deleteEdges_adj] at huv
  obtain ⟨huv, hnot⟩ := huv
  rcases huv with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact h2
  · exfalso
    apply hnot
    have hu : u = y u.1 := Prod.ext rfl (Prod.ext h5 (Fin.ext h3))
    have hv : v = y v.1 := Prod.ext rfl (Prod.ext h6 (Fin.ext h4))
    have hk : κ u.1 = κ v.1 := by rw [← h5, ← h6, h2]
    rw [Finset.mem_coe, Finset.mem_image]
    rcases lt_or_gt_of_ne h1 with hlt | hlt
    · exact ⟨(u.1, v.1), by simp [hlt, hk], by rw [← hu, ← hv]⟩
    · exact ⟨(v.1, u.1), by simp [hlt, hk], by rw [← hu, ← hv, Sym2.eq_swap]⟩
  · exact h2

theorem exists_layered {r : ℕ} (t N : ℕ) (hr : 1 ≤ r) :
    ∃ G : SimpleGraph (Fin r × Fin r × Fin (N + 1)), ColorableUpTo r N G ∧
      ColorableAfterDeleting r t G ∧ ¬ G.Colorable (2 * r - leastParts r t - 1) := by
  obtain ⟨hm, κ, hκ⟩ := leastParts_spec t hr
  have hmr := leastParts_le_self t hr
  refine ⟨layered r N fun p => Fin.castLE hmr (κ p), layered_colorableUpTo _ _ _,
    layered_colorableAfterDeleting _ _ ?_, layered_not_colorable hm hmr fun p => (κ p).2⟩
  simpa [pairsTogether] using hκ

theorem greedy_parts {r : ℕ} (Q : SimpleGraph (Fin r)) [DecidableRel Q.Adj]
    (W : Finset (Fin r)) :
    ∃ M ⊆ W, ∃ κ : Fin r → ℕ, (∀ i ∈ M, ∀ j ∈ M, ¬ Q.Adj i j) ∧ (∀ i ∈ W, κ i < M.card) ∧
      ∑ i ∈ W, (W.filter fun j => i ≠ j ∧ κ i = κ j).card ≤
        ∑ i ∈ W, (W.filter fun j => Q.Adj i j).card := by
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hW
    · exact ⟨∅, subset_rfl, fun _ => 0, by simp, by simp, by simp⟩
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image W (fun i => (W.filter (Q.Adj i)).card) hW
      let A := insert v (W.filter (Q.Adj v))
      have hvA : v ∈ A := Finset.mem_insert_self _ _
      have hAW : A ⊆ W := Finset.insert_subset hv (Finset.filter_subset _ _)
      have hAcard : A.card = (W.filter (Q.Adj v)).card + 1 :=
        Finset.card_insert_of_notMem (by simp)
      have hss : W \ A ⊂ W :=
        Finset.sdiff_ssubset hAW ⟨v, hvA⟩
      obtain ⟨M, hMW, κ, hind, hlt, hsum⟩ := ih (W \ A) hss
      have hvM : v ∉ M := fun h => (Finset.mem_sdiff.mp (hMW h)).2 hvA
      have hnot : ∀ j ∈ M, ¬ Q.Adj v j := by
        intro j hj hadj
        have h1 := Finset.mem_sdiff.mp (hMW hj)
        exact h1.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h1.1, hadj⟩))
      refine ⟨insert v M, Finset.insert_subset hv (hMW.trans Finset.sdiff_subset),
        fun i => if i ∈ A then M.card else κ i, ?_, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with hi' | hi' <;>
          rcases Finset.mem_insert.mp hj with hj' | hj'
        · rw [hi', hj']
          exact Q.irrefl
        · rw [hi']
          exact hnot j hj'
        · rw [hj']
          exact fun h => hnot i hi' h.symm
        · exact hind i hi' j hj'
      · intro i hi
        rw [Finset.card_insert_of_notMem hvM]
        dsimp only
        split_ifs with hA
        · omega
        · have := hlt i (Finset.mem_sdiff.mpr ⟨hi, hA⟩)
          omega
      · rw [← Finset.sum_sdiff hAW, ← Finset.sum_sdiff hAW]
        refine Nat.add_le_add ?_ ?_
        · refine le_trans (le_trans (Finset.sum_le_sum fun i hi => ?_) hsum)
            (Finset.sum_le_sum fun i _ => Finset.card_le_card
              (Finset.filter_subset_filter _ Finset.sdiff_subset))
          apply Finset.card_le_card
          intro j hj
          have hiA := (Finset.mem_sdiff.mp hi).2
          obtain ⟨hjW, hne, hk⟩ := Finset.mem_filter.mp hj
          have hil := hlt i hi
          dsimp only at hk
          rw [ite_eq_right hiA] at hk
          by_cases hjA : j ∈ A
          · rw [ite_eq_left hjA] at hk
            omega
          · rw [ite_eq_right hjA] at hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjW, hjA⟩, hne, hk⟩
        · refine Finset.sum_le_sum fun i hi => ?_
          have hsub : (W.filter fun j => i ≠ j ∧
              (if i ∈ A then M.card else κ i) = if j ∈ A then M.card else κ j) ⊆ A.erase i := by
            intro j hj
            obtain ⟨hjW, hne, hk⟩ := Finset.mem_filter.mp hj
            refine Finset.mem_erase.mpr ⟨hne.symm, ?_⟩
            by_contra hjA
            rw [ite_eq_left hi, ite_eq_right hjA] at hk
            have := hlt j (Finset.mem_sdiff.mpr ⟨hjW, hjA⟩)
            omega
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi, hAcard, Nat.add_sub_cancel] at h1
          exact h1.trans (hmin i (hAW hi))

theorem two_mul_pairsTogether {r m : ℕ} (κ : Fin r → Fin m) :
    2 * pairsTogether κ ≤ ∑ i, (Finset.univ.filter fun j => i ≠ j ∧ κ i = κ j).card := by
  have e1 : pairsTogether κ = ∑ i, ∑ j, if i < j ∧ κ i = κ j then 1 else 0 := by
    unfold pairsTogether
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have e2 : pairsTogether κ = ∑ i, ∑ j, if j < i ∧ κ j = κ i then 1 else 0 :=
    e1.trans Finset.sum_comm
  have e3 := congrArg₂ (· + ·) e1 e2
  simp only [← Finset.sum_add_distrib] at e3
  rw [two_mul, e3]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : κ i = κ j
  · rcases lt_trichotomy i j with h | h | h
    · simp [hk, h, h.ne, h.le]
    · simp [h]
    · simp [hk, h, h.ne', h.le]
  · simp [hk, Ne.symm hk]

theorem exists_independent {r t : ℕ} (hr : 1 ≤ r) (Q : SimpleGraph (Fin r))
    [DecidableRel Q.Adj] (hQ : Q.edgeFinset.card ≤ t) :
    ∃ M : Finset (Fin r), (∀ i ∈ M, ∀ j ∈ M, ¬ Q.Adj i j) ∧ leastParts r t ≤ M.card := by
  obtain ⟨M, -, κ, hind, hlt, hsum⟩ := greedy_parts Q Finset.univ
  refine ⟨M, hind, ?_⟩
  have hpos : 1 ≤ M.card := by
    have := hlt ⟨0, hr⟩ (Finset.mem_univ _)
    omega
  refine leastParts_le hpos (fun i => ⟨κ i, hlt i (Finset.mem_univ _)⟩) ?_
  have h1 := two_mul_pairsTogether fun i => (⟨κ i, hlt i (Finset.mem_univ _)⟩ : Fin M.card)
  simp only [Fin.mk.injEq] at h1
  have h2 : ∑ i, (Finset.univ.filter fun j => Q.Adj i j).card = 2 * Q.edgeFinset.card := by
    rw [← Q.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun i _ => by rw [← Q.card_neighborFinset_eq_degree,
      Q.neighborFinset_eq_filter]
  omega

theorem colorable_of_budget {V : Type u} {r t N : ℕ} (hr : 1 ≤ r) (hN : 2 * t ≤ N)
    (G : SimpleGraph V) (hloc : ColorableUpTo r N G) (hdel : ColorableAfterDeleting r t G) :
    G.Colorable (2 * r - leastParts r t) := by
  classical
  obtain ⟨F, hF, ⟨a⟩⟩ := hdel
  let Y : Finset V := F.biUnion fun e => e.toFinset
  have hY : Y.card ≤ F.card * 2 := Finset.card_biUnion_le_card_mul _ _ 2 fun e _ => by
    rw [Sym2.card_toFinset]
    split_ifs <;> omega
  have hends : ∀ u v, s(u, v) ∈ F → u ∈ Y ∧ v ∈ Y := fun u v h =>
    ⟨Finset.mem_biUnion.mpr ⟨_, h, by simp⟩, Finset.mem_biUnion.mpr ⟨_, h, by simp⟩⟩
  obtain ⟨b⟩ := hloc Y (by omega)
  let β : V → Fin r := fun v => if h : v ∈ Y then b ⟨v, h⟩ else a v
  have hβ : ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → β u ≠ β v := by
    intro u hu v hv huv
    simp only [β, hu, hv, dite_eq_left]
    exact b.valid huv
  let Q : SimpleGraph (Fin r) := fromEdgeSet (F.image (Sym2.map β) : Finset (Sym2 (Fin r)))
  have hQ : Q.edgeFinset.card ≤ t := by
    refine (Finset.card_le_card (t := F.image (Sym2.map β)) ?_).trans
      (Finset.card_image_le.trans hF)
    intro e he
    rw [mem_edgeFinset, edgeSet_fromEdgeSet] at he
    exact he.1
  obtain ⟨M, hind, hM⟩ := exists_independent hr Q (by convert hQ)
  let c : V → Fin r ⊕ {i : Fin r // i ∉ M} := fun v =>
    if h : v ∈ Y ∧ β v ∉ M then Sum.inr ⟨β v, h.2⟩ else Sum.inl (a v)
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v huv
    by_cases hu : u ∈ Y ∧ β u ∉ M <;> by_cases hv : v ∈ Y ∧ β v ∉ M
    · simp only [c, hu, hv, dite_eq_left, ne_eq, Sum.inr.injEq, Subtype.mk.injEq, not_false_eq_true,
        and_self]
      exact hβ u hu.1 v hv.1 huv
    · simp only [c, dite_eq_left hu, dite_eq_right hv]
      exact Sum.inr_ne_inl
    · simp only [c, dite_eq_right hu, dite_eq_left hv]
      exact Sum.inl_ne_inr
    · simp only [c, dite_eq_right hu, dite_eq_right hv]
      intro he
      by_cases hmem : s(u, v) ∈ F
      · obtain ⟨huY, hvY⟩ := hends u v hmem
        have huM : β u ∈ M := by
          by_contra h
          exact hu ⟨huY, h⟩
        have hvM : β v ∈ M := by
          by_contra h
          exact hv ⟨hvY, h⟩
        refine hind _ huM _ hvM ?_
        rw [fromEdgeSet_adj]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, rfl⟩), hβ u huY v hvY huv⟩
      · refine a.valid (v := u) (w := v) ?_ (Sum.inl_injective he)
        rw [deleteEdges_adj]
        exact ⟨huv, hmem⟩
  have hcol := (Coloring.mk c fun {u v} h => hc u v h).colorable
  refine hcol.mono ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]
  have := Finset.card_le_univ M
  rw [Fintype.card_fin] at this
  omega

theorem not_isAdmissible {V : Type u} [Fintype V] {r : ℕ} {g : ℕ → ℕ} (G : SimpleGraph V)
    (hG : ¬ G.Colorable (r + 1))
    (h : ∀ S : Finset V, ∃ F : Finset (Sym2 V), F.card ≤ g S.card ∧
      ∃ c : V → Fin r, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → s(u, v) ∉ F → c u ≠ c v) :
    ¬ IsAdmissible r g := by
  classical
  intro hadm
  let e := Fintype.equivFin V
  have key := hadm _ (G.comap e.symm) ?_
  · have hcast : (r + 1 : ℕ∞) = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [hcast, chromaticNumber_le_iff_colorable] at key
    obtain ⟨C⟩ := key
    refine hG ⟨Coloring.mk (fun v => C (e v)) fun {u v} huv => C.valid ?_⟩
    simpa using huv
  · intro H
    let φ : H.verts → V := fun x => e.symm x.1
    have hφ : Function.Injective φ := e.symm.injective.comp Subtype.val_injective
    have hS : (Finset.univ.image φ).card = Fintype.card H.verts := by
      rw [Finset.card_image_of_injective _ hφ, Finset.card_univ]
    obtain ⟨F, hF, c, hc⟩ := h (Finset.univ.image φ)
    refine ⟨H.coe.edgeFinset.filter fun x => x.map φ ∈ F, Finset.filter_subset _ _, ?_, ?_⟩
    · have h1 : (H.coe.edgeFinset.filter fun x => x.map φ ∈ F).card ≤ F.card :=
        Finset.card_le_card_of_injOn (Sym2.map φ) (fun x hx => (Finset.mem_filter.mp hx).2)
          (Sym2.map.injective hφ).injOn
      rw [hS] at hF
      exact h1.trans hF
    · rw [chromaticNumber_le_iff_colorable]
      refine ⟨Coloring.mk (fun x => c (φ x)) fun {x y} hxy => ?_⟩
      rw [deleteEdges_adj] at hxy
      refine hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ y)) (H.adj_sub hxy.1) fun hmem => hxy.2 ?_
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨mem_edgeFinset.mpr hxy.1, hmem⟩

theorem not_isAdmissible_of_leastParts {r t N : ℕ} {g : ℕ → ℕ}
    (h : leastParts r t + 2 ≤ r) (hg : ∀ n, N < n → t ≤ g n) : ¬ IsAdmissible r g := by
  classical
  have hr : 1 ≤ r := by omega
  obtain ⟨G, h1, h2, h3⟩ := exists_layered t N hr
  refine not_isAdmissible G (fun hc => h3 (hc.mono (by omega))) fun S => ?_
  by_cases hS : S.card ≤ N
  · obtain ⟨c⟩ := h1 S hS
    refine ⟨∅, by simp, fun v => if hv : v ∈ S then c ⟨v, hv⟩ else ⟨0, hr⟩, ?_⟩
    intro u hu v hv huv _
    simp only [hu, hv, dite_eq_left]
    exact c.valid huv
  · obtain ⟨F, hF, ⟨c⟩⟩ := h2
    refine ⟨F, hF.trans (hg _ (by omega)), c, fun u _ v _ huv hn => c.valid ?_⟩
    rw [deleteEdges_adj]
    exact ⟨huv, hn⟩

theorem leastParts_two {r : ℕ} (hr : 4 ≤ r) : leastParts r 2 + 2 ≤ r := by
  have h := leastParts_le (r := r) (t := 2) (m := r - 2) (by omega)
    (fun i => ⟨if (i : ℕ) < 4 then i / 2 else i - 2, by split_ifs <;> omega⟩) (by
      unfold pairsTogether
      refine (Finset.card_le_card (t := {(⟨0, by omega⟩, ⟨1, by omega⟩),
        (⟨2, by omega⟩, ⟨3, by omega⟩)}) ?_).trans Finset.card_le_two
      rintro ⟨i, j⟩ hij
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hij
      simp only [Fin.mk.injEq] at h2
      simp only [Fin.lt_def] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      split_ifs at h2 <;> omega)
  omega

theorem leastParts_square (r : ℕ) : leastParts r (r * r) ≤ 1 := by
  refine leastParts_le le_rfl (fun _ => 0) ?_
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]

theorem two_le_leastParts_three_two : 2 ≤ leastParts 3 2 := by
  obtain ⟨h1, h2⟩ := leastParts_spec (r := 3) 2 (by norm_num)
  by_contra h
  have h3 : leastParts 3 2 = 1 := by omega
  rw [h3] at h2
  exact absurd h2 (by decide)

open scoped Classical in
theorem budget_on {n r : ℕ} {g : ℕ → ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ H : Subgraph G, ∃ E : Finset (Sym2 H.verts),
      E ⊆ H.coe.edgeFinset ∧ E.card ≤ g (Fintype.card H.verts) ∧
      chromaticNumber (H.coe.deleteEdges E) ≤ (r : ℕ∞)) (S : Finset (Fin n)) :
    ∃ F : Finset (Sym2 (Fin n)), F.card ≤ g S.card ∧
      ((G.deleteEdges (F : Set (Sym2 (Fin n)))).induce (S : Set (Fin n))).Colorable r := by
  obtain ⟨E, -, hcard, hcol⟩ := h ((⊤ : Subgraph G).induce (S : Set (Fin n)))
  have hS : Fintype.card ((⊤ : Subgraph G).induce (S : Set (Fin n))).verts = S.card :=
    Fintype.card_of_subtype
      (p := fun x => x ∈ ((⊤ : Subgraph G).induce (S : Set (Fin n))).verts) S fun x => Iff.rfl
  rw [hS] at hcard
  rw [chromaticNumber_le_iff_colorable] at hcol
  obtain ⟨c⟩ := hcol
  refine ⟨E.image (Sym2.map Subtype.val), Finset.card_image_le.trans hcard,
    ⟨Coloring.mk (fun x => c ⟨x.1, x.2⟩) fun {x y} hxy => c.valid ?_⟩⟩
  rw [comap_adj, deleteEdges_adj] at hxy
  rw [deleteEdges_adj]
  refine ⟨⟨x.2, y.2, hxy.1⟩, fun hmem => hxy.2 ?_⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)

theorem isAdmissible_of_le_one {r : ℕ} {g : ℕ → ℕ} (hg : ∀ n, g n ≤ 1) : IsAdmissible r g := by
  classical
  intro n G h
  obtain ⟨F, hF, ⟨a⟩⟩ := budget_on G h Finset.univ
  have hcast : (r + 1 : ℕ∞) = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast, chromaticNumber_le_iff_colorable]
  have ha : ∀ u v, G.Adj u v → s(u, v) ∉ F → a ⟨u, by simp⟩ ≠ a ⟨v, by simp⟩ := by
    intro u v huv hn
    refine a.valid ?_
    rw [comap_adj, deleteEdges_adj]
    exact ⟨huv, hn⟩
  have hx : F = ∅ ∨ ∃ x y, F = {s(x, y)} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hF.trans (hg _)) with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      induction e using Sym2.ind with
      | h x y => exact Or.inr ⟨x, y, he⟩
  rcases hx with rfl | ⟨x, y, rfl⟩
  · exact Colorable.mono (Nat.le_succ r)
      ⟨Coloring.mk (fun v => a ⟨v, by simp⟩) fun {u v} huv => ha u v huv (by simp)⟩
  · refine ⟨Coloring.mk
      (fun v => if v = x then Fin.last r else (a ⟨v, by simp⟩).castSucc) fun {u v} huv => ?_⟩
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) huv.ne
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · intro he
      refine ha u v huv ?_ (Fin.castSucc_injective _ he)
      rw [Finset.mem_singleton, Sym2.eq_iff]
      rintro (⟨h3, -⟩ | ⟨-, h3⟩)
      · exact h1 h3
      · exact h2 h3

theorem isAdmissible_three {g : ℕ → ℕ} (hmono : Monotone g) (h4 : g 4 = 0)
    (hg : ∀ n, g n ≤ 2) : IsAdmissible 3 g := by
  classical
  intro n G h
  have hloc : ColorableUpTo 3 4 G := by
    intro S hS
    obtain ⟨F, hF, hcol⟩ := budget_on G h S
    have h0 : F = ∅ := by
      have := hmono hS
      exact Finset.card_eq_zero.mp (by omega)
    subst h0
    simpa using hcol
  have hdel : ColorableAfterDeleting 3 2 G := by
    obtain ⟨F, hF, ⟨a⟩⟩ := budget_on G h Finset.univ
    refine ⟨F, hF.trans (hg _),
      ⟨Coloring.mk (fun v => a ⟨v, by simp⟩) fun {u v} huv => a.valid ?_⟩⟩
    exact huv
  have hcol := colorable_of_budget (by norm_num) (by norm_num) G hloc hdel
  have h2 := two_le_leastParts_three_two
  have hcast : ((3 : ℕ) + 1 : ℕ∞) = ((4 : ℕ) : ℕ∞) := by norm_num
  rw [hcast, chromaticNumber_le_iff_colorable]
  exact hcol.mono (by omega)

def withEdge {W : Type u} (G : SimpleGraph W) : SimpleGraph (Fin 2 ⊕ W) where
  Adj x y := x ≠ y ∧ ∀ a b, x = Sum.inr a → y = Sum.inr b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b ha hb => (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem withEdge_not_colorable {W : Type u} {G : SimpleGraph W} (hG : ¬ G.Colorable 2) :
    ¬ (withEdge G).Colorable 4 := by
  classical
  rintro ⟨C⟩
  have hpq : C (Sum.inl 0) ≠ C (Sum.inl 1) := C.valid ⟨by simp, by simp⟩
  have hcard : ∀ p q : Fin 4, p ≠ q → Fintype.card {k : Fin 4 // k ≠ p ∧ k ≠ q} = 2 := by decide
  have hout : ∀ (i : Fin 2) (w : W), C (Sum.inr w) ≠ C (Sum.inl i) := fun i w =>
    C.valid ⟨by simp, by simp⟩
  have hcol := (Coloring.mk (G := G)
    (fun w => (⟨C (Sum.inr w), hout 0 w, hout 1 w⟩ :
      {k : Fin 4 // k ≠ C (Sum.inl 0) ∧ k ≠ C (Sum.inl 1)}))
    fun {u v} huv he => C.valid (v := Sum.inr u) (w := Sum.inr v)
      ⟨by simpa using huv.ne, by
        intro a b ha hb
        rw [← Sum.inr_injective ha, ← Sum.inr_injective hb]
        exact huv⟩ (congrArg Subtype.val he)).colorable
  rw [hcard _ _ hpq] at hcol
  exact hG hcol

theorem not_isAdmissible_three {g : ℕ → ℕ} {N : ℕ} (hmono : Monotone g) (h4 : 1 ≤ g 4)
    (hN : 2 ≤ g N) : ¬ IsAdmissible 3 g := by
  classical
  obtain ⟨G, h1, h2, h3⟩ := exists_layered (r := 2) 1 N (by norm_num)
  have hone : leastParts 2 1 ≤ 1 := leastParts_le le_rfl (fun _ => 0) (by decide)
  have hG : ¬ G.Colorable 2 := fun hc => h3 (hc.mono (by omega))
  refine not_isAdmissible (withEdge G) (withEdge_not_colorable hG) fun S => ?_
  have build : ∀ (F : Finset (Sym2 (Fin 2 × Fin 2 × Fin (N + 1))))
      (c : Fin 2 × Fin 2 × Fin (N + 1) → Fin 2), F.card + 1 ≤ g S.card →
      (∀ u v, Sum.inr u ∈ S → Sum.inr v ∈ S → G.Adj u v → s(u, v) ∉ F → c u ≠ c v) →
      ∃ F' : Finset (Sym2 (Fin 2 ⊕ (Fin 2 × Fin 2 × Fin (N + 1)))), F'.card ≤ g S.card ∧
        ∃ c' : Fin 2 ⊕ (Fin 2 × Fin 2 × Fin (N + 1)) → Fin 3, ∀ x ∈ S, ∀ y ∈ S,
          (withEdge G).Adj x y → s(x, y) ∉ F' → c' x ≠ c' y := by
    intro F c hF hc
    refine ⟨insert s(Sum.inl 0, Sum.inl 1) (F.image (Sym2.map Sum.inr)),
      (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le 1).trans hF),
      Sum.elim (fun _ => Fin.last 2) (fun w => (c w).castSucc), ?_⟩
    rintro (i | u) hx (j | v) hy hxy hn
    · exfalso
      apply hn
      have hij : i ≠ j := fun h => hxy.1 (by rw [h])
      apply Finset.mem_insert.mpr
      left
      fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · intro he
      refine hc u v hx hy (hxy.2 u v rfl rfl) (fun hmem => hn ?_) (Fin.castSucc_injective _ he)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
  by_cases hsmall : S.card ≤ 3
  · obtain ⟨f⟩ : Nonempty (S ↪ Fin 3) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hsmall)
    refine ⟨∅, by simp, fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0, ?_⟩
    intro x hx y hy hxy _ he
    simp only [hx, hy, dite_eq_left] at he
    exact hxy.1 (congrArg Subtype.val (f.injective he))
  · by_cases hS : S.card ≤ N
    · obtain ⟨c⟩ := h1 (S.preimage Sum.inr Sum.inr_injective.injOn)
        ((Finset.card_le_card_of_injOn Sum.inr (fun w hw => by simpa using hw)
          Sum.inr_injective.injOn).trans hS)
      refine build ∅ (fun w => if hw : Sum.inr w ∈ S then c ⟨w, by simpa using hw⟩ else 0) ?_ ?_
      · have := hmono (show 4 ≤ S.card by omega)
        simp only [Finset.card_empty]
        omega
      · intro u v hu hv huv _
        simp only [hu, hv, dite_eq_left]
        exact c.valid huv
    · obtain ⟨F, hF, ⟨c⟩⟩ := h2
      refine build F c ?_ fun u v _ _ huv hn => c.valid ?_
      · have := hmono (show N ≤ S.card by omega)
        omega
      · rw [deleteEdges_adj]
        exact ⟨huv, hn⟩

theorem constant_budgets :
    (∀ r t N : ℕ, 1 ≤ r → 2 * t ≤ N →
      (∀ (V : Type u) (G : SimpleGraph V), ColorableUpTo r N G → ColorableAfterDeleting r t G →
        G.chromaticNumber ≤ (2 * r - leastParts r t : ℕ)) ∧
      ∃ G : SimpleGraph (Fin r × Fin r × Fin (N + 1)), ColorableUpTo r N G ∧
        ColorableAfterDeleting r t G ∧ G.chromaticNumber = (2 * r - leastParts r t : ℕ)) ∧
    (∀ (r : ℕ) (g : ℕ → ℕ), 4 ≤ r → Monotone g → (IsAdmissible r g ↔ ∀ n, g n ≤ 1)) ∧
    (∀ g : ℕ → ℕ, Monotone g →
      (IsAdmissible 3 g ↔ (∀ n, g n ≤ 1) ∨ (g 4 = 0 ∧ ∀ n, g n ≤ 2))) ∧
    (∀ (r : ℕ) (g : ℕ → ℕ), 3 ≤ r → Tendsto g atTop atTop → ¬ IsAdmissible r g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t N hr hN
    have upper : ∀ (V : Type u) (G : SimpleGraph V), ColorableUpTo r N G →
        ColorableAfterDeleting r t G → G.chromaticNumber ≤ (2 * r - leastParts r t : ℕ) :=
      fun V G h1 h2 => chromaticNumber_le_iff_colorable.mpr (colorable_of_budget hr hN G h1 h2)
    refine ⟨upper, ?_⟩
    obtain ⟨G, h1, h2, h3⟩ := exists_layered t N hr
    refine ⟨G, h1, h2, le_antisymm
      (chromaticNumber_le_iff_colorable.mpr (colorable_of_budget hr hN G h1 h2)) ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have h4 := leastParts_le_self t hr
    apply h3
    rw [← chromaticNumber_le_iff_colorable]
    have h5 : 2 * r - leastParts r t = (2 * r - leastParts r t - 1) + 1 := by omega
    rw [h5] at hlt
    exact Order.le_of_lt_add_one (by exact_mod_cast hlt)
  · intro r g hr hmono
    refine ⟨fun hadm n => ?_, isAdmissible_of_le_one⟩
    by_contra hn
    refine not_isAdmissible_of_leastParts (N := n) (leastParts_two hr) (fun k hk => ?_) hadm
    have := hmono hk.le
    omega
  · intro g hmono
    constructor
    · intro hadm
      by_contra hno
      rw [not_or, not_forall, not_and_or, not_forall] at hno
      obtain ⟨⟨n, hn⟩, h4 | ⟨k, hk⟩⟩ := hno
      · exact not_isAdmissible_three (N := n) hmono (by omega) (by omega) hadm
      · refine not_isAdmissible_of_leastParts (r := 3) (t := 3) (N := k) ?_ (fun l hl => ?_) hadm
        · have : leastParts 3 3 ≤ 1 := leastParts_le le_rfl (fun _ => 0) (by decide)
          omega
        · have := hmono hl.le
          omega
    · rintro (h | ⟨h4, h⟩)
      · exact isAdmissible_of_le_one h
      · exact isAdmissible_three hmono h4 h
  · intro r g hr hlim
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (r * r))
    refine not_isAdmissible_of_leastParts (N := N) (t := r * r) ?_ fun n hn => hN n hn.le
    have := leastParts_square r
    omega

end Erdos1092.ConstantBudgets
