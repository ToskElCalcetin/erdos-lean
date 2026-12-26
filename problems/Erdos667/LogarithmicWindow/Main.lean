import Mathlib

namespace Erdos667.LogarithmicWindow

open SimpleGraph Filter

def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

noncomputable def window (p : ℕ) : ℕ := ⌈3 * Real.logb 2 (p : ℝ)⌉₊ + 2

noncomputable def strictSteps (p : ℕ) : ℕ :=
  {q : ℕ | 1 ≤ q ∧ q ≤ (p - 1).choose 2 ∧ c p q < c p (q + 1)}.ncard

section Deletion

variable {V : Type} [DecidableEq V]

def pairsIn (S : Finset V) : Finset (Sym2 V) := S.offDiag.image Sym2.mk.uncurry

lemma mem_pairsIn {S : Finset V} {a b : V} : s(a, b) ∈ pairsIn S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  unfold pairsIn
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair,
    Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, hxy.symm⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma card_pairsIn (S : Finset V) : (pairsIn S).card = S.card.choose 2 :=
  Sym2.card_image_offDiag S

lemma induce_ncard (G : SimpleGraph V) (S : Finset V) [DecidablePred fun e => e ∈ G.edgeSet] :
    (G.induce (S : Set V)).edgeSet.ncard
      = ((pairsIn S).filter (fun e => e ∈ G.edgeSet)).card := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(S : Set V) → V)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_coe_finset]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_image, Finset.coe_filter, Set.mem_setOf_eq, mem_pairsIn, mem_edgeSet]
    constructor
    · rintro ⟨e', he', h⟩
      induction e' using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, comap_adj] at he'
        rw [Sym2.map_mk, Sym2.eq_iff] at h
        have hx : (x : V) ∈ S := x.2
        have hy : (y : V) ∈ S := y.2
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact ⟨⟨hx, hy, he'.ne⟩, he'⟩
        · rw [← h1, ← h2]
          exact ⟨⟨hy, hx, he'.ne.symm⟩, he'.symm⟩
    · rintro ⟨⟨ha, hb, -⟩, h⟩
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩

variable {E : Type} [DecidableEq E]

noncomputable def wt (ρ : ℝ) (X R : Finset E) : ℝ :=
  ρ ^ R.card * (1 - ρ) ^ (X \ R).card

lemma wt_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (X R : Finset E) : 0 ≤ wt ρ X R :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma sum_wt (ρ : ℝ) (X : Finset E) : ∑ R ∈ X.powerset, wt ρ X R = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow ρ (1 - ρ) X
  rw [show ρ + (1 - ρ) = 1 by ring, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun R hR => ?_
  unfold wt
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hR)]

lemma prob_le [Fintype E] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {D P : Finset E} (hP : P ⊆ D) :
    ∑ R : Finset E, (if R ∩ D = P then wt ρ Finset.univ R else 0)
      ≤ ρ ^ P.card * (1 - ρ) ^ (D \ P).card := by
  rw [← Finset.sum_filter]
  set S := (Finset.univ : Finset (Finset E)).filter (fun R => R ∩ D = P) with hS
  have hinj : Set.InjOn (fun R => R \ D) (S : Set (Finset E)) := by
    intro R hR R' hR' h
    have e1 := (Finset.mem_filter.1 hR).2
    have e2 := (Finset.mem_filter.1 hR').2
    simp only at h
    rw [← Finset.sdiff_union_inter R D, ← Finset.sdiff_union_inter R' D, h, e1, e2]
  have hterm : ∀ R ∈ S, wt ρ Finset.univ R
      = ρ ^ P.card * (1 - ρ) ^ (D \ P).card * wt ρ Dᶜ (R \ D) := by
    intro R hR
    have hR2 := (Finset.mem_filter.1 hR).2
    have c1 : R.card = P.card + (R \ D).card := by
      rw [← hR2, Finset.card_inter_add_card_sdiff]
    have c2 : (Finset.univ \ R).card = (D \ P).card + (Dᶜ \ (R \ D)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        have ha : a ∈ R ∩ D ↔ a ∈ P := by rw [hR2]
        simp only [Finset.mem_inter] at ha
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, Finset.mem_compl]
        tauto
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_sdiff, Finset.mem_compl] at ha hb
        exact hb.1 ha.1
    unfold wt
    rw [c1, c2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hnn : 0 ≤ ρ ^ P.card * (1 - ρ) ^ (D \ P).card :=
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  refine mul_le_of_le_one_right hnn ?_
  rw [← Finset.sum_image (f := fun R => wt ρ Dᶜ R) hinj, ← sum_wt ρ Dᶜ]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun R _ _ => wt_nonneg h0 h1 _ _)
  intro T hT
  obtain ⟨R, -, rfl⟩ := Finset.mem_image.1 hT
  refine Finset.mem_powerset.2 fun a ha => ?_
  exact Finset.mem_compl.2 (Finset.mem_sdiff.1 ha).2

end Deletion

lemma exists_good {N p r m : ℕ} {ρ n : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hn : 0 < n)
    (hA : (N : ℝ) ^ p * (2 ^ (p.choose 2) * ρ ^ (r + 1)) ≤ n / 4)
    (hB : (N : ℝ) ^ m * (1 - ρ) ^ (m.choose 2) ≤ 1 / 4) :
    ∃ R : Finset (Sym2 (Fin N)), (∀ T : Finset (Fin N), T.card = m → (R ∩ pairsIn T).Nonempty) ∧
      (((Finset.powersetCard p (Finset.univ : Finset (Fin N))).filter
        (fun S => r + 1 ≤ (R ∩ pairsIn S).card)).card : ℝ) < n := by
  have hd : 0 ≤ 1 - ρ := by linarith
  let bad : Finset (Sym2 (Fin N)) → ℝ := fun R =>
    ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin N)),
      ∑ D ∈ Finset.powersetCard (r + 1) (pairsIn S), if R ∩ D = D then 1 else 0
  let ind : Finset (Sym2 (Fin N)) → ℝ := fun R =>
    ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
      if R ∩ pairsIn T = ∅ then 1 else 0
  have cardN : ∀ k, ((Finset.powersetCard k (Finset.univ : Finset (Fin N))).card : ℝ)
      ≤ (N : ℝ) ^ k := by
    intro k
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow N k
  have bad_le : ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * bad R ≤ n / 4 := by
    refine le_trans ?_ hA
    simp only [bad, Finset.mul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin N)),
        ∑ R : Finset (Sym2 (Fin N)), ∑ D ∈ Finset.powersetCard (r + 1) (pairsIn S),
          wt ρ Finset.univ R * (if R ∩ D = D then 1 else 0)
        ≤ 2 ^ (p.choose 2) * ρ ^ (r + 1) := by
      intro S hS
      rw [Finset.sum_comm]
      have : ∀ D ∈ Finset.powersetCard (r + 1) (pairsIn S),
          ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * (if R ∩ D = D then 1 else 0)
            ≤ ρ ^ (r + 1) := by
        intro D hD
        have := prob_le h0 h1 (Finset.Subset.refl D)
        rw [Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one,
          (Finset.mem_powersetCard.1 hD).2] at this
        simpa only [mul_ite, mul_one, mul_zero] using this
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 _)
      have hc : (Finset.powersetCard (r + 1) (pairsIn S)).card ≤ 2 ^ (p.choose 2) := by
        rw [← (Finset.mem_powersetCard.1 hS).2, ← card_pairsIn, ← Finset.card_powerset]
        exact Finset.card_le_card fun T hT =>
          Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hT).1
      exact_mod_cast hc
    refine (Finset.sum_le_sum inner).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cardN p) (by positivity)
  have ind_le : ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * ind R ≤ 1 / 4 := by
    refine le_trans ?_ hB
    simp only [ind, Finset.mul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        ∑ R : Finset (Sym2 (Fin N)),
          wt ρ Finset.univ R * (if R ∩ pairsIn T = ∅ then 1 else 0)
        ≤ (1 - ρ) ^ (m.choose 2) := by
      intro T hT
      have := prob_le h0 h1 (Finset.empty_subset (pairsIn T))
      rw [Finset.sdiff_empty, Finset.card_empty, pow_zero, one_mul, card_pairsIn,
        (Finset.mem_powersetCard.1 hT).2] at this
      simpa only [mul_ite, mul_one, mul_zero] using this
    refine (Finset.sum_le_sum inner).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cardN m) (pow_nonneg hd _)
  have bad0 : ∀ R, 0 ≤ bad R := fun R => Finset.sum_nonneg fun S _ =>
    Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num
  have ind0 : ∀ R, 0 ≤ ind R := fun R => Finset.sum_nonneg fun S _ => by
    split_ifs <;> norm_num
  obtain ⟨R, hR⟩ : ∃ R : Finset (Sym2 (Fin N)), bad R + n * ind R < n := by
    by_contra hcon
    push Not at hcon
    have h2 : ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * n
        ≤ ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * (bad R + n * ind R) :=
      Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hcon R) (wt_nonneg h0 h1 _ _)
    have h3 := sum_wt ρ (Finset.univ : Finset (Sym2 (Fin N)))
    rw [Finset.powerset_univ] at h3
    rw [← Finset.sum_mul, h3, one_mul] at h2
    have h4 : ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * (bad R + n * ind R)
        = ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * bad R
          + n * ∑ R : Finset (Sym2 (Fin N)), wt ρ Finset.univ R * ind R := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => by ring
    rw [h4] at h2
    nlinarith
  refine ⟨R, ?_, ?_⟩
  · intro T hT
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have hmem : T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT⟩
    have h2 : (1 : ℝ) ≤ ind R := by
      have := Finset.single_le_sum (f := fun T : Finset (Fin N) =>
        if R ∩ pairsIn T = ∅ then (1 : ℝ) else 0) (fun T _ => by
          split_ifs <;> norm_num) hmem
      simpa only [hE, if_true] using this
    nlinarith [bad0 R]
  · refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg hn.le (ind0 R))) hR)
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hS
    · obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq hS
      have hmem : D ∈ Finset.powersetCard (r + 1) (pairsIn S) :=
        Finset.mem_powersetCard.2 ⟨hD.trans Finset.inter_subset_right, hDc⟩
      have := Finset.single_le_sum (f := fun D : Finset (Sym2 (Fin N)) =>
        if R ∩ D = D then (1 : ℝ) else 0) (fun D _ => by
          split_ifs <;> norm_num) hmem
      simpa only [Finset.inter_eq_right.2 (hD.trans Finset.inter_subset_left), if_true] using this
    · exact Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num

lemma sparse_graph {n p q r m : ℕ} {ρ : ℝ} (hp : 1 ≤ p) (hqr : q + r ≤ p.choose 2) (hn : 1 ≤ n)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hA : ((2 * n : ℕ) : ℝ) ^ p * (2 ^ (p.choose 2) * ρ ^ (r + 1)) ≤ n / 4)
    (hB : ((2 * n : ℕ) : ℝ) ^ m * (1 - ρ) ^ (m.choose 2) ≤ 1 / 4) :
    ∃ G : SimpleGraph (Fin n), LocallyDense p q G ∧ G.CliqueFree m := by
  classical
  obtain ⟨R, hR1, hR2⟩ := exists_good (N := 2 * n) h0 h1 (by exact_mod_cast hn) hA hB
  set B := (Finset.powersetCard p (Finset.univ : Finset (Fin (2 * n)))).filter
        (fun S => r + 1 ≤ (R ∩ pairsIn S).card) with hBdef
  have hBn : B.card < n := by exact_mod_cast hR2
  have hne : ∀ S ∈ B, ∃ v, v ∈ S := fun S hS => by
    have := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2
    exact Finset.card_pos.1 (by omega)
  haveI : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  choose! g hg using hne
  have hXc : n ≤ (B.image g)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_image_le (s := B) (f := g)
    omega
  obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq hXc
  let f : Fin n ↪ Fin (2 * n) := (W.orderEmbOfFin hWc).toEmbedding
  have hf : ∀ a, ¬ ∃ S, S ∈ B ∧ g S = f a := by
    rintro a ⟨S, hS, hSa⟩
    have := Finset.mem_compl.1 (hW (Finset.orderEmbOfFin_mem W hWc a))
    exact this (Finset.mem_image.2 ⟨S, hS, hSa⟩)
  let G : SimpleGraph (Fin n) := fromEdgeSet {e | e.map f ∉ R}
  have hG : ∀ a b, G.Adj a b ↔ s(f a, f b) ∉ R ∧ a ≠ b := fun a b => by
    simp [G, fromEdgeSet_adj]
  refine ⟨G, ?_, ?_⟩
  · intro S hS
    have hmapc : (S.map f).card = p := by rw [Finset.card_map, hS]
    have hnb : S.map f ∉ B := by
      intro hSB
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (hg _ hSB)
      exact hf a ⟨_, hSB, ha.symm⟩
    have hle : (R ∩ pairsIn (S.map f)).card ≤ r := by
      by_contra hcon
      exact hnb (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hmapc⟩,
        by omega⟩)
    have hle2 : ((pairsIn S).filter (fun e => e ∉ G.edgeSet)).card ≤ r := by
      refine le_trans (Finset.card_le_card_of_injOn (Sym2.map f) ?_
        (Sym2.map.injective f.injective).injOn) hle
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro he
        obtain ⟨he1, he2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        rw [mem_edgeSet, hG] at he2
        obtain ⟨ha, hb, hab⟩ := mem_pairsIn.1 he1
        refine Finset.mem_coe.2 (Finset.mem_inter.2 ⟨?_, ?_⟩)
        · by_contra hcon
          exact he2 ⟨hcon, hab⟩
        · exact mem_pairsIn.2 ⟨Finset.mem_map_of_mem f ha, Finset.mem_map_of_mem f hb,
            fun h => hab (f.injective h)⟩
    have hcard := Finset.card_filter_add_card_filter_not (s := pairsIn S) (fun e => e ∈ G.edgeSet)
    rw [card_pairsIn, hS] at hcard
    rw [induce_ncard]
    omega
  · intro T hT
    obtain ⟨e, he⟩ := hR1 (T.map f) (by rw [Finset.card_map, hT.card_eq])
    obtain ⟨he1, he2⟩ := Finset.mem_inter.1 he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hx, hy, hxy⟩ := mem_pairsIn.1 he2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      exact ((hG a b).1 (hT.isClique ha hb (fun h => hxy (h ▸ rfl)))).1 he1

section Stages

variable {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]

def outer (Y W : Finset V) : Finset (Sym2 V) :=
  F.edgeFinset.filter (fun e => e ∈ W.sym2 ∧ e ∉ Y.sym2)

noncomputable def pot (b : ℝ) (Y W : Finset V) : ℝ := ((outer F Y W).card : ℝ) - b * W.card

lemma mem_outer {Y W : Finset V} {v x : V} :
    s(v, x) ∈ outer F Y W ↔ F.Adj v x ∧ (v ∈ W ∧ x ∈ W) ∧ ¬ (v ∈ Y ∧ x ∈ Y) := by
  simp only [outer, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mk_mem_sym2_iff]

lemma outer_mono {Y W W' : Finset V} (h : W ⊆ W') : outer F Y W ⊆ outer F Y W' := by
  intro e
  induction e using Sym2.ind with
  | _ v x =>
    rw [mem_outer, mem_outer]
    exact fun hh => ⟨hh.1, ⟨h hh.2.1.1, h hh.2.1.2⟩, hh.2.2⟩

lemma outer_sdiff {Y Y' W W' : Finset V} (hY : Y' ⊆ Y) :
    outer F Y W' \ outer F Y W ⊆ outer F Y' W' \ outer F Y' W := by
  intro e
  induction e using Sym2.ind with
  | _ v x =>
    have h1 := @hY v
    have h2 := @hY x
    simp only [Finset.mem_sdiff, mem_outer]
    tauto

variable {F}

lemma pot_sub {b : ℝ} {Y W W' : Finset V} (h : W ⊆ W') :
    pot F b Y W' - pot F b Y W
      = ((outer F Y W' \ outer F Y W).card : ℝ) - b * ((W'.card : ℝ) - W.card) := by
  have := Finset.card_sdiff_add_card_eq_card (outer_mono F (Y := Y) h)
  have h2 : ((outer F Y W').card : ℝ)
      = (outer F Y W' \ outer F Y W).card + (outer F Y W).card := by exact_mod_cast this.symm
  unfold pot
  rw [h2]
  ring

lemma pot_gain {b : ℝ} {Y Y' W W' : Finset V} (hY : Y' ⊆ Y) (hW : W ⊆ W') :
    pot F b Y W' - pot F b Y W ≤ pot F b Y' W' - pot F b Y' W := by
  rw [pot_sub hW, pot_sub hW]
  have : ((outer F Y W' \ outer F Y W).card : ℝ) ≤ (outer F Y' W' \ outer F Y' W).card := by
    exact_mod_cast Finset.card_le_card (outer_sdiff F hY)
  linarith

lemma pot_gain_edge {b : ℝ} {Y Y' W W' : Finset V} {v x : V} (hY : Y' ⊆ Y) (hW : W ⊆ W')
    (hvx : F.Adj v x) (hv : v ∈ Y) (hx : x ∈ Y) (hvY : v ∉ Y') (hvW : v ∈ W') (hxW : x ∈ W')
    (hxn : x ∉ W) :
    pot F b Y W' - pot F b Y W + 1 ≤ pot F b Y' W' - pot F b Y' W := by
  rw [pot_sub hW, pot_sub hW]
  have hnot : s(v, x) ∉ outer F Y W' \ outer F Y W := by
    simp only [Finset.mem_sdiff, mem_outer]
    tauto
  have hsub : insert s(v, x) (outer F Y W' \ outer F Y W) ⊆ outer F Y' W' \ outer F Y' W := by
    refine Finset.insert_subset ?_ (outer_sdiff F hY)
    simp only [Finset.mem_sdiff, mem_outer]
    tauto
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  have : ((outer F Y W' \ outer F Y W).card : ℝ) + 1 ≤ (outer F Y' W' \ outer F Y' W).card := by
    exact_mod_cast hc
  linarith

variable (F)

def Reach (b : ℝ) (Y R : Finset V) (J : ℕ) (a : ℝ) : Prop :=
  ∀ W, R ⊆ W → ∀ y ∈ Y, ∃ W', W ⊆ W' ∧ y ∈ W' ∧
    ((W'.card = W.card + J ∧ pot F b Y W - (1 + a) ≤ pot F b Y W') ∨
      (W'.card < W.card + J ∧ pot F b Y W - 1 ≤ pot F b Y W'))

structure Stage (b : ℝ) (p : ℕ) (x : ℝ) (j : ℕ) where
  Y : Finset V
  R : Finset V
  J : ℕ
  a : ℝ
  nonempty : Y.Nonempty
  deg : ∀ y ∈ Y, 3 * (p : ℝ) * x ^ a ≤ ((Y.filter (F.Adj y)).card : ℝ)
  reach : Reach F b Y R J a
  fill : ∀ W, R ⊆ W → W.card ≤ p → p < W.card + J →
    ∃ W', W ⊆ W' ∧ W'.card = p ∧ pot F b ∅ W - j ≤ pot F b ∅ W'
  root : -(2 * (j : ℝ)) ≤ pot F b ∅ R
  small : R.card ≤ J
  a_nonneg : 0 ≤ a
  a_lt : a < 1
  J_ge : 2 ^ j ≤ J
  J_le : 2 * J ≤ p

variable {F}

lemma exists_new {T W : Finset V} {z : V} {p : ℕ} (hT : p ≤ T.card) (hz : z ∈ W) (hzT : z ∉ T)
    (hW : W.card ≤ p) : ∃ x ∈ T, x ∉ W := by
  by_contra hcon
  push Not at hcon
  have hsub : T ⊆ W.erase z := fun a ha =>
    Finset.mem_erase.2 ⟨fun h => hzT (h ▸ ha), hcon a ha⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_lt_of_mem hz
  omega

lemma reach_step {b a : ℝ} {Y R W Y' : Finset V} {J : ℕ} {w x : V} (hr : Reach F b Y R J a)
    (hR : R ⊆ W) (hw : w ∈ W) (hwY : w ∈ Y) (hxY : x ∈ Y) (hwx : F.Adj w x) (hxW : x ∉ W)
    (hY : Y' ⊆ Y) (hwY' : w ∉ Y') :
    ∃ W', W ⊆ W' ∧ x ∈ W' ∧
      ((W'.card = W.card + J ∧ pot F b Y' W - a ≤ pot F b Y' W') ∨
        (W'.card < W.card + J ∧ pot F b Y' W ≤ pot F b Y' W')) := by
  obtain ⟨W', hWW, hxW', h⟩ := hr W hR x hxY
  have hg := pot_gain_edge (b := b) hY hWW hwx hwY hxY hwY' (hWW hw) hxW' hxW
  refine ⟨W', hWW, hxW', ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by linarith⟩
  · exact Or.inr ⟨h1, by linarith⟩

lemma fill_many {b a : ℝ} {Y R : Finset V} {J p : ℕ} {z : V} (hr : Reach F b Y R J a)
    (hJ : 0 < J) (ha : 0 ≤ a) (hzY : z ∈ Y) (hzd : p ≤ (Y.filter (F.Adj z)).card) :
    ∀ k : ℕ, ∀ W : Finset V, p - W.card ≤ k → R ⊆ W → z ∈ W → W.card ≤ p →
      ∃ W', W ⊆ W' ∧ W'.card ≤ p ∧ p < W'.card + J ∧
        pot F b ∅ W - a * (((p - W.card) / J : ℕ) : ℝ) ≤ pot F b ∅ W' := by
  intro k
  induction k with
  | zero =>
    intro W hk _ _ hWp
    refine ⟨W, Finset.Subset.refl _, hWp, by omega, ?_⟩
    have : 0 ≤ a * (((p - W.card) / J : ℕ) : ℝ) := by positivity
    linarith
  | succ k ih =>
    intro W hk hRW hzW hWp
    by_cases hlt : p < W.card + J
    · refine ⟨W, Finset.Subset.refl _, hWp, hlt, ?_⟩
      have : 0 ≤ a * (((p - W.card) / J : ℕ) : ℝ) := by positivity
      linarith
    · obtain ⟨x, hx, hxW⟩ := exists_new hzd hzW (by simp) hWp
      obtain ⟨hxY, hzx⟩ := Finset.mem_filter.1 hx
      obtain ⟨W1, hWW1, hxW1, h1⟩ := reach_step hr hRW hzW hzY hxY hzx hxW
        (Finset.empty_subset Y) (Finset.notMem_empty z)
      have hlt1 : W.card < W1.card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hWW1 |>.2 ⟨x, hxW1, hxW⟩)
      have hle1 : W1.card ≤ W.card + J := by
        rcases h1 with h | h
        · exact h.1.le
        · exact h.1.le
      obtain ⟨W', hW1W', hW'p, hW'J, hpot⟩ := ih W1 (by omega) (hRW.trans hWW1) (hWW1 hzW)
        (by omega)
      refine ⟨W', hWW1.trans hW1W', hW'p, hW'J, le_trans ?_ hpot⟩
      rcases h1 with ⟨hc, hp⟩ | ⟨hc, hp⟩
      · have hdiv : (p - W.card) / J = (p - W1.card) / J + 1 := by
          rw [← Nat.add_div_right _ hJ]
          congr 1
          omega
        rw [hdiv]
        push_cast
        linarith
      · have hdiv : (p - W1.card) / J ≤ (p - W.card) / J := Nat.div_le_div_right (by omega)
        have : a * (((p - W1.card) / J : ℕ) : ℝ) ≤ a * (((p - W.card) / J : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hdiv) ha
        linarith

lemma nbr_ge {b x : ℝ} {p j : ℕ} (S : Stage F b p x j) (hx : 1 ≤ x) {y : V} (hy : y ∈ S.Y) :
    p ≤ (S.Y.filter (F.Adj y)).card := by
  have h1 := S.deg y hy
  have h2 : (1 : ℝ) ≤ x ^ S.a := Real.one_le_rpow hx S.a_nonneg
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have : (p : ℝ) ≤ (S.Y.filter (F.Adj y)).card := by nlinarith
  exact_mod_cast this

lemma fill_next {b x : ℝ} {p j u : ℕ} (S : Stage F b p x j) (hx : 1 ≤ x) {y : V}
    (hy : y ∈ S.Y) {R' : Finset V} (hR : S.R ⊆ R') (hyR : y ∈ R')
    (hu : ((u : ℝ) - 1) * S.a < 1) :
    ∀ W, R' ⊆ W → W.card ≤ p → p < W.card + u * S.J →
      ∃ W', W ⊆ W' ∧ W'.card = p ∧ pot F b ∅ W - ((j + 1 : ℕ) : ℝ) ≤ pot F b ∅ W' := by
  intro W hRW hWp hlt
  have hJ : 0 < S.J := lt_of_lt_of_le (by positivity) S.J_ge
  obtain ⟨W1, hWW1, hW1p, hW1J, h1⟩ := fill_many S.reach hJ S.a_nonneg hy (nbr_ge S hx hy)
    (p - W.card) W le_rfl (hR.trans hRW) (hRW hyR) hWp
  obtain ⟨W', hW1W', hW'p, h2⟩ := S.fill W1 (hR.trans (hRW.trans hWW1)) hW1p hW1J
  refine ⟨W', hWW1.trans hW1W', hW'p, ?_⟩
  have hdiv : (p - W.card) / S.J < u := by
    rw [Nat.div_lt_iff_lt_mul hJ]
    omega
  have hdiv' : (((p - W.card) / S.J : ℕ) : ℝ) ≤ (u : ℝ) - 1 := by
    have : (((p - W.card) / S.J : ℕ) : ℝ) + 1 ≤ u := by exact_mod_cast hdiv
    linarith
  have := mul_le_mul_of_nonneg_left hdiv' S.a_nonneg
  push_cast
  linarith

variable (F)

def ball (Y : Finset V) (y : V) : ℕ → Finset V
  | 0 => ∅
  | i + 1 => insert y (Y.filter (fun v => ∃ w ∈ ball Y y i, F.Adj w v))

variable {F}

lemma mem_ball_succ {Y : Finset V} {y v : V} {i : ℕ} :
    v ∈ ball F Y y (i + 1) ↔ v = y ∨ (v ∈ Y ∧ ∃ w ∈ ball F Y y i, F.Adj w v) := by
  simp [ball]

lemma ball_subset {Y : Finset V} {y : V} (hy : y ∈ Y) (i : ℕ) : ball F Y y i ⊆ Y := by
  cases i with
  | zero => exact Finset.empty_subset _
  | succ i =>
    intro v hv
    rcases mem_ball_succ.1 hv with rfl | h
    · exact hy
    · exact h.1

lemma ball_mono (Y : Finset V) (y : V) (i : ℕ) : ball F Y y i ⊆ ball F Y y (i + 1) := by
  induction i with
  | zero => exact Finset.empty_subset _
  | succ i ih =>
    intro v hv
    rcases mem_ball_succ.1 hv with h | ⟨h1, w, hw, hwv⟩
    · exact mem_ball_succ.2 (Or.inl h)
    · exact mem_ball_succ.2 (Or.inr ⟨h1, w, ih hw, hwv⟩)

lemma path {b a : ℝ} {Y R : Finset V} {J : ℕ} {y : V} (hr : Reach F b Y R J a) (hJ : 0 < J)
    (ha : 0 ≤ a) (hy : y ∈ Y) {W : Finset V} (hR : R ⊆ W) (hyW : y ∈ W) :
    ∀ i : ℕ, ∀ x, x ∈ ball F Y y (i + 1) → x ∉ ball F Y y i →
      ∃ W', W ⊆ W' ∧ x ∈ W' ∧
        ((W'.card = W.card + i * J ∧
            pot F b (Y \ ball F Y y i) W - i * a ≤ pot F b (Y \ ball F Y y i) W') ∨
          (W'.card < W.card + i * J ∧
            pot F b (Y \ ball F Y y i) W - ((i : ℝ) - 1) * a ≤
              pot F b (Y \ ball F Y y i) W')) := by
  intro i
  induction i with
  | zero =>
    intro x hx _
    have hxy : x = y := by
      rcases mem_ball_succ.1 hx with h | ⟨-, w, hw, -⟩
      · exact h
      · exact absurd hw (Finset.notMem_empty w)
    subst hxy
    exact ⟨W, Finset.Subset.refl _, hyW, Or.inl ⟨by simp, by simp⟩⟩
  | succ i ih =>
    intro x hx hxn
    rcases mem_ball_succ.1 hx with rfl | ⟨hxY, w, hw, hwx⟩
    · exact absurd (mem_ball_succ.2 (Or.inl rfl)) hxn
    have hwn : w ∉ ball F Y y i := fun h => hxn (mem_ball_succ.2 (Or.inr ⟨hxY, w, h, hwx⟩))
    obtain ⟨W1, hWW1, hwW1, h1⟩ := ih w hw hwn
    have hsub : Y \ ball F Y y (i + 1) ⊆ Y \ ball F Y y i :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (ball_mono Y y i)
    have hg := pot_gain (F := F) (b := b) hsub hWW1
    by_cases hxW1 : x ∈ W1
    · refine ⟨W1, hWW1, hxW1, Or.inr ⟨?_, ?_⟩⟩
      · have : W1.card ≤ W.card + i * J := by
          rcases h1 with h | h
          · exact h.1.le
          · exact h.1.le
        calc W1.card ≤ W.card + i * J := this
          _ < W.card + (i + 1) * J := by
            rw [Nat.succ_mul]
            omega
      · push_cast
        rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    · have hwY' : w ∉ Y \ ball F Y y (i + 1) := fun h => (Finset.mem_sdiff.1 h).2 hw
      obtain ⟨W', hW1W', hxW', h2⟩ := reach_step hr (hR.trans hWW1) hwW1
        (ball_subset hy _ hw) hxY hwx hxW1 Finset.sdiff_subset hwY'
      refine ⟨W', hWW1.trans hW1W', hxW', ?_⟩
      rw [Nat.succ_mul]
      push_cast
      rcases h1 with ⟨c1, h1⟩ | ⟨c1, h1⟩ <;> rcases h2 with ⟨c2, h2⟩ | ⟨c2, h2⟩
      · exact Or.inl ⟨by omega, by linarith⟩
      · exact Or.inr ⟨by omega, by linarith⟩
      · exact Or.inr ⟨by omega, by linarith⟩
      · exact Or.inr ⟨by omega, by linarith⟩

lemma climb {b a : ℝ} {Y R R' : Finset V} {J p i : ℕ} {y z : V} (hr : Reach F b Y R J a)
    (hJ : 0 < J) (ha : 0 ≤ a) (hy : y ∈ Y) (hR : R ⊆ R') (hyR : y ∈ R') (hia : i * a ≤ 1)
    (hzY : z ∈ Y) (hzb : z ∉ ball F Y y i)
    (hzd : p ≤ ((ball F Y y (i + 1) \ ball F Y y i).filter (F.Adj z)).card) :
    ∀ k : ℕ, ∀ W : Finset V, p - W.card ≤ k → R' ⊆ W → z ∈ W → W.card ≤ p →
      ∃ W', W ⊆ W' ∧ W'.card ≤ p ∧ p < W'.card + (i + 1) * J ∧ pot F b ∅ W ≤ pot F b ∅ W' := by
  intro k
  induction k with
  | zero =>
    intro W hk _ _ hWp
    refine ⟨W, Finset.Subset.refl _, hWp, ?_, le_rfl⟩
    have : 0 < (i + 1) * J := Nat.mul_pos (Nat.succ_pos i) hJ
    omega
  | succ k ih =>
    intro W hk hRW hzW hWp
    by_cases hlt : p < W.card + (i + 1) * J
    · exact ⟨W, Finset.Subset.refl _, hWp, hlt, le_rfl⟩
    · obtain ⟨x, hx, hxW⟩ := exists_new hzd hzW (by simp) hWp
      obtain ⟨hxS, hzx⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hxS
      have hxY : x ∈ Y := ball_subset hy _ hx1
      obtain ⟨W1, hWW1, hxW1, h1⟩ := path hr hJ ha hy (hR.trans hRW) (hRW hyR) i x hx1 hx2
      have hlt1 : W.card < W1.card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hWW1 |>.2 ⟨x, hxW1, hxW⟩)
      have hle1 : W1.card ≤ W.card + i * J := by
        rcases h1 with h | h
        · exact h.1.le
        · exact h.1.le
      rw [Nat.succ_mul] at hlt
      have hg := pot_gain_edge (F := F) (b := b) (Y := Y \ ball F Y y i) (Y' := ∅)
        (Finset.empty_subset _) hWW1 hzx (Finset.mem_sdiff.2 ⟨hzY, hzb⟩)
        (Finset.mem_sdiff.2 ⟨hxY, hx2⟩) (Finset.notMem_empty z) (hWW1 hzW) hxW1 hxW
      have hstep : pot F b ∅ W ≤ pot F b ∅ W1 := by
        rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
      obtain ⟨W', hW1W', hW'p, hW'J, hpot⟩ := ih W1 (by omega) (hRW.trans hWW1) (hWW1 hzW)
        (by omega)
      exact ⟨W', hWW1.trans hW1W', hW'p, hW'J, hstep.trans hpot⟩

lemma add_root {b x : ℝ} {p j : ℕ} (S : Stage F b p x j) {W : Finset V} (hR : S.R ⊆ W) {y : V}
    (hy : y ∈ S.Y) : ∃ W', W ⊆ W' ∧ y ∈ W' ∧ W'.card ≤ W.card + S.J ∧
      pot F b ∅ W - 2 ≤ pot F b ∅ W' := by
  obtain ⟨W', hWW', hyW', h⟩ := S.reach W hR y hy
  have hg := pot_gain (F := F) (b := b) (Finset.empty_subset S.Y) hWW'
  have ha := S.a_lt
  have ha0 := S.a_nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨W', hWW', hyW', h1.le, by linarith⟩
  · exact ⟨W', hWW', hyW', h1.le, by linarith⟩

lemma few_neighbors {b x : ℝ} {p j u i : ℕ} (S : Stage F b p x j) (hx : 1 ≤ x)
    (hD : ∀ W : Finset V, W.card = p → ∀ j : ℕ, 2 ^ (j + 1) ≤ p →
      pot F b ∅ W < -(3 * (j : ℝ) + 5))
    (hu2 : 2 ≤ u) (hu : ((u : ℝ) - 1) * S.a < 1) (hup : 2 * (u * S.J) ≤ p) {y z : V}
    (hy : y ∈ S.Y) (hiu : i < u) (hz : z ∈ S.Y) (hzb : z ∉ ball F S.Y y i) :
    ((ball F S.Y y (i + 1) \ ball F S.Y y i).filter (F.Adj z)).card < p := by
  have hJ : 0 < S.J := lt_of_lt_of_le (by positivity) S.J_ge
  by_contra hcon
  have hzd := not_lt.1 hcon
  have h2J : 2 * S.J ≤ u * S.J := Nat.mul_le_mul_right _ hu2
  have hiJ : (i + 1) * S.J ≤ u * S.J := Nat.mul_le_mul_right _ hiu
  have hia : (i : ℝ) * S.a ≤ 1 := by
    have h1 : (i : ℝ) ≤ (u : ℝ) - 1 := by
      have : (i : ℝ) + 1 ≤ u := by exact_mod_cast hiu
      linarith
    exact (mul_le_mul_of_nonneg_right h1 S.a_nonneg).trans hu.le
  obtain ⟨R1, hRR1, hyR1, hc1, hp1⟩ := add_root S (Finset.Subset.refl S.R) hy
  obtain ⟨W0, hR1W0, hzW0, hc2, hp2⟩ := add_root S hRR1 hz
  have hsm := S.small
  have hW0p : W0.card ≤ p := by omega
  obtain ⟨W1, hW0W1, hW1p, hW1J, hp3⟩ := climb S.reach hJ S.a_nonneg hy hRR1 hyR1 hia hz hzb hzd
    (p - W0.card) W0 le_rfl hR1W0 hzW0 hW0p
  obtain ⟨W2, hW1W2, hW2p, hp4⟩ := fill_next S hx hy hRR1 hyR1 hu W1 (hR1W0.trans hW0W1) hW1p
    (by omega)
  have hj : 2 ^ (j + 1) ≤ p := by
    have := S.J_ge
    have := S.J_le
    rw [pow_succ]
    omega
  have hfin := hD W2 hW2p j hj
  have hroot := S.root
  push_cast at hp4
  linarith

end Stages

section Growth

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]

lemma sphere_growth {b x : ℝ} {p j u : ℕ} (S : Stage F b p x j) (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hD : ∀ W : Finset V, W.card = p → ∀ j : ℕ, 2 ^ (j + 1) ≤ p →
      pot F b ∅ W < -(3 * (j : ℝ) + 5))
    (hu2 : 2 ≤ u) (hu : ((u : ℝ) - 1) * S.a < 1) (hup : 2 * (u * S.J) ≤ p) {y : V}
    (hy : y ∈ S.Y) :
    ∀ i ≤ u, (x ^ S.a) ^ i ≤ ((ball F S.Y y (i + 1) \ ball F S.Y y i).card : ℝ) := by
  have few := fun {i : ℕ} {z : V} (hiu : i < u) (hz : z ∈ S.Y) (hzb : z ∉ ball F S.Y y i) =>
    few_neighbors S hx hD hu2 hu hup hy hiu hz hzb
  have hxa : (1 : ℝ) ≤ x ^ S.a := Real.one_le_rpow hx S.a_nonneg
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : y ∈ ball F S.Y y 1 \ ball F S.Y y 0 :=
      Finset.mem_sdiff.2 ⟨mem_ball_succ.2 (Or.inl rfl), Finset.notMem_empty y⟩
    have h2 : 0 < (ball F S.Y y 1 \ ball F S.Y y 0).card := Finset.card_pos.2 ⟨y, h1⟩
    rw [pow_zero]
    exact_mod_cast h2
  | succ i ih =>
    intro hiu
    have hiu' : i < u := hiu
    have ih' := ih hiu'.le
    have hdeg : ∀ z ∈ ball F S.Y y (i + 1) \ ball F S.Y y i,
        (p : ℝ) * x ^ S.a ≤ (((ball F S.Y y (i + 1 + 1) \ ball F S.Y y (i + 1)).bipartiteAbove
          F.Adj z).card : ℝ) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
      have hzY : z ∈ S.Y := ball_subset hy _ hz1
      have hself := few hiu' hzY hz2
      have hprev : ((ball F S.Y y i).filter (F.Adj z)).card ≤ p := by
        cases i with
        | zero => simp [ball]
        | succ k =>
          have hk : z ∉ ball F S.Y y k := fun h => hz2 (ball_mono _ _ _ h)
          refine le_trans (Finset.card_le_card ?_) (few (by omega) hzY hk).le
          intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
          refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hw1, fun h => hz2 ?_⟩, hw2⟩
          exact mem_ball_succ.2 (Or.inr ⟨hzY, w, h, hw2.symm⟩)
      have hcover : S.Y.filter (F.Adj z) ⊆ (ball F S.Y y i).filter (F.Adj z) ∪
          (ball F S.Y y (i + 1) \ ball F S.Y y i).filter (F.Adj z) ∪
          (ball F S.Y y (i + 1 + 1) \ ball F S.Y y (i + 1)).bipartiteAbove F.Adj z := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        have hw3 : w ∈ ball F S.Y y (i + 1 + 1) := mem_ball_succ.2 (Or.inr ⟨hw1, z, hz1, hw2⟩)
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_bipartiteAbove]
        tauto
      have hc := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hc' : ((S.Y.filter (F.Adj z)).card : ℝ) ≤ p + p +
          ((ball F S.Y y (i + 1 + 1) \ ball F S.Y y (i + 1)).bipartiteAbove F.Adj z).card := by
        exact_mod_cast hc.trans (by omega)
      have := S.deg z hzY
      nlinarith
    have hback : ∀ w ∈ ball F S.Y y (i + 1 + 1) \ ball F S.Y y (i + 1),
        (((ball F S.Y y (i + 1) \ ball F S.Y y i).bipartiteBelow F.Adj w).card : ℝ) ≤ p := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      have h1 := few hiu' (ball_subset hy _ hw1) (fun h => hw2 (ball_mono _ _ _ h))
      have h2 : ((ball F S.Y y (i + 1) \ ball F S.Y y i).bipartiteBelow F.Adj w).card ≤ p := by
        refine le_trans (le_of_eq ?_) h1.le
        congr 1
        ext z
        simp only [Finset.mem_bipartiteBelow, Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
      exact_mod_cast h2
    have hdc := Finset.card_nsmul_le_card_nsmul F.Adj hdeg hback
    rw [nsmul_eq_mul, nsmul_eq_mul] at hdc
    rw [pow_succ]
    have h3 : (x ^ S.a) ^ i * (p * x ^ S.a) ≤
        ((ball F S.Y y (i + 1) \ ball F S.Y y i).card : ℝ) * (p * x ^ S.a) :=
      mul_le_mul_of_nonneg_right ih' (by positivity)
    have h4 := h3.trans hdc
    refine le_of_mul_le_mul_right ?_ hp0
    linarith

lemma exists_independent (D : ℕ) : ∀ X : Finset V,
    (∀ Y ⊆ X, Y.Nonempty → ∃ y ∈ Y, (Y.filter (F.Adj y)).card < D) →
      ∃ I ⊆ X, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) ∧ X.card ≤ I.card * D := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro h
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨y, hy, hyD⟩ := h X (Finset.Subset.refl _) hne
      set Z := insert y (X.filter (F.Adj y)) with hZ
      have hZX : Z ⊆ X := Finset.insert_subset hy (Finset.filter_subset _ _)
      have hyZ : y ∈ Z := Finset.mem_insert_self _ _
      have hss : X \ Z ⊂ X := Finset.sdiff_ssubset hZX ⟨y, hyZ⟩
      obtain ⟨I, hI, hind, hcard⟩ := ih (X \ Z) hss
        (fun Y hY hYne => h Y (hY.trans Finset.sdiff_subset) hYne)
      have hyI : y ∉ I := fun hh => (Finset.mem_sdiff.1 (hI hh)).2 hyZ
      have hno : ∀ t ∈ I, ¬ F.Adj y t := by
        intro t ht hadj
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hI ht)
        exact h2 (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1, hadj⟩))
      refine ⟨insert y I, Finset.insert_subset hy (hI.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro s hs t ht
        rcases Finset.mem_insert.1 hs with h1 | h1 <;> rcases Finset.mem_insert.1 ht with h2 | h2
        · rw [h1, h2]
          exact F.irrefl
        · rw [h1]
          exact hno t h2
        · rw [h2]
          exact fun hh => hno s h1 hh.symm
        · exact hind s h1 t h2
      · have h1 : Z.card ≤ D := (Finset.card_insert_le _ _).trans hyD
        have h2 := Finset.card_sdiff_add_card_eq_card hZX
        rw [Finset.card_insert_of_notMem hyI, Nat.succ_mul]
        omega

lemma min_degree {A : ℕ} (hI : ∀ I : Finset V, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) → I.card ≤ A)
    {D : ℕ} {X : Finset V} (hX : A * D < X.card) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∀ y ∈ Y, D ≤ (Y.filter (F.Adj y)).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨I, -, h1, h2⟩ := exists_independent (F := F) D X hcon
  have := Nat.mul_le_mul_right D (hI I h1)
  omega

lemma min_degree_rpow {A p : ℕ} (hA : 1 ≤ A)
    (hI : ∀ I : Finset V, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) → I.card ≤ A)
    {x a : ℝ} (hx : x = (3 * p + 1) * A) (ha : 0 ≤ a) {X : Finset V}
    (hX : x * x ^ a ≤ (X.card : ℝ)) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∀ y ∈ Y, 3 * (p : ℝ) * x ^ a ≤ ((Y.filter (F.Adj y)).card : ℝ) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hx1 : 1 ≤ x := by
    rw [hx]
    nlinarith
  have hxa : (1 : ℝ) ≤ x ^ a := Real.one_le_rpow hx1 ha
  have hceil : (⌈3 * (p : ℝ) * x ^ a⌉₊ : ℝ) < 3 * (p : ℝ) * x ^ a + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlt : ((A * ⌈3 * (p : ℝ) * x ^ a⌉₊ : ℕ) : ℝ) < (X.card : ℝ) := by
    push_cast
    calc (A : ℝ) * ⌈3 * (p : ℝ) * x ^ a⌉₊ < A * (3 * (p : ℝ) * x ^ a + 1) :=
          mul_lt_mul_of_pos_left hceil (by linarith)
      _ ≤ A * (3 * (p : ℝ) * x ^ a + x ^ a) := by gcongr
      _ = (3 * p + 1) * A * x ^ a := by ring
      _ = x * x ^ a := by rw [← hx]
      _ ≤ _ := hX
  obtain ⟨Y, hY, hne, hdeg⟩ := min_degree hI (by exact_mod_cast hlt)
  exact ⟨Y, hY, hne, fun y hy => (Nat.le_ceil _).trans (by exact_mod_cast hdeg y hy)⟩

lemma mul_rpow_pred {x : ℝ} (hx : 0 < x) (t : ℝ) : x * x ^ (t - 1) = x ^ t := by
  rw [Real.rpow_sub_one hx.ne', mul_div_cancel₀ _ hx.ne']

lemma next_stage {b x : ℝ} {p j A : ℕ} (hA : 1 ≤ A)
    (hI : ∀ I : Finset V, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) → I.card ≤ A)
    (hx : x = (3 * p + 1) * A)
    (hD : ∀ W : Finset V, W.card = p → ∀ j : ℕ, 2 ^ (j + 1) ≤ p →
      pot F b ∅ W < -(3 * (j : ℝ) + 5))
    (S : Stage F b p x j) : Nonempty (Stage F b p x (j + 1)) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hx1 : 1 ≤ x := by
    rw [hx]
    nlinarith
  have hJ : 0 < S.J := lt_of_lt_of_le (by positivity) S.J_ge
  have hJle := S.J_le
  have hsm := S.small
  have hroot := S.root
  have ha0 := S.a_nonneg
  have ha1 := S.a_lt
  have hj : 2 ^ (j + 1) ≤ p := by
    have := S.J_ge
    rw [pow_succ]
    omega
  obtain ⟨y, hy⟩ := S.nonempty
  obtain ⟨R1, hRR1, hyR1, hc1, hp1⟩ := add_root S (Finset.Subset.refl S.R) hy
  have hR1p : R1.card ≤ p := by omega
  have terminal : ¬ S.a * (((p - R1.card) / S.J : ℕ) : ℝ) ≤ 3 := by
    intro hcost
    obtain ⟨W1, hW, hW1p, hW1J, h1⟩ := fill_many S.reach hJ ha0 hy (nbr_ge S hx1 hy)
      (p - R1.card) R1 le_rfl hRR1 hyR1 hR1p
    obtain ⟨W2, -, hW2p, h2⟩ := S.fill W1 (hRR1.trans hW) hW1p hW1J
    have := hD W2 hW2p j hj
    linarith
  have hapos : 0 < S.a := by
    rcases ha0.eq_or_lt with h | h
    · exact absurd (by rw [← h]; norm_num) terminal
    · exact h
  set u : ℕ := ⌈1 / S.a⌉₊ with hu
  have hu1 : 1 ≤ (u : ℝ) * S.a := by
    have := Nat.le_ceil (1 / S.a)
    rwa [div_le_iff₀ hapos] at this
  have hult : ((u : ℝ) - 1) * S.a < 1 := by
    have h1 : (u : ℝ) < 1 / S.a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (u : ℝ) - 1 < 1 / S.a := by linarith
    rwa [lt_div_iff₀ hapos] at h2
  have hu2 : 2 ≤ u := by
    by_contra hcon
    have : (u : ℝ) ≤ 1 := by exact_mod_cast (by omega : u ≤ 1)
    nlinarith
  have hup : 2 * (u * S.J) ≤ p := by
    by_contra hcon
    refine terminal ?_
    have hdiv : (p - R1.card) / S.J < 2 * u := by
      rw [Nat.div_lt_iff_lt_mul hJ]
      have : 2 * u * S.J = 2 * (u * S.J) := by ring
      omega
    have hdiv' : (((p - R1.card) / S.J : ℕ) : ℝ) ≤ 2 * (u : ℝ) - 1 := by
      have : (((p - R1.card) / S.J : ℕ) : ℝ) + 1 ≤ 2 * u := by exact_mod_cast hdiv
      linarith
    have := mul_le_mul_of_nonneg_left hdiv' ha0
    nlinarith
  have hp : 1 ≤ p := by omega
  have hgrow := sphere_growth S hx1 hp hD hu2 hult hup hy u le_rfl
  have hpow : (x ^ S.a) ^ u = x * x ^ ((u : ℝ) * S.a - 1) := by
    have hx0 : 0 < x := by linarith
    rw [mul_rpow_pred hx0, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm S.a]
  rw [hpow] at hgrow
  obtain ⟨Y', hY', hne', hdeg'⟩ := min_degree_rpow hA hI hx (by linarith) hgrow
  have hYsub : Y' ⊆ S.Y \ ball F S.Y y u := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hY' hv)
    exact Finset.mem_sdiff.2 ⟨ball_subset hy _ h1, h2⟩
  have h2J : 2 * S.J ≤ u * S.J := Nat.mul_le_mul_right _ hu2
  exact ⟨{
    Y := Y'
    R := R1
    J := u * S.J
    a := (u : ℝ) * S.a - 1
    nonempty := hne'
    deg := hdeg'
    reach := by
      intro W hW v hv
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hY' hv)
      obtain ⟨W', hWW', hvW', h⟩ := path S.reach hJ ha0 hy (hRR1.trans hW) (hW hyR1) u v h1 h2
      have hg := pot_gain (F := F) (b := b) hYsub hWW'
      refine ⟨W', hWW', hvW', ?_⟩
      rcases h with ⟨c1, h⟩ | ⟨c1, h⟩
      · exact Or.inl ⟨c1, by linarith⟩
      · exact Or.inr ⟨c1, by linarith⟩
    fill := fill_next S hx1 hy hRR1 hyR1 hult
    root := by
      push_cast
      linarith
    small := by omega
    a_nonneg := by linarith
    a_lt := by linarith
    J_ge := by
      have := S.J_ge
      rw [pow_succ]
      omega
    J_le := hup }⟩

lemma order_lt {b x : ℝ} {p A : ℕ} (hA : 1 ≤ A) (hp : 2 ≤ p) (hb1 : 1 ≤ b) (hb2 : b < 2)
    (hI : ∀ I : Finset V, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) → I.card ≤ A)
    (hx : x = (3 * p + 1) * A)
    (hD : ∀ W : Finset V, W.card = p → ∀ j : ℕ, 2 ^ (j + 1) ≤ p →
      pot F b ∅ W < -(3 * (j : ℝ) + 5)) :
    (Fintype.card V : ℝ) < x ^ b := by
  by_contra hcon
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hx1 : 1 ≤ x := by
    rw [hx]
    nlinarith
  have hx0 : 0 < x := by linarith
  have hpow : x * x ^ (b - 1) ≤ ((Finset.univ : Finset V).card : ℝ) := by
    rw [Finset.card_univ]
    refine le_trans (le_of_eq ?_) (not_lt.1 hcon)
    exact mul_rpow_pred hx0 b
  obtain ⟨Y, -, hne, hdeg⟩ := min_degree_rpow hA hI hx (by linarith) hpow
  have S0 : Stage F b p x 0 := {
    Y := Y
    R := ∅
    J := 1
    a := b - 1
    nonempty := hne
    deg := hdeg
    reach := by
      intro W _ y hy
      by_cases hyW : y ∈ W
      · exact ⟨W, Finset.Subset.refl _, hyW, Or.inr ⟨by omega, by linarith⟩⟩
      · refine ⟨insert y W, Finset.subset_insert _ _, Finset.mem_insert_self _ _,
          Or.inl ⟨Finset.card_insert_of_notMem hyW, ?_⟩⟩
        have h1 := pot_sub (F := F) (b := b) (Y := Y) (Finset.subset_insert y W)
        rw [Finset.card_insert_of_notMem hyW] at h1
        have h2 : (0 : ℝ) ≤ ((outer F Y (insert y W) \ outer F Y W).card : ℝ) :=
          Nat.cast_nonneg _
        push_cast at h1
        linarith
    fill := by
      intro W _ h1 h2
      exact ⟨W, Finset.Subset.refl _, by omega, by simp⟩
    root := by simp [pot, outer]
    small := by simp
    a_nonneg := by linarith
    a_lt := by linarith
    J_ge := by simp
    J_le := by omega }
  have all : ∀ j, Nonempty (Stage F b p x j) := by
    intro j
    induction j with
    | zero => exact ⟨S0⟩
    | succ j ih =>
      obtain ⟨S⟩ := ih
      exact next_stage hA hI hx hD S
  obtain ⟨S⟩ := all p
  have h1 := S.J_ge
  have h2 := S.J_le
  have h3 := Nat.lt_two_pow_self (n := p)
  omega

end Growth

lemma H_le {p q n m : ℕ} {G : SimpleGraph (Fin n)} (hG : LocallyDense p q G)
    (hm : G.CliqueFree m) : H p q n ≤ m := by
  classical
  by_contra hcon
  have hne : H p q n ≠ 0 := by omega
  have := Nat.findGreatest_of_ne_zero (P := fun m => ∀ G : SimpleGraph (Fin n),
    LocallyDense p q G → ¬ G.CliqueFree m) (n := n) (m := H p q n) (by unfold H; congr!) hne
  exact this G hG (hm.mono (by omega))

lemma H_le_self (p q n : ℕ) : H p q n ≤ n := by
  classical
  unfold H
  exact Nat.findGreatest_le n

lemma ratio_nonneg (p q n : ℕ) : 0 ≤ Real.log (H p q n) / Real.log n :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma ratio_le_one (p q n : ℕ) : Real.log (H p q n) / Real.log n ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Real.log_natCast_nonneg _)
  rcases Nat.eq_zero_or_pos (H p q n) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast H_le_self p q n)

lemma condA {n p r C : ℕ} {ρ : ℝ} (hp : 1 ≤ p)
    (h : (2 : ℝ) ^ p * 2 ^ C * ((n : ℝ) ^ (p - 1) * ρ ^ (r + 1)) ≤ 1 / 4) :
    ((2 * n : ℕ) : ℝ) ^ p * (2 ^ C * ρ ^ (r + 1)) ≤ n / 4 := by
  have e : (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  rw [mul_pow, e]
  calc _ = n * ((2 : ℝ) ^ p * 2 ^ C * ((n : ℝ) ^ (p - 1) * ρ ^ (r + 1))) := by ring
    _ ≤ n * (1 / 4) := mul_le_mul_of_nonneg_left h hn
    _ = n / 4 := by ring

lemma condB {n m : ℕ} {ρ : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : ρ ≤ 1)
    (h : Real.log n + 3 ≤ ρ * ((m : ℝ) - 1) / 2) :
    ((2 * n : ℕ) : ℝ) ^ m * (1 - ρ) ^ (m.choose 2) ≤ 1 / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e1 : 1 - ρ ≤ Real.exp (-ρ) := by
    have := Real.add_one_le_exp (-ρ)
    linarith
  have e2 : (1 - ρ) ^ (m.choose 2) ≤ Real.exp (-ρ * ((m : ℝ) * (m - 1) / 2)) := by
    rw [← Nat.cast_choose_two ℝ m, mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) e1 _
  have e3 : ((2 * n : ℕ) : ℝ) ^ m = Real.exp (m * (Real.log 2 + Real.log n)) := by
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log hn0, Real.exp_log (by norm_num)]
    push_cast
    rfl
  have e4 : Real.exp (-2) ≤ 1 / 4 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [Real.exp_neg, h3, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_trans ?_ e4)
  rw [e3, ← Real.exp_add, Real.exp_le_exp]
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have k : (m : ℝ) * (Real.log 2 + Real.log n + 2) ≤ m * (ρ * ((m : ℝ) - 1) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

lemma c_le {p q r : ℕ} (hp : 1 ≤ p) (hqr : q + r ≤ p.choose 2) :
    c p q ≤ ((p : ℝ) - 1) / ((r : ℝ) + 1) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  by_contra hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hcon)
  obtain ⟨s, hs1, hs2⟩ := exists_between ht1
  have hs0 : 0 < s := lt_of_le_of_lt (div_nonneg (by linarith) hr'.le) hs1
  have ht0 : 0 < t := hs0.trans hs2
  have hts : 0 < t - s := by linarith
  have hexp : 0 < s * (r + 1) - (p - 1) := by
    rw [div_lt_iff₀ hr'] at hs1
    linarith
  refine absurd ?_ (not_le.2 ht2)
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ev1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ p * 2 ^ (p.choose 2) *
      (n : ℝ) ^ (-(s * (r + 1) - (p - 1))) ≤ 1 / 4 := by
    have h1 := ((tendsto_rpow_neg_atTop hexp).comp cast).const_mul
      ((2 : ℝ) ^ p * 2 ^ (p.choose 2))
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun n hn => hn.le
  have ev2 : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 1 / 4 * (n : ℝ) ^ (t - s) := by
    have h1 := (isLittleO_log_rpow_atTop hts).bound (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [cast.eventually h1] with n hn
    have : (0 : ℝ) ≤ (n : ℝ) ^ (t - s) := by positivity
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg this] at hn
    exact hn
  have ev3 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) ^ (t - s) :=
    ((tendsto_rpow_atTop hts).comp cast).eventually_ge_atTop 16
  have ev4 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) ^ t :=
    ((tendsto_rpow_atTop ht0).comp cast).eventually_ge_atTop 1
  have ev : ∀ᶠ n : ℕ in atTop, Real.log (H p q n) / Real.log n ≤ t := by
    filter_upwards [ev1, ev2, ev3, ev4, eventually_ge_atTop 2] with n h1 h2 h3 h4 hn
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    set ρ : ℝ := (n : ℝ) ^ (-s) with hρ
    set m : ℕ := ⌊(n : ℝ) ^ t⌋₊ with hm
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hn0 _
    have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hm2 : 1 ≤ m := Nat.le_floor (by exact_mod_cast h4)
    have hmt : (m : ℝ) ≤ (n : ℝ) ^ t := Nat.floor_le (by positivity)
    have hmt' : (n : ℝ) ^ t < m + 1 := Nat.lt_floor_add_one _
    have hprod : ρ * (n : ℝ) ^ t = (n : ℝ) ^ (t - s) := by
      rw [hρ, ← Real.rpow_add hn0]
      congr 1
      ring
    obtain ⟨G, hG1, hG2⟩ := sparse_graph (n := n) (p := p) (q := q) (r := r) (m := m) (ρ := ρ)
      hp hqr (by omega) hρ0.le hρ1
      (by
        refine condA hp (le_trans (le_of_eq ?_) h1)
        congr 1
        rw [← Real.rpow_natCast (n : ℝ) (p - 1), hρ,
          ← Real.rpow_natCast ((n : ℝ) ^ (-s)) (r + 1),
          ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        congr 1
        rw [Nat.cast_sub hp]
        push_cast
        ring)
      (by
        refine condB (by omega) hm2 hρ1 ?_
        have k2 : (n : ℝ) ^ (t - s) - 2 ≤ ρ * ((m : ℝ) - 1) := by
          rw [← hprod]
          nlinarith
        linarith)
    have hH : (H p q n : ℝ) ≤ (n : ℝ) ^ t :=
      le_trans (by exact_mod_cast H_le hG1 hG2) hmt
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [div_le_iff₀ hlog]
    rcases Nat.eq_zero_or_pos (H p q n) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      positivity
    · rw [← Real.log_rpow hn0]
      exact Real.log_le_log (by exact_mod_cast h) hH
  refine liminf_le_of_frequently_le ev.frequently ?_
  exact isBoundedUnder_of ⟨0, fun n => ratio_nonneg p q n⟩

def Sparse {V : Type} [Fintype V] [DecidableEq V] (p r : ℕ) (F : SimpleGraph V)
    [DecidableRel F.Adj] : Prop :=
  ∀ W : Finset V, W.card = p → (outer F ∅ W).card ≤ r

def Bound (p r : ℕ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (A : ℕ), 1 ≤ A → Sparse p r F →
    (∀ I : Finset V, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) → I.card ≤ A) →
      (Fintype.card V : ℝ) ≤ C * (A : ℝ) ^ b

lemma window_ge {p j : ℕ} (hj : 2 ^ (j + 1) ≤ p) : 3 * (j : ℝ) + 5 ≤ window p := by
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ Real.logb 2 p := by
    have h2 : Real.logb 2 ((2 : ℝ) ^ (j + 1)) ≤ Real.logb 2 p :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hj)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have h3 := Nat.le_ceil (3 * Real.logb 2 (p : ℝ))
  unfold window
  push_cast at h1 ⊢
  linarith

lemma two_le_window (p : ℕ) : 2 ≤ window p := by
  unfold window
  omega

lemma floor_bound {p r : ℕ} (hp : 2 ≤ p) (h1 : p ≤ r + 2) (h2 : r + window p + 1 ≤ 2 * p) :
    Bound p r (((r : ℝ) + 1 + window p) / p) := by
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have h1' : (p : ℝ) ≤ r + 2 := by exact_mod_cast h1
  have h2' : (r : ℝ) + window p + 1 ≤ 2 * p := by exact_mod_cast h2
  have hT : (2 : ℝ) ≤ window p := by exact_mod_cast two_le_window p
  set b' : ℝ := ((r : ℝ) + 1 + window p) / p with hb'
  have hb'0 : 0 ≤ b' := by positivity
  refine ⟨(3 * (p : ℝ) + 1) ^ b', Real.one_le_rpow (by linarith) hb'0, ?_⟩
  intro V _ _ F _ A hA hS hI
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set b : ℝ := ((r : ℝ) + window p + 1 / 2) / p with hb
  have hbp : b * p = (r : ℝ) + window p + 1 / 2 := by
    rw [hb]
    field_simp
  have hb1 : 1 ≤ b := by
    rw [hb, le_div_iff₀ hp0]
    linarith
  have hb2 : b < 2 := by
    rw [hb, div_lt_iff₀ hp0]
    linarith
  have hbb : b ≤ b' := by
    rw [hb, hb']
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  have hD : ∀ W : Finset V, W.card = p → ∀ j : ℕ, 2 ^ (j + 1) ≤ p →
      pot F b ∅ W < -(3 * (j : ℝ) + 5) := by
    intro W hW j hj
    have e1 := window_ge hj
    have e2 : ((outer F ∅ W).card : ℝ) ≤ r := by exact_mod_cast hS W hW
    unfold pot
    rw [hW, hbp]
    linarith
  have hlt := order_lt hA hp hb1 hb2 hI rfl hD
  have hx1 : (1 : ℝ) ≤ (3 * (p : ℝ) + 1) * A := by nlinarith
  refine hlt.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hbb).trans (le_of_eq ?_))
  exact Real.mul_rpow (by positivity) (by positivity)

lemma sparse_compl {n p r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : LocallyDense p (p.choose 2 - r) G) : Sparse p r Gᶜ := by
  classical
  intro W hW
  have h1 := hG W hW
  rw [induce_ncard] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := pairsIn W) (fun e => e ∈ G.edgeSet)
  rw [card_pairsIn, hW] at h2
  have h3 : outer Gᶜ ∅ W ⊆ (pairsIn W).filter (fun e => ¬ e ∈ G.edgeSet) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      obtain ⟨h4, h5, -⟩ := (mem_outer _).1 he
      obtain ⟨h6, h7⟩ := (compl_adj G a b).1 h4
      exact Finset.mem_filter.2 ⟨mem_pairsIn.2 ⟨h5.1, h5.2, h6⟩, h7⟩
  have h4 := Finset.card_le_card h3
  omega

lemma le_c {p r : ℕ} {b : ℝ} (hb : 1 ≤ b) (h : Bound p r b) :
    1 / b ≤ c p (p.choose 2 - r) := by
  classical
  obtain ⟨C, hC, hall⟩ := h
  have hb0 : 0 < b := by linarith
  have hC0 : 0 < C := by linarith
  have key : ∀ n : ℕ, 1 ≤ n → 1 ≤ H p (p.choose 2 - r) n ∧
      (n : ℝ) ≤ C * (H p (p.choose 2 - r) n : ℝ) ^ b := by
    intro n hn
    set q := p.choose 2 - r with hq
    have h1 : 1 ≤ H p q n := by
      unfold H
      refine Nat.le_findGreatest hn fun G _ hfree => ?_
      exact hfree {⟨0, hn⟩} (isNClique_one.2 ⟨_, rfl⟩)
    refine ⟨h1, ?_⟩
    rcases (H_le_self p q n).lt_or_eq with hlt | heq
    · have hnot : ¬ ∀ G : SimpleGraph (Fin n), LocallyDense p q G →
          ¬ G.CliqueFree (H p q n + 1) := by
        have := Nat.findGreatest_is_greatest (P := fun m => ∀ G : SimpleGraph (Fin n),
          LocallyDense p q G → ¬ G.CliqueFree m) (n := n) (k := H p q n + 1)
          (by unfold H; exact Nat.lt_succ_self _) hlt
        exact this
      push Not at hnot
      obtain ⟨G, hG, hfree⟩ := hnot
      have := hall (Fin n) Gᶜ (H p q n) h1 (sparse_compl hG) (by
        intro I hI
        by_contra hcon
        have hle : H p q n + 1 ≤ I.card := by omega
        refine hfree.mono hle I ⟨?_, rfl⟩
        intro s hs t ht hst
        by_contra hadj
        exact hI s hs t ht ((compl_adj G s t).2 ⟨hst, hadj⟩))
      rwa [Fintype.card_fin] at this
    · rw [heq]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ b := by
        have := Real.rpow_le_rpow_of_exponent_le hn1 hb
        rwa [Real.rpow_one] at this
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ b := by positivity
      nlinarith
  by_contra hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hcon)
  refine absurd ?_ (not_le.2 ht1)
  have hlim : Tendsto (fun n : ℕ => 1 / b - Real.log C / b / Real.log n) atTop
      (nhds (1 / b)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log C / b / Real.log n) atTop (nhds 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h1
  have ev : ∀ᶠ n : ℕ in atTop, t ≤ Real.log (H p (p.choose 2 - r) n) / Real.log n := by
    filter_upwards [hlim.eventually (lt_mem_nhds ht2), eventually_ge_atTop 2] with n h1 hn
    obtain ⟨k1, k2⟩ := key n (by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hH0 : (0 : ℝ) < H p (p.choose 2 - r) n := by exact_mod_cast k1
    have k3 := Real.log_le_log hn0 k2
    rw [Real.log_mul hC0.ne' (Real.rpow_pos_of_pos hH0 b).ne', Real.log_rpow hH0] at k3
    refine h1.le.trans ?_
    rw [div_div, div_sub_div _ _ hb0.ne' (mul_pos hb0 hlog).ne',
      div_le_div_iff₀ (mul_pos hb0 (mul_pos hb0 hlog)) hlog]
    have k4 := mul_le_mul_of_nonneg_left k3 (mul_pos hb0 hlog).le
    nlinarith
  refine le_liminf_of_le ?_ ev
  exact (isBoundedUnder_of ⟨1, fun n => ratio_le_one p _ n⟩).isCoboundedUnder_ge

lemma strict_window {p r W : ℕ} {b : ℝ} (hp : 1 ≤ p) (hb : 1 ≤ b) (h : Bound p r b)
    (hr : r + W ≤ p.choose 2) (hlt : ((p : ℝ) - 1) * b < (r : ℝ) + W + 1) :
    c p (p.choose 2 - (r + W)) < c p (p.choose 2 - r) := by
  have h1 := le_c hb h
  have h2 := c_le (p := p) (q := p.choose 2 - (r + W)) (r := r + W) hp (by omega)
  refine lt_of_le_of_lt h2 (lt_of_lt_of_le ?_ h1)
  have hb0 : 0 < b := by linarith
  have h3 : (0 : ℝ) < ((r + W : ℕ) : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h3 hb0, one_mul]
  push_cast
  exact hlt

lemma choose_pred {p : ℕ} (hp : 1 ≤ p) : p.choose 2 = (p - 1).choose 2 + (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 k, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
  exact Nat.add_comm _ _

lemma two_mul_choose (p : ℕ) : 2 * p.choose 2 = p * (p - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd

lemma two_mul_le_choose (p : ℕ) : 2 * p ≤ p.choose 2 + 6 := by
  have h := two_mul_choose p
  rcases p with _ | k
  · omega
  · rw [Nat.add_sub_cancel] at h
    nlinarith

open Classical in
noncomputable def rises (f : ℕ → ℝ) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun q => f q < f (q + 1))).card

lemma rises_add (f : ℕ → ℝ) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    rises f a b + rises f b d = rises f a d := by
  classical
  unfold rises
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbd, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b d)

lemma rises_mono (f : ℕ → ℝ) {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    rises f a b ≤ rises f a' b' := by
  classical
  unfold rises
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico ha hb))

lemma rises_pos (f : ℕ → ℝ) (a W : ℕ) (h : f a < f (a + W)) : 1 ≤ rises f a (a + W) := by
  classical
  by_contra hcon
  have h0 : rises f a (a + W) = 0 := by omega
  have hno : ∀ q ∈ Finset.Ico a (a + W), ¬ f q < f (q + 1) := by
    intro q hq hlt
    have := Finset.card_eq_zero.1 h0
    exact Finset.notMem_empty q (this ▸ Finset.mem_filter.2 ⟨hq, hlt⟩)
  have : ∀ i ≤ W, f (a + i) ≤ f a := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro hi
      exact (not_lt.1 (hno (a + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))).trans (ih (by omega))
  exact absurd h (not_lt.2 (this W le_rfl))

lemma rises_windows (f : ℕ → ℝ) (a W : ℕ) :
    ∀ k : ℕ, (∀ i < k, f (a + i * W) < f (a + i * W + W)) → k ≤ rises f a (a + k * W) := by
  intro k
  induction k with
  | zero => exact fun _ => Nat.zero_le _
  | succ k ih =>
    intro h
    have h1 := ih fun i hi => h i (by omega)
    have h2 := rises_pos f (a + k * W) W (h k (Nat.lt_succ_self k))
    have h3 := rises_add f (a := a) (b := a + k * W) (d := a + k * W + W) (by omega) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc]
    omega

lemma strictSteps_eq (p : ℕ) : strictSteps p = rises (c p) 1 ((p - 1).choose 2 + 1) := by
  classical
  unfold strictSteps rises
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by omega, h3⟩

lemma five_le_window {p : ℕ} (hp : 2 ≤ p) : 5 ≤ window p := by
  have := window_ge (p := p) (j := 0) (by simpa using hp)
  have h : ((5 : ℕ) : ℝ) ≤ window p := by
    push_cast at this ⊢
    linarith
  exact_mod_cast h

lemma eight_le_window {p : ℕ} (hp : 4 ≤ p) : 8 ≤ window p := by
  have := window_ge (p := p) (j := 1) (by simpa using hp)
  have h : ((8 : ℕ) : ℝ) ≤ window p := by
    push_cast at this ⊢
    linarith
  exact_mod_cast h

lemma window_strict {p : ℕ} (hp : 2 ≤ p) {q : ℕ} (h1 : p.choose 2 + 1 ≤ q + 2 * p)
    (h2 : q + window p ≤ (p - 1).choose 2 + 1) : c p q < c p (q + window p) := by
  have hc := choose_pred (p := p) (by omega)
  have hT := two_le_window p
  obtain ⟨r, hr⟩ : ∃ r, r + (q + window p) = p.choose 2 :=
    ⟨p.choose 2 - (q + window p), by omega⟩
  have hb := floor_bound (p := p) (r := r) hp (by omega) (by omega)
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hr1 : (p : ℝ) ≤ (r : ℝ) + 2 := by exact_mod_cast (by omega : p ≤ r + 2)
  have hT' : (2 : ℝ) ≤ window p := by exact_mod_cast hT
  have := strict_window (p := p) (r := r) (W := window p) (by omega)
    (by rw [le_div_iff₀ hp0]; linarith) hb (by omega)
    (by
      rw [mul_div_assoc', div_lt_iff₀ hp0]
      nlinarith)
  have e1 : p.choose 2 - (r + window p) = q := by omega
  have e2 : p.choose 2 - r = q + window p := by omega
  rwa [e1, e2] at this

theorem logarithmic_window (p : ℕ) (hp : 2 ≤ p) :
    (∀ r : ℕ, p - 2 ≤ r → r + window p + 1 ≤ 2 * p →
      (p : ℝ) / ((r : ℝ) + 1 + (window p : ℝ)) ≤ c p (p.choose 2 - r) ∧
        c p (p.choose 2 - r) ≤ ((p : ℝ) - 1) / ((r : ℝ) + 1)) ∧
    (∀ q : ℕ, p.choose 2 + 1 ≤ q + 2 * p → q + window p ≤ (p - 1).choose 2 + 1 →
      c p q < c p (q + window p)) ∧
    (p + 1) / window p ≤ strictSteps p := by
  have hT := five_le_window hp
  have hch := two_mul_le_choose p
  have hc := choose_pred (p := p) (by omega)
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  refine ⟨fun r h1 h2 => ⟨?_, ?_⟩, fun q h1 h2 => window_strict hp h1 h2, ?_⟩
  · have hb := floor_bound (p := p) (r := r) hp (by omega) h2
    have hr1 : (p : ℝ) ≤ (r : ℝ) + 2 := by exact_mod_cast (by omega : p ≤ r + 2)
    have hT' : (2 : ℝ) ≤ window p := by exact_mod_cast two_le_window p
    have := le_c (by rw [le_div_iff₀ hp0]; linarith) hb
    rwa [one_div_div] at this
  · exact c_le (by omega) (by omega)
  · rw [strictSteps_eq]
    set k := (p + 1) / window p with hk
    have hkT : k * window p ≤ p + 1 := Nat.div_mul_le_self _ _
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · have h3 : window p ≤ k * window p := Nat.le_mul_of_pos_left _ h0
      have h4 := eight_le_window (p := p) (by omega)
      have h5 : 2 * p ≤ p.choose 2 := by
        have h := two_mul_choose p
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ p)
        rw [show 5 + m - 1 = 4 + m by omega] at h
        nlinarith
      refine (rises_windows (c p) (p.choose 2 + 1 - 2 * p) (window p) k ?_).trans
        (rises_mono _ (by omega) (by omega))
      intro i hi
      have h6 : (i + 1) * window p ≤ k * window p := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at h6
      exact window_strict hp (by omega) (by omega)

section Star

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]

lemma star_subset {v : V} {W : Finset V} (hW : ∀ w ∈ W, F.Adj v w) :
    W.image (fun w => s(v, w)) ⊆ outer F ∅ (insert v W) := by
  intro e he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
  exact (mem_outer F).2 ⟨hW w hw, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hw⟩,
    fun h => Finset.notMem_empty v h.1⟩

lemma star_card (v : V) (W : Finset V) : (W.image (fun w => s(v, w))).card = W.card := by
  exact Finset.card_image_of_injective _ fun a b h => Sym2.congr_right.1 h

lemma star_notMem {v : V} {W : Finset V} (hW : ∀ w ∈ W, F.Adj v w) : v ∉ W :=
  fun h => F.irrefl (hW v h)

lemma card_le_of_nbr {A D : ℕ}
    (hI : ∀ I : Finset V, (∀ s ∈ I, ∀ t ∈ I, ¬ F.Adj s t) → I.card ≤ A)
    (hd : ∀ v : V, ((Finset.univ : Finset V).filter (F.Adj v)).card < D) :
    Fintype.card V ≤ A * D := by
  obtain ⟨I, -, h1, h2⟩ := exists_independent (F := F) D Finset.univ (by
    rintro Y - ⟨y, hy⟩
    exact ⟨y, hy, lt_of_le_of_lt
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hd y)⟩)
  rw [Finset.card_univ] at h2
  exact h2.trans (Nat.mul_le_mul_right D (hI I h1))

end Star

lemma bound_base {p r : ℕ} (hp : r + 2 = p) : Bound p r 1 := by
  refine ⟨(p : ℝ), by exact_mod_cast (by omega : 1 ≤ p), ?_⟩
  intro V _ _ F _ A hA hS hI
  have h := card_le_of_nbr (F := F) (A := A) (D := p) hI (by
    intro v
    by_contra hcon
    obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq
      (show p - 1 ≤ ((Finset.univ : Finset V).filter (F.Adj v)).card by omega)
    have hW' : ∀ w ∈ W, F.Adj v w := fun w hw => (Finset.mem_filter.1 (hW hw)).2
    have h1 := Finset.card_le_card (star_subset hW')
    rw [star_card] at h1
    have h2 := hS (insert v W) (by
      rw [Finset.card_insert_of_notMem (star_notMem hW')]
      omega)
    omega)
  rw [Real.rpow_one, mul_comm]
  exact_mod_cast h

lemma bound_mono {p r : ℕ} {b b' : ℝ} (hbb : b ≤ b') (h : Bound p r b) : Bound p r b' := by
  obtain ⟨C, hC, hall⟩ := h
  refine ⟨C, hC, ?_⟩
  intro V _ _ F _ A hA hS hI
  refine (hall V F A hA hS hI).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA) hbb

lemma bound_succ {p s : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : Bound p s b) :
    Bound (p + 1) (s + p) (1 + b) := by
  classical
  obtain ⟨C, hC, hall⟩ := h
  refine ⟨1 + C, by linarith, ?_⟩
  intro V _ _ F _ A hA hS hI
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0 : ℝ) < A := by linarith
  have hAb : (1 : ℝ) ≤ (A : ℝ) ^ b := Real.one_le_rpow hA' hb
  have hdeg : ∀ v : V, ((((Finset.univ : Finset V).filter (F.Adj v)).card : ℕ) : ℝ)
      ≤ C * (A : ℝ) ^ b := by
    intro v
    set N := (Finset.univ : Finset V).filter (F.Adj v) with hN
    let f : {x // x ∈ N} ↪ V := Function.Embedding.subtype _
    let F' : SimpleGraph {x // x ∈ N} := F.comap f
    have hadj : ∀ W : Finset {x // x ∈ N}, ∀ w ∈ W.map f, F.Adj v w := by
      intro W w hw
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hw
      exact (Finset.mem_filter.1 x.2).2
    have h1 := hall {x // x ∈ N} F' A hA (by
      intro W hW
      have hmc : (W.map f).card = p := by rw [Finset.card_map, hW]
      have h2 := hS (insert v (W.map f)) (by
        rw [Finset.card_insert_of_notMem (star_notMem (hadj W)), hmc])
      have hsub : (outer F' ∅ W).image (Sym2.map f) ⊆ outer F ∅ (insert v (W.map f)) := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
        induction e' using Sym2.ind with
        | _ x y =>
          obtain ⟨k1, k2, -⟩ := (mem_outer F').1 he'
          exact (mem_outer F).2 ⟨k1,
            ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem f k2.1),
              Finset.mem_insert_of_mem (Finset.mem_map_of_mem f k2.2)⟩,
            fun hh => Finset.notMem_empty _ hh.1⟩
      have hdis : Disjoint ((outer F' ∅ W).image (Sym2.map f))
          ((W.map f).image (fun w => s(v, w))) := by
        rw [Finset.disjoint_left]
        intro e he he2
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 he2
        induction e' using Sym2.ind with
        | _ x y =>
          have hv : v ∈ s(f x, f y) := by
            have : v ∈ s(v, w) := Sym2.mem_mk_left v w
            rwa [hwe] at this
          have hne : ∀ z : {x // x ∈ N}, v ≠ f z := by
            intro z hz
            have h3 : F.Adj v (f z) := (Finset.mem_filter.1 z.2).2
            exact h3.ne hz
          rcases Sym2.mem_iff.1 hv with h3 | h3
          · exact hne x h3
          · exact hne y h3
      have h3 := Finset.card_le_card (Finset.union_subset hsub (star_subset (hadj W)))
      rw [Finset.card_union_of_disjoint hdis, star_card, hmc,
        Finset.card_image_of_injective _ (Sym2.map.injective f.injective)] at h3
      omega) (by
      intro I hIn
      have := hI (I.map f) (by
        intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
        exact hIn x hx y hy)
      rwa [Finset.card_map] at this)
    rwa [Fintype.card_coe] at h1
  have h1 := card_le_of_nbr (F := F) (A := A) (D := ⌊C * (A : ℝ) ^ b⌋₊ + 1) hI
    (fun v => Nat.lt_succ_of_le (Nat.le_floor (hdeg v)))
  have h2 : (⌊C * (A : ℝ) ^ b⌋₊ : ℝ) ≤ C * (A : ℝ) ^ b := Nat.floor_le (by positivity)
  have h3 : (Fintype.card V : ℝ) ≤ A * ((⌊C * (A : ℝ) ^ b⌋₊ : ℝ) + 1) := by exact_mod_cast h1
  rw [Real.rpow_add hA0, Real.rpow_one]
  calc (Fintype.card V : ℝ) ≤ A * ((⌊C * (A : ℝ) ^ b⌋₊ : ℝ) + 1) := h3
    _ ≤ A * (C * (A : ℝ) ^ b + (A : ℝ) ^ b) := by gcongr
    _ = (1 + C) * (A * (A : ℝ) ^ b) := by ring

lemma window_mono {m p : ℕ} (hm : 1 ≤ m) (h : m ≤ p) : window m ≤ window p := by
  unfold window
  have h1 : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (p : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast h)
  have := Nat.ceil_mono (show 3 * Real.logb 2 (m : ℝ) ≤ 3 * Real.logb 2 (p : ℝ) by linarith)
  omega

lemma row_bound {m s T : ℕ} (hm : 2 ≤ m) (h1 : m ≤ s + 2) (hT : window m ≤ T)
    (h2 : s + T + 1 ≤ 2 * m) :
    ∀ h : ℕ, Bound (m + h) (s + h * m + h.choose 2) ((h : ℝ) + ((s : ℝ) + 1 + T) / m) := by
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  intro h
  induction h with
  | zero =>
    have hb := floor_bound (p := m) (r := s) hm h1 (by omega)
    have hT' : (window m : ℝ) ≤ T := by exact_mod_cast hT
    have := bound_mono (b' := ((s : ℝ) + 1 + T) / m)
      (div_le_div_of_nonneg_right (by linarith) hm0.le) hb
    simpa using this
  | succ h ih =>
    have := bound_succ (by positivity) ih
    have e1 : s + h * m + h.choose 2 + (m + h) = s + (h + 1) * m + (h + 1).choose 2 := by
      rw [Nat.choose_succ_succ' h 1, Nat.choose_one_right]
      change _ = s + (h + 1) * m + (h + h.choose 2)
      ring
    have e2 : (1 : ℝ) + ((h : ℝ) + ((s : ℝ) + 1 + T) / m)
        = ((h + 1 : ℕ) : ℝ) + ((s : ℝ) + 1 + T) / m := by
      push_cast
      ring
    rw [e1, e2] at this
    exact this

lemma row_window {m s h T : ℕ} (hm : 2 ≤ m) (h1 : m ≤ s + 2) (hT : window m ≤ T)
    (h2 : s + T + 1 ≤ 2 * m) (hh : h * h ≤ T)
    (h3 : s + h * m + h.choose 2 + 4 * T ≤ (m + h).choose 2) :
    c (m + h) ((m + h).choose 2 - (s + h * m + h.choose 2 + 4 * T)) <
      c (m + h) ((m + h).choose 2 - (s + h * m + h.choose 2)) := by
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (two_le_window m).trans hT
  have h1' : (m : ℝ) ≤ s + 2 := by exact_mod_cast h1
  have h2' : (s : ℝ) + T + 1 ≤ 2 * m := by exact_mod_cast h2
  have hh' : (h : ℝ) * h ≤ T := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hq : (1 : ℝ) ≤ ((s : ℝ) + 1 + T) / m := by
    rw [le_div_iff₀ hm0]
    linarith
  refine strict_window (by omega) (by linarith) (row_bound hm h1 hT h2 h) h3 ?_
  have hc : ((h.choose 2 : ℕ) : ℝ) = h * (h - 1) / 2 := Nat.cast_choose_two ℝ h
  push_cast
  rw [hc]
  have key : (((m : ℝ) + h - 1) * (h * m + (s + 1 + T))) <
      ((s : ℝ) + h * m + h * (h - 1) / 2 + 4 * T + 1) * m := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      push_cast
      nlinarith
    · have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h0
      have k1 : ((h : ℝ) - 1) * (s + 1 + T) ≤ (h - 1) * (2 * m) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have k2 : (h : ℝ) * (h - 1) / 2 + 2 * (h - 1) < 3 * T := by nlinarith
      have k3 := mul_lt_mul_of_pos_right k2 hm0
      nlinarith
  have e : ((m : ℝ) + h - 1) * (h + (s + 1 + T) / m)
      = (((m : ℝ) + h - 1) * (h * m + (s + 1 + T))) / m := by
    field_simp
  rw [e, div_lt_iff₀ hm0]
  exact key

def rowStart (p : ℕ) : ℕ → ℕ
  | 0 => p - 2
  | h + 1 => rowStart p h + (p - h - 2)

lemma rowStart_eq {p : ℕ} : ∀ h m : ℕ, 2 ≤ m → m + h = p →
    rowStart p h + 2 = m + h * m + h.choose 2 := by
  intro h
  induction h with
  | zero =>
    intro m hm hp
    simp only [rowStart, Nat.choose_zero_succ]
    omega
  | succ h ih =>
    intro m hm hp
    have h1 := ih (m + 1) (by omega) (by omega)
    have h2 : (h + 1).choose 2 = h + h.choose 2 := by
      rw [Nat.choose_succ_succ' h 1, Nat.choose_one_right]
    have h3 : h * (m + 1) = h * m + h := Nat.mul_succ h m
    have h4 : (h + 1) * m = h * m + m := Nat.succ_mul h m
    simp only [rowStart]
    rw [h2, h4]
    omega

lemma rowStart_le (p : ℕ) : ∀ h : ℕ, rowStart p h ≤ (h + 1) * p := by
  intro h
  induction h with
  | zero =>
    simp only [rowStart]
    omega
  | succ h ih =>
    simp only [rowStart]
    rw [Nat.succ_mul (h + 1) p]
    omega

lemma row_count {p h m : ℕ} (hm : 2 ≤ m) (hp : m + h = p) (hh : h * h ≤ window p)
    (hC : rowStart p (h + 1) ≤ p.choose 2) :
    (m - 2) / (4 * window p) ≤
      rises (c p) (p.choose 2 - rowStart p (h + 1)) (p.choose 2 - rowStart p h) := by
  set T := window p with hT
  have hT2 : 2 ≤ T := two_le_window p
  have hTm : window m ≤ T := window_mono (by omega) (by omega)
  have hrow := rowStart_eq (p := p) h m hm hp
  have hnext : rowStart p (h + 1) = rowStart p h + (m - 2) := by
    simp only [rowStart]
    omega
  set k := (m - 2) / (4 * T) with hk
  have hkT : k * (4 * T) ≤ m - 2 := Nat.div_mul_le_self _ _
  have hwin := rises_windows (c p) (p.choose 2 - rowStart p h - k * (4 * T)) (4 * T) k (by
    intro i hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hi
    have e0 : k * (4 * T) = i * (4 * T) + j * (4 * T) + 4 * T := by
      rw [hj]
      ring
    rw [e0] at hkT ⊢
    have := row_window (m := m) (s := m - 2 + j * (4 * T)) (h := h) (T := T) hm (by omega) hTm
      (by omega) hh (by rw [hp]; omega)
    rw [hp] at this
    have e1 : p.choose 2 - (m - 2 + j * (4 * T) + h * m + h.choose 2 + 4 * T)
        = p.choose 2 - rowStart p h - (i * (4 * T) + j * (4 * T) + 4 * T) + i * (4 * T) := by
      omega
    have e2 : p.choose 2 - (m - 2 + j * (4 * T) + h * m + h.choose 2)
        = p.choose 2 - rowStart p h - (i * (4 * T) + j * (4 * T) + 4 * T) + i * (4 * T)
          + 4 * T := by
      omega
    rwa [e1, e2] at this)
  exact hwin.trans (rises_mono _ (by omega) (by omega))

lemma row_real {p h m T : ℕ} (hp : m + h = p) (hT : 2 ≤ T) (hh : h ≤ T) (hpT : 16 * T ≤ p) :
    (p : ℝ) / (8 * T) ≤ (((m - 2) / (4 * T) : ℕ) : ℝ) := by
  have hT0 : (0 : ℝ) < T := by
    have : 0 < T := by omega
    exact_mod_cast this
  have h1 : m - 2 < ((m - 2) / (4 * T) + 1) * (4 * T) :=
    Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
  have h2 : p ≤ (m - 2) / (4 * T) * (8 * T) := by
    have e : ((m - 2) / (4 * T) + 1) * (4 * T) * 2
        = (m - 2) / (4 * T) * (8 * T) + 8 * T := by ring
    omega
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h2

lemma rows_sum {p : ℕ} (hpT : 16 * window p ≤ p) :
    ∀ M ≤ Nat.sqrt (window p) + 1, (M : ℝ) * ((p : ℝ) / (8 * window p)) ≤
      (rises (c p) (p.choose 2 - rowStart p M) (p.choose 2 - rowStart p 0) : ℝ) := by
  have hT2 := two_le_window p
  intro M
  induction M with
  | zero =>
    intro _
    rw [Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  | succ h ih =>
    intro hM
    have hhs : h ≤ Nat.sqrt (window p) := by omega
    have hh : h * h ≤ window p := (Nat.mul_le_mul hhs hhs).trans (Nat.sqrt_le _)
    have hhT : h ≤ window p := hhs.trans (Nat.sqrt_le_self _)
    have hC : rowStart p (h + 1) ≤ p.choose 2 := by
      have h1 := rowStart_le p (h + 1)
      have h2 := two_mul_choose p
      have h3 : 2 * (h + 1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hrow := row_count (p := p) (h := h) (m := p - h) (by omega) (by omega) hh hC
    have hreal := row_real (p := p) (h := h) (m := p - h) (T := window p) (by omega) hT2 hhT hpT
    have hmono : rowStart p h ≤ rowStart p (h + 1) := by
      simp only [rowStart]
      omega
    have hmono0 : ∀ j, rowStart p 0 ≤ rowStart p j := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ihj =>
        refine ihj.trans ?_
        simp only [rowStart]
        omega
    have hadd := rises_add (c p) (a := p.choose 2 - rowStart p (h + 1))
      (b := p.choose 2 - rowStart p h) (d := p.choose 2 - rowStart p 0) (by omega)
      (by have := hmono0 h; omega)
    have hrow' : (((p - h - 2) / (4 * window p) : ℕ) : ℝ) ≤
        (rises (c p) (p.choose 2 - rowStart p (h + 1)) (p.choose 2 - rowStart p h) : ℝ) := by
      exact_mod_cast hrow
    have := ih (by omega)
    rw [← hadd]
    push_cast at hreal hrow' ⊢
    linarith

lemma window_le {p e : ℕ} (hp : 1 ≤ p) (h : p ^ 3 ≤ 2 ^ e) : window p ≤ e + 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : Real.logb 2 ((p : ℝ) ^ 3) ≤ Real.logb 2 ((2 : ℝ) ^ e) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have h2 : ⌈3 * Real.logb 2 (p : ℝ)⌉₊ ≤ e := Nat.ceil_le.2 (by exact_mod_cast h1)
  unfold window
  omega

lemma le_logb {p j : ℕ} (h : 2 ^ j ≤ p) : (j : ℝ) ≤ Real.logb 2 p := by
  have h2 : Real.logb 2 ((2 : ℝ) ^ j) ≤ Real.logb 2 p :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2

lemma sixteen_window {p : ℕ} (hp : 464 ≤ p) : 16 * window p ≤ p := by
  rcases Nat.lt_or_ge p 512 with h | h
  · have h1 := window_le (p := p) (e := 27) (by omega)
      ((Nat.pow_le_pow_left h.le 3).trans (by norm_num))
    omega
  · have hne : p ≠ 0 := by omega
    set j := Nat.log 2 p with hj
    have h1 : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hne
    have h2 : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have h3 := window_le (p := p) (e := (j + 1) * 3) (by omega) (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h2.le 3)
    have h9 : 9 ≤ j := by
      by_contra hcon
      have : 2 ^ (j + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4 : ∀ i, 9 ≤ i → 48 * i + 80 ≤ 2 ^ i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => norm_num
      | succ i hi ih =>
        rw [pow_succ]
        omega
    have := h4 j h9
    omega

lemma big_case {p : ℕ} (hp : 464 ≤ p) :
    (p : ℝ) / (16 * Real.sqrt (Real.logb 2 (p : ℝ))) ≤ (strictSteps p : ℝ) := by
  have hpT := sixteen_window hp
  have hT2 := two_le_window p
  have hsum := rows_sum hpT (Nat.sqrt (window p) + 1) le_rfl
  have hend : p.choose 2 - rowStart p 0 = (p - 1).choose 2 + 1 := by
    have := choose_pred (p := p) (by omega)
    simp only [rowStart]
    omega
  have hstart : 1 ≤ p.choose 2 - rowStart p (Nat.sqrt (window p) + 1) := by
    have h1 := rowStart_le p (Nat.sqrt (window p) + 1)
    have h2 := two_mul_choose p
    have h4 := Nat.sqrt_le_self (window p)
    have h3 : (2 * (Nat.sqrt (window p) + 1 + 1) + 1) * p ≤ (p - 1) * p :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : rowStart p (Nat.sqrt (window p) + 1) < p.choose 2 := by nlinarith
    omega
  have hle : (rises (c p) (p.choose 2 - rowStart p (Nat.sqrt (window p) + 1))
      (p.choose 2 - rowStart p 0) : ℝ) ≤ (strictSteps p : ℝ) := by
    rw [strictSteps_eq]
    exact_mod_cast rises_mono (c p) hstart hend.le
  refine le_trans ?_ (hsum.trans hle)
  set L := Real.logb 2 (p : ℝ) with hL
  have hL3 : (3 : ℝ) ≤ L := by
    have := le_logb (p := p) (j := 3) (by omega)
    exact_mod_cast this
  have hTL : (window p : ℝ) ≤ 4 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * L by linarith)
    unfold window
    push_cast
    linarith
  have hT0 : (0 : ℝ) < window p := by
    have : 0 < window p := by omega
    exact_mod_cast this
  have hM : (window p : ℝ) ≤ ((Nat.sqrt (window p) + 1 : ℕ) : ℝ) ^ 2 := by
    have := (Nat.lt_succ_sqrt (window p)).le
    rw [sq]
    exact_mod_cast this
  set M : ℝ := ((Nat.sqrt (window p) + 1 : ℕ) : ℝ) with hMdef
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have key : (window p : ℝ) ≤ 2 * M * Real.sqrt L := by
    refine (pow_le_pow_iff_left₀ hT0.le (by positivity) two_ne_zero).1 ?_
    calc (window p : ℝ) ^ 2 = window p * window p := sq _
      _ ≤ M ^ 2 * (4 * L) := mul_le_mul hM hTL hT0.le (by positivity)
      _ = (2 * M * Real.sqrt L) ^ 2 := by
        rw [mul_pow, mul_pow, hsq]
        ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 8 * p by positivity)
  nlinarith

lemma small_table : ∀ p < 464, 12 ≤ p → p ^ 3 ≤ 2 ^ (Nat.log2 (p ^ 3 - 1) + 1) ∧
    2 ^ Nat.log2 p ≤ p ∧
    p ^ 2 ≤ 256 * ((p + 1) / (Nat.log2 (p ^ 3 - 1) + 1 + 2)) ^ 2 * Nat.log2 p := by
  decide +kernel

lemma mid_case {p : ℕ} (hp : 12 ≤ p) (hp' : p < 464) :
    (p : ℝ) / (16 * Real.sqrt (Real.logb 2 (p : ℝ))) ≤ (strictSteps p : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := small_table p hp' hp
  set e := Nat.log2 (p ^ 3 - 1) + 1 with he
  set j := Nat.log2 p with hj
  have hw := window_le (p := p) (by omega) h1
  have hk : (p + 1) / (e + 2) ≤ strictSteps p :=
    (Nat.div_le_div_left hw (by have := two_le_window p; omega)).trans
      (logarithmic_window p (by omega)).2.2
  set k := (p + 1) / (e + 2) with hkdef
  have hL := le_logb h2
  set L := Real.logb 2 (p : ℝ) with hLdef
  have hL3 : (3 : ℝ) ≤ L := by
    have := le_logb (p := p) (j := 3) (by omega)
    exact_mod_cast this
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have h3' : (p : ℝ) ^ 2 ≤ 256 * (k : ℝ) ^ 2 * j := by exact_mod_cast h3
  have key : (p : ℝ) ≤ k * (16 * Real.sqrt L) := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) (by positivity) two_ne_zero).1 ?_
    calc (p : ℝ) ^ 2 ≤ 256 * (k : ℝ) ^ 2 * j := h3'
      _ ≤ 256 * (k : ℝ) ^ 2 * L := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (k * (16 * Real.sqrt L)) ^ 2 := by
        rw [mul_pow, mul_pow, hsq]
        ring
  rw [div_le_iff₀ (by positivity)]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast hk

lemma one_le_strictSteps {p : ℕ} (hp : 3 ≤ p) : 1 ≤ strictSteps p := by
  have hc := choose_pred (p := p) (by omega)
  have h1 := le_c le_rfl (bound_base (p := p) (r := p - 2) (by omega))
  have h2 := c_le (p := p) (q := (p - 1).choose 2) (r := p - 1) (by omega) (by omega)
  have e1 : p.choose 2 - (p - 2) = (p - 1).choose 2 + 1 := by omega
  rw [e1, div_one] at h1
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have h3 : ((p : ℝ) - 1) / (((p - 1 : ℕ) : ℝ) + 1) < 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_lt_one hp0]
    linarith
  have h4 : 0 < (p - 1).choose 2 := Nat.choose_pos (by omega)
  rw [strictSteps_eq]
  exact (rises_pos (c p) ((p - 1).choose 2) 1 (lt_of_le_of_lt h2 (lt_of_lt_of_le h3 h1))).trans
    (rises_mono _ h4 le_rfl)

theorem strict_steps_lower_bound (p : ℕ) (hp : 3 ≤ p) :
    (p : ℝ) / (16 * Real.sqrt (Real.logb 2 (p : ℝ))) ≤ (strictSteps p : ℝ) := by
  rcases Nat.lt_or_ge p 12 with h | h
  · have hL : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
      have := le_logb (p := p) (j := 1) (by omega)
      exact_mod_cast this
    have hs : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (p : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hL
    have h1 : (1 : ℝ) ≤ (strictSteps p : ℝ) := by exact_mod_cast one_le_strictSteps hp
    refine le_trans ?_ h1
    rw [div_le_one (by positivity)]
    have : (p : ℝ) ≤ 16 := by exact_mod_cast (by omega : p ≤ 16)
    linarith
  · rcases Nat.lt_or_ge p 464 with h' | h'
    · exact mid_case h h'
    · exact big_case h'

end Erdos667.LogarithmicWindow
