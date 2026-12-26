import Mathlib

universe u

namespace Erdos760.CochromaticHalf

open Finset

def Cocolorable {V : Type u} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ i, H.IsClique {v | f v = i} ∨ H.IsIndepSet {v | f v = i}

noncomputable def cochromaticNumber {V : Type u} (H : SimpleGraph V) : ℕ :=
  sInf {k | Cocolorable H k}

def Col {V : Type u} (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ U, c v < k) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → c u ≠ c v

section

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

lemma col_union {U U' : Finset V} {k k' : ℕ} (h : Col G U k) (h' : Col G U' k') :
    Col G (U ∪ U') (k + k') := by
  obtain ⟨c, hc, hc2⟩ := h
  obtain ⟨c', hc', hc2'⟩ := h'
  refine ⟨fun v => if v ∈ U then c v else k + c' v, ?_, ?_⟩
  · intro v hv
    by_cases hU : v ∈ U
    · have := hc v hU
      simp only [hU, ite_true]
      omega
    · have := hc' v ((mem_union.1 hv).resolve_left hU)
      simp only [hU, ite_false]
      omega
  · intro u hu v hv huv
    by_cases h1 : u ∈ U <;> by_cases h2 : v ∈ U <;> simp only [h1, h2, ite_true, ite_false]
    · exact hc2 u h1 v h2 huv
    · have := hc u h1
      omega
    · have := hc v h2
      omega
    · have := hc2' u ((mem_union.1 hu).resolve_left h1) v ((mem_union.1 hv).resolve_left h2) huv
      omega

lemma col_biUnion {ι : Type*} [DecidableEq ι] (I : Finset ι) (U : ι → Finset V) (d : ℕ)
    (h : ∀ i ∈ I, Col G (U i) d) : Col G (I.biUnion U) (I.card * d) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [biUnion_insert, card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact col_union (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma col_card (U : Finset V) : Col G U U.card := by
  have h := col_biUnion (G := G) U (fun v => {v}) 1 fun v _ =>
    ⟨0, by simp, by
      intro a ha b hb hab
      rw [mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab.ne⟩
  simpa using h

lemma col_of_sparse [DecidableRel G.Adj] (d : ℕ) (U : Finset V)
    (h : ∀ B ⊆ U, B.Nonempty → ∃ v ∈ B, (B.filter (G.Adj v)).card < d) : Col G U d := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨v, hv, hd⟩ := h U Subset.rfl hne
    obtain ⟨c, hc, hc2⟩ := ih (U.erase v) (erase_ssubset hv)
      fun B hB => h B (hB.trans (erase_subset v U))
    obtain ⟨a, ha, ha2⟩ : ∃ a ∈ range d, a ∉ (U.filter (G.Adj v)).image c :=
      exists_mem_notMem_of_card_lt_card (by
        rw [card_range]
        exact card_image_le.trans_lt hd)
    have key : ∀ w ∈ U, G.Adj v w → a ≠ c w := fun w hw hvw e =>
      ha2 (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hvw⟩, e.symm⟩)
    refine ⟨Function.update c v a, ?_, ?_⟩
    · intro w hw
      by_cases e : w = v
      · subst e
        simpa using ha
      · rw [Function.update_of_ne e]
        exact hc w (mem_erase.2 ⟨e, hw⟩)
    · intro x hx y hy hxy
      by_cases e : x = v
      · subst e
        rw [Function.update_self, Function.update_of_ne hxy.ne']
        exact key y hy hxy
      · by_cases e' : y = v
        · subst e'
          rw [Function.update_self, Function.update_of_ne e]
          exact (key x hx hxy.symm).symm
        · rw [Function.update_of_ne e, Function.update_of_ne e']
          exact hc2 x (mem_erase.2 ⟨e, hx⟩) y (mem_erase.2 ⟨e', hy⟩) hxy

lemma count {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (F : Finset α) (S : Finset κ) :
    (univ.filter (fun ω : α → κ => ∀ e ∈ F, ω e ∈ S)).card * Fintype.card κ ^ F.card =
      S.card ^ F.card * Fintype.card (α → κ) := by
  have h1 : univ.filter (fun ω : α → κ => ∀ e ∈ F, ω e ∈ S) =
      Fintype.piFinset fun e => if e ∈ F then S else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    by_cases he : e ∈ F <;> simp [he]
  have h2 : ∏ e, (if e ∈ F then S else univ).card =
      S.card ^ F.card * Fintype.card κ ^ (Fintype.card α - F.card) := by
    simp only [apply_ite card, card_univ]
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
    congr 2
    rw [← card_compl]
    congr 1
    ext
    simp
  rw [h1, Fintype.card_piFinset, h2, Fintype.card_fun, mul_assoc, ← pow_add,
    Nat.sub_add_cancel (card_le_univ F)]

def edges (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Finset (Sym2 V) :=
  ((B ×ˢ B).filter fun p => G.Adj p.1 p.2).image fun p => s(p.1, p.2)

lemma edges_card [DecidableRel G.Adj] {B : Finset V} {r : ℕ}
    (h : ∀ v ∈ B, r ≤ (B.filter (G.Adj v)).card) : r * B.card ≤ 2 * (edges G B).card := by
  have h1 : ((B ×ˢ B).filter fun p => G.Adj p.1 p.2).card =
      ∑ v ∈ B, (B.filter (G.Adj v)).card := by
    simp only [card_filter, sum_product]
  have h2 := card_nsmul_le_sum B (fun v => (B.filter (G.Adj v)).card) r h
  rw [← h1, smul_eq_mul, mul_comm] at h2
  refine h2.trans (card_le_mul_card_image _ 2 fun b _ => ?_)
  induction b with
  | h x y =>
    refine (card_le_card (t := {(x, y), (y, x)}) ?_).trans card_le_two
    rintro ⟨p, q⟩ hp
    have h3 := (mem_filter.1 hp).2
    rw [Sym2.eq_iff] at h3
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    exact h3

lemma bad_lt [Fintype V] [DecidableRel G.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (S : Finset κ) (W : Finset V) (N : ℝ) (hN : 0 < N) (hW : (W.card : ℝ) ≤ N)
    (r : ℕ) (hr : ((S.card : ℝ) / Fintype.card κ) ^ r * (16 * N ^ 2) ≤ 1) :
    ∃ X : Finset (Sym2 V → κ), 2 * X.card < Fintype.card (Sym2 V → κ) ∧
      ∀ ω ∉ X, ∀ B ⊆ W, B.Nonempty → (∀ v ∈ B, r ≤ (B.filter (G.Adj v)).card) →
        ∃ e ∈ edges G B, ω e ∉ S := by
  classical
  set P := W.powerset.filter fun B =>
    B.Nonempty ∧ ∀ v ∈ B, r ≤ (B.filter (G.Adj v)).card with hP
  set A : Finset V → Finset (Sym2 V → κ) := fun B =>
    univ.filter fun ω => ∀ e ∈ edges G B, ω e ∈ S with hA
  refine ⟨P.biUnion A, ?_, ?_⟩
  · set p : ℝ := (S.card : ℝ) / Fintype.card κ with hp
    set K : ℝ := (Fintype.card (Sym2 V → κ) : ℝ) with hK
    set x : ℝ := 1 / (4 * N) with hx
    have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hK0 : 0 < K := by
      rw [hK]
      exact_mod_cast Fintype.card_pos
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one hκ]
      exact_mod_cast card_le_univ S
    have hx0 : 0 < x := by positivity
    have hprx : p ^ r ≤ x ^ 2 := by
      have : x ^ 2 = 1 / (16 * N ^ 2) := by
        rw [hx]
        field_simp
        norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact hr
    have h1 : ∀ B ∈ P, ((A B).card : ℝ) ≤ x ^ B.card * K := by
      intro B hB
      have hdeg := (mem_filter.1 hB).2.2
      have hc : ((A B).card : ℝ) = p ^ (edges G B).card * K := by
        have := count (edges G B) S
        have h3 : ((A B).card : ℝ) * (Fintype.card κ : ℝ) ^ (edges G B).card =
            (S.card : ℝ) ^ (edges G B).card * K := by
          rw [hK]
          exact_mod_cast this
        rw [hp, div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity)]
        exact h3
      rw [hc]
      refine mul_le_mul_of_nonneg_right ?_ hK0.le
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      calc (p ^ (edges G B).card) ^ 2 = p ^ (2 * (edges G B).card) := by
            rw [← pow_mul, mul_comm]
        _ ≤ p ^ (r * B.card) := pow_le_pow_of_le_one hp0 hp1 (edges_card hdeg)
        _ = (p ^ r) ^ B.card := pow_mul _ _ _
        _ ≤ (x ^ 2) ^ B.card := pow_le_pow_left₀ (by positivity) hprx _
        _ = (x ^ B.card) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : ∑ B ∈ P, x ^ B.card ≤ (x + 1) ^ W.card - 1 := by
      have h3 := sum_pow_mul_eq_add_pow x 1 W
      simp only [one_pow, mul_one] at h3
      rw [← h3, ← add_sum_erase _ _ (empty_mem_powerset W)]
      simp only [card_empty, pow_zero, add_sub_cancel_left]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro B hB
      exact mem_erase.2 ⟨(mem_filter.1 hB).2.1.ne_empty, (mem_filter.1 hB).1⟩
    have h4 : (x + 1) ^ W.card ≤ 4 / 3 := by
      have h5 : (x + 1) ^ W.card ≤ Real.exp (1 / 4) := by
        calc (x + 1) ^ W.card ≤ Real.exp x ^ W.card :=
              pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
          _ = Real.exp (W.card * x) := (Real.exp_nat_mul x _).symm
          _ ≤ Real.exp (1 / 4) := by
              refine Real.exp_le_exp.2 ?_
              calc (W.card : ℝ) * x ≤ N * x := mul_le_mul_of_nonneg_right hW hx0.le
                _ = 1 / 4 := by
                  rw [hx]
                  field_simp
      have h6 := Real.add_one_le_exp (-(1 / 4) : ℝ)
      have h7 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [Real.exp_pos (1 / 4)]
    have h8 : ((P.biUnion A).card : ℝ) ≤ (∑ B ∈ P, x ^ B.card) * K := by
      rw [sum_mul]
      calc ((P.biUnion A).card : ℝ) ≤ ∑ B ∈ P, ((A B).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ _ := sum_le_sum h1
    have h9 : 2 * ((P.biUnion A).card : ℝ) < K := by nlinarith
    rw [hK] at h9
    exact_mod_cast h9
  · intro ω hω B hB hne hdeg
    by_contra hcon
    push Not at hcon
    exact hω (mem_biUnion.2 ⟨B, mem_filter.2 ⟨mem_powerset.2 hB, hne, hdeg⟩,
      mem_filter.2 ⟨mem_univ _, hcon⟩⟩)

lemma round [Fintype V] (W : Finset V) (N : ℝ) (hN : 0 < N) (hW : (W.card : ℝ) ≤ N)
    (Q d s : ℕ) (hQ : 0 < Q) (h1 : (1 / (Q : ℝ)) ^ d * (16 * N ^ 2) ≤ 1)
    (h2 : (1 - 1 / (Q : ℝ)) ^ s * (16 * N ^ 2) ≤ 1) :
    ∃ H ≤ G, (∀ K ⊆ W, H.IsClique (K : Set V) → K.card ≤ s) ∧
      ∀ U ⊆ W, H.IsIndepSet (U : Set V) → Col G U d := by
  classical
  have : NeZero Q := ⟨hQ.ne'⟩
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨X, hX, hX2⟩ := bad_lt (G := G) (κ := Fin Q) {0} W N hN hW d (by simpa using h1)
  obtain ⟨Y, hY, hY2⟩ := bad_lt (G := G) (κ := Fin Q) {0}ᶜ W N hN hW s (by
    have : ((({0}ᶜ : Finset (Fin Q)).card : ℝ) / Fintype.card (Fin Q)) = 1 - 1 / (Q : ℝ) := by
      rw [card_compl, card_singleton, Fintype.card_fin, Nat.cast_sub hQ, Nat.cast_one, sub_div,
        div_self hQ'.ne']
    rw [this]
    exact h2)
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ X ∪ Y := by
    by_contra hcon
    push Not at hcon
    have h3 : X ∪ Y = univ := eq_univ_iff_forall.2 hcon
    have h4 := card_union_le X Y
    rw [h3, card_univ] at h4
    omega
  rw [mem_union, not_or] at hω
  refine ⟨G.deleteEdges {e | ω e = 0}, G.deleteEdges_le _, ?_, ?_⟩
  · intro K hK hcl
    by_contra hlt
    push Not at hlt
    obtain ⟨e, he, he2⟩ := hY2 ω hω.2 K hK (card_pos.1 (by omega)) (fun v hv => by
      have h5 : K.erase v ⊆ K.filter (G.Adj v) := fun w hw => by
        rw [mem_erase] at hw
        exact mem_filter.2 ⟨hw.2, (SimpleGraph.deleteEdges_adj.1 (hcl hv hw.2 hw.1.symm)).1⟩
      have h6 := card_le_card h5
      rw [card_erase_of_mem hv] at h6
      omega)
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
    obtain ⟨hab1, hab2⟩ := mem_filter.1 hab
    rw [mem_product] at hab1
    have h7 := (SimpleGraph.deleteEdges_adj.1 (hcl hab1.1 hab1.2 hab2.ne)).2
    rw [mem_compl, not_not, mem_singleton] at he2
    exact h7 he2
  · intro U hU hin
    refine col_of_sparse d U fun B hB hne => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, he2⟩ := hX2 ω hω.1 B (hB.trans hU) hne hcon
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
    obtain ⟨hab1, hab2⟩ := mem_filter.1 hab
    rw [mem_product] at hab1
    rw [mem_singleton] at he2
    exact hin (hB hab1.1) (hB hab1.2) hab2.ne (SimpleGraph.deleteEdges_adj.2 ⟨hab2, he2⟩)

lemma split [Fintype V] {H : SimpleGraph V} {z : ℕ} (hz : Cocolorable H z) (W : Finset V)
    (d s : ℕ) (ha : ∀ K ⊆ W, H.IsClique (K : Set V) → K.card ≤ s)
    (hb : ∀ U ⊆ W, H.IsIndepSet (U : Set V) → Col G U d) :
    ∃ W' : Finset V, ∃ i j : ℕ, i + j = z ∧ W'.card ≤ j * s ∧
      ∀ k, Col G W' k → Col G W (i * d + k) := by
  classical
  obtain ⟨f, hf⟩ := hz
  set I : Finset (Fin z) := univ.filter fun i => H.IsIndepSet {v | f v = i} with hI
  refine ⟨W.filter fun v => f v ∉ I, I.card, Iᶜ.card, ?_, ?_, ?_⟩
  · rw [card_add_card_compl, Fintype.card_fin]
  · rw [mul_comm]
    refine card_le_mul_card_image_of_maps_to (f := f)
      (fun v hv => mem_compl.2 (mem_filter.1 hv).2) s fun i hi => ?_
    refine ha _ ((filter_subset _ _).trans (filter_subset _ _)) ?_
    have h1 : H.IsClique {v | f v = i} :=
      (hf i).resolve_right fun h => mem_compl.1 hi (mem_filter.2 ⟨mem_univ i, h⟩)
    exact Set.Pairwise.mono (fun v hv => (mem_filter.1 hv).2) h1
  · intro k hk
    have h1 := col_biUnion (G := G) I (fun i => W.filter fun v => f v = i) d fun i hi =>
      hb _ (filter_subset _ _) ((mem_filter.1 hi).2.mono fun v hv => (mem_filter.1 hv).2)
    have h2 : (I.biUnion fun i => W.filter fun v => f v = i) ∪ (W.filter fun v => f v ∉ I) =
        W := by
      ext v
      simp only [mem_union, mem_biUnion, mem_filter]
      constructor
      · rintro (⟨i, _, h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hv : f v ∈ I
        · exact Or.inl ⟨f v, hv, h, rfl⟩
        · exact Or.inr ⟨h, hv⟩
    have h3 := col_union h1 hk
    rwa [h2] at h3

lemma core [Fintype V] {m z t l d : ℕ} (hG : G.chromaticNumber = m) (hm : 2 ≤ m)
    (h : ∀ H ≤ G, Cocolorable H z) (hl : m ≤ 2 ^ l) (hd : 4 * l ≤ t * d) :
    m ≤ z * (2 * l + 2 * t + d + 7) := by
  by_contra hlt
  push Not at hlt
  have hz : 4 * z ≤ m := by
    have := Nat.mul_le_mul_left z (show 4 ≤ 2 * l + 2 * t + d + 7 by omega)
    linarith
  have hz2 : 2 * l * z ≤ m := by
    have := Nat.mul_le_mul_left z (show 2 * l ≤ 2 * l + 2 * t + d + 7 by omega)
    linarith
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hlR : (m : ℝ) ≤ 2 ^ l := by exact_mod_cast hl
  have hm4 : (m : ℝ) ^ 4 ≤ 2 ^ (4 * l) := by
    calc (m : ℝ) ^ 4 ≤ (2 ^ l) ^ 4 := pow_le_pow_left₀ hm0.le hlR 4
      _ = 2 ^ (4 * l) := by rw [← pow_mul, mul_comm]
  have hN : 16 * ((m : ℝ) ^ 2 / 4) ^ 2 = m ^ 4 := by ring
  obtain ⟨W₁, i₀, j₀, hij₀, hW₁, hc₀⟩ := split (G := G) (h G le_rfl) univ 1 m
    (fun K _ hK => by
      have h1 := hK.card_le_chromaticNumber
      rw [hG] at h1
      exact_mod_cast h1)
    (fun U _ hU => ⟨0, by simp, fun u hu v hv huv => absurd huv (hU hu hv huv.ne)⟩)
  have hN₁ : (W₁.card : ℝ) ≤ (m : ℝ) ^ 2 / 4 := by
    have h1 : 4 * W₁.card ≤ m * m := by
      calc 4 * W₁.card ≤ 4 * (z * m) := by
            refine Nat.mul_le_mul_left 4 (hW₁.trans (Nat.mul_le_mul_right m ?_))
            omega
        _ = 4 * z * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m hz
    have h2 : (4 : ℝ) * W₁.card ≤ m * m := by exact_mod_cast h1
    linarith
  obtain ⟨H₁, hH₁, ha₁, hb₁⟩ := round (G := G) W₁ ((m : ℝ) ^ 2 / 4) (by positivity) hN₁
    (2 ^ t) d (2 ^ t * (4 * l)) (by positivity) (by
      rw [hN, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      refine hm4.trans ?_
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two hd) (by
      rw [hN, pow_mul]
      have h1 : (1 - 1 / ((2 ^ t : ℕ) : ℝ)) ^ (2 ^ t) ≤ 1 / 2 :=
        (Real.one_sub_div_pow_le_exp_neg (n := 2 ^ t) (t := 1)
          (by exact_mod_cast Nat.one_le_two_pow)).trans Real.exp_neg_one_lt_half.le
      have h2 : (0 : ℝ) ≤ 1 - 1 / ((2 ^ t : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact_mod_cast Nat.one_le_two_pow
      calc _ ≤ ((1 : ℝ) / 2) ^ (4 * l) * 2 ^ (4 * l) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) hm4 (by positivity) (by positivity)
        _ = 1 := by
            rw [← mul_pow]
            norm_num)
  obtain ⟨W₂, i₁, j₁, hij₁, hW₂, hc₁⟩ := split (h H₁ hH₁) W₁ d _ ha₁ hb₁
  have hN₂ : (W₂.card : ℝ) ≤ 2 ^ (t + 1) * m := by
    have h1 : W₂.card ≤ 2 ^ (t + 1) * m := by
      calc W₂.card ≤ z * (2 ^ t * (4 * l)) := by
            refine hW₂.trans (Nat.mul_le_mul_right _ ?_)
            omega
        _ = 2 ^ (t + 1) * (2 * l * z) := by ring
        _ ≤ 2 ^ (t + 1) * m := Nat.mul_le_mul_left _ hz2
    exact_mod_cast h1
  have h3 : ((1 : ℝ) / 2) ^ (2 * l + 2 * t + 6) * (16 * (2 ^ (t + 1) * m) ^ 2) ≤ 1 := by
    calc _ = ((1 : ℝ) / 2) ^ (2 * l + 2 * t + 6) * 2 ^ (2 * t + 6) * m ^ 2 := by ring
      _ ≤ ((1 : ℝ) / 2) ^ (2 * l + 2 * t + 6) * 2 ^ (2 * t + 6) * (2 ^ l) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le hlR 2) (by positivity)
      _ = ((1 : ℝ) / 2) ^ (2 * l + 2 * t + 6) * 2 ^ (2 * l + 2 * t + 6) := by ring
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  obtain ⟨H₂, hH₂, ha₂, hb₂⟩ := round (G := G) W₂ (2 ^ (t + 1) * m) (by positivity) hN₂
    2 (2 * l + 2 * t + 6) (2 * l + 2 * t + 6) two_pos (by exact_mod_cast h3) (by
      have : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [this]
      exact h3)
  obtain ⟨W₃, i₂, j₂, hij₂, hW₃, hc₂⟩ := split (h H₂ hH₂) W₂ _ _ ha₂ hb₂
  obtain ⟨c, hc, hc'⟩ := hc₀ _ (hc₁ _ (hc₂ _ (col_card W₃)))
  have hcol : G.Colorable (i₀ * 1 + (i₁ * d + (i₂ * (2 * l + 2 * t + 6) + W₃.card))) :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hc v (mem_univ v)⟩) fun {a b} hab e =>
      hc' a (mem_univ a) b (mem_univ b) hab (congrArg Fin.val e)⟩
  have h4 := hcol.chromaticNumber_le
  rw [hG] at h4
  have h5 : m ≤ i₀ * 1 + (i₁ * d + (i₂ * (2 * l + 2 * t + 6) + W₃.card)) := by
    exact_mod_cast h4
  have h6 : i₁ * d ≤ z * d := Nat.mul_le_mul_right d (by omega)
  have h7 : i₂ * (2 * l + 2 * t + 6) + W₃.card ≤ z * (2 * l + 2 * t + 6) := by
    rw [← hij₂, add_mul]
    exact Nat.add_le_add_left hW₃ _
  have h8 : z * (2 * l + 2 * t + d + 7) = z + (z * d + z * (2 * l + 2 * t + 6)) := by ring
  omega

end

lemma cocolorable_mono {V : Type u} {H : SimpleGraph V} {k k' : ℕ} (h : Cocolorable H k)
    (hk : k ≤ k') : Cocolorable H k' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun v => Fin.castLE hk (f v), fun i => ?_⟩
  by_cases hi : ∃ v, Fin.castLE hk (f v) = i
  · obtain ⟨v, rfl⟩ := hi
    simpa only [Fin.castLE_inj] using hf (f v)
  · push Not at hi
    exact Or.inl fun a ha => absurd ha (hi a)

lemma cocolorable_self {V : Type u} [Finite V] (H : SimpleGraph V) :
    Cocolorable H (cochromaticNumber H) :=
  Nat.sInf_mem (s := {k | Cocolorable H k}) ⟨Nat.card V, Finite.equivFin V, fun _ =>
    Or.inl fun _ ha _ hb hab => absurd ((Finite.equivFin V).injective (ha.trans hb.symm)) hab⟩

theorem cochromatic_half {V : Type u} [Finite V] (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (hG : G.chromaticNumber = m) :
    ∃ H ≤ G, (m : ℝ) / (2 * Real.logb 2 m + 6 * √(Real.logb 2 m) + 16) ≤
      cochromaticNumber H := by
  classical
  have := Fintype.ofFinite V
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set L := Real.logb 2 m with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le one_lt_two hm0, Real.rpow_one]
    exact hmR
  set r := √L with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hL1
  have hrr : r * r = L := Real.mul_self_sqrt (by linarith)
  have hl : m ≤ 2 ^ ⌈L⌉₊ := by
    have h1 := (Real.logb_le_iff_le_rpow one_lt_two hm0).1 (Nat.le_ceil L)
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hl2 := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
  have ht := Nat.le_ceil r
  have ht2 := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  set l := ⌈L⌉₊
  set t := ⌈r⌉₊
  have ht0 : (0 : ℝ) < t := by linarith
  have hd := Nat.le_ceil (4 * (l : ℝ) / t)
  have hd2 := Nat.ceil_lt_add_one (show 0 ≤ 4 * (l : ℝ) / t by positivity)
  set d := ⌈4 * (l : ℝ) / t⌉₊
  have hd3 : 4 * l ≤ t * d := by
    rw [div_le_iff₀ ht0, mul_comm (d : ℝ)] at hd
    exact_mod_cast hd
  have hd4 : 4 * (l : ℝ) / t ≤ 4 * r + 4 := by
    rw [div_le_iff₀ ht0]
    nlinarith
  by_contra hcon
  push Not at hcon
  set D := 2 * L + 6 * r + 16 with hD
  have hD0 : 0 < D := by linarith
  have hx : 0 < (m : ℝ) / D := by positivity
  have hz := Nat.ceil_pos.2 hx
  have hzx : ((⌈(m : ℝ) / D⌉₊ - 1 : ℕ) : ℝ) < m / D := Nat.lt_ceil.1 (by omega)
  have hcore := core (t := t) hG hm (fun H hH => cocolorable_mono (cocolorable_self H)
    (Nat.le_pred_of_lt (Nat.lt_ceil.2 (hcon H hH)))) hl hd3
  set z := ⌈(m : ℝ) / D⌉₊ - 1
  have h1 : (m : ℝ) ≤ z * (2 * l + 2 * t + d + 7) := by exact_mod_cast hcore
  have h2 : (z : ℝ) * (2 * l + 2 * t + d + 7) ≤ z * D :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg z)
  rw [lt_div_iff₀ hD0] at hzx
  linarith

theorem cochromatic_half_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (m : ℕ), m₀ ≤ m →
      G.chromaticNumber = m →
        ∃ H ≤ G, (1 / 2 - ε) * m / Real.logb 2 m ≤ cochromaticNumber H := by
  refine ⟨max 2 ⌈(2 : ℝ) ^ ((11 / (2 * ε)) ^ 2)⌉₊, fun V _ G m hm hG => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  obtain ⟨H, hH, h⟩ := cochromatic_half G m hm2 hG
  refine ⟨H, hH, le_trans ?_ h⟩
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : (11 / (2 * ε)) ^ 2 ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hm0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hL1 : 1 ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hm0, Real.rpow_one]
    exact hmR
  set L := Real.logb 2 m
  have hr1 : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hrr : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have h2 : 11 ≤ 2 * ε * √L := by
    have h3 := Real.le_sqrt_of_sq_le h1
    rwa [div_le_iff₀ (by positivity), mul_comm] at h3
  rw [div_le_div_iff₀ (by linarith) (by linarith), mul_right_comm, mul_comm (m : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ hm0.le
  have h4 : 11 * √L ≤ 2 * ε * L := by nlinarith
  have h5 : 0 ≤ ε * (6 * √L + 16) := by positivity
  nlinarith

end Erdos760.CochromaticHalf
