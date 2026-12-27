import Mathlib

namespace Erdos1008.UnequalParts

def ContainsComplete {V : Type} [DecidableEq V] {k : ℕ} (s : Fin k → ℕ)
    (G : Finset (Finset V)) : Prop :=
  ∃ U : Fin k → Finset V, (∀ i, (U i).card = s i) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    ∀ x : Fin k → V, (∀ i, x i ∈ U i) → Finset.univ.image x ∈ G

def expQ {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  ∑ i, ∏ l ∈ Finset.Iio i, s l

open Finset

lemma card_colorings {α : Type} [Fintype α] [DecidableEq α] (T : ℕ) (S : Finset α)
    (g : α → Fin T) :
    (univ.filter fun c : α → Fin T => ∀ v ∈ S, c v = g v).card * T ^ S.card
      = T ^ Fintype.card α := by
  have h : (univ.filter fun c : α → Fin T => ∀ v ∈ S, c v = g v)
      = Fintype.piFinset fun v => if v ∈ S then {g v} else univ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ S <;> simp [hv]
  have h1 : ∀ v, (if v ∈ S then ({g v} : Finset (Fin T)) else univ).card
      = if v ∈ S then 1 else T := by
    intro v; split_ifs <;> simp
  have h2 : (univ.filter fun v => v ∉ S) = Sᶜ := by ext; simp
  rw [h, Fintype.card_piFinset]
  simp only [h1]
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add, h2, card_compl,
    Nat.sub_add_cancel (card_le_univ S)]

lemma deletion {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι] (T : ℕ) (hT : 0 < T)
    (X : Finset α) (B : Finset ι) (C : ι → Finset α) (hC : ∀ b ∈ B, (C b).Nonempty) :
    ∃ X' ⊆ X, (∀ b ∈ B, ¬ C b ⊆ X') ∧
      (X.card : ℝ) / T - ∑ b ∈ B, (1 / (T : ℝ)) ^ (C b).card ≤ X'.card := by
  let z : Fin T := ⟨0, hT⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have cnt : ∀ S : Finset α, ((univ.filter fun c : α → Fin T => ∀ v ∈ S, c v = z).card : ℝ)
      = (T : ℝ) ^ Fintype.card α * (1 / (T : ℝ)) ^ S.card := by
    intro S
    have h : ((univ.filter fun c : α → Fin T => ∀ v ∈ S, c v = z).card : ℝ) * (T : ℝ) ^ S.card
        = (T : ℝ) ^ Fintype.card α := by exact_mod_cast card_colorings T S (fun _ => z)
    rw [← h, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have s1 : ∑ c : α → Fin T, ((X.filter fun v => c v = z).card : ℝ)
      = (T : ℝ) ^ Fintype.card α * (X.card / T) := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm]
    have : ∀ v ∈ X, ∑ c : α → Fin T, (((if c v = z then 1 else 0 : ℕ)) : ℝ)
        = (T : ℝ) ^ Fintype.card α * (1 / T) := by
      intro v _
      have h := cnt {v}
      rw [card_singleton, pow_one, card_filter, Nat.cast_sum] at h
      rw [← h]
      exact sum_congr rfl fun c _ => by simp only [mem_singleton, forall_eq]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    ring
  have s2 : ∑ c : α → Fin T, ((B.filter fun b => ∀ v ∈ C b, c v = z).card : ℝ)
      = (T : ℝ) ^ Fintype.card α * ∑ b ∈ B, (1 / (T : ℝ)) ^ (C b).card := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← cnt (C b), card_filter, Nat.cast_sum]
  have hex : ∃ c ∈ (univ : Finset (α → Fin T)),
      (X.card : ℝ) / T - ∑ b ∈ B, (1 / (T : ℝ)) ^ (C b).card
        ≤ ((X.filter fun v => c v = z).card : ℝ)
          - ((B.filter fun b => ∀ v ∈ C b, c v = z).card : ℝ) := by
    refine Finset.exists_le_of_sum_le ⟨fun _ => z, mem_univ _⟩ ?_
    rw [sum_const, sum_sub_distrib, s1, s2, card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact le_of_eq (by ring)
  obtain ⟨c, -, hc⟩ := hex
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨X, Subset.rfl, fun b hb => isEmptyElim (hC b hb).choose, ?_⟩
    have : (0 : ℝ) ≤ ∑ b ∈ B, (1 / (T : ℝ)) ^ (C b).card := by positivity
    rw [X.eq_empty_of_isEmpty, card_empty, Nat.cast_zero, zero_div]
    linarith
  choose! pick hpick using hC
  refine ⟨(X.filter fun v => c v = z) \ ((B.filter fun b => ∀ v ∈ C b, c v = z).image pick),
    sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · intro b hb hsub
    have hb' : b ∈ B.filter fun b => ∀ v ∈ C b, c v = z :=
      mem_filter.2 ⟨hb, fun v hv => (mem_filter.1 (mem_sdiff.1 (hsub hv)).1).2⟩
    exact (mem_sdiff.1 (hsub (hpick b hb))).2 (mem_image_of_mem _ hb')
  · refine hc.trans ?_
    have h1 := le_card_sdiff ((B.filter fun b => ∀ v ∈ C b, c v = z).image pick)
      (X.filter fun v => c v = z)
    have h2 : ((B.filter fun b => ∀ v ∈ C b, c v = z).image pick).card
      ≤ (B.filter fun b => ∀ v ∈ C b, c v = z).card := card_image_le
    have h3 : (X.filter fun v => c v = z).card
        ≤ ((X.filter fun v => c v = z) \
            ((B.filter fun b => ∀ v ∈ C b, c v = z).image pick)).card
          + (B.filter fun b => ∀ v ∈ C b, c v = z).card := by omega
    have h4 : ((X.filter fun v => c v = z).card : ℝ)
        ≤ ((X.filter fun v => c v = z) \
            ((B.filter fun b => ∀ v ∈ C b, c v = z).image pick)).card
          + (B.filter fun b => ∀ v ∈ C b, c v = z).card := by exact_mod_cast h3
    linarith

def qq (s : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, ∏ l ∈ range i, s l

lemma expo (s : ℕ → ℕ) (hs : Monotone s) (h1 : ∀ i, 1 ≤ s i) {ι : Type} [DecidableEq ι]
    (p : ι → ℕ) (hp : Function.Injective p) (T : ℕ) (J : Finset ι) :
    (∀ i ∈ J, s (p i) ≤ T) →
    (∏ l ∈ range J.card, s l ≤ ∏ i ∈ J, s (p i)) ∧
    qq s J.card * T + 1 ≤ ∑ t ∈ range T, qq s (J.filter fun i => s (p i) ≤ t).card
      + qq s J.card + ∏ i ∈ J, s (p i) := by
  induction J using Finset.induction_on_max_value p with
  | empty => intro _; simp [qq]
  | insert a J ha hmax ih =>
    intro hT
    obtain ⟨ih1, ih2⟩ := ih fun i hi => hT i (mem_insert_of_mem hi)
    have hle : J.card ≤ p a := by
      have : J.image p ⊆ range (p a) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact mem_range.2 (lt_of_le_of_ne (hmax x hx) fun h => ha (hp h ▸ hx))
      simpa [card_image_of_injective _ hp] using card_le_card this
    have hr := hs hle
    have hq : qq s (J.card + 1) = qq s J.card + ∏ l ∈ range J.card, s l := by
      simp [qq, sum_range_succ]
    rw [card_insert_of_notMem ha, prod_insert ha, prod_range_succ, hq]
    refine ⟨by rw [mul_comm]; exact Nat.mul_le_mul hr ih1, ?_⟩
    have hsum : ∑ t ∈ range T, qq s ((insert a J).filter fun i => s (p i) ≤ t).card
        = ∑ t ∈ range T, qq s (J.filter fun i => s (p i) ≤ t).card
          + (T - s (p a)) * ∏ l ∈ range J.card, s l := by
      have h : ∀ t ∈ range T, qq s ((insert a J).filter fun i => s (p i) ≤ t).card
          = qq s (J.filter fun i => s (p i) ≤ t).card
            + if s (p a) ≤ t then ∏ l ∈ range J.card, s l else 0 := by
        intro t _
        rw [filter_insert]
        split_ifs with hat
        · have : (J.filter fun i => s (p i) ≤ t) = J :=
            filter_true_of_mem fun x hx => (hs (hmax x hx)).trans hat
          rw [this, card_insert_of_notMem ha, hq]
        · rfl
      rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      congr 2
      have : (range T).filter (fun t => s (p a) ≤ t) = Ico (s (p a)) T := by
        ext t; simp [and_comm]
      rw [this, Nat.card_Ico]
    rw [hsum]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hT a (mem_insert_self a J))
    obtain ⟨r, hr'⟩ := Nat.exists_eq_add_of_le (h1 (p a))
    have hTd : T - s (p a) = d := by omega
    rw [hTd]
    have hT2 : T = 1 + r + d := by omega
    rw [hr']
    have h3 : (∏ l ∈ range J.card, s l) * r ≤ (∏ i ∈ J, s (p i)) * r := Nat.mul_le_mul_right _ ih1
    generalize ∑ t ∈ range T, qq s (J.filter fun i => s (p i) ≤ t).card = S at *
    subst hT2
    nlinarith

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

def near (E : Finset (Fin k → V)) (J : Finset (Fin k)) (e : Fin k → V) : Finset (Fin k → V) :=
  E.filter fun x => ∀ i, i ∉ J → x i = e i

def Good (E : Finset (Fin k → V)) (N : ℕ) (q : ℕ → ℕ) (J : Finset (Fin k)) (e : Fin k → V) :
    Prop :=
  J.Nonempty ∧ (near E J e).card ≤ N ^ q J.card ∧
    ∀ J', J' ⊂ J → N ^ q J'.card ≤ (near E J' e).card

omit [Fintype V] in
lemma exists_good (hk : 0 < k) (E : Finset (Fin k → V)) (N : ℕ) (q : ℕ → ℕ) (hq : q 0 = 0)
    (hE : E.card ≤ N ^ q k) (e : Fin k → V) (he : e ∈ E) : ∃ J, Good E N q J e := by
  have hne : (univ.filter fun J : Finset (Fin k) =>
      J.Nonempty ∧ (near E J e).card ≤ N ^ q J.card).Nonempty := by
    refine ⟨univ, mem_filter.2 ⟨mem_univ _, ⟨⟨0, hk⟩, mem_univ _⟩, ?_⟩⟩
    rw [card_univ, Fintype.card_fin]
    exact (card_le_card (filter_subset _ _)).trans hE
  obtain ⟨J, hJ, hmin⟩ := exists_min_image _ card hne
  obtain ⟨-, hJ1, hJ2⟩ := mem_filter.1 hJ
  refine ⟨J, hJ1, hJ2, fun J' hJ' => ?_⟩
  rcases J'.eq_empty_or_nonempty with rfl | h0
  · rw [card_empty, hq, pow_zero]
    exact card_pos.2 ⟨e, mem_filter.2 ⟨he, fun _ _ => rfl⟩⟩
  · by_contra hcon
    have := hmin J' (mem_filter.2 ⟨mem_univ _, h0, by omega⟩)
    exact absurd (card_lt_card hJ') (by omega)

omit [Fintype V] in
open Classical in
lemma exists_level (hk : 0 < k) (E : Finset (Fin k → V)) (N : ℕ) (q : ℕ → ℕ) (hq : q 0 = 0)
    (hE : E.card ≤ N ^ q k) :
    ∃ J : Finset (Fin k), J.Nonempty ∧ E.card ≤ 2 ^ k * (E.filter (Good E N q J)).card := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < E.card := by
    have := hcon univ ⟨⟨0, hk⟩, mem_univ _⟩
    omega
  have h1 : ∀ J : Finset (Fin k), 2 ^ k * (E.filter (Good E N q J)).card < E.card := by
    intro J
    rcases J.eq_empty_or_nonempty with rfl | h0
    · have : E.filter (Good E N q ∅) = ∅ :=
        filter_false_of_mem fun x _ h => by simpa using h.1
      simpa [this] using hpos
    · exact hcon J h0
  have h2 : E ⊆ (univ : Finset (Finset (Fin k))).biUnion fun J => E.filter (Good E N q J) := by
    intro e he
    obtain ⟨J, hJ⟩ := exists_good hk E N q hq hE e he
    exact mem_biUnion.2 ⟨J, mem_univ _, mem_filter.2 ⟨he, hJ⟩⟩
  have h3 := (card_le_card h2).trans card_biUnion_le
  have h4 : ∑ J : Finset (Fin k), 2 ^ k * (E.filter (Good E N q J)).card
      < ∑ _J : Finset (Fin k), E.card :=
    sum_lt_sum_of_nonempty univ_nonempty fun J _ => h1 J
  rw [← mul_sum, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul] at h4
  exact absurd (Nat.mul_le_mul_left (2 ^ k) h3) (by omega)

omit [Fintype V] [DecidableEq V] in
lemma enum_finset (A : Finset V) (hA : 1 ≤ A.card) :
    ∃ g : ℕ → V, (∀ t, g t ∈ A) ∧ ∀ v ∈ A, ∃ t < A.card, g t = v := by
  refine ⟨fun t => if h : t < A.card then (A.equivFin.symm ⟨t, h⟩ : A).1
    else (A.equivFin.symm ⟨0, hA⟩ : A).1, fun t => ?_, fun v hv => ?_⟩
  · dsimp only
    split_ifs <;> exact Subtype.property _
  · refine ⟨A.equivFin ⟨v, hv⟩, (A.equivFin ⟨v, hv⟩).2, ?_⟩
    simp

open Classical in
lemma count_boxes (E : Finset (Fin k → V)) (N : ℕ) (q : ℕ → ℕ) (J : Finset (Fin k))
    (r : Fin k → ℕ) (hr1 : ∀ i, 1 ≤ r i) (hrJ : ∀ i, i ∉ J → r i = 1) (R : ℕ)
    (hR : ∀ i ∈ J, r i ≤ R + 1) (hR' : ∃ i ∈ J, r i = R + 1) :
    (univ.filter fun W : Fin k → Finset V =>
      (∀ i, (W i).card = r i) ∧ Fintype.piFinset W ⊆ E.filter (Good E N q J)).card
      * N ^ (∑ t ∈ range (R + 1), q (J.filter fun i => r i ≤ t).card)
      ≤ E.card * N ^ (q J.card * R) := by
  set B := univ.filter fun W : Fin k → Finset V =>
      (∀ i, (W i).card = r i) ∧ Fintype.piFinset W ⊆ E.filter (Good E N q J) with hB
  have en : ∀ W ∈ B, ∃ g : Fin k → ℕ → V, (∀ i t, g i t ∈ W i) ∧
      ∀ i, ∀ v ∈ W i, ∃ t < r i, g i t = v := by
    intro W hW
    have hW1 := (mem_filter.1 hW).2.1
    have := fun i => enum_finset (W i) (by rw [hW1]; exact hr1 i)
    choose g hg1 hg2 using this
    exact ⟨g, hg1, fun i v hv => by simpa [hW1] using hg2 i v hv⟩
  rcases B.eq_empty_or_nonempty with h0 | ⟨W0, hW0⟩
  · rw [h0, card_empty, zero_mul]; exact Nat.zero_le _
  have : Nonempty V := ⟨(en W0 hW0).choose hR'.choose 0⟩
  choose! g hg1 hg2 using en
  let D : ℕ → Finset (Fin k) := fun t => J.filter fun i => r i ≤ t
  let A : (Fin k → Finset V) → Finset (Fin (R + 1) → Fin k → V) := fun W =>
    Fintype.piFinset fun t => near E (D t) (fun i => g W i t)
  have hx : ∀ W ∈ B, ∀ t, Good E N q J (fun i => g W i t) := fun W hW t =>
    (mem_filter.1 ((mem_filter.1 hW).2.2 (Fintype.mem_piFinset.2 fun i => hg1 W hW i t))).2
  have hlt : ∀ i, r i ≤ R + 1 := fun i => by
    by_cases hi : i ∈ J
    · exact hR i hi
    · rw [hrJ i hi]; omega
  have hA : ∀ W ∈ B, N ^ (∑ t ∈ range (R + 1), q (D t).card) ≤ (A W).card := by
    intro W hW
    rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum, prod_range]
    refine prod_le_prod fun t _ => (hx W hW t).2.2 (D t) ?_
    refine (ssubset_iff_of_subset (filter_subset _ _)).2 ?_
    obtain ⟨i, hi, hri⟩ := hR'
    exact ⟨i, hi, fun h => by have := (mem_filter.1 h).2; have := t.2; omega⟩
  have key : ∀ W ∈ B, ∀ f ∈ A W, ∀ i, ∀ t : Fin (R + 1), (t : ℕ) < r i → f t i = g W i t := by
    intro W _ f hf i t ht
    have := (mem_filter.1 (Fintype.mem_piFinset.1 hf t)).2 i
    exact this fun h => by have := (mem_filter.1 h).2; omega
  have hinc : ∀ W ∈ B, ∀ W' ∈ B, ∀ f, f ∈ A W → f ∈ A W' → ∀ i, W i ⊆ W' i := by
    intro W hW W' hW' f hf hf' i v hv
    obtain ⟨t, ht, rfl⟩ := hg2 W hW i v hv
    have h1 := key W hW f hf i ⟨t, ht.trans_le (hlt i)⟩ ht
    have h2 := key W' hW' f hf' i ⟨t, ht.trans_le (hlt i)⟩ ht
    simp only at h1 h2
    rw [← h1, h2]
    exact hg1 W' hW' i t
  have hdisj : ∀ W ∈ B, ∀ W' ∈ B, W ≠ W' → Disjoint (A W) (A W') := by
    intro W hW W' hW' hne
    refine disjoint_left.2 fun f hf hf' => hne (funext fun i => ?_)
    exact (hinc W hW W' hW' f hf hf' i).antisymm (hinc W' hW' W hW f hf' hf i)
  have hsub : B.biUnion A ⊆ (E.filter fun e => (near E J e).card ≤ N ^ q J.card).biUnion
      fun e => Fintype.piFinset fun t : Fin (R + 1) => if t = 0 then {e} else near E J e := by
    intro f hf
    obtain ⟨W, hW, hfW⟩ := mem_biUnion.1 hf
    have hW1 := (mem_filter.1 hW).2.1
    have hfE : ∀ t, f t ∈ E := fun t => (mem_filter.1 (Fintype.mem_piFinset.1 hfW t)).1
    have hoff : ∀ t, ∀ i, i ∉ J → f t i = g W i 0 := by
      intro t i hi
      have h1 := (mem_filter.1 (Fintype.mem_piFinset.1 hfW t)).2 i
        fun h => hi (mem_filter.1 h).1
      rw [h1]
      exact card_le_one.1 (by rw [hW1, hrJ i hi]) _ (hg1 W hW i t) _ (hg1 W hW i 0)
    have hnear : near E J (f 0) = near E J (fun i => g W i 0) := by
      refine filter_congr fun x _ => forall_congr' fun i => ?_
      refine imp_congr_right fun hi => ?_
      rw [hoff 0 i hi]
    refine mem_biUnion.2 ⟨f 0, mem_filter.2 ⟨hfE 0, ?_⟩, Fintype.mem_piFinset.2 fun t => ?_⟩
    · rw [hnear]; exact (hx W hW 0).2.1
    · split_ifs with ht
      · rw [ht]; exact mem_singleton_self _
      · exact mem_filter.2 ⟨hfE t, fun i hi => by rw [hoff t i hi, hoff 0 i hi]⟩
  calc B.card * N ^ (∑ t ∈ range (R + 1), q (D t).card) ≤ ∑ W ∈ B, (A W).card := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hA
    _ = (B.biUnion A).card := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ e ∈ E.filter fun e => (near E J e).card ≤ N ^ q J.card, N ^ (q J.card * R) := by
        refine sum_le_sum fun e he => ?_
        rw [Fintype.card_piFinset, Fin.prod_univ_succ]
        simp only [ite_true, card_singleton, one_mul, Fin.succ_ne_zero, ite_false, prod_const,
          card_univ, Fintype.card_fin]
        rw [pow_mul]
        exact Nat.pow_le_pow_left (mem_filter.1 he).2 R
    _ ≤ E.card * N ^ (q J.card * R) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

lemma core (hk : 0 < k) (s : ℕ → ℕ) (hs : Monotone s) (h2 : ∀ i, 2 ≤ s i)
    (E : Finset (Fin k → V)) (N : ℕ) (hN : 1 ≤ N) (hE : E.card ≤ N ^ qq s k) :
    ∃ X ⊆ E, (∀ (π : Equiv.Perm (Fin k)) (W : Fin k → Finset V),
      (∀ i, (W i).card = s (π i)) → ¬ Fintype.piFinset W ⊆ X) ∧
      (E.card : ℝ) ≤ 4 ^ (k + 1) * k.factorial * N * X.card := by
  classical
  obtain ⟨J, hJ, hlev⟩ := exists_level hk E N (qq s) (by simp [qq]) hE
  let r : Equiv.Perm (Fin k) → Fin k → ℕ := fun π i => if i ∈ J then s (π i) else 1
  let B : Equiv.Perm (Fin k) → Finset (Fin k → Finset V) := fun π =>
    univ.filter fun W => (∀ i, (W i).card = r π i) ∧
      Fintype.piFinset W ⊆ E.filter (Good E N (qq s) J)
  let P : Equiv.Perm (Fin k) → ℕ := fun π => ∏ i ∈ J, s (π i)
  have hr1 : ∀ π i, 1 ≤ r π i := by
    intro π i
    have := h2 (π i)
    simp only [r]; split_ifs <;> omega
  have hP : ∀ π, 2 ≤ P π := by
    intro π
    obtain ⟨i, hi⟩ := hJ
    exact (h2 (π i)).trans (single_le_prod (f := fun i => s (π i))
      (fun j _ => (h2 (π j)).trans' one_le_two) hi)
  have hcard : ∀ π, ∀ W ∈ B π, (Fintype.piFinset W).card = P π := by
    intro π W hW
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ => (mem_filter.1 hW).2.1 i]
    simp only [r, P]
    rw [prod_ite_mem, univ_inter]
  have hB : ∀ π, (B π).card * N ≤ E.card * N ^ P π := by
    intro π
    obtain ⟨i0, hi0, hmax⟩ := exists_max_image J (fun i => s (π i)) hJ
    obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le' ((h2 (π i0)).trans' one_le_two)
    have hrJ : ∀ i ∈ J, r π i = s (π i) := fun i hi => ite_eq_left hi
    have c1 := count_boxes E N (qq s) J (r π) (hr1 π) (fun i hi => ite_eq_right hi) R
      (fun i hi => by rw [hrJ i hi, ← hR]; exact hmax i hi) ⟨i0, hi0, by rw [hrJ i0 hi0, hR]⟩
    have c2 := (expo s hs (fun i => (h2 i).trans' one_le_two) (fun i => (π i : ℕ))
      (Fin.val_injective.comp π.injective) (R + 1) J (fun i hi => hR ▸ hmax i hi)).2
    have c3 : ∀ t ∈ range (R + 1), qq s (J.filter fun i => r π i ≤ t).card
        = qq s (J.filter fun i => s (π i) ≤ t).card := by
      intro t _
      rw [filter_congr fun i hi => by rw [hrJ i hi]]
    rw [sum_congr rfl c3] at c1
    generalize ∑ t ∈ range (R + 1), qq s (J.filter fun i => s (π i) ≤ t).card = S at c1 c2
    have c4 : qq s J.card * R + 1 ≤ S + P π := by simp only [P]; linarith
    refine Nat.le_of_mul_le_mul_right (c := N ^ S) ?_ (pow_pos hN S)
    calc (B π).card * N * N ^ S = (B π).card * N ^ S * N := by ring
      _ ≤ E.card * N ^ (qq s J.card * R) * N := Nat.mul_le_mul_right _ c1
      _ = E.card * N ^ (qq s J.card * R + 1) := by ring
      _ ≤ E.card * N ^ (S + P π) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN c4)
      _ = E.card * N ^ P π * N ^ S := by ring
  have hf : 0 < k.factorial := Nat.factorial_pos k
  obtain ⟨X, hXY, hXB, hXc⟩ := deletion (k.factorial * 2 ^ (k + 1) * N) (by positivity)
    (E.filter (Good E N (qq s) J)) (univ.sigma B) (fun b => Fintype.piFinset b.2) (by
      rintro ⟨π, W⟩ hb
      rw [← card_pos, hcard π W (mem_sigma.1 hb).2]
      exact (hP π).trans' (by norm_num))
  refine ⟨X, hXY.trans (filter_subset _ _), ?_, ?_⟩
  · intro π W hW hWX
    have : ∀ i, ∃ A ⊆ W i, A.card = r π i := by
      intro i
      refine exists_subset_card_eq ?_
      rw [hW i]
      have := h2 (π i)
      simp only [r]; split_ifs <;> omega
    choose W' hW1 hW2 using this
    have hsub : Fintype.piFinset W' ⊆ X := (Fintype.piFinset_subset _ _ hW1).trans hWX
    exact hXB ⟨π, W'⟩ (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hW2, hsub.trans hXY⟩⟩)
      hsub
  · rw [sum_sigma] at hXc
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hf' : (1 : ℝ) ≤ k.factorial := by exact_mod_cast hf
    set a : ℝ := 1 / (k.factorial * 2 ^ (k + 1)) with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := by
      rw [ha, div_le_one (by positivity)]
      exact one_le_mul_of_one_le_of_one_le hf' (one_le_pow₀ (by norm_num))
    have hT : (1 : ℝ) / ((k.factorial * 2 ^ (k + 1) * N : ℕ) : ℝ) = a / N := by
      push_cast; rw [ha]; field_simp
    have hπ : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin k))),
        ∑ W ∈ B π, (1 / ((k.factorial * 2 ^ (k + 1) * N : ℕ) : ℝ)) ^ (Fintype.piFinset W).card
          ≤ E.card * a ^ 2 / N := by
      intro π _
      rw [sum_congr rfl fun W hW => by rw [hcard π W hW], sum_const, nsmul_eq_mul, hT, div_pow]
      have h1 : ((B π).card : ℝ) * N ≤ E.card * (N : ℝ) ^ P π := by exact_mod_cast hB π
      have h3 : a ^ P π ≤ a ^ 2 := pow_le_pow_of_le_one ha0.le ha1 (hP π)
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hN']
      calc ((B π).card : ℝ) * a ^ P π * N = ((B π).card : ℝ) * N * a ^ P π := by ring
        _ ≤ E.card * (N : ℝ) ^ P π * a ^ 2 := by gcongr
        _ = E.card * a ^ 2 * (N : ℝ) ^ P π := by ring
    have hsum := sum_le_sum hπ
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, hT] at hsum
    have hlev' : (E.card : ℝ) ≤ 2 ^ k * (E.filter (Good E N (qq s) J)).card := by
      exact_mod_cast hlev
    rw [div_eq_mul_one_div, hT] at hXc
    have hfa : (k.factorial : ℝ) * a = 1 / 2 ^ (k + 1) := by rw [ha]; field_simp
    have h5 : (k.factorial : ℝ) * (E.card * a ^ 2 / N) = E.card * (a / N) / 2 ^ (k + 1) := by
      calc (k.factorial : ℝ) * (E.card * a ^ 2 / N)
          = (k.factorial * a) * (E.card * (a / N)) := by ring
        _ = _ := by rw [hfa]; ring
    have h6 : (E.card : ℝ) * (a / N) / 2 ^ k
        ≤ (E.filter (Good E N (qq s) J)).card * (a / N) := by
      rw [div_le_iff₀ (by positivity)]
      calc (E.card : ℝ) * (a / N)
          ≤ 2 ^ k * (E.filter (Good E N (qq s) J)).card * (a / N) := by gcongr
        _ = _ := by ring
    have h7 : (E.card : ℝ) * (a / N) / 2 ^ k
        = 2 * (E.card * (a / N) / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp
    have h8 : (E.card : ℝ) * (a / N) / 2 ^ (k + 1) ≤ X.card := by linarith
    have h9 : (E.card : ℝ) = 4 ^ (k + 1) * k.factorial * N *
        (E.card * (a / N) / 2 ^ (k + 1)) := by
      have : (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      rw [this, ha]; field_simp
    rw [h9]
    gcongr

lemma partite (hk : 0 < k) (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = k) :
    ∃ c : V → Fin k, k.factorial * G.card ≤
      (univ.filter fun x : Fin k → V => (∀ i, c (x i) = i) ∧ univ.image x ∈ G).card
        * k ^ k := by
  classical
  have en : ∀ e ∈ G, ∃ x : Fin k → V, Function.Injective x ∧ univ.image x = e := by
    intro e he
    refine ⟨fun i => ((e.equivFinOfCardEq (hG e he)).symm i : e).1,
      Subtype.val_injective.comp (Equiv.injective _), ?_⟩
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ Subtype.property _,
      fun hv => ⟨e.equivFinOfCardEq (hG e he) ⟨v, hv⟩, by simp⟩⟩
  choose x hx1 hx2 using en
  set Y := univ.filter fun x : Fin k → V => univ.image x ∈ G with hY
  have h1 : k.factorial * G.card ≤ Y.card := by
    have : (G.attach ×ˢ (univ : Finset (Equiv.Perm (Fin k)))).card = k.factorial * G.card := by
      rw [card_product, card_attach, card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
    rw [← this]
    have him : ∀ (e : {e // e ∈ G}) (π : Equiv.Perm (Fin k)),
        univ.image (x e.1 e.2 ∘ π) = e.1 := by
      intro e π
      rw [← image_image, image_univ_equiv, hx2]
    refine card_le_card_of_injOn (fun p => x p.1.1 p.1.2 ∘ p.2) ?_ ?_
    · intro p _
      simp only [hY, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [him]; exact p.1.2
    · rintro ⟨e, π⟩ - ⟨e', π'⟩ - h
      simp only at h
      have h' : e = e' := Subtype.ext (by rw [← him e π, h, him])
      subst h'
      have : π = π' := Equiv.ext fun i => hx1 e.1 e.2 (congrFun h i)
      rw [this]
  have h2 : ∀ y ∈ Y, (univ.filter fun c : V → Fin k => ∀ i, c (y i) = i).card * k ^ k
      = k ^ Fintype.card V := by
    intro y hy
    have hy' := hG _ (mem_filter.1 hy).2
    have hinj : Function.Injective y := by
      have := card_image_iff.1 (hy'.trans (by rw [card_univ, Fintype.card_fin] : k = #univ))
      rwa [coe_univ, Set.injOn_univ] at this
    have h := card_colorings k (univ.image y) (Function.extend y id fun _ => ⟨0, hk⟩)
    rw [hy'] at h
    rw [← h]
    congr 2
    refine filter_congr fun c _ => ?_
    simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      hinj.extend_apply, id]
  by_contra hcon
  push Not at hcon
  have h3 : ∑ c : V → Fin k, (univ.filter fun x : Fin k → V =>
      (∀ i, c (x i) = i) ∧ univ.image x ∈ G).card = ∑ y ∈ Y,
        (univ.filter fun c : V → Fin k => ∀ i, c (y i) = i).card := by
    simp_rw [card_filter]
    rw [sum_comm, hY, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h <;> simp [h]
  have h4 : ∑ c : V → Fin k, (univ.filter fun x : Fin k → V =>
      (∀ i, c (x i) = i) ∧ univ.image x ∈ G).card * k ^ k
        < ∑ _c : V → Fin k, k.factorial * G.card :=
    sum_lt_sum_of_nonempty ⟨fun _ => ⟨0, hk⟩, mem_univ _⟩ fun c _ => hcon c
  rw [← sum_mul, h3, sum_mul, sum_congr rfl h2, sum_const, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_comm] at h4
  exact absurd (Nat.lt_of_mul_lt_mul_left h4) (by omega)

omit [Fintype V] in
lemma not_contains (s : Fin k → ℕ) (h1 : ∀ i, 1 ≤ s i) (c : V → Fin k)
    (X : Finset (Fin k → V)) (hc : ∀ x ∈ X, ∀ i, c (x i) = i)
    (hX : ∀ (π : Equiv.Perm (Fin k)) (W : Fin k → Finset V),
      (∀ i, (W i).card = s (π i)) → ¬ Fintype.piFinset W ⊆ X) :
    ¬ ContainsComplete s (X.image fun x => univ.image x) := by
  rintro ⟨U, hU, -, hall⟩
  have hne : ∀ i, (U i).Nonempty := fun i => card_pos.1 (by rw [hU]; exact h1 i)
  choose x0 hx0 using hne
  have col : ∀ x : Fin k → V, (∀ i, x i ∈ U i) → ∃ y ∈ X, univ.image y = univ.image x :=
    fun x hx => mem_image.1 (hall x hx)
  have bij : ∀ x : Fin k → V, (∀ i, x i ∈ U i) → Function.Bijective fun i => c (x i) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := col x hx
    refine Finite.surjective_iff_bijective.1 fun i => ?_
    have : y i ∈ univ.image x := hyx ▸ mem_image_of_mem y (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.1 this
    exact ⟨j, by simp only [hj, hc y hy i]⟩
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective _ (bij x0 hx0)
  have hτ : ∀ l, τ l = c (x0 l) := fun _ => rfl
  have hcol : ∀ l, ∀ u ∈ U l, c u = τ l := by
    intro l u hu
    have hb := (bij (Function.update x0 l u) (by
      intro i
      by_cases h : i = l
      · subst h; simpa using hu
      · simpa [Function.update_of_ne h] using hx0 i)).1
    obtain ⟨l', hl'⟩ := τ.surjective (c u)
    by_cases h : l' = l
    · rw [← hl', h]
    · exact absurd (hb (by simp [Function.update_of_ne h, ← hτ, hl'])) h
  refine hX τ.symm (fun i => U (τ.symm i)) (fun i => hU _) fun y' hy' => ?_
  have hy1 : ∀ i, y' i ∈ U (τ.symm i) := Fintype.mem_piFinset.1 hy'
  obtain ⟨y, hy, hyx⟩ := col (fun l => y' (τ l)) (fun l => by simpa using hy1 (τ l))
  have : y = y' := by
    funext i
    have : y i ∈ univ.image fun l => y' (τ l) := hyx ▸ mem_image_of_mem y (mem_univ i)
    obtain ⟨l, -, hl⟩ := mem_image.1 this
    have h3 : c (y' (τ l)) = τ l := by simpa using hcol _ _ (hy1 (τ l))
    have h4 := hc y hy i
    rw [← hl, h3] at h4
    rw [← hl, h4]
  exact this ▸ hy

omit [Fintype V] in
lemma image_inj (c : V → Fin k) (x y : Fin k → V) (hx : ∀ i, c (x i) = i)
    (hy : ∀ i, c (y i) = i) (h : univ.image x = univ.image y) : x = y := by
  funext i
  have : x i ∈ univ.image y := h ▸ mem_image_of_mem x (mem_univ i)
  obtain ⟨j, -, hj⟩ := mem_image.1 this
  have h1 := hx i
  rw [← hj, hy j] at h1
  rw [← hj, h1]

lemma exists_root (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ N : ℕ, 1 ≤ N ∧ m ≤ N ^ q ∧ (N : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (q : ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (q : ℝ)) := Real.one_le_rpow hm' (by positivity)
  refine ⟨⌈(m : ℝ) ^ (1 / (q : ℝ))⌉₊, Nat.one_le_ceil_iff.2 (by linarith), ?_, ?_⟩
  · have h2 : ((m : ℝ) ^ (1 / (q : ℝ))) ^ q = m := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
    have h3 : (m : ℝ) ≤ (⌈(m : ℝ) ^ (1 / (q : ℝ))⌉₊ : ℝ) ^ q := by
      calc (m : ℝ) = ((m : ℝ) ^ (1 / (q : ℝ))) ^ q := h2.symm
        _ ≤ _ := by gcongr; exact Nat.le_ceil _
    exact_mod_cast h3
  · have := Nat.ceil_lt_add_one (a := (m : ℝ) ^ (1 / (q : ℝ))) (by positivity)
    linarith

lemma two_le_expQ (hk : 2 ≤ k) (s : Fin k → ℕ) (h2 : ∀ i, 2 ≤ s i) : 2 ≤ expQ s := by
  have : ∀ i : Fin k, 1 ≤ ∏ l ∈ Iio i, s l := fun i =>
    one_le_prod fun l _ => (h2 l).trans' one_le_two
  calc 2 ≤ ∑ _i : Fin k, 1 := by simpa using hk
    _ ≤ expQ s := sum_le_sum fun i _ => this i

lemma lower (hk : 2 ≤ k) (s : Fin k → ℕ) (hs : Monotone s) (h2 : ∀ i, 2 ≤ s i)
    (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = k) :
    ∃ H ⊆ G, ¬ ContainsComplete s H ∧
      1 / (4 ^ (k + 1) * (k.factorial : ℝ) * (k : ℝ) ^ k) *
        (G.card : ℝ) ^ (1 - 1 / (expQ s : ℝ)) ≤ (H.card : ℝ) := by
  classical
  have hQ := two_le_expQ hk s h2
  have h1 : ∀ i, 1 ≤ s i := fun i => (h2 i).trans' one_le_two
  have hQ' : (2 : ℝ) ≤ expQ s := by exact_mod_cast hQ
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · rintro ⟨U, hU, -, h⟩
      have hne : ∀ i, (U i).Nonempty := fun i => card_pos.1 (by rw [hU]; exact h1 i)
      choose x hx using hne
      simpa using h x hx
    · have : 1 / (expQ s : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
      positivity
  let s' : ℕ → ℕ := fun n => s ⟨min n (k - 1), by omega⟩
  have hs' : Monotone s' := fun a b hab => hs (by
    rw [Fin.mk_le_mk]; exact min_le_min_right _ hab)
  have hval : ∀ i : Fin k, s' i = s i := fun i => by
    have := i.2
    simp only [s']; congr 1; ext; simp only; omega
  have hqq : qq s' k = expQ s := by
    rw [qq, expQ, sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]
    exact prod_congr rfl fun l _ => hval l
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_root G.card (expQ s) hpos (by omega)
  obtain ⟨c, hc⟩ := partite (by omega) G hG
  set E := univ.filter fun x : Fin k → V => (∀ i, c (x i) = i) ∧ univ.image x ∈ G with hE
  have hEc : ∀ x ∈ E, ∀ i, c (x i) = i := fun x hx => (mem_filter.1 hx).2.1
  have hinj : ∀ x ∈ E, ∀ y ∈ E, univ.image x = univ.image y → x = y := fun x hx y hy h =>
    image_inj c x y (hEc x hx) (hEc y hy) h
  have hEG : E.card ≤ G.card := card_le_card_of_injOn (fun x => univ.image x)
    (fun x hx => (mem_filter.1 hx).2.2) hinj
  obtain ⟨X, hXE, hXf, hXc⟩ := core (by omega) s' hs' (fun i => h2 _) E N hN1
    (by rw [hqq]; exact hEG.trans hN2)
  refine ⟨X.image fun x => univ.image x, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    exact (mem_filter.1 (hXE hx)).2.2
  · exact not_contains s h1 c X (fun x hx => hEc x (hXE hx)) fun π W hW =>
      hXf π W fun i => by rw [hW, hval]
  · rw [card_image_of_injOn fun x hx y hy h => hinj x (hXE hx) y (hXE hy) h]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hf : (2 : ℝ) ≤ k.factorial := by
      exact_mod_cast hk.trans (Nat.self_le_factorial k)
    have hm : (0 : ℝ) < G.card := by exact_mod_cast hpos
    have hc' : (k.factorial : ℝ) * G.card ≤ E.card * (k : ℝ) ^ k := by exact_mod_cast hc
    have hr : (0 : ℝ) < (G.card : ℝ) ^ (1 / (expQ s : ℝ)) := by positivity
    rw [Real.rpow_sub hm, Real.rpow_one, one_div_mul_eq_div, div_div,
      div_le_iff₀ (by positivity)]
    have h3 : (k.factorial : ℝ) * G.card ≤ k.factorial *
        (4 ^ (k + 1) * (k : ℝ) ^ k * (2 * (G.card : ℝ) ^ (1 / (expQ s : ℝ))) * X.card) := by
      calc (k.factorial : ℝ) * G.card ≤ E.card * (k : ℝ) ^ k := hc'
        _ ≤ 4 ^ (k + 1) * k.factorial * N * X.card * (k : ℝ) ^ k := by gcongr
        _ ≤ 4 ^ (k + 1) * k.factorial * (2 * (G.card : ℝ) ^ (1 / (expQ s : ℝ))) * X.card
            * (k : ℝ) ^ k := by gcongr
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_left h3 (by linarith)
    calc (G.card : ℝ) ≤ 4 ^ (k + 1) * (k : ℝ) ^ k *
          (2 * (G.card : ℝ) ^ (1 / (expQ s : ℝ))) * X.card := h4
      _ ≤ 4 ^ (k + 1) * (k : ℝ) ^ k *
          (k.factorial * (G.card : ℝ) ^ (1 / (expQ s : ℝ))) * X.card := by gcongr
      _ = _ := by ring

lemma prod_Iio_succ (s : Fin (k + 1) → ℕ) (i : Fin k) :
    ∏ l ∈ Iio i.succ, s l = s 0 * ∏ l ∈ Iio i, s l.succ := by
  have h : ∀ (n : ℕ) (f : Fin n → ℕ) (j : Fin n),
      ∏ l ∈ Iio j, f l = ∏ l, if l < j then f l else 1 := by
    intro n f j
    rw [← prod_filter]
    exact prod_congr (by ext; simp) fun _ _ => rfl
  rw [h, h, Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

lemma expQ_succ (s : Fin (k + 1) → ℕ) : expQ s = 1 + s 0 * expQ fun i => s i.succ := by
  rw [expQ, Fin.sum_univ_succ, expQ, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => prod_Iio_succ s i

lemma le_choose (d t : ℕ) : d ≤ d.choose (t + 1) + t := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [show (d + 1).choose (t + 1) = d.choose t + d.choose (t + 1) from
      Nat.choose_succ_succ d t]
    rcases le_or_gt t d with h | h
    · have := Nat.choose_pos h
      omega
    · omega

lemma box {α : Type} [DecidableEq α] : ∀ (k : ℕ) (s : Fin k → ℕ) (n : ℕ)
    (B : Fin k → Finset α) (F : Finset (Fin k → α)), (∀ i, 1 ≤ s i) →
    (∀ i, (B i).card ≤ n ^ ∏ l ∈ Iio i, s l) → F ⊆ Fintype.piFinset B →
    (∑ i, (s i - 1)) * n ^ (expQ s - 1) < F.card →
    ∃ S : Fin k → Finset α, (∀ i, (S i).card = s i) ∧ Fintype.piFinset S ⊆ F := by
  intro k
  induction k with
  | zero =>
    intro s n B F _ _ _ hF
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.zero_lt_of_lt hF)
    exact ⟨fun _ => ∅, fun i => i.elim0, fun y _ => Subsingleton.elim x y ▸ hx⟩
  | succ k ih =>
    intro s n B F h1 hB hF hcard
    set s' : Fin k → ℕ := fun i => s i.succ with hs'
    set W := Fintype.piFinset fun i : Fin k => B i.succ with hW
    let d : (Fin k → α) → Finset α := fun w =>
      (B 0).filter fun v => (Fin.cons v w : Fin (k + 1) → α) ∈ F
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (h1 0)
    have hB' : ∀ i : Fin k, (B i.succ).card ≤ (n ^ s 0) ^ ∏ l ∈ Iio i, s' l := fun i => by
      rw [← pow_mul, ← prod_Iio_succ]; exact hB i.succ
    have hFc : F.card ≤ ∑ w ∈ W, (d w).card := by
      rw [card_eq_sum_card_fiberwise (f := fun x : Fin (k + 1) → α => Fin.tail x) (t := W)
        fun x hx => Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 (hF hx) i.succ]
      refine sum_le_sum fun w _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨Fintype.mem_piFinset.1 (hF hx1) 0, ?_⟩
        rw [← hx2, Fin.cons_self_tail]; exact hx1
      · intro x hx y hy hxy
        have hx2 := (mem_filter.1 hx).2
        have hy2 := (mem_filter.1 hy).2
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx2, hy2]
        exact congrArg (fun v => (Fin.cons v w : Fin (k + 1) → α)) hxy
    have hWc : W.card ≤ (n ^ s 0) ^ expQ s' := by
      rw [hW, Fintype.card_piFinset, expQ, ← prod_pow_eq_pow_sum]
      exact prod_le_prod fun i _ => hB' i
    have hdc : ∑ X ∈ (B 0).powersetCard (s 0), (W.filter fun w => X ⊆ d w).card
        = ∑ w ∈ W, (d w).card.choose (s 0) := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← card_filter, ← card_powersetCard]
      congr 1
      ext X
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
    have hX : ∃ X ∈ (B 0).powersetCard (s 0),
        (∑ i, (s' i - 1)) * (n ^ s 0) ^ (expQ s' - 1) < (W.filter fun w => X ⊆ d w).card := by
      by_contra hcon
      push Not at hcon
      have e1 := sum_le_sum hcon
      rw [hdc, sum_const, card_powersetCard, smul_eq_mul] at e1
      have e2 : (B 0).card.choose (s 0) ≤ n ^ s 0 := by
        have := hB 0
        have h0 : Iio (0 : Fin (k + 1)) = ∅ := by ext; simp
        rw [h0, prod_empty, pow_one] at this
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left this _)
      have e3 : n ^ s 0 * ((∑ i, (s' i - 1)) * (n ^ s 0) ^ (expQ s' - 1))
          = (∑ i, (s' i - 1)) * (n ^ s 0) ^ expQ s' := by
        rcases k.eq_zero_or_pos with rfl | hk
        · simp
        · have : 1 ≤ expQ s' :=
            (one_le_prod fun l _ => h1 l.succ : 1 ≤ ∏ l ∈ Iio (⟨0, hk⟩ : Fin k), s' l).trans
              (single_le_sum (f := fun i => ∏ l ∈ Iio i, s' l) (fun _ _ => Nat.zero_le _)
                (mem_univ _))
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' this
          rw [hq, Nat.add_sub_cancel, pow_succ]; ring
      have e4 : ∑ w ∈ W, (d w).card ≤ ∑ w ∈ W, ((d w).card.choose (s 0) + u) :=
        sum_le_sum fun w _ => by rw [hu]; exact le_choose _ _
      rw [sum_add_distrib, sum_const, smul_eq_mul] at e4
      have e5 : (∑ i, (s i - 1)) * n ^ (expQ s - 1)
          = (∑ i, (s' i - 1)) * (n ^ s 0) ^ expQ s' + (n ^ s 0) ^ expQ s' * u := by
        rw [expQ_succ, Nat.add_sub_cancel_left, pow_mul, Fin.sum_univ_succ]
        have : s 0 - 1 = u := by omega
        rw [this]; ring
      have e6 := Nat.mul_le_mul_right u hWc
      have e7 := Nat.mul_le_mul_right
        ((∑ i, (s' i - 1)) * (n ^ s 0) ^ (expQ s' - 1)) e2
      rw [e3] at e7
      omega
    obtain ⟨X, hX1, hX2⟩ := hX
    obtain ⟨hXB, hXc⟩ := mem_powersetCard.1 hX1
    obtain ⟨S, hS1, hS2⟩ := ih s' (n ^ s 0) (fun i => B i.succ) (W.filter fun w => X ⊆ d w)
      (fun i => h1 i.succ) hB' (filter_subset _ _) hX2
    refine ⟨Fin.cons X S, fun i => ?_, fun y hy => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hXc
      · exact hS1 j
    · have hy' := Fintype.mem_piFinset.1 hy
      have h3 : Fin.tail y ∈ Fintype.piFinset S := Fintype.mem_piFinset.2 fun i => hy' i.succ
      have h4 := (mem_filter.1 ((mem_filter.1 (hS2 h3)).2 (hy' 0))).2
      rwa [Fin.cons_self_tail] at h4

lemma upper (hk : 2 ≤ k) (s : Fin k → ℕ) (h2 : ∀ i, 2 ≤ s i) (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Finset (Finset V)),
      (∀ e ∈ G, e.card = k) ∧ G.card = m ∧
        ∀ H ⊆ G, ¬ ContainsComplete s H →
          (H.card : ℝ) ≤ 2 ^ (expQ s - 1) * ((∑ i, ∏ l ∈ Finset.Iic i, s l : ℕ) : ℝ) *
            (m : ℝ) ^ (1 - 1 / (expQ s : ℝ)) := by
  have hQ := two_le_expQ hk s h2
  have h1 : ∀ i, 1 ≤ s i := fun i => (h2 i).trans' one_le_two
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Unit, inferInstance, inferInstance, ∅, by simp, rfl, fun H hH _ => ?_⟩
    rw [subset_empty.1 hH, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_root m (expQ s) hm (by omega)
  have hB : ∀ i : Fin k, ∃ B ⊆ (univ : Finset (Fin (N ^ expQ s))),
      B.card = N ^ ∏ l ∈ Iio i, s l := by
    intro i
    refine exists_subset_card_eq ?_
    rw [card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_right hN1 (single_le_sum (f := fun i => ∏ l ∈ Iio i, s l)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  choose B _ hB using hB
  let edge : (Fin k → Fin (N ^ expQ s)) → Finset (Fin k × Fin (N ^ expQ s)) := fun x =>
    univ.image fun i => (i, x i)
  have hinj : Function.Injective edge := by
    intro x y hxy
    funext i
    have : (i, x i) ∈ edge y := hxy ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.1 this
    obtain ⟨rfl, h⟩ := Prod.mk.inj hj
    exact h.symm
  obtain ⟨G, hG1, hG2⟩ := exists_subset_card_eq
    (s := (Fintype.piFinset B).image edge) (n := m) (by
      rw [card_image_of_injective _ hinj, Fintype.card_piFinset, prod_congr rfl fun i _ => hB i,
        prod_pow_eq_pow_sum]
      exact hN2)
  refine ⟨_, inferInstance, inferInstance, G, fun e he => ?_, hG2, fun H hH hfree => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 (hG1 he)
    rw [card_image_of_injective _ fun i j h => (Prod.mk.inj h).1, card_univ, Fintype.card_fin]
  have hle : H.card ≤ (∑ i, (s i - 1)) * N ^ (expQ s - 1) := by
    by_contra hcon
    push Not at hcon
    have hF : H.card ≤ ((Fintype.piFinset B).filter fun x => edge x ∈ H).card := by
      rw [← card_image_of_injective _ hinj]
      refine card_le_card fun e he => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hG1 (hH he))
      exact mem_image_of_mem _ (mem_filter.2 ⟨hx, he⟩)
    obtain ⟨S, hS1, hS2⟩ := box k s N B _ h1 (fun i => (hB i).le) (filter_subset _ _)
      (hcon.trans_le hF)
    refine hfree ⟨fun i => {i} ×ˢ S i, fun i => ?_, fun i j hij => ?_, fun x hx => ?_⟩
    · rw [card_product, card_singleton, one_mul, hS1]
    · refine disjoint_left.2 fun v hv hv' => hij ?_
      rw [← mem_singleton.1 (mem_product.1 hv).1, mem_singleton.1 (mem_product.1 hv').1]
    · have h3 := fun i => mem_product.1 (hx i)
      have h4 := (mem_filter.1 (hS2 (Fintype.mem_piFinset.2 fun i => (h3 i).2))).2
      have h5 : x = fun i => (i, (x i).2) :=
        funext fun i => Prod.ext (mem_singleton.1 (h3 i).1) rfl
      rw [h5]; exact h4
  have hsum : ∑ i, (s i - 1) ≤ ∑ i, ∏ l ∈ Iic i, s l := by
    refine sum_le_sum fun i _ => (Nat.sub_le _ _).trans ?_
    exact single_le_prod (f := s) (fun l _ => h1 l) (mem_Iic.2 le_rfl)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : ((m : ℝ) ^ (1 / (expQ s : ℝ))) ^ (expQ s - 1)
      = (m : ℝ) ^ (1 - 1 / (expQ s : ℝ)) := by
    have hQ' : (expQ s : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm'.le]
    congr 1
    rw [Nat.cast_sub (by omega)]
    field_simp
    simp
  calc (H.card : ℝ) ≤ ((∑ i, ∏ l ∈ Iic i, s l : ℕ) : ℝ) * (N : ℝ) ^ (expQ s - 1) := by
        exact_mod_cast hle.trans (Nat.mul_le_mul_right _ hsum)
    _ ≤ ((∑ i, ∏ l ∈ Iic i, s l : ℕ) : ℝ) *
          (2 * (m : ℝ) ^ (1 / (expQ s : ℝ))) ^ (expQ s - 1) := by gcongr
    _ = _ := by rw [mul_pow, hpow]; ring

theorem unequal_parts (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ) (hs : Monotone s)
    (h2 : ∀ i, 2 ≤ s i) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
      ∃ H ⊆ G, ¬ ContainsComplete s H ∧
        1 / (4 ^ (k + 1) * (k.factorial : ℝ) * (k : ℝ) ^ k) *
          (G.card : ℝ) ^ (1 - 1 / (expQ s : ℝ)) ≤ (H.card : ℝ)) ∧
    (∀ m : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Finset (Finset V)),
      (∀ e ∈ G, e.card = k) ∧ G.card = m ∧
        ∀ H ⊆ G, ¬ ContainsComplete s H →
          (H.card : ℝ) ≤ 2 ^ (expQ s - 1) * ((∑ i, ∏ l ∈ Finset.Iic i, s l : ℕ) : ℝ) *
            (m : ℝ) ^ (1 - 1 / (expQ s : ℝ))) :=
  ⟨fun _ _ _ G hG => lower hk s hs h2 G hG, upper hk s h2⟩

end Erdos1008.UnequalParts
