import Mathlib

namespace Erdos837.MixedJumps

noncomputable def lubellOn {n : ℕ} (G : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℝ :=
  ∑ e ∈ G with e ⊆ T, ((T.card.choose e.card : ℕ) : ℝ)⁻¹

def IsJump (R : Finset ℕ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R.sup id ≤ t → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card ∈ R) → α + ε ≤ lubellOn G Finset.univ →
      ∃ T : Finset (Fin n), T.card = t ∧ α + c ≤ lubellOn G T

def IsStrongJump (R : Finset ℕ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, R.sup id ≤ t → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card ∈ R) → α - c ≤ lubellOn G Finset.univ →
      ∃ T : Finset (Fin n), T.card = t ∧ α + c ≤ lubellOn G T

def IsWeakJump (R : Finset ℕ) (α : ℝ) : Prop :=
  IsJump R α ∧ ¬ IsStrongJump R α

namespace Caja

open Finset

lemma desc_big (k : ℕ) (η : ℝ) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (1 - η) * (n : ℝ) ^ k ≤ (n.descFactorial k : ℝ) := by
  have h := (isEquivalent_descFactorial k).isLittleO.def hη
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ k)] at h1
  have h2 := (abs_le.1 h1).1
  linarith

lemma card_fibers {r n : ℕ} (E : Finset (Fin (r + 1) → Fin n)) :
    E.card = ∑ x : Fin r → Fin n,
      (univ.filter fun v : Fin n => (Fin.cons v x : Fin (r + 1) → Fin n) ∈ E).card := by
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (r + 1) → Fin n => Fin.tail f) (t := univ)
    (by intro f _; simp)]
  refine sum_congr rfl fun x _ => ?_
  refine card_bij' (fun f _ => f 0) (fun v _ => (Fin.cons v x : Fin (r + 1) → Fin n)) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.1 hf
    subst h2
    simpa using h1
  · intro v hv
    simpa using hv
  · intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.1 hf
    subst h2
    simp
  · intro v hv
    simp

lemma double_count {r n : ℕ} (t : ℕ) (E : Finset (Fin (r + 1) → Fin n)) :
    ∑ x : Fin r → Fin n,
      (univ.filter fun v : Fin n => (Fin.cons v x : Fin (r + 1) → Fin n) ∈ E).card ^ t =
    ∑ w : Fin t → Fin n, (univ.filter fun x : Fin r → Fin n =>
      ∀ j, (Fin.cons (w j) x : Fin (r + 1) → Fin n) ∈ E).card := by
  have h : ∀ x : Fin r → Fin n,
      (univ.filter fun v : Fin n => (Fin.cons v x : Fin (r + 1) → Fin n) ∈ E).card ^ t =
      (univ.filter fun w : Fin t → Fin n =>
        ∀ j, (Fin.cons (w j) x : Fin (r + 1) → Fin n) ∈ E).card := by
    intro x
    have h1 := Fintype.card_piFinset_const
      (univ.filter fun v : Fin n => (Fin.cons v x : Fin (r + 1) → Fin n) ∈ E) t
    rw [← h1]
    congr 1
    ext w
    simp [Fintype.mem_piFinset]
  rw [sum_congr rfl fun x _ => h x]
  simp only [card_filter]
  exact sum_comm

lemma mean_pow {r n t : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (a : (Fin r → Fin n) → ℕ)
    (h : ε * (n : ℝ) ^ (r + 1) ≤ ∑ x, (a x : ℝ)) :
    ε ^ t * (n : ℝ) ^ (r + t) ≤ ∑ x, (a x : ℝ) ^ t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases t with _ | s
  · simp
  · have h1 := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin r → Fin n)))
      (f := fun x => (a x : ℝ)) (fun _ _ => Nat.cast_nonneg _) s
    refine le_trans ?_ h1
    have hc : (((univ : Finset (Fin r → Fin n)).card : ℕ) : ℝ) = (n : ℝ) ^ r := by simp
    rw [hc, le_div_iff₀ (by positivity)]
    calc ε ^ (s + 1) * (n : ℝ) ^ (r + (s + 1)) * ((n : ℝ) ^ r) ^ s
        = (ε * (n : ℝ) ^ (r + 1)) ^ (s + 1) := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

lemma card_not_inj (n t : ℕ) :
    ((univ.filter fun w : Fin t → Fin n => ¬ Function.Injective w).card : ℝ) =
      (n : ℝ) ^ t - (n.descFactorial t : ℝ) := by
  have h1 : (univ.filter fun w : Fin t → Fin n => Function.Injective w).card =
      n.descFactorial t := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin t) (Fin n)),
      Fintype.card_embedding_eq]
    simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin t → Fin n)))
    (fun w => Function.Injective w)
  rw [h1] at h2
  have h3 : (univ : Finset (Fin t → Fin n)).card = n ^ t := by simp
  rw [h3] at h2
  have h4 : (n.descFactorial t : ℝ) +
      ((univ.filter fun w : Fin t → Fin n => ¬ Function.Injective w).card : ℝ) =
      (n : ℝ) ^ t := by exact_mod_cast h2
  linarith

lemma good_tuple {r n t : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (hd : (1 - ε ^ t / 4) * (n : ℝ) ^ t ≤ (n.descFactorial t : ℝ))
    (E : Finset (Fin (r + 1) → Fin n)) (hE : ε * (n : ℝ) ^ (r + 1) ≤ E.card) :
    ∃ w : Fin t → Fin n, Function.Injective w ∧
      ε ^ t / 2 * (n : ℝ) ^ r ≤ ((univ.filter fun x : Fin r → Fin n =>
        ∀ j, (Fin.cons (w j) x : Fin (r + 1) → Fin n) ∈ E).card : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hno
  push Not at hno
  set X : (Fin t → Fin n) → ℕ := fun w => (univ.filter fun x : Fin r → Fin n =>
        ∀ j, (Fin.cons (w j) x : Fin (r + 1) → Fin n) ∈ E).card with hX
  have h1 : ε ^ t * (n : ℝ) ^ (r + t) ≤ ∑ w, (X w : ℝ) := by
    have h2 := card_fibers E
    have h3 := double_count t E
    have h4 := mean_pow (t := t) hn ε hε
      (fun x : Fin r → Fin n =>
        (univ.filter fun v : Fin n => (Fin.cons v x : Fin (r + 1) → Fin n) ∈ E).card)
      (by rw [h2] at hE; exact_mod_cast hE)
    refine h4.trans (le_of_eq ?_)
    exact_mod_cast h3
  have hle : ∀ w, (X w : ℝ) ≤ (n : ℝ) ^ r := by
    intro w
    have : X w ≤ n ^ r := by
      refine (card_le_univ _).trans ?_
      simp
    exact_mod_cast this
  have h5 : ∑ w, (X w : ℝ) ≤ ∑ w : Fin t → Fin n, (ε ^ t / 2 * (n : ℝ) ^ r +
      if ¬ Function.Injective w then (n : ℝ) ^ r else 0) := by
    refine sum_le_sum fun w _ => ?_
    by_cases hw : Function.Injective w
    · have := (hno w hw).le
      simpa [hw] using this
    · have h6 := hle w
      have h7 : 0 ≤ ε ^ t / 2 * (n : ℝ) ^ r := by positivity
      simp only [hw, not_false_eq_true, ite_true]
      linarith
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_not_inj] at h5
  have h8 : (((univ : Finset (Fin t → Fin n)).card : ℕ) : ℝ) = (n : ℝ) ^ t := by simp
  rw [h8] at h5
  have h9 : ((n : ℝ) ^ t - (n.descFactorial t : ℝ)) * (n : ℝ) ^ r ≤
      ε ^ t / 4 * (n : ℝ) ^ t * (n : ℝ) ^ r := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have h10 : 0 < ε ^ t * ((n : ℝ) ^ r * (n : ℝ) ^ t) := by positivity
  rw [pow_add] at h1
  linarith

lemma box_tuples (t : ℕ) (r : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ E : Finset (Fin r → Fin n), ε * (n : ℝ) ^ r ≤ E.card →
      ∃ V : Fin r → Finset (Fin n), (∀ i, (V i).card = t) ∧
        ∀ f : Fin r → Fin n, (∀ i, f i ∈ V i) → f ∈ E := by
  induction r with
  | zero =>
    intro ε hε
    refine ⟨0, fun n _ E hE => ⟨fun i => i.elim0, fun i => i.elim0, fun f _ => ?_⟩⟩
    have h1 : (0 : ℝ) < E.card := lt_of_lt_of_le (by simpa using hε) hE
    have h2 : 0 < E.card := by exact_mod_cast h1
    obtain ⟨g, hg⟩ := card_pos.1 h2
    rwa [Subsingleton.elim f g]
  | succ r ih =>
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := ih (ε ^ t / 2) (by positivity)
    obtain ⟨n₂, hn₂⟩ := desc_big t (ε ^ t / 4) (by positivity)
    refine ⟨max (max n₁ n₂) 1, fun n hn E hE => ?_⟩
    have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have h3 : 0 < n := (le_max_right _ _).trans hn
    obtain ⟨w, hw, hX⟩ := good_tuple h3 ε hε (hn₂ n h2) E hE
    obtain ⟨V, hV, hVE⟩ := hn₁ n h1 _ hX
    refine ⟨Fin.cons (univ.image w) V, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [card_image_of_injective _ hw]
      · simpa using hV j
    · intro f hf
      have h4 := hf 0
      rw [Fin.cons_zero, mem_image] at h4
      obtain ⟨j, _, hj⟩ := h4
      have h5 := hVE (Fin.tail f) fun i => by simpa [Fin.tail] using hf i.succ
      have h6 := (mem_filter.1 h5).2 j
      rwa [hj, Fin.cons_self_tail] at h6

theorem box (r t : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card = r) → ε * (n.choose r : ℝ) ≤ G.card →
      ∃ V : Fin r → Finset (Fin n), (∀ i, (V i).card = t) ∧
        (Pairwise fun i j => Disjoint (V i) (V j)) ∧
        ∀ f : Fin r → Fin n, (∀ i, f i ∈ V i) → Finset.univ.image f ∈ G := by
  have hr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
  obtain ⟨n₁, hn₁⟩ := box_tuples t r (ε / (2 * r.factorial)) (by positivity)
  obtain ⟨n₂, hn₂⟩ := desc_big r (1 / 2) (by norm_num)
  refine ⟨max n₁ n₂, fun n hn G hG hGc => ?_⟩
  have h1 := hn₂ n ((le_max_right _ _).trans hn)
  have h2 : (n.descFactorial r : ℝ) = r.factorial * (n.choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
  set E : Finset (Fin r → Fin n) := univ.filter fun f => univ.image f ∈ G with hE
  have h3 : G.card ≤ E.card := by
    refine card_le_card_of_surjOn (fun f => univ.image f) fun e he => ?_
    have h4 := hG e he
    have h5 : univ.image (fun i => ((e.equivFinOfCardEq h4).symm i : Fin n)) = e := by
      ext a
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ((e.equivFinOfCardEq h4).symm i).2
      · intro ha
        exact ⟨e.equivFinOfCardEq h4 ⟨a, ha⟩, by simp⟩
    refine ⟨fun i => ((e.equivFinOfCardEq h4).symm i : Fin n), ?_, h5⟩
    simp only [hE, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    rw [h5]
    exact he
  have h6 : ε / (2 * r.factorial) * (n : ℝ) ^ r ≤ E.card := by
    have h7 : (n : ℝ) ^ r ≤ 2 * (r.factorial * (n.choose r : ℝ)) := by
      rw [← h2]
      linarith
    calc ε / (2 * r.factorial) * (n : ℝ) ^ r
        ≤ ε / (2 * r.factorial) * (2 * (r.factorial * (n.choose r : ℝ))) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = ε * (n.choose r : ℝ) := by field_simp
      _ ≤ G.card := hGc
      _ ≤ E.card := by exact_mod_cast h3
  obtain ⟨V, hV, hVE⟩ := hn₁ n ((le_max_left _ _).trans hn) E h6
  have h8 : ∀ f : Fin r → Fin n, (∀ i, f i ∈ V i) → univ.image f ∈ G := fun f hf =>
    (mem_filter.1 (hVE f hf)).2
  refine ⟨V, hV, ?_, h8⟩
  intro i j hij
  rw [disjoint_left]
  intro a hai haj
  have ht : 0 < t := by
    rw [← hV i]
    exact card_pos.2 ⟨a, hai⟩
  have hne : ∀ k, (V k).Nonempty := fun k => card_pos.1 (by rw [hV k]; exact ht)
  choose g hg using hne
  have h9 := h8 (fun k => if k = i ∨ k = j then a else g k) (by
    intro k
    by_cases hk : k = i ∨ k = j
    · rw [ite_eq_left hk]
      rcases hk with rfl | rfl
      · exact hai
      · exact haj
    · rw [ite_eq_right hk]
      exact hg k)
  have h10 := hG _ h9
  have h11 : Function.Injective (fun k => if k = i ∨ k = j then a else g k) := by
    have h12 := Finset.card_image_iff.1 (h10.trans (by simp : r = (univ : Finset (Fin r)).card))
    rwa [coe_univ, Set.injOn_univ] at h12
  exact hij (h11 (by simp))

end Caja

def Attains (R : Finset ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∃ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card ∈ R) ∧ α - ε ≤ lubellOn G Finset.univ ∧
      ∀ U : Finset (Fin n), M ≤ U.card → lubellOn G U ≤ α + ε

def Thick (i : ℕ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, ∀ S : Finset (Fin n), ∀ w : ℕ, M ≤ w → S.card ≤ w →
    ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card = i ∧ e ⊆ S) ∧
      a * (S.card : ℝ) ^ i - ε * (w : ℝ) ^ i ≤ (i.factorial : ℝ) * (G.card : ℝ) ∧
      ∀ U : Finset (Fin n), ∀ v : ℕ, M ≤ v → U.card ≤ v →
        (i.factorial : ℝ) * ((G.filter (· ⊆ U)).card : ℝ) ≤
          a * ((U ∩ S).card : ℝ) ^ i + ε * (v : ℝ) ^ i

def TwoPart (J : Finset (ℕ × ℕ)) (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ S : Finset (Fin n),
    ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, ((e \ S).card, (e ∩ S).card) ∈ J) ∧
      F ((S.card : ℝ) / (n : ℝ)) - ε ≤ lubellOn G Finset.univ ∧
      ∀ U : Finset (Fin n), M ≤ U.card →
        lubellOn G U ≤ F (((U ∩ S).card : ℝ) / (U.card : ℝ)) + ε

noncomputable def crit (k : ℕ) : ℝ := (k.factorial : ℝ) / (k : ℝ) ^ k

theorem lubellOn_uniform {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (hG : ∀ e ∈ G, e.card = r) :
    lubellOn G T = ((G.filter (· ⊆ T)).card : ℝ) * ((T.card.choose r : ℕ) : ℝ)⁻¹ := by
  unfold lubellOn
  rw [Finset.sum_congr rfl (g := fun _ => ((T.card.choose r : ℕ) : ℝ)⁻¹)]
  · simp
  · intro e he
    rw [hG e (Finset.mem_filter.1 he).1]

theorem lubellOn_uniform_le_one {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) (hG : ∀ e ∈ G, e.card = r) : lubellOn G T ≤ 1 := by
  rw [lubellOn_uniform r G T hG]
  have h : (G.filter (· ⊆ T)).card ≤ T.card.choose r := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_powersetCard.2 ⟨he.2, hG e he.1⟩
  have h' : ((G.filter (· ⊆ T)).card : ℝ) ≤ ((T.card.choose r : ℕ) : ℝ) := by exact_mod_cast h
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ h' (by positivity)

theorem lubellOn_union {n : ℕ} (G H : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (h : Disjoint G H) : lubellOn (G ∪ H) T = lubellOn G T + lubellOn H T := by
  unfold lubellOn
  rw [Finset.filter_union, Finset.sum_union]
  exact Finset.disjoint_filter_filter h

theorem lubellOn_mono {n : ℕ} (G H : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (h : G ⊆ H) : lubellOn G T ≤ lubellOn H T := by
  unfold lubellOn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    fun e _ _ => by positivity

theorem lubellOn_split {n : ℕ} (R : Finset ℕ) (G : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) (hG : ∀ e ∈ G, e.card ∈ R) :
    lubellOn G T = ∑ r ∈ R, lubellOn (G.filter (fun e => e.card = r)) T := by
  unfold lubellOn
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.filter (· ⊆ T)) (t := R) (g := Finset.card)
    (fun e he => hG e (Finset.mem_filter.1 he).1)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_comm]

theorem lubellOn_average {n : ℕ} (G : Finset (Finset (Fin n))) (t : ℕ)
    (hG : ∀ e ∈ G, e.card ≤ t) (U : Finset (Fin n)) (hU : t ≤ U.card) :
    ∑ T ∈ U.powersetCard t, lubellOn G T = ((U.card.choose t : ℕ) : ℝ) * lubellOn G U := by
  unfold lubellOn
  have h1 : ∀ T ∈ U.powersetCard t,
      ∑ e ∈ G with e ⊆ T, ((T.card.choose e.card : ℕ) : ℝ)⁻¹ =
        ∑ e ∈ G with e ⊆ U, if e ⊆ T then ((t.choose e.card : ℕ) : ℝ)⁻¹ else 0 := by
    intro T hT
    obtain ⟨hTU, hTt⟩ := Finset.mem_powersetCard.1 hT
    rw [hTt, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.trans hTU, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨heG, heU⟩ := Finset.mem_filter.1 he
  have het := hG e heG
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_filter_powersetCard_subset _ _ _ heU het]
  have hm : ((U.card.choose t : ℕ) : ℝ) * ((t.choose e.card : ℕ) : ℝ) =
      ((U.card.choose e.card : ℕ) : ℝ) * (((U.card - e.card).choose (t - e.card) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul het
  have p1 : (0 : ℝ) < ((t.choose e.card : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos het
  have p2 : (0 : ℝ) < ((U.card.choose e.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (het.trans hU)
  field_simp
  linarith

theorem exists_dense_subset {n : ℕ} (G : Finset (Finset (Fin n))) (t : ℕ)
    (hG : ∀ e ∈ G, e.card ≤ t) (U : Finset (Fin n)) (hU : t ≤ U.card) :
    ∃ T : Finset (Fin n), T ⊆ U ∧ T.card = t ∧ lubellOn G U ≤ lubellOn G T := by
  have h := lubellOn_average G t hG U hU
  have hne : (U.powersetCard t).Nonempty := Finset.powersetCard_nonempty.2 hU
  obtain ⟨T, hT, hle⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => lubellOn G U) (g := fun T => lubellOn G T) (by
      rw [h, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul])
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hT
  exact ⟨T, h1, h2, hle⟩

theorem factorial_mul_choose_le (u r : ℕ) :
    (r.factorial : ℝ) * (u.choose r : ℝ) ≤ (u : ℝ) ^ r := by
  have h := Nat.descFactorial_le_pow u r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h

theorem pow_le_factorial_mul_choose (r : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, 1 ≤ M ∧ r ≤ M ∧
    ∀ u : ℕ, M ≤ u → (1 - δ) * (u : ℝ) ^ r ≤ (r.factorial : ℝ) * (u.choose r : ℝ) := by
  have h := (isEquivalent_descFactorial r).isLittleO.def hδ
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨n₀ + r + 1, by omega, by omega, fun u hu => ?_⟩
  have h1 := hn₀ u (by omega)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ r)] at h1
  have h2 := (abs_le.1 h1).1
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  push_cast at h2
  linarith

theorem attains_iff (R : Finset ℕ) (α : ℝ) : Attains R α ↔ ¬ IsStrongJump R α := by
  constructor
  · rintro h ⟨c, hc, hj⟩
    obtain ⟨M, hM⟩ := h (c / 2) (by linarith)
    obtain ⟨n₀, hn₀⟩ := hj (max M (R.sup id)) (le_max_right _ _)
    obtain ⟨G, hG, h1, h2⟩ := hM (max n₀ M) (le_max_right _ _)
    obtain ⟨T, hT, h3⟩ := hn₀ (max n₀ M) (le_max_left _ _) G hG (by linarith)
    have := h2 T (by rw [hT]; exact le_max_left _ _)
    linarith
  · intro h ε hε
    unfold IsStrongJump at h
    push Not at h
    obtain ⟨t, ht, h⟩ := h ε hε
    refine ⟨t, fun m hm => ?_⟩
    obtain ⟨n, hn, G, hG, h1, h2⟩ := h m
    have hsize : ∀ e ∈ G, e.card ≤ t := fun e he =>
      (Finset.le_sup (f := id) (hG e he)).trans ht
    obtain ⟨W, -, hW, hle⟩ := exists_dense_subset G m (fun e he => (hsize e he).trans hm)
      Finset.univ (by simpa using hn)
    let φ : Fin m ↪ Fin n := (W.orderEmbOfFin hW).toEmbedding
    have hφ : Finset.univ.map φ = W := by
      ext x
      have : x ∈ Set.range (W.orderEmbOfFin hW) ↔ x ∈ W := by
        rw [Finset.range_orderEmbOfFin]
        rfl
      rw [← this]
      simp [φ]
    let G' : Finset (Finset (Fin m)) := Finset.univ.filter fun e => e.map φ ∈ G
    have key : ∀ U : Finset (Fin m), lubellOn G' U = lubellOn G (U.map φ) := by
      intro U
      unfold lubellOn
      refine Finset.sum_bij (fun e _ => e.map φ) ?_ ?_ ?_ ?_
      · intro e he
        simp only [G', Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.1, Finset.map_subset_map.2 he.2⟩
      · intro a _ b _ hab
        exact Finset.map_injective φ hab
      · intro b hb
        rw [Finset.mem_filter] at hb
        obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hb.2
        refine ⟨u, ?_, rfl⟩
        simp only [G', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hb.1, hu⟩
      · intro e _
        simp
    refine ⟨G', ?_, ?_, ?_⟩
    · intro e he
      simp only [G', Finset.mem_filter, Finset.mem_univ, true_and] at he
      have := hG _ he
      simpa using this
    · rw [key, hφ]
      linarith
    · intro U hU
      rw [key]
      obtain ⟨T, -, hT, hle'⟩ := exists_dense_subset G t hsize (U.map φ) (by simpa using hU)
      have := h2 T hT
      linarith

theorem thick_of (i : ℕ) (a : ℝ) (hi : 1 ≤ i) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (h : ¬ IsStrongJump {i} a) : Thick i a := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (attains_iff _ _).2 h (ε / 3) (by linarith)
  obtain ⟨M₁, hM1, hiM, hM₁⟩ := pow_le_factorial_mul_choose i (ε / 3) (by linarith)
  obtain ⟨N, hN0, hN1⟩ : ∃ N : ℕ, M₀ ≤ N ∧ M₁ ≤ N := ⟨max M₀ M₁, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK⟩ := exists_nat_ge ((N : ℝ) ^ i / ε)
  have small : ∀ u v : ℕ, u ≤ N → max N K ≤ v → (u : ℝ) ^ i ≤ ε * (v : ℝ) ^ i := by
    intro u v hu hv
    have h2 : (u : ℝ) ^ i ≤ (N : ℝ) ^ i := by gcongr
    have h3 : (N : ℝ) ^ i ≤ ε * K := by
      rw [div_le_iff₀ hε] at hK
      linarith
    have h4 : (K : ℝ) ≤ v := by exact_mod_cast (le_max_right _ _).trans hv
    have h5 : (1 : ℝ) ≤ v := by
      have : N ≤ v := (le_max_left _ _).trans hv
      exact_mod_cast hM1.trans (hN1.trans this)
    have h6 : (v : ℝ) ≤ (v : ℝ) ^ i := le_self_pow₀ h5 (by omega)
    calc (u : ℝ) ^ i ≤ ε * K := h2.trans h3
      _ ≤ ε * (v : ℝ) ^ i := by
        apply mul_le_mul_of_nonneg_left (h4.trans h6) hε.le
  refine ⟨max N K, fun n S w hw hSw => ?_⟩
  rcases lt_or_ge S.card N with hS | hS
  · refine ⟨∅, by simp, ?_, ?_⟩
    · have h2 := small S.card w hS.le hw
      have h3 : a * (S.card : ℝ) ^ i ≤ 1 * (S.card : ℝ) ^ i := by gcongr
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      linarith
    · intro U v _ _
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  · obtain ⟨G₀, hG₀, hlow, hup⟩ := hM₀ S.card (hN0.trans hS)
    simp only [Finset.mem_singleton] at hG₀
    let φ : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
    have hφ : ∀ x, φ x ∈ S := fun x => S.orderEmbOfFin_mem rfl x
    have hφ' : Finset.univ.map φ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact hφ y
      · simp
    let ψ : Finset (Fin S.card) ↪ Finset (Fin n) := ⟨Finset.map φ, Finset.map_injective φ⟩
    have hchoose : ∀ u : ℕ, 0 ≤ (u.choose i : ℝ) := fun u => by positivity
    have hf : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast i.factorial_pos
    refine ⟨G₀.map ψ, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 he
      refine ⟨by simp [ψ, hG₀ f hf], ?_⟩
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact hφ y
    · rw [Finset.card_map]
      rw [lubellOn_uniform i G₀ _ hG₀] at hlow
      simp only [Finset.subset_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hlow
      have hp : (0 : ℝ) < (S.card.choose i : ℝ) := by
        exact_mod_cast Nat.choose_pos (hiM.trans (hN1.trans hS))
      rw [← div_eq_mul_inv, le_div_iff₀ hp] at hlow
      have h2 := hM₁ S.card (hN1.trans hS)
      have h3 := factorial_mul_choose_le S.card i
      have h4 : (S.card : ℝ) ^ i ≤ (w : ℝ) ^ i := by gcongr
      have h5 : 0 ≤ (S.card : ℝ) ^ i := by positivity
      have h6 := mul_le_mul_of_nonneg_left hlow hf.le
      have h7 := mul_le_mul_of_nonneg_left h2 h0
      have h8 := mul_le_mul_of_nonneg_left h3 hε.le
      have h9 := mul_le_mul_of_nonneg_left h4 hε.le
      have h10 : a * (ε * (S.card : ℝ) ^ i) ≤ 1 * (ε * (S.card : ℝ) ^ i) := by gcongr
      nlinarith
    · intro U v hv hUv
      let U' : Finset (Fin S.card) := Finset.univ.filter fun x => φ x ∈ U
      have hU' : U'.map φ = U ∩ S := by
        ext x
        simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨hy, hφ y⟩
        · rintro ⟨h2, h3⟩
          rw [← hφ'] at h3
          obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 h3
          exact ⟨y, h2, rfl⟩
      have hcU : U'.card = (U ∩ S).card := by rw [← hU', Finset.card_map]
      have hcount : ((G₀.map ψ).filter (· ⊆ U)).card = (G₀.filter (· ⊆ U')).card := by
        rw [Finset.filter_map, Finset.card_map]
        congr 1
        apply Finset.filter_congr
        intro e _
        simp only [Function.comp_apply, ψ, Function.Embedding.coeFn_mk, U']
        constructor
        · intro h2 x hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 (Finset.mem_map_of_mem φ hx)⟩
        · intro h2 x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          exact (Finset.mem_filter.1 (h2 hy)).2
      rw [hcount, ← hcU]
      have huv : U'.card ≤ v := by
        rw [hcU]
        exact (Finset.card_le_card Finset.inter_subset_left).trans hUv
      have h3 := factorial_mul_choose_le U'.card i
      have h5 : 0 ≤ (U'.card : ℝ) ^ i := by positivity
      rcases lt_or_ge U'.card N with hUN | hUN
      · have h2 := small U'.card v hUN.le hv
        have h4 := lubellOn_uniform_le_one i G₀ U' hG₀
        rw [lubellOn_uniform i G₀ _ hG₀] at h4
        have h6 : ((G₀.filter (· ⊆ U')).card : ℝ) ≤ (U'.card.choose i : ℝ) := by
          have : (G₀.filter (· ⊆ U')).card ≤ U'.card.choose i := by
            rw [← Finset.card_powersetCard]
            apply Finset.card_le_card
            intro e he
            rw [Finset.mem_filter] at he
            exact Finset.mem_powersetCard.2 ⟨he.2, hG₀ e he.1⟩
          exact_mod_cast this
        have h7 := mul_le_mul_of_nonneg_left h6 hf.le
        have h8 := mul_nonneg h0 h5
        linarith
      · have h4 := hup U' (hN0.trans hUN)
        rw [lubellOn_uniform i G₀ _ hG₀] at h4
        have hp : (0 : ℝ) < (U'.card.choose i : ℝ) := by
          exact_mod_cast Nat.choose_pos (hiM.trans (hN1.trans hUN))
        rw [← div_eq_mul_inv, div_le_iff₀ hp] at h4
        have h6 := mul_le_mul_of_nonneg_left h4 hf.le
        have h7 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ a + ε / 3)
        have h8 : (U'.card : ℝ) ^ i ≤ (v : ℝ) ^ i := by gcongr
        have h9 := mul_le_mul_of_nonneg_left h8 hε.le
        nlinarith

theorem thick_zero : Thick 0 1 := by
  intro ε hε
  refine ⟨0, fun n S w _ _ => ⟨{∅}, by simp, ?_, ?_⟩⟩
  · simp
    linarith
  · intro U v _ _
    have : (({∅} : Finset (Finset (Fin n))).filter (· ⊆ U)) = {∅} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl
        simp
    rw [this]
    simp
    linarith

theorem card_join {n : ℕ} (S : Finset (Fin n)) (A B : Finset (Finset (Fin n)))
    (hA : ∀ e ∈ A, Disjoint e S) (hB : ∀ e ∈ B, e ⊆ S) (U : Finset (Fin n)) :
    (((A ×ˢ B).image fun p => p.1 ∪ p.2).filter (· ⊆ U)).card =
      (A.filter (· ⊆ U)).card * (B.filter (· ⊆ U)).card := by
  have h : ((A ×ˢ B).image fun p => p.1 ∪ p.2).filter (· ⊆ U) =
      ((A.filter (· ⊆ U)) ×ˢ (B.filter (· ⊆ U))).image fun p => p.1 ∪ p.2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨x, y, ⟨hx, hy⟩, rfl⟩, hU⟩
      exact ⟨x, y, ⟨⟨hx, Finset.union_subset_left hU⟩, ⟨hy, Finset.union_subset_right hU⟩⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hxU⟩, ⟨hy, hyU⟩⟩, rfl⟩
      exact ⟨⟨x, y, ⟨hx, hy⟩, rfl⟩, Finset.union_subset hxU hyU⟩
  rw [h, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hx hx' heq
  have e1 := hA x hx.1.1
  have e2 := hB y hx.2.1
  have e1' := hA x' hx'.1.1
  have e2' := hB y' hx'.2.1
  have k1 : x = x' := by
    have : (x ∪ y) \ S = (x' ∪ y') \ S := by rw [heq]
    rwa [Finset.union_sdiff_distrib, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_empty_iff_subset.2 e2, Finset.sdiff_eq_empty_iff_subset.2 e2',
      Finset.union_empty, Finset.union_empty, Finset.sdiff_eq_self_of_disjoint e1,
      Finset.sdiff_eq_self_of_disjoint e1'] at this
  have k2 : y = y' := by
    have : (x ∪ y) ∩ S = (x' ∪ y') ∩ S := by rw [heq]
    rwa [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1 e1, Finset.disjoint_iff_inter_eq_empty.1 e1',
      Finset.empty_union, Finset.empty_union, Finset.inter_eq_left.2 e2,
      Finset.inter_eq_left.2 e2'] at this
  rw [k1, k2]

theorem prod_le_one {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by
  nlinarith

theorem prod_bounds (p q η X Y L : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL0 : 1 - η ≤ L) (hL1 : L ≤ 1) :
    (X ≤ p + η → Y ≤ q + η → X * Y / L ≤ p * q + 8 * η) ∧
      (p - η ≤ X → q - η ≤ Y → p * q - 8 * η ≤ X * Y / L) := by
  have hL : 0 < L := by linarith
  constructor
  · intro h1 h2
    rw [div_le_iff₀ hL]
    have h3 : X * Y ≤ (p + η) * (q + η) := mul_le_mul h1 h2 hY (by linarith)
    have h4 : (p * q + 8 * η) * (1 - η) ≤ (p * q + 8 * η) * L :=
      mul_le_mul_of_nonneg_left hL0 (by positivity)
    have h5 : p * q ≤ 1 := by nlinarith
    nlinarith
  · intro h1 h2
    have h3 : X * Y ≤ X * Y / L := by
      rw [le_div_iff₀ hL]
      nlinarith [mul_nonneg hX hY]
    refine le_trans ?_ h3
    rcases le_total p η with h4 | h4
    · nlinarith [mul_nonneg hX hY]
    · rcases le_total q η with h5 | h5
      · nlinarith [mul_nonneg hX hY]
      · have h6 : (p - η) * (q - η) ≤ X * Y :=
          mul_le_mul h1 h2 (by linarith) hX
        nlinarith

theorem twoPart_single (i j : ℕ) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (ha : Thick i a) (hb : Thick j b) :
    TwoPart {(i, j)} (fun t => ((i + j).choose i : ℝ) * (a * (1 - t) ^ i * (b * t ^ j))) := by
  intro ε hε
  have hC : (0 : ℝ) < ((i + j).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right i j)
  obtain ⟨η, hη, hη2, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ((i + j).choose i : ℝ) * (8 * η) ≤ ε := by
    refine ⟨min (1 / 2) (ε / (8 * ((i + j).choose i : ℝ))), by positivity, min_le_left _ _, ?_⟩
    calc ((i + j).choose i : ℝ) * (8 * min (1 / 2) (ε / (8 * ((i + j).choose i : ℝ))))
        ≤ ((i + j).choose i : ℝ) * (8 * (ε / (8 * ((i + j).choose i : ℝ)))) := by
          gcongr
          exact min_le_right _ _
      _ = ε := by field_simp
  obtain ⟨M₁, hM₁⟩ := ha η hη
  obtain ⟨M₂, hM₂⟩ := hb η hη
  obtain ⟨M₃, h31, h3r, hM₃⟩ := pow_le_factorial_mul_choose (i + j) η hη
  refine ⟨max M₁ (max M₂ M₃), fun n hn S => ?_⟩
  have hn1 : M₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : M₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : M₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hcn : ∀ V : Finset (Fin n), V.card ≤ n := fun V => by
    simpa using Finset.card_le_univ V
  obtain ⟨A, hA, hAlow, hAup⟩ := hM₁ n Sᶜ n hn1 (hcn _)
  obtain ⟨B, hB, hBlow, hBup⟩ := hM₂ n S n hn2 (hcn _)
  have hAd : ∀ e ∈ A, Disjoint e S := fun e he =>
    Finset.disjoint_left.2 fun x hx => Finset.mem_compl.1 ((hA e he).2 hx)
  have hBs : ∀ e ∈ B, e ⊆ S := fun e he => (hB e he).2
  have hcard : ∀ e ∈ (A ×ˢ B).image fun p => p.1 ∪ p.2,
      (e \ S).card = i ∧ (e ∩ S).card = j := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at he
    obtain ⟨x, y, ⟨hx, hy⟩, rfl⟩ := he
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 (hBs y hy),
      Finset.union_empty, Finset.sdiff_eq_self_of_disjoint (hAd x hx),
      Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 (hAd x hx),
      Finset.empty_union, Finset.inter_eq_left.2 (hBs y hy)]
    exact ⟨(hA x hx).1, (hB y hy).1⟩
  have huni : ∀ e ∈ (A ×ˢ B).image fun p => p.1 ∪ p.2, e.card = i + j := by
    intro e he
    rw [← Finset.card_sdiff_add_card_inter e S, (hcard e he).1, (hcard e he).2]
  have hfac : ((i + j).factorial : ℝ) =
      ((i + j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial i j).symm
  have main : ∀ U : Finset (Fin n), M₃ ≤ U.card →
      lubellOn ((A ×ˢ B).image fun p => p.1 ∪ p.2) U = ((i + j).choose i : ℝ) *
        (((i.factorial : ℝ) * ((A.filter (· ⊆ U)).card : ℝ) / (U.card : ℝ) ^ i) *
          ((j.factorial : ℝ) * ((B.filter (· ⊆ U)).card : ℝ) / (U.card : ℝ) ^ j) /
            (((i + j).factorial : ℝ) * (U.card.choose (i + j) : ℝ) / (U.card : ℝ) ^ (i + j))) := by
    intro U hU
    rw [lubellOn_uniform (i + j) _ U huni, card_join S A B hAd hBs U, hfac, pow_add]
    have hu : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hU
    have hp : (0 : ℝ) < (U.card.choose (i + j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (h3r.trans hU)
    have f1 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast i.factorial_pos
    have f2 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    push_cast
    field_simp
  have hratio : ∀ U : Finset (Fin n), M₃ ≤ U.card →
      1 - η ≤ ((i + j).factorial : ℝ) * (U.card.choose (i + j) : ℝ) / (U.card : ℝ) ^ (i + j) ∧
        ((i + j).factorial : ℝ) * (U.card.choose (i + j) : ℝ) / (U.card : ℝ) ^ (i + j) ≤ 1 := by
    intro U hU
    have hu : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hU
    constructor
    · rw [le_div_iff₀ (by positivity)]
      exact hM₃ U.card hU
    · rw [div_le_one (by positivity)]
      exact factorial_mul_choose_le _ _
  have hfrac : ∀ U : Finset (Fin n), M₃ ≤ U.card →
      ((U ∩ Sᶜ).card : ℝ) / (U.card : ℝ) = 1 - ((U ∩ S).card : ℝ) / (U.card : ℝ) ∧
        0 ≤ ((U ∩ S).card : ℝ) / (U.card : ℝ) ∧ ((U ∩ S).card : ℝ) / (U.card : ℝ) ≤ 1 := by
    intro U hU
    have hu : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hU
    have h1 : ((U ∩ Sᶜ).card : ℝ) + ((U ∩ S).card : ℝ) = U.card := by
      rw [← Finset.sdiff_eq_inter_compl]
      exact_mod_cast Finset.card_sdiff_add_card_inter U S
    have h2 : (0 : ℝ) ≤ ((U ∩ Sᶜ).card : ℝ) := by positivity
    refine ⟨?_, by positivity, ?_⟩
    · rw [eq_sub_iff_add_eq, ← add_div, h1, div_self hu.ne']
    · rw [div_le_one hu]
      linarith
  refine ⟨(A ×ˢ B).image fun p => p.1 ∪ p.2, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton, (hcard e he).1, (hcard e he).2]
  · have hU : M₃ ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn3
    obtain ⟨e1, e2, e3⟩ := hfrac Finset.univ hU
    obtain ⟨l1, l2⟩ := hratio Finset.univ hU
    rw [main Finset.univ hU]
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, Finset.subset_univ,
      Finset.filter_true] at e1 e2 e3 l1 l2 ⊢
    have hu : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hn3
    have g0 : 0 ≤ 1 - (S.card : ℝ) / (n : ℝ) := by linarith
    have b1 : a * (1 - (S.card : ℝ) / (n : ℝ)) ^ i - η ≤
        (i.factorial : ℝ) * (A.card : ℝ) / (n : ℝ) ^ i := by
      rw [le_div_iff₀ (by positivity), ← e1, sub_mul, mul_assoc, ← mul_pow,
        div_mul_cancel₀ _ hu.ne']
      exact hAlow
    have b2 : b * ((S.card : ℝ) / (n : ℝ)) ^ j - η ≤
        (j.factorial : ℝ) * (B.card : ℝ) / (n : ℝ) ^ j := by
      rw [le_div_iff₀ (by positivity), sub_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hu.ne']
      exact hBlow
    have := (prod_bounds (a * (1 - (S.card : ℝ) / (n : ℝ)) ^ i) (b * ((S.card : ℝ) / (n : ℝ)) ^ j)
      η _ _ _ (by positivity) (prod_le_one ha1 (by positivity) (pow_le_one₀ g0 (by linarith)))
      (by positivity) (prod_le_one hb1 (by positivity) (pow_le_one₀ e2 e3)) hη hη2
      (by positivity) (by positivity) l1 l2).2 b1 b2
    have := mul_le_mul_of_nonneg_left this hC.le
    linarith
  · intro U hU'
    have hU1 : M₁ ≤ U.card := (le_max_left _ _).trans hU'
    have hU2 : M₂ ≤ U.card := (le_max_left _ _).trans ((le_max_right _ _).trans hU')
    have hU : M₃ ≤ U.card := (le_max_right _ _).trans ((le_max_right _ _).trans hU')
    obtain ⟨e1, e2, e3⟩ := hfrac U hU
    obtain ⟨l1, l2⟩ := hratio U hU
    rw [main U hU]
    have hu : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hU
    have g0 : 0 ≤ 1 - ((U ∩ S).card : ℝ) / (U.card : ℝ) := by linarith
    have b1 : (i.factorial : ℝ) * ((A.filter (· ⊆ U)).card : ℝ) / (U.card : ℝ) ^ i ≤
        a * (1 - ((U ∩ S).card : ℝ) / (U.card : ℝ)) ^ i + η := by
      rw [div_le_iff₀ (by positivity), ← e1, add_mul, mul_assoc, ← mul_pow,
        div_mul_cancel₀ _ hu.ne']
      exact hAup U U.card hU1 le_rfl
    have b2 : (j.factorial : ℝ) * ((B.filter (· ⊆ U)).card : ℝ) / (U.card : ℝ) ^ j ≤
        b * (((U ∩ S).card : ℝ) / (U.card : ℝ)) ^ j + η := by
      rw [div_le_iff₀ (by positivity), add_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hu.ne']
      exact hBup U U.card hU2 le_rfl
    have := (prod_bounds (a * (1 - ((U ∩ S).card : ℝ) / (U.card : ℝ)) ^ i)
      (b * (((U ∩ S).card : ℝ) / (U.card : ℝ)) ^ j)
      η _ _ _ (by positivity) (prod_le_one ha1 (by positivity) (pow_le_one₀ g0 (by linarith)))
      (by positivity) (prod_le_one hb1 (by positivity) (pow_le_one₀ e2 e3)) hη hη2
      (by positivity) (by positivity) l1 l2).1 b1 b2
    have := mul_le_mul_of_nonneg_left this hC.le
    linarith

theorem twoPart_add (I J : Finset (ℕ × ℕ)) (F H : ℝ → ℝ) (hIJ : Disjoint I J)
    (hF : TwoPart I F) (hH : TwoPart J H) : TwoPart (I ∪ J) (fun t => F t + H t) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hF (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := hH (ε / 2) (by linarith)
  refine ⟨max M₁ M₂, fun n hn S => ?_⟩
  obtain ⟨A, hA, hA1, hA2⟩ := hM₁ n ((le_max_left _ _).trans hn) S
  obtain ⟨B, hB, hB1, hB2⟩ := hM₂ n ((le_max_right _ _).trans hn) S
  have hd : Disjoint A B := Finset.disjoint_left.2 fun e he he' =>
    Finset.disjoint_left.1 hIJ (hA e he) (hB e he')
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact Finset.mem_union_left _ (hA e h)
    · exact Finset.mem_union_right _ (hB e h)
  · rw [lubellOn_union A B _ hd]
    dsimp only
    linarith
  · intro U hU
    rw [lubellOn_union A B _ hd]
    have h1 := hA2 U ((le_max_left _ _).trans hU)
    have h2 := hB2 U ((le_max_right _ _).trans hU)
    dsimp only
    linarith

theorem twoPart_max (R : Finset ℕ) (J : Finset (ℕ × ℕ)) (F : ℝ → ℝ) (h : TwoPart J F)
    (hJ : ∀ p ∈ J, p.1 + p.2 ∈ R) (hF : Continuous F) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hτ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F t ≤ F τ) : ¬ IsStrongJump R (F τ) := by
  rw [← attains_iff]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := h (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hF τ (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / δ)
  have hM2 : (0 : ℝ) < M₂ := lt_trans (by positivity) hM₂
  refine ⟨max M₁ M₂, fun n hn => ?_⟩
  have hn2 : (M₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : ⌊τ * n⌋₊ ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    apply Nat.floor_le_of_le
    nlinarith
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨G, hG, hG1, hG2⟩ := hM₁ n ((le_max_left _ _).trans hn) S
  refine ⟨G, ?_, ?_, ?_⟩
  · intro e he
    rw [← Finset.card_sdiff_add_card_inter e S]
    exact hJ _ (hG e he)
  · have f1 : (⌊τ * n⌋₊ : ℝ) ≤ τ * n := Nat.floor_le (by positivity)
    have f2 : τ * n < (⌊τ * n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdist : dist ((S.card : ℝ) / (n : ℝ)) τ < δ := by
      rw [Real.dist_eq, hS, abs_lt]
      have h3 : 1 < δ * n := by
        rw [div_lt_iff₀ hδ] at hM₂
        nlinarith
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn0]
        nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn0]
        nlinarith
    have h4 := hδ' _ hdist
    rw [Real.dist_eq, abs_lt] at h4
    linarith [h4.1]
  · intro U hU
    have h3 := hG2 U ((le_max_left _ _).trans hU)
    have hU2 : (M₂ : ℝ) ≤ U.card := by exact_mod_cast (le_max_right _ _).trans hU
    have hU0 : (0 : ℝ) < U.card := by linarith
    have h4 : ((U ∩ S).card : ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have h5 := hτ (((U ∩ S).card : ℝ) / (U.card : ℝ)) (by positivity) ((div_le_one hU0).2 h4)
    linarith

theorem sweep (R : Finset ℕ) (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B) (u v : ℝ)
    (huv : u ≤ v)
    (h : ∀ y : ℝ, u ≤ y → y ≤ v → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → A t + y * B t ≤ A τ + y * B τ) →
        ¬ IsStrongJump R (A τ + y * B τ))
    (lo hi s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlo : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → A t + u * B t ≤ lo) (hhi : hi ≤ A s + v * B s) :
    ∀ α : ℝ, lo ≤ α → α ≤ hi → ¬ IsStrongJump R α := by
  intro α h1 h2
  have hK : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  have hcont : Continuous fun y : ℝ => sSup ((fun t => A t + y * B t) '' Set.Icc (0 : ℝ) 1) := by
    apply hK.continuous_sSup (f := fun y t => A t + y * B t)
    exact (hA.comp continuous_snd).add (continuous_fst.mul (hB.comp continuous_snd))
  have hmax : ∀ y : ℝ, ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      sSup ((fun t => A t + y * B t) '' Set.Icc (0 : ℝ) 1) = A τ + y * B τ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, A t + y * B t ≤ A τ + y * B τ := by
    intro y
    exact hK.exists_sSup_image_eq_and_ge hne
      (hA.add (continuous_const.mul hB)).continuousOn
  have hu : sSup ((fun t => A t + u * B t) '' Set.Icc (0 : ℝ) 1) ≤ α := by
    obtain ⟨τ, hτ, he, -⟩ := hmax u
    rw [he]
    exact (hlo τ hτ.1 hτ.2).trans h1
  have hv : α ≤ sSup ((fun t => A t + v * B t) '' Set.Icc (0 : ℝ) 1) := by
    obtain ⟨τ, hτ, he, hm⟩ := hmax v
    rw [he]
    exact h2.trans (hhi.trans (hm s ⟨hs0, hs1⟩))
  obtain ⟨y, hy, hyα⟩ := intermediate_value_Icc huv hcont.continuousOn ⟨hu, hv⟩
  obtain ⟨τ, hτ, he, hm⟩ := hmax y
  dsimp only at hyα
  rw [← hyα, he]
  exact h y hy.1 hy.2 τ hτ.1 hτ.2 fun t ht0 ht1 => hm t ⟨ht0, ht1⟩

theorem isClosed_attains (R : Finset ℕ) : IsClosed {α : ℝ | ¬ IsStrongJump R α} := by
  apply isClosed_of_closure_subset
  intro α hα
  rw [Set.mem_ofPred_eq, ← attains_iff]
  intro ε hε
  obtain ⟨β, hβ, hd⟩ := Metric.mem_closure_iff.1 hα (ε / 2) (by linarith)
  rw [Set.mem_ofPred_eq, ← attains_iff] at hβ
  rw [Real.dist_eq, abs_lt] at hd
  obtain ⟨M, hM⟩ := hβ (ε / 2) (by linarith)
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨G, hG, h1, h2⟩ := hM n hn
  exact ⟨G, hG, by linarith [hd.2], fun U hU => by linarith [h2 U hU, hd.1]⟩

theorem isJump_of_isStrongJump (R : Finset ℕ) (α : ℝ) (h : IsStrongJump R α) : IsJump R α := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun ε hε t ht => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h t ht
  exact ⟨n₀, fun n hn G hG h1 => hn₀ n hn G hG (by linarith)⟩

theorem not_isJump_of (R : Finset ℕ) (α β : ℝ) (hαβ : α < β)
    (h : ∀ γ : ℝ, α < γ → γ ≤ β → ¬ IsStrongJump R γ) : ¬ IsJump R α := by
  rintro ⟨c, hc, hj⟩
  obtain ⟨γ, h1, h2, h3⟩ : ∃ γ : ℝ, α < γ ∧ γ ≤ β ∧ γ ≤ α + c / 2 :=
    ⟨min β (α + c / 2), lt_min hαβ (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M, hM⟩ := (attains_iff R γ).2 (h γ h1 h2) ((γ - α) / 2) (by linarith)
  obtain ⟨n₀, hn₀⟩ := hj ((γ - α) / 2) (by linarith) (max M (R.sup id)) (le_max_right _ _)
  obtain ⟨G, hG, h4, h5⟩ := hM (max n₀ M) (le_max_right _ _)
  obtain ⟨T, hT, h6⟩ := hn₀ (max n₀ M) (le_max_left _ _) G hG (by linarith)
  have := h5 T (by rw [hT]; exact le_max_left _ _)
  linarith

theorem add_mem (R : Finset ℕ) (s : ℕ) (hs : s ∉ R) (α β : ℝ) (hα : ¬ IsStrongJump R α)
    (hβ : ¬ IsStrongJump {s} β) : ¬ IsStrongJump (insert s R) (α + β) := by
  rw [← attains_iff] at hα hβ ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hα (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := hβ (ε / 2) (by linarith)
  refine ⟨max M₁ M₂, fun n hn => ?_⟩
  obtain ⟨A, hA, hA1, hA2⟩ := hM₁ n ((le_max_left _ _).trans hn)
  obtain ⟨B, hB, hB1, hB2⟩ := hM₂ n ((le_max_right _ _).trans hn)
  have hd : Disjoint A B := Finset.disjoint_left.2 fun e he he' => by
    have h1 := hA e he
    rw [Finset.mem_singleton.1 (hB e he')] at h1
    exact hs h1
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact Finset.mem_insert_of_mem (hA e h)
    · rw [Finset.mem_singleton.1 (hB e h)]
      exact Finset.mem_insert_self _ _
  · rw [lubellOn_union A B _ hd]
    linarith
  · intro U hU
    rw [lubellOn_union A B _ hd]
    have h1 := hA2 U ((le_max_left _ _).trans hU)
    have h2 := hB2 U ((le_max_right _ _).trans hU)
    linarith

theorem zero_mem (R : Finset ℕ) : ¬ IsStrongJump R 0 := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n₀, hn₀⟩ := h (R.sup id) le_rfl
  obtain ⟨T, -, hT⟩ := hn₀ n₀ le_rfl ∅ (by simp) (by simp [lubellOn]; linarith)
  simp only [lubellOn, Finset.filter_empty, Finset.sum_empty] at hT
  linarith

theorem one_mem (r : ℕ) : ¬ IsStrongJump {r} 1 := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n₀, hn₀⟩ := h (({r} : Finset ℕ).sup id) le_rfl
  have hG : ∀ e ∈ (Finset.univ : Finset (Fin (max n₀ r))).powersetCard r, e.card = r :=
    fun e he => (Finset.mem_powersetCard.1 he).2
  have h1 : lubellOn ((Finset.univ : Finset (Fin (max n₀ r))).powersetCard r) Finset.univ = 1 := by
    rw [lubellOn_uniform r _ _ hG]
    simp only [Finset.subset_univ, Finset.filter_true, Finset.card_powersetCard]
    apply mul_inv_cancel₀
    have : 0 < (Finset.univ : Finset (Fin (max n₀ r))).card.choose r := by
      apply Nat.choose_pos
      simp
    exact_mod_cast this.ne'
  obtain ⟨T, -, hT⟩ := hn₀ (max n₀ r) (le_max_left _ _) _
    (fun e he => Finset.mem_singleton.2 (hG e he)) (by rw [h1]; linarith)
  have := lubellOn_uniform_le_one r _ T hG
  linarith

theorem lubellOn_le_card {n : ℕ} (R : Finset ℕ) (G : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) (hG : ∀ e ∈ G, e.card ∈ R) : lubellOn G T ≤ R.card := by
  rw [lubellOn_split R G T hG]
  calc ∑ r ∈ R, lubellOn (G.filter (fun e => e.card = r)) T ≤ ∑ _r ∈ R, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ =>
          lubellOn_uniform_le_one r _ T fun e he => (Finset.mem_filter.1 he).2
    _ = R.card := by simp

theorem card_isJump (R : Finset ℕ) : IsJump R (R.card : ℝ) := by
  refine ⟨1, one_pos, fun ε hε t _ => ⟨0, fun n _ G hG h => ?_⟩⟩
  have := lubellOn_le_card R G Finset.univ hG
  linarith

theorem cast_mem {R : Finset ℕ} {a b : ℝ} (hab : a = b) (h : ¬ IsStrongJump R a) :
    ¬ IsStrongJump R b := hab ▸ h

theorem turan_mem (m : ℕ) (hm : 1 ≤ m) : ¬ IsStrongJump {2} (1 - 1 / (m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using zero_mem {2}
  | succ m hm ih =>
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hy0 : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hm0
    have hy1 : 1 - 1 / (m : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    have T := twoPart_add {(0, 2)} {(1, 1)} _ _ (by decide)
      (twoPart_single 0 2 1 _ zero_le_one le_rfl hy0 hy1 thick_zero
        (thick_of 2 _ (by norm_num) hy0 hy1 ih))
      (twoPart_single 1 1 1 1 zero_le_one le_rfl zero_le_one le_rfl
        (thick_of 1 1 le_rfl zero_le_one le_rfl (one_mem 1))
        (thick_of 1 1 le_rfl zero_le_one le_rfl (one_mem 1)))
    have e : ∀ t : ℝ, ((0 + 2).choose 0 : ℝ) * (1 * (1 - t) ^ 0 * ((1 - 1 / (m : ℝ)) * t ^ 2)) +
        ((1 + 1).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (1 * t ^ 1)) =
          (1 - 1 / ((m : ℝ) + 1)) - (1 + 1 / (m : ℝ)) * (t - m / (m + 1)) ^ 2 := by
      intro t
      norm_num
      field_simp
      ring
    have h := twoPart_max {2} _ _ T (by decide) (by fun_prop) ((m : ℝ) / (m + 1))
      (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by
        intro t _ _
        rw [e, e, sub_self]
        have : 0 ≤ (1 + 1 / (m : ℝ)) * (t - m / (m + 1)) ^ 2 := by positivity
        linarith)
    rw [e, sub_self] at h
    push_cast
    simpa using h

theorem link_max (k : ℕ) (hk : 3 ≤ k) (y q τ : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hy : ¬ IsStrongJump {k} y) (hq : ¬ IsStrongJump {k - 1} q)
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hτ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → y * t ^ k + k * q * (t ^ (k - 1) * (1 - t)) ≤
      y * τ ^ k + k * q * (τ ^ (k - 1) * (1 - τ))) :
    ¬ IsStrongJump {k} (y * τ ^ k + k * q * (τ ^ (k - 1) * (1 - τ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hq hτ ⊢
  have T := twoPart_add {(0, m + 1)} {(1, m)} _ _ (by simp)
    (twoPart_single 0 (m + 1) 1 y zero_le_one le_rfl hy0 hy1 thick_zero
      (thick_of (m + 1) y (by omega) hy0 hy1 hy))
    (twoPart_single 1 m 1 q zero_le_one le_rfl hq0 hq1
      (thick_of 1 1 le_rfl zero_le_one le_rfl (one_mem 1))
      (thick_of m q (by omega) hq0 hq1 hq))
  have e : ∀ t : ℝ, ((0 + (m + 1)).choose 0 : ℝ) * (1 * (1 - t) ^ 0 * (y * t ^ (m + 1))) +
      ((1 + m).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (q * t ^ m)) =
        y * t ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * q * (t ^ m * (1 - t)) := by
    intro t
    rw [Nat.choose_zero_right, Nat.choose_one_right]
    push_cast
    ring
  have h := twoPart_max {m + 1} _ _ T (by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl <;> simp only <;> omega) (by fun_prop) τ h0 h1 (by
      intro t ht0 ht1
      rw [e, e]
      exact hτ t ht0 ht1)
  rwa [e] at h

theorem crit_pos (k : ℕ) (hk : 1 ≤ k) : 0 < crit k := by
  unfold crit
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := Nat.factorial_pos k
  positivity

theorem crit_succ (k : ℕ) (hk : 1 ≤ k) :
    crit (k + 1) = ((k : ℝ) / (k + 1)) ^ k * crit k := by
  unfold crit
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.factorial_succ, div_pow, pow_succ]
  push_cast
  field_simp

theorem crit_half (k : ℕ) (hk : 1 ≤ k) : 2 * crit (k + 1) ≤ crit k := by
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((k : ℝ) / (k + 1)) ^ k ≤ 1 / 2 := by
    have h2 := one_add_mul_le_pow (a := 1 / (k : ℝ)) (by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith) k
    have h3 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    rw [h3] at h2
    have h4 : (k : ℝ) / (k + 1) = (1 + 1 / (k : ℝ))⁻¹ := by field_simp
    rw [h4, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [crit_succ k hk]
  nlinarith [crit_pos k hk]

theorem crit_anti (r k : ℕ) (hr : 1 ≤ r) (hrk : r < k) : 2 * crit k ≤ crit r := by
  induction k, hrk using Nat.le_induction with
  | base => exact crit_half r hr
  | succ k hk ih =>
    have h1 := crit_half k (by omega)
    have h2 := crit_pos k (by omega)
    linarith

theorem crit_three : crit 3 = 2 / 9 := by
  norm_num [crit, Nat.factorial]

theorem crit_le (k : ℕ) (hk : 3 ≤ k) : 2 * crit k ≤ 4 / 9 := by
  rcases Nat.lt_or_ge 3 k with h | h
  · have := crit_anti 3 k (by norm_num) h
    rw [crit_three] at this
    linarith
  · have : k = 3 := by omega
    rw [this, crit_three]
    norm_num

theorem link_bound (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (h0 : 0 ≤ t) :
    ((k : ℝ) + 1) * (t ^ k * (1 - t)) ≤ ((k : ℝ) / (k + 1)) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rcases h0.eq_or_lt with h | h
  · rw [← h, zero_pow (by omega)]
    simp only [zero_mul, mul_zero]
    positivity
  · have h2 := one_add_mul_sub_le_pow (a := (k : ℝ) / ((k + 1) * t)) (by
      have : 0 < (k : ℝ) / ((k + 1) * t) := by positivity
      linarith) (k + 1)
    have h3 : ((k : ℝ) / ((k + 1) * t)) ^ (k + 1) * t ^ (k + 1) = ((k : ℝ) / (k + 1)) ^ (k + 1) := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ t ^ (k + 1))
    rw [h3] at h4
    have h5 : (1 + ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1) * t) - 1)) * t ^ (k + 1) =
        k * (t ^ k * (1 - t)) := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [h5, pow_succ, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h4
    have h6 : (k : ℝ) * (((k : ℝ) + 1) * (t ^ k * (1 - t))) ≤ k * ((k : ℝ) / (k + 1)) ^ k := by
      linarith
    exact le_of_mul_le_mul_left h6 hk0

theorem link_bound_eq (k : ℕ) :
    ((k : ℝ) + 1) * (((k : ℝ) / (k + 1)) ^ k * (1 - (k : ℝ) / (k + 1))) =
      ((k : ℝ) / (k + 1)) ^ k := by
  have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h : ((k : ℝ) + 1) * (1 - (k : ℝ) / (k + 1)) = 1 := by
    field_simp
    ring
  calc _ = ((k : ℝ) / (k + 1)) ^ k * (((k : ℝ) + 1) * (1 - (k : ℝ) / (k + 1))) := by ring
    _ = _ := by rw [h, mul_one]

theorem push_up (k : ℕ) (hk : 1 ≤ k) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ d < d * s ^ (k + 1) + ((k : ℝ) + 1) * (s ^ k * (1 - s)) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u * ((k : ℝ) + 1) = 1 - d := ⟨(1 - d) / (k + 1), by field_simp⟩
  have hu0 : 0 < u := by
    by_contra h
    push Not at h
    nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  refine ⟨1 - u, by linarith, by linarith, ?_⟩
  have h1 := one_add_mul_le_pow (a := -u) (by linarith) k
  have h2 : 0 < d * (1 - u) + ((k : ℝ) + 1) * u := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h1 h2.le
  have h4 : d < (1 + (k : ℝ) * -u) * (d * (1 - u) + ((k : ℝ) + 1) * u) := by
    have e : (1 + (k : ℝ) * -u) * (d * (1 - u) + ((k : ℝ) + 1) * u) - d =
        u * ((u * ((k : ℝ) + 1)) * ((k : ℝ) + 1) - k * (((k : ℝ) + 1) - d) * u) := by
      rw [hu]
      ring
    have e2 : (u * ((k : ℝ) + 1)) * ((k : ℝ) + 1) - k * (((k : ℝ) + 1) - d) * u =
        u * (((k : ℝ) + 1) + k * d) := by ring
    have : 0 < u * (u * (((k : ℝ) + 1) + k * d)) := by positivity
    rw [e2] at e
    linarith
  have h5 : d * (1 - u) ^ (k + 1) + ((k : ℝ) + 1) * ((1 - u) ^ k * (1 - (1 - u))) =
      (1 + -u) ^ k * (d * (1 - u) + ((k : ℝ) + 1) * u) := by
    rw [pow_succ, ← sub_eq_add_neg]
    ring
  rw [h5]
  linarith

theorem uniform_step (k : ℕ) (hk : 3 ≤ k)
    (ih : ∀ α : ℝ, 2 * crit k ≤ α → α ≤ 1 → ¬ IsStrongJump {k} α) :
    ∀ α : ℝ, 2 * crit (k + 1) ≤ α → α ≤ 1 → ¬ IsStrongJump {k + 1} α := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set β : ℝ := ((k : ℝ) / (k + 1)) ^ k with hβ
  have hβ0 : 0 < β := by positivity
  have hq0 : 0 < crit k := crit_pos k (by omega)
  have hq1 := crit_le k hk
  have ha : crit (k + 1) = β * crit k := crit_succ k (by omega)
  set a : ℝ := 2 * crit (k + 1) with ha'
  have hac : a = 2 * crit k * β := by rw [ha', ha]; ring
  have ha0 : 0 < a := by rw [hac]; positivity
  have hs1 : (k : ℝ) / (k + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hβ1 : β ≤ 1 := pow_le_one₀ (by positivity) hs1
  have haβ : 2 * a ≤ β := by
    rw [hac]
    nlinarith
  have low : ∀ α : ℝ, a ≤ α → α ≤ β → ¬ IsStrongJump {k + 1} α := by
    refine sweep {k + 1} (fun _ => 0) (fun t => ((k : ℝ) + 1) * (t ^ k * (1 - t)))
      (by fun_prop) (by fun_prop) (2 * crit k) 1 (by linarith) ?_ a β ((k : ℝ) / (k + 1))
      (by positivity) hs1 ?_ ?_
    · intro y hy0 hy1 τ h0 h1 hτ
      have := link_max (k + 1) (by omega) 0 y τ le_rfl zero_le_one (by linarith) hy1
        (zero_mem _) (ih y hy0 hy1) h0 h1 (by
          intro t ht0 ht1
          have := hτ t ht0 ht1
          rw [Nat.add_sub_cancel]
          push_cast
          linarith)
      rw [Nat.add_sub_cancel] at this
      push_cast at this
      refine cast_mem ?_ this
      ring
    · intro t ht0 ht1
      have := link_bound k (by omega) t ht0
      rw [hac, zero_add]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · rw [link_bound_eq, one_mul, zero_add]
  intro α hα1 hα2
  by_contra hcon
  have hclosed := isClosed_attains {k + 1}
  set T : Set ℝ := {x | a ≤ x ∧ x ≤ 1 ∧ IsStrongJump {k + 1} x} with hT
  have hαT : α ∈ T := ⟨hα1, hα2, hcon⟩
  have hbdd : BddBelow T := ⟨a, fun x hx => hx.1⟩
  set d : ℝ := sInf T with hd
  have hβd : β ≤ d := by
    apply le_csInf ⟨α, hαT⟩
    intro x hx
    by_contra h
    push Not at h
    exact low x hx.1 h.le hx.2.2
  have had : a < d := by linarith
  have hdα : d ≤ α := csInf_le hbdd hαT
  have hico : Set.Ico a d ⊆ {x : ℝ | ¬ IsStrongJump {k + 1} x} := by
    intro x hx hx'
    exact absurd (csInf_le hbdd ⟨hx.1, by linarith [hx.2], hx'⟩) (not_le.2 hx.2)
  have hicc : Set.Icc a d ⊆ {x : ℝ | ¬ IsStrongJump {k + 1} x} := by
    rw [← closure_Ico had.ne]
    exact closure_minimal hico hclosed
  have hd1 : d < 1 := by
    rcases (hdα.trans hα2).lt_or_eq with h | h
    · exact h
    · exfalso
      have : α = 1 := le_antisymm hα2 (h ▸ hdα)
      rw [this] at hcon
      exact one_mem _ hcon
  obtain ⟨s, hs0, hs1', hs⟩ := push_up k (by omega) d (by linarith) hd1
  have up : ∀ x : ℝ, β ≤ x →
      x ≤ d * s ^ (k + 1) + ((k : ℝ) + 1) * (s ^ k * (1 - s)) → ¬ IsStrongJump {k + 1} x := by
    refine sweep {k + 1}
      (fun t => a * t ^ (k + 1) + ((k : ℝ) + 1) * (2 * crit k) * (t ^ k * (1 - t)))
      (fun t => (d - a) * t ^ (k + 1) + ((k : ℝ) + 1) * (1 - 2 * crit k) * (t ^ k * (1 - t)))
      (by fun_prop) (by fun_prop) 0 1 zero_le_one ?_ β _ s hs0 hs1' ?_ ?_
    · intro y hy0 hy1 τ h0 h1 hτ
      have c1 : a ≤ a + y * (d - a) := by nlinarith
      have c2 : a + y * (d - a) ≤ d := by nlinarith
      have c3 : 2 * crit k ≤ 2 * crit k + y * (1 - 2 * crit k) := by nlinarith
      have c4 : 2 * crit k + y * (1 - 2 * crit k) ≤ 1 := by nlinarith
      have := link_max (k + 1) (by omega) (a + y * (d - a)) (2 * crit k + y * (1 - 2 * crit k)) τ
        (by linarith) (by linarith) (by linarith) c4 (hicc ⟨c1, c2⟩) (ih _ c3 c4) h0 h1 (by
          intro t ht0 ht1
          have := hτ t ht0 ht1
          rw [Nat.add_sub_cancel]
          push_cast
          linarith)
      rw [Nat.add_sub_cancel] at this
      push_cast at this
      refine cast_mem ?_ this
      ring
    · intro t ht0 ht1
      have h1 := link_bound k (by omega) t ht0
      have h2 : a * t ^ (k + 1) ≤ a * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) ha0.le
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * crit k)
      have h4 : 2 * crit k * β = a := hac.symm
      linarith
    · apply le_of_eq
      ring
  have hge : d * s ^ (k + 1) + ((k : ℝ) + 1) * (s ^ k * (1 - s)) ≤ d := by
    apply le_csInf ⟨α, hαT⟩
    intro x hx
    by_contra h
    push Not at h
    exact up x (hβd.trans (csInf_le hbdd hx)) h.le hx.2.2
  linarith

theorem uniform_interval
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (k : ℕ) (hk : 3 ≤ k) :
    ∀ α : ℝ, 2 * crit k ≤ α → α ≤ 1 → ¬ IsStrongJump {k} α := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro α h1 h2
    rw [crit_three] at h1
    rcases h2.lt_or_eq with h | h
    · exact fun hs => li_liu α (by linarith) h (isJump_of_isStrongJump _ _ hs)
    · rw [h]
      exact one_mem 3
  | succ k hk ih => exact uniform_step k hk ih

theorem half_mem
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (r : ℕ) (hr : 2 ≤ r) :
    ¬ IsStrongJump {r} (1 / 2) := by
  rcases Nat.lt_or_ge r 3 with h | h
  · have : r = 2 := by omega
    subst this
    have := turan_mem 2 (by norm_num)
    norm_num at this
    exact this
  · have := crit_le r h
    exact uniform_interval li_liu r h _ (by linarith) (by norm_num)

theorem pair_large
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
    ∀ α : ℝ, 1 ≤ α → α ≤ 2 → ¬ IsStrongJump {r, k} α := by
  intro α h1 h2
  have hc := crit_le k (by omega)
  have hn : r ∉ ({k} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have hu := uniform_interval li_liu k (by omega)
  rcases le_total α (3 / 2) with h | h
  · have := add_mem {k} r hn (α - 1 / 2) (1 / 2) (hu _ (by linarith) (by linarith))
      (half_mem li_liu r hr)
    simpa using this
  · have := add_mem {k} r hn (α - 1) 1 (hu _ (by linarith) (by linarith)) (one_mem r)
    simpa using this

theorem pair_one_top
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (k : ℕ) (hk : 3 ≤ k) :
    ∀ α : ℝ, 1 + 2 * crit k ≤ α → α ≤ 2 → ¬ IsStrongJump {1, k} α := by
  intro α h1 h2
  have hn : 1 ∉ ({k} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have := add_mem {k} 1 hn (α - 1) 1
    (uniform_interval li_liu k hk _ (by linarith) (by linarith)) (one_mem 1)
  simpa using this

theorem link_three (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : ¬ IsStrongJump {2} q) :
    ¬ IsStrongJump {3} (4 / 9 * q) := by
  have h := link_max 3 le_rfl 0 q (2 / 3) le_rfl zero_le_one hq0 hq1 (zero_mem _) hq
    (by norm_num) (by norm_num) (by
      intro t h0 h1
      have := mul_le_mul_of_nonneg_left (link_bound 2 (by norm_num) t h0) hq0
      norm_num at this ⊢
      linarith)
  refine cast_mem ?_ h
  norm_num
  ring

theorem two_ninths_mem : ¬ IsStrongJump {3} (2 / 9) :=
  cast_mem (by norm_num) (link_three (1 / 2) (by norm_num) (by norm_num)
    (cast_mem (by norm_num) (turan_mem 2 (by norm_num))))

theorem eight_mem : ¬ IsStrongJump {3} (8 / 27) :=
  cast_mem (by norm_num) (link_three (2 / 3) (by norm_num) (by norm_num)
    (cast_mem (by norm_num) (turan_mem 3 (by norm_num))))

theorem mix_three (z p q y τ : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : ¬ IsStrongJump {3} z) (hp : ¬ IsStrongJump {2} p) (hq : ¬ IsStrongJump {2} q)
    (hy : ¬ IsStrongJump {3} y) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hτ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((1 - t) + z * (1 - t) ^ 3 + 3 * p * ((1 - t) ^ 2 * t) + 3 * q * ((1 - t) * t ^ 2)) +
        y * t ^ 3 ≤
      ((1 - τ) + z * (1 - τ) ^ 3 + 3 * p * ((1 - τ) ^ 2 * τ) + 3 * q * ((1 - τ) * τ ^ 2)) +
        y * τ ^ 3) :
    ¬ IsStrongJump {1, 3}
      (((1 - τ) + z * (1 - τ) ^ 3 + 3 * p * ((1 - τ) ^ 2 * τ) + 3 * q * ((1 - τ) * τ ^ 2)) +
        y * τ ^ 3) := by
  have t1 : Thick 1 1 := thick_of 1 1 le_rfl zero_le_one le_rfl (one_mem 1)
  have tz : Thick 3 z := thick_of 3 z (by norm_num) hz0 hz1 hz
  have tp : Thick 2 p := thick_of 2 p (by norm_num) hp0 hp1 hp
  have tq : Thick 2 q := thick_of 2 q (by norm_num) hq0 hq1 hq
  have ty : Thick 3 y := thick_of 3 y (by norm_num) hy0 hy1 hy
  have T := twoPart_add _ {(0, 3)} _ _ (by decide)
    (twoPart_add _ {(1, 2)} _ _ (by decide)
      (twoPart_add _ {(2, 1)} _ _ (by decide)
        (twoPart_add {(1, 0)} {(3, 0)} _ _ (by decide)
          (twoPart_single 1 0 1 1 zero_le_one le_rfl zero_le_one le_rfl t1 thick_zero)
          (twoPart_single 3 0 z 1 hz0 hz1 zero_le_one le_rfl tz thick_zero))
        (twoPart_single 2 1 p 1 hp0 hp1 zero_le_one le_rfl tp t1))
      (twoPart_single 1 2 1 q zero_le_one le_rfl hq0 hq1 t1 tq))
    (twoPart_single 0 3 1 y zero_le_one le_rfl hy0 hy1 thick_zero ty)
  have e : ∀ t : ℝ, ((((1 + 0).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (1 * t ^ 0)) +
      ((3 + 0).choose 3 : ℝ) * (z * (1 - t) ^ 3 * (1 * t ^ 0)) +
      ((2 + 1).choose 2 : ℝ) * (p * (1 - t) ^ 2 * (1 * t ^ 1))) +
      ((1 + 2).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (q * t ^ 2))) +
      ((0 + 3).choose 0 : ℝ) * (1 * (1 - t) ^ 0 * (y * t ^ 3)) =
        ((1 - t) + z * (1 - t) ^ 3 + 3 * p * ((1 - t) ^ 2 * t) + 3 * q * ((1 - t) * t ^ 2)) +
          y * t ^ 3 := by
    intro t
    norm_num [Nat.choose]
    ring
  have h := twoPart_max {1, 3} _ _ T (by decide) (by fun_prop) τ h0 h1 (by
    intro t ht0 ht1
    rw [e, e]
    exact hτ t ht0 ht1)
  rwa [e] at h

theorem row_three
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (z p q : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hz : ¬ IsStrongJump {3} z) (hp : ¬ IsStrongJump {2} p) (hq : ¬ IsStrongJump {2} q)
    (lo hi s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlo : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((1 - t) + z * (1 - t) ^ 3 + 3 * p * ((1 - t) ^ 2 * t) + 3 * q * ((1 - t) * t ^ 2)) +
        4 / 9 * t ^ 3 ≤ lo)
    (hhi : hi ≤
      ((1 - s) + z * (1 - s) ^ 3 + 3 * p * ((1 - s) ^ 2 * s) + 3 * q * ((1 - s) * s ^ 2)) +
        1 * s ^ 3) :
    ∀ α : ℝ, lo ≤ α → α ≤ hi → ¬ IsStrongJump {1, 3} α := by
  refine sweep {1, 3}
    (fun t => (1 - t) + z * (1 - t) ^ 3 + 3 * p * ((1 - t) ^ 2 * t) + 3 * q * ((1 - t) * t ^ 2))
    (fun t => t ^ 3) (by fun_prop) (by fun_prop) (4 / 9) 1 (by norm_num) ?_ lo hi s hs0 hs1 hlo hhi
  intro y hy0 hy1 τ h0 h1 hτ
  exact mix_three z p q y τ hz0 hz1 hp0 hp1 hq0 hq1 (by linarith) hy1 hz hp hq
    (uniform_interval li_liu 3 le_rfl y (by rw [crit_three]; linarith) hy1) h0 h1 hτ

theorem pair_one_three
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) :
    ∀ α : ℝ, 1 ≤ α → α ≤ 13 / 9 → ¬ IsStrongJump {1, 3} α := by
  intro α ha hb
  rcases le_total α (137 / 125) with h0 | h0
  · exact row_three li_liu (0) (0) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (zero_mem {2})
        (one_mem 2) (1) (137 / 125) (79 / 100)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 27 / 46)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 27 / 46))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (567 / 500) with h1 | h1
  · exact row_three li_liu (0) (1 / 2) (6 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 2 (by norm_num)))
        (by exact cast_mem (by norm_num) (turan_mem 7 (by norm_num))) (137 / 125) (567 / 500) (13 / 25)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 42 / 125)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 42 / 125))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (149 / 125) with h2 | h2
  · exact row_three li_liu (0) (1 / 2) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 2 (by norm_num)))
        (one_mem 2) (1133 / 1000) (149 / 125) (29 / 50)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 397 / 1000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 397 / 1000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (611 / 500) with h3 | h3
  · exact row_three li_liu (0) (2 / 3) (12 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 3 (by norm_num)))
        (by exact cast_mem (by norm_num) (turan_mem 13 (by norm_num))) (593 / 500) (611 / 500) (47 / 100)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 89 / 250)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 89 / 250))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (1253 / 1000) with h4 | h4
  · exact row_three li_liu (0) (3 / 4) (11 / 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 4 (by norm_num)))
        (by exact cast_mem (by norm_num) (turan_mem 12 (by norm_num))) (1221 / 1000) (1253 / 1000) (11 / 25)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 439 / 1250)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 439 / 1250))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (641 / 500) with h5 | h5
  · exact row_three li_liu (0) (3 / 4) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 4 (by norm_num)))
        (one_mem 2) (621 / 500) (641 / 500) (47 / 100)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 187 / 500)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 187 / 500))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (263 / 200) with h6 | h6
  · exact row_three li_liu (0) (5 / 6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 6 (by norm_num)))
        (one_mem 2) (1279 / 1000) (263 / 200) (9 / 20)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 1847 / 5000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 1847 / 5000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (673 / 500) with h7 | h7
  · exact row_three li_liu (0) (10 / 11) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (by exact cast_mem (by norm_num) (turan_mem 11 (by norm_num)))
        (one_mem 2) (164 / 125) (673 / 500) (11 / 25)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 183 / 500)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 183 / 500))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (681 / 500) with h8 | h8
  · exact row_three li_liu (2 / 9) (5 / 6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) two_ninths_mem (by exact cast_mem (by norm_num) (turan_mem 6 (by norm_num)))
        (one_mem 2) (269 / 200) (681 / 500) (7 / 20)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 71699 / 250000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 71699 / 250000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (173 / 125) with h9 | h9
  · exact row_three li_liu (0) (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (zero_mem {3}) (one_mem 2)
        (one_mem 2) (169 / 125) (173 / 125) (21 / 50)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 18127 / 50000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 18127 / 50000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (1399 / 1000) with h10 | h10
  · exact row_three li_liu (2 / 9) (11 / 12) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) two_ninths_mem (by exact cast_mem (by norm_num) (turan_mem 12 (by norm_num)))
        (one_mem 2) (691 / 500) (1399 / 1000) (7 / 20)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 1467 / 5000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 1467 / 5000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (353 / 250) with h11 | h11
  · exact row_three li_liu (2 / 9) (1) (8 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) two_ninths_mem (one_mem 2)
        (by exact cast_mem (by norm_num) (turan_mem 9 (by norm_num))) (1399 / 1000) (353 / 250) (31 / 100)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 1367 / 5000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 1367 / 5000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (1421 / 1000) with h12 | h12
  · exact row_three li_liu (8 / 27) (11 / 12) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) eight_mem (by exact cast_mem (by norm_num) (turan_mem 12 (by norm_num)))
        (one_mem 2) (141 / 100) (1421 / 1000) (31 / 100)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 261 / 1000)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 261 / 1000))]) (by norm_num) α (by linarith) (by linarith)
  rcases le_total α (359 / 250) with h13 | h13
  · exact row_three li_liu (2 / 9) (1) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) two_ninths_mem (one_mem 2)
        (one_mem 2) (1419 / 1000) (359 / 250) (7 / 20)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 373 / 1250)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 373 / 1250))]) (by norm_num) α (by linarith) (by linarith)
  exact row_three li_liu (8 / 27) (1) (14 / 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) eight_mem (one_mem 2)
        (by exact cast_mem (by norm_num) (turan_mem 15 (by norm_num))) (359 / 250) (723 / 500) (29 / 100)
        (by norm_num) (by norm_num) (by
          intro t h0 h1
          nlinarith [mul_nonneg h0 (sq_nonneg (t - 51 / 200)),
            mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 51 / 200))]) (by norm_num) α (by linarith) (by linarith)

theorem mix_four (p q y τ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hp : ¬ IsStrongJump {3} p) (hq : ¬ IsStrongJump {3} q)
    (hy : ¬ IsStrongJump {4} y) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hτ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) + 4 * p * ((1 - t) ^ 3 * t) + 4 * q * ((1 - t) * t ^ 3) + y * t ^ 4 ≤
      (1 - τ) + 4 * p * ((1 - τ) ^ 3 * τ) + 4 * q * ((1 - τ) * τ ^ 3) + y * τ ^ 4) :
    ¬ IsStrongJump {1, 4}
      ((1 - τ) + 4 * p * ((1 - τ) ^ 3 * τ) + 4 * q * ((1 - τ) * τ ^ 3) + y * τ ^ 4) := by
  have t1 : Thick 1 1 := thick_of 1 1 le_rfl zero_le_one le_rfl (one_mem 1)
  have tp : Thick 3 p := thick_of 3 p (by norm_num) hp0 hp1 hp
  have tq : Thick 3 q := thick_of 3 q (by norm_num) hq0 hq1 hq
  have ty : Thick 4 y := thick_of 4 y (by norm_num) hy0 hy1 hy
  have T := twoPart_add _ {(0, 4)} _ _ (by decide)
    (twoPart_add _ {(1, 3)} _ _ (by decide)
      (twoPart_add {(1, 0)} {(3, 1)} _ _ (by decide)
        (twoPart_single 1 0 1 1 zero_le_one le_rfl zero_le_one le_rfl t1 thick_zero)
        (twoPart_single 3 1 p 1 hp0 hp1 zero_le_one le_rfl tp t1))
      (twoPart_single 1 3 1 q zero_le_one le_rfl hq0 hq1 t1 tq))
    (twoPart_single 0 4 1 y zero_le_one le_rfl hy0 hy1 thick_zero ty)
  have e : ∀ t : ℝ, (((1 + 0).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (1 * t ^ 0)) +
      ((3 + 1).choose 3 : ℝ) * (p * (1 - t) ^ 3 * (1 * t ^ 1)) +
      ((1 + 3).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (q * t ^ 3))) +
      ((0 + 4).choose 0 : ℝ) * (1 * (1 - t) ^ 0 * (y * t ^ 4)) =
        (1 - t) + 4 * p * ((1 - t) ^ 3 * t) + 4 * q * ((1 - t) * t ^ 3) + y * t ^ 4 := by
    intro t
    norm_num [Nat.choose]
    ring
  have h := twoPart_max {1, 4} _ _ T (by decide) (by fun_prop) τ h0 h1 (by
    intro t ht0 ht1
    rw [e, e]
    exact hτ t ht0 ht1)
  rwa [e] at h

theorem pair_one_four
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) :
    ∀ α : ℝ, 1 ≤ α → α ≤ 1 + 2 * crit 4 → ¬ IsStrongJump {1, 4} α := by
  intro α ha hb
  have hc : crit 4 = 3 / 32 := by norm_num [crit, Nat.factorial]
  rw [hc] at hb
  rcases le_total α (26 / 25) with h | h
  · refine sweep {1, 4} (fun t => (1 - t) + 4 * ((1 - t) * t ^ 3)) (fun t => t ^ 4)
      (by fun_prop) (by fun_prop) (9 / 10) 1 (by norm_num) ?_ 1 (26 / 25) (9 / 10)
      (by norm_num) (by norm_num) ?_ (by norm_num) α ha h
    · intro y hy0 hy1 τ h0 h1 hτ
      have := mix_four 0 1 y τ le_rfl zero_le_one zero_le_one le_rfl (by linarith) hy1
        (zero_mem _) (one_mem 3)
        (uniform_interval li_liu 4 (by norm_num) y (by rw [hc]; linarith) hy1) h0 h1 (by
          intro t ht0 ht1
          have := hτ t ht0 ht1
          linarith)
      refine cast_mem ?_ this
      ring
    · intro t h0 h1
      have h2 : 0 ≤ 1 - 4 * t ^ 2 + 31 / 10 * t ^ 3 := by
        nlinarith [mul_nonneg h0 (sq_nonneg (t - 43 / 50)), sq_nonneg (t - 43 / 50)]
      have h3 := mul_nonneg h0 h2
      linarith
  · refine sweep {1, 4} (fun t => 1 - t) (fun t => 4 * ((1 - t) ^ 3 * t))
      (by fun_prop) (by fun_prop) (4 / 9) 1 (by norm_num) ?_ (26 / 25) (1 + 2 * (3 / 32)) (1 / 5)
      (by norm_num) (by norm_num) ?_ (by norm_num) α h hb
    · intro y hy0 hy1 τ h0 h1 hτ
      have := mix_four y 0 0 τ (by linarith) hy1 le_rfl zero_le_one le_rfl zero_le_one
        (uniform_interval li_liu 3 le_rfl y (by rw [crit_three]; linarith) hy1) (zero_mem _)
        (zero_mem _) h0 h1 (by
          intro t ht0 ht1
          have := hτ t ht0 ht1
          linarith)
      refine cast_mem ?_ this
      ring
    · intro t h0 h1
      have h2 : 0 ≤ 1 - t := by linarith
      nlinarith [sq_nonneg ((1 - t) * ((1 - t) - 917 / 1000)),
        mul_nonneg h2 (sq_nonneg ((1 - t) - 917 / 1000)), sq_nonneg ((1 - t) - 917 / 1000)]

theorem crit_small (m : ℕ) (hm : 4 ≤ m) : 2 * ((m : ℝ) + 1) * crit m ≤ 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [crit, Nat.factorial]
  | succ m hm ih =>
    have h1 := crit_half m (by omega)
    have h2 := crit_pos m (by omega)
    have h3 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith

theorem beta_ge (m : ℕ) (hm : 1 ≤ m) : 1 / 3 ≤ ((m : ℝ) / (m + 1)) ^ m := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 1 / (m : ℝ) + 1 ≤ Real.exp (1 / (m : ℝ)) := Real.add_one_le_exp _
  have h2 : (1 / (m : ℝ) + 1) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m := by gcongr
  rw [← Real.exp_nat_mul] at h2
  have h3 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
  rw [h3] at h2
  have h4 := Real.exp_one_lt_d9
  have h5 : (m : ℝ) / (m + 1) = (1 / (m : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [h5, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem mix_big (m : ℕ) (hm : 2 ≤ m) (p τ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ¬ IsStrongJump {m} p) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hτ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) + p * (((m : ℝ) + 1) * ((1 - t) ^ m * t)) ≤
      (1 - τ) + p * (((m : ℝ) + 1) * ((1 - τ) ^ m * τ))) :
    ¬ IsStrongJump {1, m + 1} ((1 - τ) + p * (((m : ℝ) + 1) * ((1 - τ) ^ m * τ))) := by
  have t1 : Thick 1 1 := thick_of 1 1 le_rfl zero_le_one le_rfl (one_mem 1)
  have T := twoPart_add {(1, 0)} {(m, 1)} _ _ (by simp)
    (twoPart_single 1 0 1 1 zero_le_one le_rfl zero_le_one le_rfl t1 thick_zero)
    (twoPart_single m 1 p 1 hp0 hp1 zero_le_one le_rfl (thick_of m p (by omega) hp0 hp1 hp) t1)
  have e : ∀ t : ℝ, ((1 + 0).choose 1 : ℝ) * (1 * (1 - t) ^ 1 * (1 * t ^ 0)) +
      ((m + 1).choose m : ℝ) * (p * (1 - t) ^ m * (1 * t ^ 1)) =
        (1 - t) + p * (((m : ℝ) + 1) * ((1 - t) ^ m * t)) := by
    intro t
    rw [Nat.choose_succ_self_right]
    norm_num
    ring
  have h := twoPart_max {1, m + 1} _ _ T (by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp) (by fun_prop) τ h0 h1 (by
      intro t ht0 ht1
      rw [e, e]
      exact hτ t ht0 ht1)
  rwa [e] at h

theorem pair_one_big
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (k : ℕ) (hk : 5 ≤ k) :
    ∀ α : ℝ, 1 ≤ α → α ≤ 1 + 2 * crit k → ¬ IsStrongJump {1, k} α := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  have hm0 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have c0 := crit_pos m (by omega)
  have c1 := crit_small m hm
  have c2 := crit_le m (by omega)
  have hu := uniform_interval li_liu m (by omega)
  refine sweep {1, m + 1} (fun t => 1 - t) (fun t => ((m : ℝ) + 1) * ((1 - t) ^ m * t))
    (by fun_prop) (by fun_prop) (2 * crit m) 1 (by linarith) ?_ 1 _ (1 / ((m : ℝ) + 1))
    (by positivity) (by rw [div_le_one (by positivity)]; linarith) ?_ ?_
  · intro y hy0 hy1 τ h0 h1 hτ
    exact mix_big m (by omega) y τ (by linarith) hy1 (hu y hy0 hy1) h0 h1 hτ
  · intro t ht0 ht1
    have h1 : (1 - t) ^ m * t ≤ t := by
      have : (1 - t) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    have h2 : 0 ≤ (1 - t) ^ m * t := mul_nonneg (pow_nonneg (by linarith) _) ht0
    have h3 := mul_le_mul_of_nonneg_right c1 h2
    linarith
  · have h1 := beta_ge m (by omega)
    have h2 : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / (m + 1) := by
      field_simp
      ring
    rw [crit_succ m (by omega), h2]
    set β : ℝ := ((m : ℝ) / (m + 1)) ^ m
    have h3 : 1 * (((m : ℝ) + 1) * (β * (1 / ((m : ℝ) + 1)))) = β := by field_simp
    rw [h3, ← h2]
    have h4 : 2 * crit m ≤ 1 / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 1 / ((m : ℝ) + 1) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith

theorem pair_interval
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α) (r k : ℕ) (hr : 1 ≤ r) (hrk : r < k)
    (hk : 3 ≤ k) :
    ∀ α : ℝ, 1 ≤ α → α ≤ 2 → ¬ IsStrongJump {r, k} α := by
  intro α h1 h2
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hr1 : r = 1 := by omega
    subst hr1
    rcases le_total (1 + 2 * crit k) α with h | h
    · exact pair_one_top li_liu k hk α h h2
    · rcases Nat.lt_or_ge k 4 with hk4 | hk4
      · have hk3 : k = 3 := by omega
        subst hk3
        have := crit_le 3 le_rfl
        exact pair_one_three li_liu α h1 (by linarith)
      · rcases Nat.lt_or_ge k 5 with hk5 | hk5
        · have hk3 : k = 4 := by omega
          subst hk3
          exact pair_one_four li_liu α h1 h
        · exact pair_one_big li_liu k hk5 α h1 h
  · exact pair_large li_liu r k hr2 hrk α h1 h2

theorem extend_interval (P : Finset ℕ) (hP : 2 ≤ P.card)
    (h : ∀ α : ℝ, 1 ≤ α → α ≤ P.card → ¬ IsStrongJump P α) (Q : Finset ℕ) :
    ∀ α : ℝ, 1 ≤ α → α ≤ (P ∪ Q).card → ¬ IsStrongJump (P ∪ Q) α := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using h
  | insert s Q hs ih =>
    intro α h1 h2
    by_cases hsP : s ∈ P ∪ Q
    · have : P ∪ insert s Q = P ∪ Q := by
        rw [Finset.union_insert, Finset.insert_eq_self.2 hsP]
      rw [this] at h2 ⊢
      exact ih α h1 h2
    · rw [Finset.union_insert] at h2 ⊢
      rw [Finset.card_insert_of_notMem hsP] at h2
      push_cast at h2
      have hc : (2 : ℝ) ≤ ((P ∪ Q).card : ℝ) := by
        have : P.card ≤ (P ∪ Q).card := Finset.card_le_card Finset.subset_union_left
        exact_mod_cast hP.trans this
      rcases le_total α 2 with h3 | h3
      · have := add_mem (P ∪ Q) s hsP α 0 (ih α h1 (h3.trans hc)) (zero_mem _)
        simpa using this
      · have := add_mem (P ∪ Q) s hsP (α - 1) 1 (ih (α - 1) (by linarith) (by linarith))
          (one_mem _)
        simpa using this

theorem interval_mem
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α)
    (R : Finset ℕ) (k : ℕ) (hpos : ∀ r ∈ R, 1 ≤ r) (hcard : 2 ≤ R.card)
    (hk : 3 ≤ k) (hkR : k ∈ R) (hmax : ∀ r ∈ R, r ≤ k) :
    ∀ α : ℝ, 1 ≤ α → α ≤ R.card → ¬ IsStrongJump R α := by
  obtain ⟨r, hr, hrk⟩ := Finset.exists_mem_ne (by omega : 1 < R.card) k
  have hlt : r < k := lt_of_le_of_ne (hmax r hr) hrk
  have hsub : ({r, k} : Finset ℕ) ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr
    · exact hkR
  have hc2 : ({r, k} : Finset ℕ).card = 2 := Finset.card_pair hrk
  have := extend_interval {r, k} hc2.ge
    (by
      rw [hc2]
      push_cast
      exact pair_interval li_liu r k (hpos r hr) hlt hk) R
  rwa [Finset.union_eq_right.2 hsub] at this

theorem dense_of_box {n : ℕ} (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (G : Finset (Finset (Fin n)))
    (V : Fin r → Finset (Fin n)) (hV : ∀ i, (V i).card = t)
    (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hG : ∀ f : Fin r → Fin n, (∀ i, f i ∈ V i) → Finset.univ.image f ∈ G) :
    (Finset.univ.biUnion V).card = r * t ∧ crit r ≤ lubellOn G (Finset.univ.biUnion V) := by
  have hU : (Finset.univ.biUnion V).card = r * t := by
    rw [Finset.card_biUnion fun i _ j _ hij => hd hij]
    simp [hV]
  refine ⟨hU, ?_⟩
  have hinj : Set.InjOn (fun f : Fin r → Fin n => Finset.univ.image f)
      (Fintype.piFinset V : Set (Fin r → Fin n)) := by
    intro f hf g hg hfg
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hf hg
    funext i
    have h1 : f i ∈ Finset.univ.image g := by
      have : f i ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ i)
      dsimp only at hfg
      rwa [hfg] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
    by_cases hij : i = j
    · rw [hij] at hj ⊢
      exact hj.symm
    · exact absurd (hj ▸ hg j) (Finset.disjoint_left.1 (hd hij) (hf i))
  set H : Finset (Finset (Fin n)) := (Fintype.piFinset V).image fun f => Finset.univ.image f with hH
  have hHc : H.card = t ^ r := by
    rw [hH, Finset.card_image_of_injOn hinj, Fintype.card_piFinset]
    simp [hV]
  have hHG : H ⊆ G := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact hG f (Fintype.mem_piFinset.1 hf)
  have hHr : ∀ e ∈ H, e.card = r := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    by_contra h
    exact Finset.disjoint_left.1 (hd h) (hf i) (hij ▸ hf j)
  have hHU : H.filter (· ⊆ Finset.univ.biUnion V) = H := by
    apply Finset.filter_true_of_mem
    intro e he x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Fintype.mem_piFinset.1 hf i⟩
  refine le_trans ?_ (lubellOn_mono H G _ hHG)
  rw [lubellOn_uniform r H _ hHr, hHU, hHc, hU]
  have h1 := factorial_mul_choose_le (r * t) r
  have hp : (0 : ℝ) < ((r * t).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right r ht)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold crit
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
  push_cast at h1 ⊢
  rw [mul_pow] at h1
  linarith

theorem dense_or_uniform (R : Finset ℕ) (k : ℕ) (hpos : ∀ r ∈ R, 1 ≤ r) (hkR : k ∈ R)
    (hmax : ∀ r ∈ R, r ≤ k) (δ : ℝ) (hδ : 0 < δ) (t : ℕ) (ht : k ≤ t) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card ∈ R) →
      (∃ T : Finset (Fin n), T.card = t ∧ 2 * crit k ≤ lubellOn G T) ∨
      lubellOn G Finset.univ - δ ≤ lubellOn (G.filter (fun e => e.card = k)) Finset.univ := by
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.2 ⟨k, hkR⟩
  have hη : 0 < δ / R.card := by positivity
  choose N hN using fun r => Caja.box r t (δ / R.card) hη
  refine ⟨R.sup N, fun n hn G hG => ?_⟩
  by_cases h : ∃ r ∈ R, r ≠ k ∧
      δ / R.card * (n.choose r : ℝ) ≤ (G.filter (fun e => e.card = r)).card
  · left
    obtain ⟨r, hr, hrk, hle⟩ := h
    have hrk' : r < k := lt_of_le_of_ne (hmax r hr) hrk
    obtain ⟨V, hV, hd, hf⟩ := hN r n ((Finset.le_sup hr).trans hn) _
      (fun e he => (Finset.mem_filter.1 he).2) hle
    have hk1 := hpos r hr
    obtain ⟨h1, h2⟩ := dense_of_box r t hk1 (by omega) G V hV hd
      (fun f hf' => (Finset.mem_filter.1 (hf f hf')).1)
    obtain ⟨T, -, hT, h3⟩ := exists_dense_subset G t (fun e he => (hmax _ (hG e he)).trans ht)
      (Finset.univ.biUnion V) (by rw [h1]; exact Nat.le_mul_of_pos_left t hk1)
    exact ⟨T, hT, (crit_anti r k hk1 hrk').trans (h2.trans h3)⟩
  · right
    push Not at h
    rw [lubellOn_split R G Finset.univ hG, ← Finset.add_sum_erase R _ hkR]
    have h1 : ∑ r ∈ R.erase k, lubellOn (G.filter (fun e => e.card = r)) Finset.univ ≤
        ∑ _r ∈ R.erase k, δ / R.card := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hr1, hr2⟩ := Finset.mem_erase.1 hr
      have h2 := h r hr2 hr1
      rw [lubellOn_uniform r _ _ (fun e he => (Finset.mem_filter.1 he).2)]
      simp only [Finset.subset_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      rcases (Nat.cast_nonneg (α := ℝ) (n.choose r)).eq_or_lt with h3 | h3
      · rw [← h3, inv_zero, mul_zero]
        exact hη.le
      · rw [← div_eq_mul_inv, div_le_iff₀ h3]
        exact h2.le
    have h2 : ∑ _r ∈ R.erase k, δ / R.card ≤ δ := by
      calc ∑ _r ∈ R.erase k, δ / R.card ≤ ∑ _r ∈ R, δ / R.card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hη.le
        _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
    linarith

theorem sup_eq (R : Finset ℕ) (k : ℕ) (hkR : k ∈ R) (hmax : ∀ r ∈ R, r ≤ k) : R.sup id = k :=
  le_antisymm (Finset.sup_le fun r hr => hmax r hr) (Finset.le_sup (f := id) hkR)

theorem isJump_mono (R : Finset ℕ) (k : ℕ) (hkR : k ∈ R) (hmax : ∀ r ∈ R, r ≤ k) (α : ℝ)
    (h : IsJump R α) : IsJump {k} α := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun ε hε t ht => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h ε hε t (by rw [sup_eq R k hkR hmax]; simpa using ht)
  refine ⟨n₀, fun n hn G hG => hn₀ n hn G fun e he => ?_⟩
  rw [Finset.mem_singleton.1 (hG e he)]
  exact hkR

theorem isStrongJump_mono (R : Finset ℕ) (k : ℕ) (hkR : k ∈ R) (hmax : ∀ r ∈ R, r ≤ k) (α : ℝ)
    (h : IsStrongJump R α) : IsStrongJump {k} α := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun t ht => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h t (by rw [sup_eq R k hkR hmax]; simpa using ht)
  refine ⟨n₀, fun n hn G hG => hn₀ n hn G fun e he => ?_⟩
  rw [Finset.mem_singleton.1 (hG e he)]
  exact hkR

theorem isJump_lift (R : Finset ℕ) (k : ℕ) (hpos : ∀ r ∈ R, 1 ≤ r) (hkR : k ∈ R)
    (hmax : ∀ r ∈ R, r ≤ k) (α : ℝ) (hα : α < 2 * crit k) (h : IsJump {k} α) : IsJump R α := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨min c (2 * crit k - α), lt_min hc (by linarith), fun ε hε t ht => ?_⟩
  rw [sup_eq R k hkR hmax] at ht
  obtain ⟨n₀, hn₀⟩ := h (ε / 2) (by linarith) t (by simpa using ht)
  obtain ⟨n₁, hn₁⟩ := dense_or_uniform R k hpos hkR hmax (ε / 2) (by linarith) t ht
  refine ⟨max n₀ n₁, fun n hn G hG hle => ?_⟩
  rcases hn₁ n ((le_max_right _ _).trans hn) G hG with ⟨T, hT, h1⟩ | h1
  · exact ⟨T, hT, by linarith [min_le_right c (2 * crit k - α)]⟩
  · obtain ⟨T, hT, h2⟩ := hn₀ n ((le_max_left _ _).trans hn) (G.filter fun e => e.card = k)
      (fun e he => Finset.mem_singleton.2 (Finset.mem_filter.1 he).2) (by linarith)
    have h3 := lubellOn_mono _ G T (Finset.filter_subset (fun e => e.card = k) G)
    exact ⟨T, hT, by linarith [min_le_left c (2 * crit k - α)]⟩

theorem isStrongJump_lift (R : Finset ℕ) (k : ℕ) (hpos : ∀ r ∈ R, 1 ≤ r) (hkR : k ∈ R)
    (hmax : ∀ r ∈ R, r ≤ k) (α : ℝ) (hα : α < 2 * crit k) (h : IsStrongJump {k} α) :
    IsStrongJump R α := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨min (c / 2) (2 * crit k - α), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
  rw [sup_eq R k hkR hmax] at ht
  obtain ⟨n₀, hn₀⟩ := h t (by simpa using ht)
  obtain ⟨n₁, hn₁⟩ := dense_or_uniform R k hpos hkR hmax (c / 2) (by linarith) t ht
  have c1 := min_le_left (c / 2) (2 * crit k - α)
  have c2 := min_le_right (c / 2) (2 * crit k - α)
  refine ⟨max n₀ n₁, fun n hn G hG hle => ?_⟩
  rcases hn₁ n ((le_max_right _ _).trans hn) G hG with ⟨T, hT, h1⟩ | h1
  · exact ⟨T, hT, by linarith⟩
  · obtain ⟨T, hT, h2⟩ := hn₀ n ((le_max_left _ _).trans hn) (G.filter fun e => e.card = k)
      (fun e he => Finset.mem_singleton.2 (Finset.mem_filter.1 he).2) (by linarith)
    have h3 := lubellOn_mono _ G T (Finset.filter_subset (fun e => e.card = k) G)
    exact ⟨T, hT, by linarith⟩

theorem mixed_jumps
    (li_liu : ∀ α : ℝ, 4 / 9 ≤ α → α < 1 → ¬ IsJump {3} α)
    (R : Finset ℕ) (k : ℕ) (hpos : ∀ r ∈ R, 1 ≤ r) (hcard : 2 ≤ R.card)
    (hk : 3 ≤ k) (hkR : k ∈ R) (hmax : ∀ r ∈ R, r ≤ k) :
    (∀ α : ℝ, 0 ≤ α → α ≤ R.card →
      (¬ IsStrongJump R α ↔ ¬ IsStrongJump {k} α ∨ 1 ≤ α)) ∧
    (∀ α : ℝ, 1 ≤ α → α < R.card → ¬ IsJump R α) ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 →
      ((IsJump R α ↔ IsJump {k} α) ∧ (IsStrongJump R α ↔ IsStrongJump {k} α))) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ R.card →
      (IsWeakJump R α ↔ (α < 1 ∧ IsWeakJump {k} α) ∨ α = R.card)) := by
  have hN := interval_mem li_liu R k hpos hcard hk hkR hmax
  have hU := uniform_interval li_liu k hk
  have hcR : (2 : ℝ) ≤ R.card := by exact_mod_cast hcard
  have h2 : ∀ α : ℝ, 1 ≤ α → α < R.card → ¬ IsJump R α := fun α h1 hα =>
    not_isJump_of R α R.card hα (fun γ hγ hγ' => hN γ (by linarith) hγ')
  have h3 : ∀ α : ℝ, 0 ≤ α → α < 1 →
      ((IsJump R α ↔ IsJump {k} α) ∧ (IsStrongJump R α ↔ IsStrongJump {k} α)) := by
    intro α h0 h1
    rcases lt_or_ge α (2 * crit k) with hα | hα
    · exact ⟨⟨isJump_mono R k hkR hmax α, isJump_lift R k hpos hkR hmax α hα⟩,
        ⟨isStrongJump_mono R k hkR hmax α, isStrongJump_lift R k hpos hkR hmax α hα⟩⟩
    · have hj : ¬ IsJump {k} α :=
        not_isJump_of {k} α 1 h1 (fun γ hγ hγ' => hU γ (by linarith) hγ')
      have hs : ¬ IsStrongJump {k} α := hU α hα h1.le
      exact ⟨⟨isJump_mono R k hkR hmax α, fun h => absurd h hj⟩,
        ⟨isStrongJump_mono R k hkR hmax α, fun h => absurd h hs⟩⟩
  refine ⟨?_, h2, h3, ?_⟩
  · intro α h0 hα
    rcases lt_or_ge α 1 with h1 | h1
    · rw [(h3 α h0 h1).2]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.2 h1)⟩
    · exact ⟨fun _ => Or.inr h1, fun _ => hN α h1 hα⟩
  · intro α h0 hα
    rcases lt_or_ge α 1 with h1 | h1
    · have hne : α ≠ R.card := by
        intro h
        linarith
      unfold IsWeakJump
      rw [(h3 α h0 h1).1, (h3 α h0 h1).2]
      exact ⟨fun h => Or.inl ⟨h1, h⟩, fun h => (h.resolve_right hne).2⟩
    · rcases lt_or_eq_of_le hα with h4 | h4
      · exact ⟨fun h => absurd h.1 (h2 α h1 h4), fun h => by
          rcases h with h | h
          · exact absurd h.1 (not_lt.2 h1)
          · exact absurd h (ne_of_lt h4)⟩
      · refine ⟨fun _ => Or.inr h4, fun _ => ?_⟩
        rw [h4]
        exact ⟨card_isJump R, hN _ (by linarith) le_rfl⟩

end Erdos837.MixedJumps
