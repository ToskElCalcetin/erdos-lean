import Mathlib

open Finset

universe u

namespace Erdos165.CliqueFreeAverage

open Classical in
noncomputable def indepSets {V : Type u} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun I => G.IsIndepSet (I : Set V)

noncomputable def meanSize {V : Type u} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (∑ I ∈ indepSets G, lam ^ #I * (#I : ℝ)) / ∑ I ∈ indepSets G, lam ^ #I

section

open Classical

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

noncomputable def avail (I : Finset V) : Finset V :=
  univ.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u

noncomputable def nb (I : Finset V) (v : V) : Finset V :=
  (avail G I).filter fun u => G.Adj v u

noncomputable def indepIn (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun T => G.IsIndepSet (T : Set V)

noncomputable def localSum (S : Finset V) (x : ℝ) : ℝ := ∑ T ∈ indepIn G S, x ^ #T

noncomputable def freeSets (v : V) : Finset (Finset V) :=
  (indepSets G).filter fun I => v ∈ avail G I

variable {G}

lemma mem_indepSets {I : Finset V} : I ∈ indepSets G ↔ G.IsIndepSet (I : Set V) := by
  simp [indepSets]

lemma mem_avail {I : Finset V} {v : V} :
    v ∈ avail G I ↔ v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u := by
  simp [avail]

lemma mem_nb {I : Finset V} {v u : V} :
    u ∈ nb G I v ↔ (u ∉ I ∧ ∀ w ∈ I, ¬ G.Adj u w) ∧ G.Adj v u := by
  simp [nb, mem_avail]

lemma mem_indepIn {S T : Finset V} : T ∈ indepIn G S ↔ T ⊆ S ∧ G.IsIndepSet (T : Set V) := by
  simp [indepIn]

lemma mem_freeSets {I : Finset V} {v : V} :
    I ∈ freeSets G v ↔ G.IsIndepSet (I : Set V) ∧ v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u := by
  simp [freeSets, mem_indepSets, mem_avail]

lemma indep_mono {S T : Finset V} (h : T ⊆ S) (hS : G.IsIndepSet (S : Set V)) :
    G.IsIndepSet (T : Set V) :=
  Set.Pairwise.mono (Finset.coe_subset.2 h) hS

lemma indep_insert {S : Finset V} {v : V} (hS : G.IsIndepSet (S : Set V))
    (h : ∀ u ∈ S, ¬ G.Adj v u) : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact h b hb
  · exact fun h' => h a ha h'.symm
  · exact hS ha hb hab

lemma insert_sum (x : ℝ) (v : V) :
    ∑ I ∈ freeSets G v, x ^ #I * x = ∑ I ∈ (indepSets G).filter (fun I => v ∈ I), x ^ #I := by
  refine Finset.sum_nbij' (fun I => insert v I) (fun I => I.erase v) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨h1, h2, h3⟩ := mem_freeSets.1 hI
    exact mem_filter.2 ⟨mem_indepSets.2 (indep_insert h1 h3), mem_insert_self _ _⟩
  · intro I hI
    obtain ⟨h1, h2⟩ := mem_filter.1 hI
    have h1 := mem_indepSets.1 h1
    refine mem_freeSets.2 ⟨indep_mono (erase_subset _ _) h1, notMem_erase _ _, ?_⟩
    intro u hu
    obtain ⟨hu1, hu2⟩ := mem_erase.1 hu
    exact h1 (mem_coe.2 h2) (mem_coe.2 hu2) (Ne.symm hu1)
  · intro I hI
    exact erase_insert (mem_freeSets.1 hI).2.1
  · intro I hI
    exact insert_erase (mem_filter.1 hI).2
  · intro I hI
    rw [card_insert_of_notMem (mem_freeSets.1 hI).2.1, pow_succ]

lemma avoid_sum (x : ℝ) (v : V) :
    ∑ I ∈ freeSets G v, x ^ #I * localSum G (nb G I v) x =
      ∑ I ∈ (indepSets G).filter (fun I => v ∉ I), x ^ #I := by
  unfold localSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2)
    (fun J => ⟨J.filter fun u => ¬ G.Adj v u, J.filter fun u => G.Adj v u⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, S⟩ h
    obtain ⟨hI, hS⟩ := mem_sigma.1 h
    obtain ⟨h1, h2, h3⟩ := mem_freeSets.1 hI
    obtain ⟨h4, h5⟩ := mem_indepIn.1 hS
    refine mem_filter.2 ⟨mem_indepSets.2 ?_, ?_⟩
    · intro a ha b hb hab
      simp only [coe_union, Set.mem_union, mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact h1 ha hb hab
      · exact fun h' => (mem_nb.1 (h4 hb)).1.2 a ha h'.symm
      · exact (mem_nb.1 (h4 ha)).1.2 b hb
      · exact h5 ha hb hab
    · intro hv
      rcases mem_union.1 hv with hv | hv
      · exact h2 hv
      · exact G.irrefl (mem_nb.1 (h4 hv)).2
  · intro J hJ
    obtain ⟨h1, h2⟩ := mem_filter.1 hJ
    have h1 := mem_indepSets.1 h1
    refine mem_sigma.2 ⟨mem_freeSets.2 ⟨indep_mono (filter_subset _ _) h1, ?_, ?_⟩,
      mem_indepIn.2 ⟨?_, indep_mono (filter_subset _ _) h1⟩⟩
    · exact fun h => h2 (mem_filter.1 h).1
    · exact fun u hu => (mem_filter.1 hu).2
    · intro u hu
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      refine mem_nb.2 ⟨⟨fun h => (mem_filter.1 h).2 hu2, ?_⟩, hu2⟩
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      exact h1 (mem_coe.2 hu1) (mem_coe.2 hw1) (fun h => hw2 (h ▸ hu2))
  · rintro ⟨I, S⟩ h
    obtain ⟨hI, hS⟩ := mem_sigma.1 h
    obtain ⟨h1, h2, h3⟩ := mem_freeSets.1 hI
    obtain ⟨h4, h5⟩ := mem_indepIn.1 hS
    have e1 : (I ∪ S).filter (fun u => ¬ G.Adj v u) = I := by
      ext u
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hu | hu, hn⟩
        · exact hu
        · exact absurd (mem_nb.1 (h4 hu)).2 hn
      · exact fun hu => ⟨Or.inl hu, h3 u hu⟩
    have e2 : (I ∪ S).filter (fun u => G.Adj v u) = S := by
      ext u
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hu | hu, hn⟩
        · exact absurd hn (h3 u hu)
        · exact hu
      · exact fun hu => ⟨Or.inr hu, (mem_nb.1 (h4 hu)).2⟩
    simp only [e1, e2]
  · intro J hJ
    ext u
    simp only [mem_union, mem_filter]
    tauto
  · rintro ⟨I, S⟩ h
    obtain ⟨hI, hS⟩ := mem_sigma.1 h
    obtain ⟨h4, h5⟩ := mem_indepIn.1 hS
    have hd : Disjoint I S :=
      Finset.disjoint_left.2 fun u hu hu' => (mem_nb.1 (h4 hu')).1.1 hu
    simp only
    rw [card_union_of_disjoint hd, pow_add]

lemma caro_wei (S : Finset V) : ∃ T ⊆ S, G.IsIndepSet (T : Set V) ∧
    ∑ v ∈ S, (1 : ℝ) / ((#(S.filter fun u => G.Adj v u) : ℝ) + 1) ≤ #T := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, Subset.refl _, by simp, by simp⟩
    obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun v => #(S.filter fun u => G.Adj v u)) hS
    set S' := S.filter fun u => ¬ (u = v ∨ G.Adj v u) with hS'
    have hsub : S' ⊂ S := by
      refine (Finset.ssubset_iff_of_subset (filter_subset _ _)).2 ⟨v, hv, ?_⟩
      simp [hS']
    obtain ⟨T, hT, hTi, hTs⟩ := ih S' hsub
    have hvT : v ∉ T := fun h => by
      have := hT h
      simp [hS'] at this
    refine ⟨insert v T, ?_, indep_insert hTi ?_, ?_⟩
    · exact insert_subset hv (hT.trans (filter_subset _ _))
    · intro u hu h
      have := (mem_filter.1 (hT hu)).2
      exact this (Or.inr h)
    · rw [card_insert_of_notMem hvT, ← sum_filter_add_sum_filter_not S (fun u => u = v ∨ G.Adj v u)]
      have hA : S.filter (fun u => u = v ∨ G.Adj v u) = insert v (S.filter fun u => G.Adj v u) := by
        ext u
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h2⟩
        · rintro (h | h)
          · exact ⟨h ▸ hv, Or.inl h⟩
          · exact ⟨h.1, Or.inr h.2⟩
      have hcard : #(insert v (S.filter fun u => G.Adj v u)) = #(S.filter fun u => G.Adj v u) + 1 :=
        card_insert_of_notMem (by simp)
      have h1 : ∑ w ∈ S.filter (fun u => u = v ∨ G.Adj v u),
          (1 : ℝ) / ((#(S.filter fun u => G.Adj w u) : ℝ) + 1) ≤ 1 := by
        have hpos : (0 : ℝ) < (#(S.filter fun u => G.Adj v u) : ℝ) + 1 := by positivity
        calc _ ≤ ∑ w ∈ S.filter (fun u => u = v ∨ G.Adj v u),
              (1 : ℝ) / ((#(S.filter fun u => G.Adj v u) : ℝ) + 1) := by
              refine sum_le_sum fun w hw => ?_
              refine one_div_le_one_div_of_le hpos ?_
              have := hmin w (mem_filter.1 hw).1
              have : (#(S.filter fun u => G.Adj v u) : ℝ) ≤ #(S.filter fun u => G.Adj w u) := by
                exact_mod_cast this
              linarith
          _ = 1 := by
              rw [hA, sum_const, hcard, nsmul_eq_mul]
              push_cast
              field_simp
      have h2 : ∑ w ∈ S.filter (fun u => ¬ (u = v ∨ G.Adj v u)),
          (1 : ℝ) / ((#(S.filter fun u => G.Adj w u) : ℝ) + 1) ≤ #T := by
        refine le_trans (sum_le_sum fun w _ => ?_) hTs
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : #(S'.filter fun u => G.Adj w u) ≤ #(S.filter fun u => G.Adj w u) :=
          card_le_card (filter_subset_filter _ (filter_subset _ _))
        have : (#(S'.filter fun u => G.Adj w u) : ℝ) ≤ #(S.filter fun u => G.Adj w u) := by
          exact_mod_cast this
        linarith
      push_cast
      linarith

lemma extend_bound {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (#I : ℝ) + ∑ v ∈ avail G I, (1 : ℝ) / ((#(nb G I v) : ℝ) + 1) ≤ G.indepNum := by
  obtain ⟨T, hT, hTi, hTs⟩ := caro_wei (G := G) (avail G I)
  have hd : Disjoint I T :=
    Finset.disjoint_left.2 fun u hu hu' => (mem_avail.1 (hT hu')).1 hu
  have hu : G.IsIndepSet ((I ∪ T : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [coe_union, Set.mem_union, mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hI ha hb hab
    · exact fun h' => (mem_avail.1 (hT hb)).2 a ha h'.symm
    · exact (mem_avail.1 (hT ha)).2 b hb
    · exact hTi ha hb hab
  have h1 := hu.card_le_indepNum
  rw [card_union_of_disjoint hd] at h1
  have h2 : (#I : ℝ) + #T ≤ G.indepNum := by exact_mod_cast h1
  have h3 : ∑ v ∈ avail G I, (1 : ℝ) / ((#(nb G I v) : ℝ) + 1) ≤ #T := hTs
  linarith

variable (G)

noncomputable def total (x : ℝ) : ℝ := ∑ I ∈ indepSets G, x ^ #I

noncomputable def weighted (x : ℝ) : ℝ := ∑ I ∈ indepSets G, x ^ #I * (#I : ℝ)

variable {G}

lemma total_pos {x : ℝ} (hx : 0 < x) : 0 < total G x := by
  refine sum_pos (fun I _ => pow_pos hx _) ⟨∅, mem_indepSets.2 (by simp)⟩

lemma weighted_pos [Nonempty V] {x : ℝ} (hx : 0 < x) : 0 < weighted G x := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine sum_pos' (fun I _ => by positivity) ⟨{v}, mem_indepSets.2 (by simp), ?_⟩
  simp [hx]

lemma sum_mem (x : ℝ) :
    ∑ v : V, ∑ I ∈ (indepSets G).filter (fun I => v ∈ I), x ^ #I = weighted G x := by
  have h : ∀ v : V, ∑ I ∈ (indepSets G).filter (fun I => v ∈ I), x ^ #I =
      ∑ I ∈ indepSets G, if v ∈ I then x ^ #I else 0 := fun v => sum_filter _ _
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp

lemma sum_free (x : ℝ) : (∑ v : V, ∑ I ∈ freeSets G v, x ^ #I) * x = weighted G x := by
  rw [← sum_mem, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [← insert_sum, sum_mul]

lemma sum_part (x : ℝ) : ∑ v : V, ∑ I ∈ freeSets G v, x ^ #I * localSum G (nb G I v) x =
    (Fintype.card V : ℝ) * total G x - weighted G x := by
  have h : ∀ v : V, ∑ I ∈ freeSets G v, x ^ #I * localSum G (nb G I v) x =
      total G x - ∑ I ∈ (indepSets G).filter (fun I => v ∈ I), x ^ #I := by
    intro v
    rw [avoid_sum, total, ← sum_filter_add_sum_filter_not (indepSets G) (fun I => v ∈ I)]
    ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_mem]
  simp

lemma base_bound {x : ℝ} (hx : 0 < x) :
    weighted G x + ∑ v : V, ∑ I ∈ freeSets G v, x ^ #I * ((1 : ℝ) / ((#(nb G I v) : ℝ) + 1)) ≤
      G.indepNum * total G x := by
  have h1 : ∑ v : V, ∑ I ∈ freeSets G v, x ^ #I * ((1 : ℝ) / ((#(nb G I v) : ℝ) + 1)) =
      ∑ I ∈ indepSets G, ∑ v ∈ avail G I, x ^ #I * ((1 : ℝ) / ((#(nb G I v) : ℝ) + 1)) := by
    refine Finset.sum_comm' fun v I => ?_
    simp [freeSets, and_comm]
  rw [h1, weighted, total, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun I hI => ?_
  rw [← mul_sum, ← mul_add, mul_comm (G.indepNum : ℝ)]
  exact mul_le_mul_of_nonneg_left (extend_bound (mem_indepSets.1 hI)) (pow_nonneg hx.le _)

lemma nb_clique {r : ℕ} (hG : G.CliqueFree r) {I K : Finset V} {v : V} (hK : K ⊆ nb G I v)
    (hc : G.IsClique (K : Set V)) : #K + 1 < r := by
  by_contra hlt
  have hv : v ∉ K := fun h => G.irrefl (mem_nb.1 (hK h)).2
  have hc' : G.IsClique ((insert v K : Finset V) : Set V) := by
    rw [coe_insert]
    exact hc.insert fun u hu _ => (mem_nb.1 (hK (mem_coe.1 hu))).2
  have hn : G.IsNClique (#K + 1) (insert v K) := ⟨hc', card_insert_of_notMem hv⟩
  exact (hG.mono (not_lt.1 hlt)) _ hn

lemma two_mul_card (S : Finset V) : ∃ K ⊆ S, G.IsClique (K : Set V) ∧
    2 * #S + 1 ≤ #(indepIn G S) + #K := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, Subset.refl _, by simp, ?_⟩
    have : 0 < #(indepIn G (∅ : Finset V)) :=
      card_pos.2 ⟨∅, mem_indepIn.2 ⟨Subset.refl _, by simp⟩⟩
    rw [card_empty]
    omega
  | insert v S hv ih =>
    obtain ⟨K, hK, hKc, hKs⟩ := ih
    rw [card_insert_of_notMem hv]
    have hmono : indepIn G S ⊆ indepIn G (insert v S) := fun T hT =>
      mem_indepIn.2 ⟨(mem_indepIn.1 hT).1.trans (subset_insert _ _), (mem_indepIn.1 hT).2⟩
    have hnot : ∀ T, v ∈ T → T ∉ indepIn G S := fun T hT h => hv ((mem_indepIn.1 h).1 hT)
    have hs : ({v} : Finset V) ∈ indepIn G (insert v S) :=
      mem_indepIn.2 ⟨by simp, by simp⟩
    by_cases hall : ∀ u ∈ K, G.Adj v u
    · refine ⟨insert v K, insert_subset_insert _ hK, ?_, ?_⟩
      · rw [coe_insert]
        exact hKc.insert fun u hu _ => hall u (mem_coe.1 hu)
      · rw [card_insert_of_notMem fun h => hv (hK h)]
        have : #(insert {v} (indepIn G S)) ≤ #(indepIn G (insert v S)) :=
          card_le_card (insert_subset hs hmono)
        rw [card_insert_of_notMem (hnot _ (mem_singleton_self v))] at this
        omega
    · push Not at hall
      obtain ⟨u, hu, huv⟩ := hall
      have huS := hK hu
      have hne : v ≠ u := fun h => hv (h ▸ huS)
      refine ⟨K, hK.trans (subset_insert _ _), hKc, ?_⟩
      have hp : ({v, u} : Finset V) ∈ indepIn G (insert v S) := by
        refine mem_indepIn.2 ⟨?_, indep_insert (by simp) (by simpa using huv)⟩
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact mem_insert_self _ _
        · rw [mem_singleton.1 hw]
          exact mem_insert_of_mem huS
      have hvu : ({v} : Finset V) ≠ {v, u} := by
        intro h
        have : u ∈ ({v} : Finset V) := h ▸ (by simp)
        exact hne (mem_singleton.1 this).symm
      have : #(insert {v} (insert {v, u} (indepIn G S))) ≤ #(indepIn G (insert v S)) :=
        card_le_card (insert_subset hs (insert_subset hp hmono))
      rw [card_insert_of_notMem, card_insert_of_notMem (hnot _ (by simp))] at this
      · omega
      · rw [mem_insert]
        rintro (h | h)
        · exact hvu h
        · exact hnot _ (mem_singleton_self v) h

lemma part_one (S : Finset V) : localSum G S 1 = #(indepIn G S) := by
  simp [localSum]

lemma linear_local {r : ℕ} (hG : G.CliqueFree r) (I : Finset V) (v : V) :
    2 * ((#(nb G I v) : ℝ) + 1) ≤ localSum G (nb G I v) 1 + (r - 1) := by
  obtain ⟨K, hK, hKc, hKs⟩ := two_mul_card (G := G) (nb G I v)
  have h1 := nb_clique hG hK hKc
  rw [part_one]
  have h2 : (2 : ℝ) * #(nb G I v) + 1 ≤ #(indepIn G (nb G I v)) + #K := by exact_mod_cast hKs
  have h3 : (#K : ℝ) + 2 ≤ r := by exact_mod_cast h1
  linarith

lemma weighted_le (x : ℝ) (hx : 0 < x) : weighted G x ≤ (Fintype.card V : ℝ) * total G x := by
  have := sum_part (G := G) x
  have h : 0 ≤ ∑ v : V, ∑ I ∈ freeSets G v, x ^ #I * localSum G (nb G I v) x := by
    refine sum_nonneg fun v _ => sum_nonneg fun I _ => mul_nonneg (pow_nonneg hx.le _) ?_
    exact sum_nonneg fun T _ => pow_nonneg hx.le _
  linarith

lemma mean_eq (x : ℝ) : meanSize G x = weighted G x / total G x := rfl

lemma quadratic {r : ℕ} (hG : G.CliqueFree r) (t : ℝ) :
    weighted G 1 + (2 * t * weighted G 1 - t ^ 2 / 2 * ((Fintype.card V : ℝ) * total G 1 - weighted G 1 + (r - 1) * weighted G 1)) ≤
      G.indepNum * total G 1 := by
  refine le_trans ?_ (base_bound one_pos)
  have h1 := sum_free (G := G) 1
  have h2 := sum_part (G := G) 1
  have h3 : ∑ v : V, ∑ I ∈ freeSets G v, (1 : ℝ) ^ #I * (2 * t - t ^ 2 / 2 *
      (localSum G (nb G I v) 1 + (r - 1))) ≤
      ∑ v : V, ∑ I ∈ freeSets G v, (1 : ℝ) ^ #I * ((1 : ℝ) / ((#(nb G I v) : ℝ) + 1)) := by
    refine sum_le_sum fun v _ => sum_le_sum fun I _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hl := linear_local hG I v
    have hpos : (0 : ℝ) < (#(nb G I v) : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg (t * ((#(nb G I v) : ℝ) + 1) - 1),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ t ^ 2 / 2 * ((#(nb G I v) : ℝ) + 1))]
  have h4 : ∑ v : V, ∑ I ∈ freeSets G v, (1 : ℝ) ^ #I * (2 * t - t ^ 2 / 2 *
      (localSum G (nb G I v) 1 + (r - 1))) =
      (2 * t - t ^ 2 / 2 * (r - 1)) * (∑ v : V, ∑ I ∈ freeSets G v, (1 : ℝ) ^ #I) -
        t ^ 2 / 2 * ∑ v : V, ∑ I ∈ freeSets G v, (1 : ℝ) ^ #I * localSum G (nb G I v) 1 := by
    simp_rw [mul_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    ring
  rw [mul_one] at h1
  rw [h4, h1, h2] at h3
  linarith

lemma mean_pos [Nonempty V] {x : ℝ} (hx : 0 < x) : 0 < meanSize G x :=
  div_pos (weighted_pos hx) (total_pos hx)

lemma mean_le {x : ℝ} (hx : 0 < x) : meanSize G x ≤ Fintype.card V := by
  rw [mean_eq, div_le_iff₀ (total_pos hx)]
  exact weighted_le x hx

theorem first_bound [Nonempty V] {r : ℕ} (hr : 2 ≤ r) (hG : G.CliqueFree r) :
    meanSize G 1 + 2 * meanSize G 1 ^ 2 / (Fintype.card V + (r - 2) * meanSize G 1) ≤
      G.indepNum := by
  have hZ := total_pos (G := G) one_pos
  have hm := mean_pos (G := G) one_pos
  have hM : weighted G 1 = meanSize G 1 * total G 1 := by
    rw [mean_eq, div_mul_cancel₀ _ hZ.ne']
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set m := meanSize G 1
  set n := (Fintype.card V : ℝ)
  have hD : 0 < n + (r - 2) * m := by
    have : 0 ≤ (r - 2) * m := mul_nonneg (by linarith) hm.le
    linarith
  have h := quadratic hG (2 * m / (n + (r - 2) * m))
  rw [hM] at h
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) hZ
  change _ = m * total G 1 + (2 * (2 * m / (n + (r - 2) * m)) * (m * total G 1) -
    (2 * m / (n + (r - 2) * m)) ^ 2 / 2 * (n * total G 1 - m * total G 1 + (r - 1) * (m * total G 1)))
  field_simp
  ring

lemma conjecture_range [Nonempty V] {r : ℕ} (hr : 2 ≤ r) (hG : G.CliqueFree r)
    (h : ((r : ℝ) + 1) / (r * (r + 2)) * Fintype.card V ≤ G.indepNum) :
    (1 + 1 / (r : ℝ)) * meanSize G 1 ≤ G.indepNum := by
  have h1 := first_bound hr hG
  have hm := mean_pos (G := G) one_pos
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set m := meanSize G 1
  set n := (Fintype.card V : ℝ)
  have hr0 : (0 : ℝ) < r := by linarith
  have hD : 0 < n + (r - 2) * m := by
    have : 0 ≤ (r - 2) * m := mul_nonneg (by linarith) hm.le
    linarith
  rcases le_total n ((r + 2) * m) with hc | hc
  · refine le_trans ?_ h1
    have : 1 / (r : ℝ) * m ≤ 2 * m ^ 2 / (n + (r - 2) * m) := by
      rw [le_div_iff₀ hD, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left hc hm.le]
    linarith
  · refine le_trans ?_ h
    have e : (1 + 1 / (r : ℝ)) * m = (r + 1) / (r * (r + 2)) * ((r + 2) * m) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hc (by positivity)

lemma private_clique {S : Finset V} (hS : G.IsMaximumIndepSet S) {s : V} (hs : s ∈ S) :
    G.IsClique ((insert s ((univ.filter fun v => v ∉ S ∧ ∀ u ∈ S, G.Adj v u ↔ u = s)) :
      Finset V) : Set V) := by
  have hadj : ∀ v ∈ univ.filter (fun v => v ∉ S ∧ ∀ u ∈ S, G.Adj v u ↔ u = s), G.Adj s v :=
    fun v hv => (((mem_filter.1 hv).2.2 s hs).2 rfl).symm
  rw [coe_insert]
  refine SimpleGraph.IsClique.insert ?_ fun u hu _ => hadj u (mem_coe.1 hu)
  intro x hx y hy hxy
  by_contra hna
  obtain ⟨hx1, hx2⟩ := (mem_filter.1 (mem_coe.1 hx)).2
  obtain ⟨hy1, hy2⟩ := (mem_filter.1 (mem_coe.1 hy)).2
  have hi : G.IsIndepSet ((insert x (insert y (S.erase s)) : Finset V) : Set V) := by
    refine indep_insert (indep_insert (indep_mono (erase_subset _ _) hS.isIndepSet) ?_) ?_
    · intro u hu h
      exact (mem_erase.1 hu).1 ((hy2 u (mem_erase.1 hu).2).1 h)
    · intro u hu h
      rcases mem_insert.1 hu with rfl | hu
      · exact hna h
      · exact (mem_erase.1 hu).1 ((hx2 u (mem_erase.1 hu).2).1 h)
  have hc := hS.maximum _ hi
  rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hs] at hc
  · have : 0 < #S := card_pos.2 ⟨s, hs⟩
    omega
  · exact fun h => hy1 (mem_erase.1 h).2
  · rw [mem_insert]
    rintro (h | h)
    · exact hxy h
    · exact hx1 (mem_erase.1 h).2

theorem fajtlowicz {r D : ℕ} (hG : G.CliqueFree r)
    (hD : ∀ v, (G.neighborSet v).ncard ≤ D) : 2 * Fintype.card V ≤ G.indepNum * (D + r) := by
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  have hSc := G.maximumIndepSet_card_eq_indepNum S hS
  have h1 : ∀ s ∈ S, #(Sᶜ.filter fun v => G.Adj v s) +
      #(Sᶜ.filter fun v => ∀ u ∈ S, G.Adj v u ↔ u = s) + 2 ≤ D + r := by
    intro s hs
    have ha : #(Sᶜ.filter fun v => G.Adj v s) ≤ D := by
      refine le_trans ?_ (hD s)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro v hv
      exact (mem_filter.1 (mem_coe.1 hv)).2.symm
    have hb := private_clique hS hs
    have he : (Sᶜ.filter fun v => ∀ u ∈ S, G.Adj v u ↔ u = s) =
        univ.filter fun v => v ∉ S ∧ ∀ u ∈ S, G.Adj v u ↔ u = s := by
      ext v
      simp
    rw [he]
    have hn : #(insert s (univ.filter fun v => v ∉ S ∧ ∀ u ∈ S, G.Adj v u ↔ u = s)) < r := by
      by_contra hlt
      exact (hG.mono (not_lt.1 hlt)) _ ⟨hb, rfl⟩
    rw [card_insert_of_notMem (by simp [hs])] at hn
    omega
  have h2 : ∀ v ∈ Sᶜ, 2 ≤ #(S.filter fun s => G.Adj v s) +
      #(S.filter fun s => ∀ u ∈ S, G.Adj v u ↔ u = s) := by
    intro v hv
    have hv' : v ∉ S := mem_compl.1 hv
    have hne : ∃ s ∈ S, G.Adj v s := by
      by_contra hno
      push Not at hno
      have := hS.maximum _ (indep_insert hS.isIndepSet hno)
      rw [card_insert_of_notMem hv'] at this
      omega
    obtain ⟨s, hs, hvs⟩ := hne
    by_cases h : ∀ u ∈ S, G.Adj v u ↔ u = s
    · have a1 : 0 < #(S.filter fun s => G.Adj v s) := card_pos.2 ⟨s, mem_filter.2 ⟨hs, hvs⟩⟩
      have a2 : 0 < #(S.filter fun s => ∀ u ∈ S, G.Adj v u ↔ u = s) :=
        card_pos.2 ⟨s, mem_filter.2 ⟨hs, h⟩⟩
      omega
    · push Not at h
      obtain ⟨u, hu, hc⟩ := h
      have : G.Adj v u ∧ u ≠ s := by
        rcases hc with hc | hc
        · exact hc
        · exact absurd (hc.2 ▸ hvs) hc.1
      have a1 : 1 < #(S.filter fun s => G.Adj v s) :=
        one_lt_card.2 ⟨u, mem_filter.2 ⟨hu, this.1⟩, s, mem_filter.2 ⟨hs, hvs⟩, this.2⟩
      omega
  have h3 : ∑ v ∈ Sᶜ, #(S.filter fun s => G.Adj v s) = ∑ s ∈ S, #(Sᶜ.filter fun v => G.Adj v s) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v s => G.Adj v s)
  have h4 : ∑ v ∈ Sᶜ, #(S.filter fun s => ∀ u ∈ S, G.Adj v u ↔ u = s) =
      ∑ s ∈ S, #(Sᶜ.filter fun v => ∀ u ∈ S, G.Adj v u ↔ u = s) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v s => ∀ u ∈ S, G.Adj v u ↔ u = s)
  have h5 : #Sᶜ * 2 ≤ ∑ v ∈ Sᶜ, (#(S.filter fun s => G.Adj v s) +
      #(S.filter fun s => ∀ u ∈ S, G.Adj v u ↔ u = s)) := card_nsmul_le_sum _ _ _ h2
  have h6 : ∑ s ∈ S, (#(Sᶜ.filter fun v => G.Adj v s) +
      #(Sᶜ.filter fun v => ∀ u ∈ S, G.Adj v u ↔ u = s) + 2) ≤ #S * (D + r) :=
    sum_le_card_nsmul _ _ _ h1
  rw [sum_add_distrib, h3, h4, ← sum_add_distrib] at h5
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h6
  have h7 := card_add_card_compl S
  rw [← hSc]
  omega

lemma degree_range [Nonempty V] {r : ℕ} (hr : 2 ≤ r) (hG : G.CliqueFree r)
    (hD : ∀ v, (G.neighborSet v).ncard ≤ r + 1) :
    (1 + 1 / (r : ℝ)) * meanSize G 1 ≤ G.indepNum := by
  refine conjecture_range hr hG ?_
  have h := fajtlowicz hG hD
  have h' : (2 : ℝ) * Fintype.card V ≤ G.indepNum * (2 * r + 1) := by
    have : ((2 * Fintype.card V : ℕ) : ℝ) ≤ ((G.indepNum * (r + 1 + r) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    linarith
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have ha : (0 : ℝ) ≤ G.indepNum := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha hr0.le, mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ r + 1)]

lemma erdos_szekeres (s : ℕ) : ∀ (b : ℕ) (S : Finset V),
    (∀ K ⊆ S, G.IsClique (K : Set V) → #K ≤ s) →
    (∀ T ⊆ S, G.IsIndepSet (T : Set V) → #T ≤ b) → #S + 1 ≤ (s + b).choose s := by
  induction s with
  | zero =>
    intro b S hK _
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · have := hK {v} (singleton_subset_iff.2 hv) (by simp)
      simp at this
  | succ s ihs =>
    intro b
    induction b with
    | zero =>
      intro S _ hT
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · have := hT {v} (singleton_subset_iff.2 hv) (by simp)
        simp at this
    | succ b ihb =>
      intro S hK hT
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · have : 0 < (s + 1 + (b + 1)).choose (s + 1) := Nat.choose_pos (by omega)
        rw [card_empty]; omega
      · have h1 := ihs (b + 1) (S.filter fun u => G.Adj v u) (by
          intro K hKS hc
          have hvK : v ∉ K := fun h => G.irrefl (mem_filter.1 (hKS h)).2
          have := hK (insert v K) (insert_subset hv (hKS.trans (filter_subset _ _))) (by
            rw [coe_insert]
            exact hc.insert fun u hu _ => (mem_filter.1 (hKS (mem_coe.1 hu))).2)
          rw [card_insert_of_notMem hvK] at this
          omega) (fun T hTS hi => hT T (hTS.trans (filter_subset _ _)) hi)
        have h2 := ihb (S.filter fun u => u ≠ v ∧ ¬ G.Adj v u)
          (fun K hKS hc => hK K (hKS.trans (filter_subset _ _)) hc) (by
          intro T hTS hi
          have hvT : v ∉ T := fun h => (mem_filter.1 (hTS h)).2.1 rfl
          have := hT (insert v T) (insert_subset hv (hTS.trans (filter_subset _ _)))
            (indep_insert hi fun u hu => (mem_filter.1 (hTS hu)).2.2)
          rw [card_insert_of_notMem hvT] at this
          omega)
        have h3 : S ⊆ insert v ((S.filter fun u => G.Adj v u) ∪
            S.filter fun u => u ≠ v ∧ ¬ G.Adj v u) := by
          intro u hu
          simp only [mem_insert, mem_union, mem_filter]
          tauto
        have h4 := (card_le_card h3).trans (card_insert_le _ _)
        have h5 := card_union_le (S.filter fun u => G.Adj v u)
          (S.filter fun u => u ≠ v ∧ ¬ G.Adj v u)
        have h6 : (s + 1 + (b + 1)).choose (s + 1) =
            (s + (b + 1)).choose s + (s + 1 + b).choose (s + 1) := by
          have e1 : s + 1 + (b + 1) = (s + (b + 1)) + 1 := by omega
          have e2 : s + 1 + b = s + (b + 1) := by omega
          rw [e1, e2, Nat.choose_succ_succ]
        omega

lemma choose_prod (s b : ℕ) :
    ((s + b).choose s : ℝ) = ∏ j ∈ range s, (1 + (b : ℝ) / ((j : ℝ) + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ, ← ih]
    have h := Nat.add_one_mul_choose_eq (s + b) s
    have h' : ((s : ℝ) + b + 1) * (s + b).choose s = (s + b + 1).choose (s + 1) * ((s : ℝ) + 1) := by
      exact_mod_cast h
    have e : s + 1 + b = s + b + 1 := by omega
    have hs : (s : ℝ) + 1 ≠ 0 := by positivity
    rw [e]
    field_simp
    linarith

noncomputable def gain (L : ℝ) (s : ℕ) (z : ℝ) : ℝ :=
  ∏ j ∈ range s, (1 + Real.log z / (((j : ℝ) + 1) * L))⁻¹

lemma factor_pos {c z : ℝ} (hc : 0 < c) (hz : 1 ≤ z) : 0 < 1 + Real.log z / c := by
  have := div_nonneg (Real.log_nonneg hz) hc.le
  linarith

lemma factor_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ici 1) fun z : ℝ => (1 + Real.log z / c)⁻¹ := by
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (1 : ℝ) ≤ x := hx
  have hy' : (1 : ℝ) ≤ y := hy
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (show x ∈ Set.Ioi (0 : ℝ) from by
    simp only [Set.mem_Ioi]; linarith) (show y ∈ Set.Ioi (0 : ℝ) from by
    simp only [Set.mem_Ioi]; linarith) ha hb hab
  have fx := factor_pos hc hx'
  have fy := factor_pos hc hy'
  have h2 := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (Set.mem_Ioi.2 fx) (Set.mem_Ioi.2 fy) ha hb hab
  simp only [smul_eq_mul, zpow_neg_one] at h1 h2 ⊢
  refine le_trans (inv_anti₀ ?_ ?_) h2
  · rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]
      linarith
    · have := mul_pos h fx
      have := mul_nonneg hb fy.le
      linarith
  · have h3 := div_le_div_of_nonneg_right h1 hc.le
    have e : a * (1 + Real.log x / c) + b * (1 + Real.log y / c) =
        (a + b) + (a * Real.log x + b * Real.log y) / c := by ring
    rw [e, hab]
    linarith

lemma factor_anti {c : ℝ} (hc : 0 < c) :
    AntitoneOn (fun z : ℝ => (1 + Real.log z / c)⁻¹) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx' : (1 : ℝ) ≤ x := hx
  refine inv_anti₀ (factor_pos hc hx') ?_
  have := div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hxy) hc.le
  linarith

lemma gain_props {L : ℝ} (hL : 0 < L) (s : ℕ) : ConvexOn ℝ (Set.Ici 1) (gain L s) ∧
    AntitoneOn (gain L s) (Set.Ici 1) ∧ ∀ z ∈ Set.Ici (1 : ℝ), 0 ≤ gain L s z := by
  induction s with
  | zero =>
    have e : gain L 0 = fun _ => 1 := by
      funext z
      simp [gain]
    rw [e]
    exact ⟨convexOn_const _ (convex_Ici 1), fun _ _ _ _ _ => le_refl _, fun _ _ => zero_le_one⟩
  | succ s ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hc : 0 < ((s : ℝ) + 1) * L := by positivity
    have e : gain L (s + 1) = gain L s * fun z : ℝ => (1 + Real.log z / (((s : ℝ) + 1) * L))⁻¹ := by
      funext z
      simp only [gain, Pi.mul_apply, prod_range_succ]
    have hp : ∀ z ∈ Set.Ici (1 : ℝ), 0 ≤ (1 + Real.log z / (((s : ℝ) + 1) * L))⁻¹ :=
      fun z hz => (inv_pos.2 (factor_pos hc hz)).le
    rw [e]
    refine ⟨h1.mul (factor_convex hc) (fun z hz => h3 z hz) (fun z hz => hp z hz)
      (h2.monovaryOn (factor_anti hc)), ?_, ?_⟩
    · intro x hx y hy hxy
      exact mul_le_mul (h2 hx hy hxy) (factor_anti hc hx hy hxy) (hp y hy) (h3 x hx)
    · exact fun z hz => mul_nonneg (h3 z hz) (hp z hz)

lemma one_le_part {x : ℝ} (hx : 0 < x) (S : Finset V) : 1 ≤ localSum G S x := by
  have h := single_le_sum (f := fun T : Finset V => x ^ #T) (s := indepIn G S)
    (fun T _ => pow_nonneg hx.le _) (mem_indepIn.2 ⟨empty_subset S, by simp⟩)
  simpa [localSum] using h

lemma pow_le_part {x : ℝ} (hx : 0 < x) {S T : Finset V} (hT : T ⊆ S)
    (hi : G.IsIndepSet (T : Set V)) : (1 + x) ^ #T ≤ localSum G S x := by
  have h := sum_pow_mul_eq_add_pow x 1 T
  simp only [one_pow, mul_one] at h
  rw [add_comm, ← h]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hx.le _
  intro U hU
  have hU' := mem_powerset.1 hU
  exact mem_indepIn.2 ⟨hU'.trans hT, indep_mono hU' hi⟩

lemma gain_local {r : ℕ} (hG : G.CliqueFree r) {x : ℝ} (hx : 0 < x) (I : Finset V) (v : V) :
    gain (Real.log (1 + x)) (r - 2) (localSum G (nb G I v) x) ≤ 1 / ((#(nb G I v) : ℝ) + 1) := by
  have hL : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  obtain ⟨T, hT, hmax⟩ := exists_max_image (indepIn G (nb G I v)) (fun T => #T)
    ⟨∅, mem_indepIn.2 ⟨empty_subset _, by simp⟩⟩
  obtain ⟨hT1, hT2⟩ := mem_indepIn.1 hT
  have h1 := erdos_szekeres (G := G) (r - 2) #T (nb G I v) (by
    intro K hK hc
    have := nb_clique hG hK hc
    omega) (fun U hU hi => hmax U (mem_indepIn.2 ⟨hU, hi⟩))
  have h2 : (#(nb G I v) : ℝ) + 1 ≤ ∏ j ∈ range (r - 2), (1 + (#T : ℝ) / ((j : ℝ) + 1)) := by
    rw [← choose_prod]
    exact_mod_cast h1
  have hz := one_le_part (G := G) hx (nb G I v)
  have h3 : (#T : ℝ) * Real.log (1 + x) ≤ Real.log (localSum G (nb G I v) x) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (pow_le_part hx hT1 hT2)
  have h4 : ∏ j ∈ range (r - 2), (1 + (#T : ℝ) / ((j : ℝ) + 1)) ≤
      ∏ j ∈ range (r - 2),
        (1 + Real.log (localSum G (nb G I v) x) / (((j : ℝ) + 1) * Real.log (1 + x))) := by
    refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have : (#T : ℝ) / ((j : ℝ) + 1) ≤
        Real.log (localSum G (nb G I v) x) / (((j : ℝ) + 1) * Real.log (1 + x)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    linarith
  unfold gain
  rw [prod_inv_distrib, one_div]
  exact inv_anti₀ (by positivity) (h2.trans h4)

lemma jensen_bound [Nonempty V] {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 1) f)
    (hloc : ∀ (I : Finset V) (v : V), f (localSum G (nb G I v) x) ≤ 1 / ((#(nb G I v) : ℝ) + 1)) :
    1 ≤ x * (Fintype.card V - meanSize G x) / meanSize G x ∧
    meanSize G x + meanSize G x / x * f (x * (Fintype.card V - meanSize G x) / meanSize G x) ≤
      G.indepNum := by
  have hZ := total_pos (G := G) hx
  have hM := weighted_pos (G := G) hx
  set D : Finset (Σ _ : V, Finset V) := univ.sigma fun v => freeSets G v with hDdef
  set w : (Σ _ : V, Finset V) → ℝ := fun p => x ^ #p.2 * (x / weighted G x) with hw
  have hw0 : ∀ p ∈ D, 0 ≤ w p := fun p _ => by
    simp only [hw]
    positivity
  have s1 : ∑ p ∈ D, w p = 1 := by
    rw [hDdef, sum_sigma]
    simp only [hw]
    simp_rw [← sum_mul]
    rw [← mul_div_assoc, sum_free, div_self hM.ne']
  have s2 : ∑ p ∈ D, w p • localSum G (nb G p.2 p.1) x =
      x * (Fintype.card V - meanSize G x) / meanSize G x := by
    have e : ∀ p ∈ D, w p • localSum G (nb G p.2 p.1) x =
        x ^ #p.2 * localSum G (nb G p.2 p.1) x * (x / weighted G x) := fun p _ => by
      simp only [hw, smul_eq_mul]
      ring
    rw [sum_congr rfl e, hDdef, sum_sigma]
    simp only
    simp_rw [← sum_mul]
    rw [sum_part, mean_eq]
    have := hM.ne'
    have := hZ.ne'
    field_simp
  have hmem : ∀ p ∈ D, localSum G (nb G p.2 p.1) x ∈ Set.Ici (1 : ℝ) := fun p _ => one_le_part hx _
  have hj := hf.map_sum_le hw0 s1 hmem
  have hX := hf.1.sum_mem hw0 s1 hmem
  rw [s2] at hj hX
  refine ⟨hX, ?_⟩
  have s3 : ∑ p ∈ D, w p • f (localSum G (nb G p.2 p.1) x) ≤
      (∑ v : V, ∑ I ∈ freeSets G v, x ^ #I * ((1 : ℝ) / ((#(nb G I v) : ℝ) + 1))) * (x / weighted G x) := by
    rw [hDdef, sum_sigma, sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun I _ => ?_
    simp only [hw, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hloc I v) (by positivity : 0 ≤ x ^ #I * (x / weighted G x))
    linarith
  have hb := base_bound (G := G) hx
  set B := ∑ v : V, ∑ I ∈ freeSets G v, x ^ #I * ((1 : ℝ) / ((#(nb G I v) : ℝ) + 1))
  set F := f (x * (Fintype.card V - meanSize G x) / meanSize G x)
  have h5 : weighted G x / x * F ≤ B := by
    have h6 := mul_le_mul_of_nonneg_left (hj.trans s3) (by positivity : 0 ≤ weighted G x / x)
    have e : weighted G x / x * (B * (x / weighted G x)) = B := by
      field_simp
    rwa [e] at h6
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) ((add_le_add_right h5 _).trans hb)) hZ
  rw [mean_eq]
  field_simp

end

theorem max_vs_mean {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (r : ℕ)
    (hr : 2 ≤ r) (hG : G.CliqueFree r) :
    (meanSize G 1 + 2 * meanSize G 1 ^ 2 / (Fintype.card V + ((r : ℝ) - 2) * meanSize G 1) ≤
      G.indepNum) ∧
    (((r : ℝ) + 1) / (r * (r + 2)) * Fintype.card V ≤ G.indepNum →
      (1 + 1 / (r : ℝ)) * meanSize G 1 ≤ G.indepNum) ∧
    ((∀ v, (G.neighborSet v).ncard ≤ r + 1) →
      (1 + 1 / (r : ℝ)) * meanSize G 1 ≤ G.indepNum) ∧
    ∀ lam : ℝ, 0 < lam →
      1 ≤ lam * (Fintype.card V - meanSize G lam) / meanSize G lam ∧
      meanSize G lam + meanSize G lam / lam *
        (∏ j ∈ range (r - 2), (1 +
          Real.log (lam * (Fintype.card V - meanSize G lam) / meanSize G lam) /
            (((j : ℝ) + 1) * Real.log (1 + lam))))⁻¹ ≤ G.indepNum := by
  refine ⟨first_bound hr hG, conjecture_range hr hG, degree_range hr hG, fun lam hlam => ?_⟩
  have hL : 0 < Real.log (1 + lam) := Real.log_pos (by linarith)
  have h := jensen_bound (G := G) hlam (gain_props hL (r - 2)).1 (gain_local hG hlam)
  unfold gain at h
  rw [prod_inv_distrib] at h
  exact h

end Erdos165.CliqueFreeAverage
