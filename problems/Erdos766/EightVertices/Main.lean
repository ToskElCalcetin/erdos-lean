import Mathlib

open Finset SimpleGraph Filter Topology

namespace Erdos766.EightVertices

noncomputable def minExtremalNumber (n k l : ℕ) : ℕ∞ :=
  ⨅ (G : SimpleGraph (Fin k)) (_ : G.edgeSet.ncard = l), (extremalNumber n G : ℕ∞)

def gluedAdj (t : ℕ) : Fin 4 ⊕ Fin 2 × Fin t → Fin 4 ⊕ Fin 2 × Fin t → Prop
  | .inl 0, .inl 1 => True
  | .inl 0, .inr _ => True
  | .inl 2, .inl 1 => True
  | .inl 3, .inl 1 => True
  | .inl 2, .inr (i, _) => i = 0
  | .inl 3, .inr (i, _) => i = 1
  | _, _ => False

def glued (t : ℕ) : SimpleGraph (Fin 4 ⊕ Fin 2 × Fin t) := fromRel (gluedAdj t)

def D : SimpleGraph (Fin 8) :=
  fromEdgeSet {s(0, 2), s(1, 3), s(0, 4), s(0, 5), s(1, 4), s(1, 5), s(2, 6), s(2, 7), s(3, 6),
    s(3, 7)}

def K34MinusTwoDisjointEdges : SimpleGraph (Fin 7) :=
  fromEdgeSet {s(2, 3), s(2, 4), s(2, 5), s(2, 6), s(0, 4), s(0, 5), s(0, 6), s(1, 3), s(1, 5),
    s(1, 6)}

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def N (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V) : Finset V :=
  {v | G.Adj x v ∧ G.Adj w v}

theorem mem_N {x w v : V} : v ∈ N G x w ↔ G.Adj x v ∧ G.Adj w v := by simp [N]

theorem N_symm (x w : V) : N G x w = N G w x := by ext; simp [mem_N, and_comm]

theorem N_self (x : V) : #(N G x x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp [mem_N]

theorem sum_N : ∑ x, ∑ w, #(N G x w) = ∑ v, G.degree v ^ 2 := by
  have h (x w : V) : #(N G x w) =
      ∑ v, (if G.Adj x v then 1 else 0) * if G.Adj w v then 1 else 0 := by
    rw [N, card_filter]
    exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp_all
  have h' (v : V) : G.degree v = ∑ x, if G.Adj x v then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    simp_rw [G.adj_comm v]
  simp_rw [h, h', sq, sum_mul_sum]
  exact (sum_congr rfl fun x _ ↦ sum_comm).trans sum_comm

theorem split_sets {t : ℕ} {P Q : Finset V} (hcP : t ≤ #P) (hcQ : t ≤ #Q)
    (h : 2 * t ≤ #(P ∪ Q)) : ∃ P₀ Q₀ : Finset V, P₀ ⊆ P ∧ Q₀ ⊆ Q ∧ #P₀ = t ∧ #Q₀ = t ∧
      Disjoint P₀ Q₀ := by
  have e₁ := card_sdiff_add_card Q P
  rw [union_comm] at h
  rcases le_total t #(Q \ P) with hl | hl
  · obtain ⟨Q₀, h1, h2⟩ := exists_subset_card_eq hl
    obtain ⟨P₀, h3, h4⟩ := exists_subset_card_eq hcP
    exact ⟨P₀, Q₀, h3, h1.trans sdiff_subset, h4, h2,
      disjoint_of_subset_left h3 (disjoint_of_subset_right h1 disjoint_sdiff)⟩
  · obtain ⟨Q₀, h1, h2, h3⟩ := exists_subsuperset_card_eq (sdiff_subset (s := Q) (t := P)) hl hcQ
    have e₂ : #(P \ Q₀) + #Q₀ = #(P ∪ Q₀) := card_sdiff_add_card P Q₀
    have e₃ : Q ∪ P ⊆ P ∪ Q₀ := by
      intro a ha
      by_cases hp : a ∈ P
      · simp [hp]
      · exact mem_union_right _ (h1 (mem_sdiff.2 ⟨(mem_union.1 ha).resolve_right hp, hp⟩))
    have e₄ := card_le_card e₃
    obtain ⟨P₀, h4, h5⟩ := exists_subset_card_eq (show t ≤ #(P \ Q₀) by omega)
    exact ⟨P₀, Q₀, h4.trans sdiff_subset, h2, h5, h3, disjoint_of_subset_left h4 sdiff_disjoint⟩

theorem glued_copy {t : ℕ} (hG : (glued t).Free G) {x v w₁ w₂ : V} {P Q : Finset V}
    (hw : w₁ ≠ w₂) (h₁ : w₁ ≠ x) (h₂ : w₂ ≠ x) (hv₁ : v ∈ N G x w₁) (hv₂ : v ∈ N G x w₂)
    (hP : P ⊆ N G x w₁) (hQ : Q ⊆ N G x w₂) (hvP : v ∉ P) (hvQ : v ∉ Q) (hwP : w₂ ∉ P)
    (hwQ : w₁ ∉ Q) (hcP : t ≤ #P) (hcQ : t ≤ #Q) : #(P ∪ Q) < 2 * t := by
  by_contra! h
  obtain ⟨P₀, Q₀, hP₀, hQ₀, cP, cQ, hd⟩ := split_sets hcP hcQ h
  let p := (P₀.equivFinOfCardEq cP).symm
  let q := (Q₀.equivFinOfCardEq cQ).symm
  have mp (j) : (p j : V) ∈ N G x w₁ ∧ (p j : V) ≠ v ∧ (p j : V) ≠ w₂ :=
    ⟨hP (hP₀ (p j).2), fun e ↦ hvP (e ▸ hP₀ (p j).2), fun e ↦ hwP (e ▸ hP₀ (p j).2)⟩
  have mq (j) : (q j : V) ∈ N G x w₂ ∧ (q j : V) ≠ v ∧ (q j : V) ≠ w₁ :=
    ⟨hQ (hQ₀ (q j).2), fun e ↦ hvQ (e ▸ hQ₀ (q j).2), fun e ↦ hwQ (e ▸ hQ₀ (q j).2)⟩
  have hpq (i j) : (p i : V) ≠ q j := fun e ↦ disjoint_left.1 hd (p i).2 (e ▸ (q j).2)
  simp only [mem_N] at mp mq hv₁ hv₂
  let f : Fin 4 ⊕ Fin 2 × Fin t → V :=
    Sum.elim ![x, v, w₁, w₂] fun i ↦ if i.1 = 0 then p i.2 else q i.2
  have hf : f.Injective := by
    refine Function.Injective.sumElim ?_ ?_ ?_
    · have := hv₁.1.ne
      have := hv₁.2.ne
      have := hv₂.2.ne
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
    · rintro ⟨i, i'⟩ ⟨j, j'⟩
      have := hpq i' j'
      have := hpq j' i'
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff.symm] <;> grind
    · rintro i ⟨j, j'⟩
      have h1 := mp j'
      have h2 := mq j'
      have := h1.1.1.ne
      have := h1.1.2.ne
      have := h2.1.1.ne
      have := h2.1.2.ne
      fin_cases i <;> fin_cases j <;> simp <;> grind
  have ha : ∀ a b, gluedAdj t a b → G.Adj (f a) (f b) := by
    rintro (i | ⟨i, i'⟩) (j | ⟨j, j'⟩)
    · fin_cases i <;> fin_cases j <;> simp_all [gluedAdj, f]
    · have h1 := mp j'
      have h2 := mq j'
      fin_cases i <;> fin_cases j <;> simp_all [gluedAdj, f]
    · simp [gluedAdj]
    · simp [gluedAdj]
  refine hG ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf⟩⟩
  rw [glued, fromRel_adj] at hab
  exact hab.2.elim (ha _ _) fun h ↦ (ha _ _ h).symm

theorem heavy_unique {t : ℕ} (hG : (glued t).Free G) {x v w₁ w₂ : V} (hx : G.Adj x v)
    (h₁ : w₁ ≠ x) (h₂ : w₂ ≠ x) (a₁ : G.Adj w₁ v) (a₂ : G.Adj w₂ v)
    (c₁ : 2 * t + 2 ≤ #(N G x w₁)) (c₂ : 2 * t + 2 ≤ #(N G x w₂)) : w₁ = w₂ := by
  by_contra hw
  have e₁ := le_card_sdiff {v, w₂} (N G x w₁)
  have e₂ := le_card_sdiff {v, w₁} (N G x w₂)
  have e₃ := card_le_two (a := v) (b := w₂)
  have e₄ := card_le_two (a := v) (b := w₁)
  have := glued_copy hG hw h₁ h₂ (mem_N.2 ⟨hx, a₁⟩) (mem_N.2 ⟨hx, a₂⟩)
    (P := N G x w₁ \ {v, w₂}) (Q := N G x w₂ \ {v, w₁}) sdiff_subset sdiff_subset
    (by simp) (by simp) (by simp) (by simp) (by omega) (by omega)
  have := card_le_card (subset_union_left (s₁ := N G x w₁ \ {v, w₂}) (s₂ := N G x w₂ \ {v, w₁}))
  omega

def mids (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (x : V) : Finset V :=
  {w | w ≠ x ∧ ¬G.Adj x w ∧ t + 1 ≤ #(N G x w) ∧ #(N G x w) ≤ 2 * t + 1}

theorem parity {t : ℕ} (hG : (glued t).Free G) (ht : Even t) (h2 : 2 ≤ t) {x w : V}
    (hw : w ∈ mids G t x) :
    ∃ v ∈ N G x w, #{u ∈ mids G t x | G.Adj u v} < 2 * t * (2 * t + 2) := by
  by_contra! h
  have hW : ∀ u ∈ mids G t x, u ≠ x ∧ ¬G.Adj x u ∧ t + 1 ≤ #(N G x u) ∧
      #(N G x u) ≤ 2 * t + 1 := fun u hu ↦ by simpa [mids] using hu
  have pig : ∀ v ∈ N G x w, ∀ u, (u = v ∨ t + 2 ≤ #(N G x w)) →
      ∃ v' ∈ N G x w, v' ≠ v ∧ v' ≠ u ∧ 2 * t + 2 ≤ #(N G v v') := by
    intro v hv u hu
    have key : ∀ w' ∈ ({w' ∈ mids G t x | G.Adj w' v} : Finset V),
        ∃ b ∈ ((N G x w).erase v).erase u, b ∈ N G x w' := by
      intro w' hw'
      rw [mem_filter] at hw'
      have e₁ := card_erase_add_one hv
      have hv' : v ∈ N G x w' := mem_N.2 ⟨(mem_N.1 hv).1, hw'.2⟩
      have e₂ := card_erase_add_one hv'
      have b₁ := hW w hw
      have b₂ := hW w' hw'.1
      have hc : (if u = v then 0 else 1) < #((N G x w).erase v ∩ (N G x w').erase v) := by
        by_cases hww : w = w'
        · subst hww
          rw [inter_self]
          split_ifs <;> omega
        · have e₃ := glued_copy hG hww b₁.1 b₂.1 hv hv' (erase_subset v _) (erase_subset v _)
            (by simp) (by simp) (by simp [mem_N, b₂.2.1]) (by simp [mem_N, b₁.2.1])
            (by omega) (by omega)
          have e₄ := card_union_add_card_inter ((N G x w).erase v) ((N G x w').erase v)
          split_ifs with huv
          · omega
          · have := hu.resolve_left huv
            omega
      have hc' : 0 < #(((N G x w).erase v ∩ (N G x w').erase v).erase u) := by
        have := pred_card_le_card_erase (s := (N G x w).erase v ∩ (N G x w').erase v) (a := u)
        by_cases huv : u = v
        · subst huv
          rw [erase_eq_of_notMem (by simp)]
          simpa using hc
        · simp only [huv, ite_false] at hc
          omega
      obtain ⟨b, hb⟩ := card_pos.1 hc'
      simp only [mem_erase, mem_inter] at hb ⊢
      exact ⟨b, ⟨hb.1, hb.2.1⟩, hb.2.2.2⟩
    choose! f hf hf' using key
    have hB : #(((N G x w).erase v).erase u) ≤ 2 * t := by
      have := card_erase_add_one hv
      have := card_erase_le (s := (N G x w).erase v) (a := u)
      have := hW w hw
      omega
    have hM := h v hv
    have hne : (((N G x w).erase v).erase u).Nonempty := by
      obtain ⟨w', hw'⟩ := card_pos.1 ((by positivity : 0 < 2 * t * (2 * t + 2)).trans_le hM)
      exact ⟨_, hf w' hw'⟩
    obtain ⟨b, hb, hbc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf hne
      ((Nat.mul_le_mul_right _ hB).trans hM)
    simp only [mem_erase] at hb
    refine ⟨b, hb.2.2, hb.2.1, hb.1, hbc.trans (card_le_card fun w' hw' ↦ ?_)⟩
    rw [mem_filter] at hw'
    have := hf' w' hw'.1
    rw [hw'.2, mem_N] at this
    exact mem_N.2 ⟨(mem_filter.1 hw'.1).2.symm, this.2.symm⟩
  have uniq : ∀ v ∈ N G x w, ∀ a ∈ N G x w, ∀ b ∈ N G x w, a ≠ v → b ≠ v →
      2 * t + 2 ≤ #(N G v a) → 2 * t + 2 ≤ #(N G v b) → a = b := fun v hv a ha b hb h1 h2 ↦
    heavy_unique hG (mem_N.1 hv).1.symm h1 h2 (mem_N.1 ha).1.symm (mem_N.1 hb).1.symm
  choose! σ h1 h3 _ h4 using fun v hv ↦ pig v hv v (.inl rfl)
  have hev : ∑ _v ∈ N G x w, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ ↦ σ v) (fun _ _ ↦ by decide) (fun v hv _ ↦ h3 v hv) h1
      fun v hv ↦ uniq _ (h1 v hv) _ (h1 _ (h1 v hv)) v hv (h3 _ (h1 v hv)) (h3 v hv).symm
        (h4 _ (h1 v hv)) (by rw [N_symm]; exact h4 v hv)
  rw [sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hev
  have hc := hW w hw
  have hc' : t + 2 ≤ #(N G x w) := by
    obtain ⟨a, ha⟩ := ht
    obtain ⟨b, hb⟩ := hev
    omega
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(N G x w) by omega)
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := pig v hv (σ v) (.inr hc')
  exact hb2 (uniq v hv b hb _ (h1 v hv) hb1 (h3 v hv) hb3 (h4 v hv))

theorem row {t : ℕ} (hG : (glued t).Free G) (ht : Even t) (h2 : 2 ≤ t) (x : V) :
    ∑ w, #(N G x w) ≤ t * Fintype.card V +
      (2 + (2 * t + 1) + (2 * t + 1) * (2 * t * (2 * t + 2))) * G.degree x := by
  have hp : ∀ w, #(N G x w) ≤ t + (if w = x then G.degree x else 0) +
      (if w ≠ x ∧ 2 * t + 2 ≤ #(N G x w) then #(N G x w) else 0) +
      (if G.Adj x w then 2 * t + 1 else 0) + (if w ∈ mids G t x then 2 * t + 1 else 0) := by
    intro w
    by_cases h1 : w = x
    · subst h1
      simp only [ite_true, N_self]
      omega
    by_cases h3 : 2 * t + 2 ≤ #(N G x w)
    · simp only [h1, h3, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
      omega
    by_cases h4 : G.Adj x w
    · simp only [h1, h3, h4, ite_false, and_false, ite_true]
      omega
    by_cases h5 : t + 1 ≤ #(N G x w)
    · have : w ∈ mids G t x := by simp [mids, h1, h4, h5]; omega
      simp only [h1, h3, h4, this, ite_false, and_false, ite_true]
      omega
    · omega
  refine (sum_le_sum fun w _ ↦ hp w).trans ?_
  have s₁ : ∑ w, (if w ≠ x ∧ 2 * t + 2 ≤ #(N G x w) then #(N G x w) else 0) ≤ G.degree x := by
    rw [← sum_filter, ← card_biUnion, ← card_neighborFinset_eq_degree]
    · exact card_le_card fun v hv ↦ by
        simp only [mem_biUnion, mem_N] at hv
        obtain ⟨_, _, h, _⟩ := hv
        simpa using h
    · intro a ha b hb hab
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      refine disjoint_left.2 fun v h3 h4 ↦ hab ?_
      rw [mem_N] at h3 h4
      exact heavy_unique hG h3.1 ha.1 hb.1 h3.2 h4.2 ha.2 hb.2
  have s₂ : ∑ w, (if G.Adj x w then 2 * t + 1 else 0) = (2 * t + 1) * G.degree x := by
    rw [← sum_filter, sum_const, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      smul_eq_mul, mul_comm]
  have s₃ : #(mids G t x) ≤ G.degree x * (2 * t * (2 * t + 2)) := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (card_le_card fun w hw ↦ ?_) (card_biUnion_le_card_mul
      ({v ∈ G.neighborFinset x | #{u ∈ mids G t x | G.Adj u v} < 2 * t * (2 * t + 2)})
      (fun v ↦ {u ∈ mids G t x | G.Adj u v}) (2 * t * (2 * t + 2))
      fun v hv ↦ (mem_filter.1 hv).2.le) |>.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
    obtain ⟨v, hv, h3⟩ := parity hG ht h2 hw
    rw [mem_N] at hv
    exact mem_biUnion.2 ⟨v, by simp [hv.1, h3], by simp [hw, hv.2]⟩
  have s₄ : ∑ w, (if w ∈ mids G t x then 2 * t + 1 else 0) = #(mids G t x) * (2 * t + 1) := by
    rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter]
  have s₅ := Nat.mul_le_mul_right (2 * t + 1) s₃
  simp only [sum_add_distrib, s₂, s₄, sum_const, card_univ, smul_eq_mul, sum_ite_eq', mem_univ,
    ite_true]
  nlinarith

theorem A_edges {t : ℕ} (hG : (glued t).Free G) (ht : Even t) (h2 : 2 ≤ t) :
    (#G.edgeFinset : ℝ) ≤ √t / 2 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) +
      (2 + (2 * t + 1) + (2 * t + 1) * (2 * t * (2 * t + 2))) / 2 * Fintype.card V := by
  have h1 := sum_le_sum fun x (_ : x ∈ univ) ↦ row hG ht h2 x
  rw [sum_N, sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    sum_degrees_eq_twice_card_edges] at h1
  have h3 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ G.degree v)
  rw [sum_degrees_eq_twice_card_edges, card_univ] at h3
  have h4 := h3.trans (Nat.mul_le_mul_left _ h1)
  set n := Fintype.card V
  set e := #G.edgeFinset
  have h5 : ((2 * e : ℕ) : ℝ) ^ 2 ≤ n * (n * (t * n) +
      (2 + (2 * t + 1) + (2 * t + 1) * (2 * t * (2 * t + 2))) * (2 * e)) := by exact_mod_cast h4
  set K : ℝ := 2 + (2 * t + 1) + (2 * t + 1) * (2 * t * (2 * t + 2))
  have hK : 0 ≤ K := by positivity
  have hR : (√t * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = t * n ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set R := √t * (n : ℝ) ^ (3 / 2 : ℝ)
  have hR0 : 0 ≤ R := by positivity
  by_contra! h6
  have h7 : R / 2 + K / 2 * n < e := by convert h6 using 2; ring
  push_cast at h5
  have h8 : 0 ≤ K / 2 * n := by positivity
  nlinarith

theorem D_copy (hG : D.Free G) {x w z y : V} {P R : Finset V} (hxz : G.Adj x z)
    (hwy : G.Adj w y) (hxw : x ≠ w) (hzy : z ≠ y) (hxy : x ≠ y) (hzw : z ≠ w)
    (hP : P ⊆ N G x w) (hR : R ⊆ N G z y) (hzP : z ∉ P) (hyP : y ∉ P) (hxR : x ∉ R)
    (hwR : w ∉ R) (cP : 2 ≤ #P) (cR : 2 ≤ #R) : #(P ∪ R) < 4 := by
  by_contra! h
  obtain ⟨P₀, R₀, hP₀, hR₀, cP, cR, hd⟩ := split_sets (t := 2) cP cR h
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 cP
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 cR
  have hn : [x, w, z, y, a, b, c, d].Nodup := by
    simp only [insert_subset_iff, singleton_subset_iff] at hP₀ hR₀
    have m₁ := mem_N.1 (hP hP₀.1)
    have m₂ := mem_N.1 (hP hP₀.2)
    have m₃ := mem_N.1 (hR hR₀.1)
    have m₄ := mem_N.1 (hR hR₀.2)
    have := m₁.1.ne
    have := m₁.2.ne
    have := m₂.1.ne
    have := m₂.2.ne
    have := m₃.1.ne
    have := m₃.2.ne
    have := m₄.1.ne
    have := m₄.2.ne
    have := hxz.ne
    have := hwy.ne
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
      not_or] at hd
    grind
  simp only [insert_subset_iff, singleton_subset_iff] at hP₀ hR₀
  have m₁ := mem_N.1 (hP hP₀.1)
  have m₂ := mem_N.1 (hP hP₀.2)
  have m₃ := mem_N.1 (hR hR₀.1)
  have m₄ := mem_N.1 (hR hR₀.2)
  refine hG (isContained_iff_exists_le_comap.2 ⟨⟨_, List.nodup_iff_injective_get.1 hn⟩, ?_⟩)
  rw [D, fromEdgeSet_le]
  rintro e ⟨he, -⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hxz, hwy, m₁.1, m₂.1, m₁.2, m₂.2, m₃.1, m₄.1, m₃.2, m₄.2]

theorem sq_row (hG : D.Free G) (y : V) :
    ∑ z, #(N G y z) ^ 2 ≤ 9 * G.degree y ^ 2 + 9 * Fintype.card V := by
  have hp : ∀ z, #(N G y z) ^ 2 ≤ (if z = y then G.degree y ^ 2 else 0) +
      (if z ≠ y ∧ 4 ≤ #(N G y z) then 2 * #(N G y z).offDiag else 0) + 9 := by
    intro z
    by_cases h1 : z = y
    · subst h1
      simp only [ite_true, N_self]
      omega
    by_cases h2 : 4 ≤ #(N G y z)
    · simp only [h1, h2, ite_false, ne_eq, not_false_eq_true, and_self, ite_true, offDiag_card]
      have : #(N G y z) * 4 ≤ #(N G y z) * #(N G y z) := Nat.mul_le_mul_left _ h2
      rw [sq]
      omega
    · have : #(N G y z) ≤ 3 := by omega
      simp only [h1, h2, ite_false, and_false]
      nlinarith
  refine (sum_le_sum fun z _ ↦ hp z).trans ?_
  have hs : ∑ z, (if z ≠ y ∧ 4 ≤ #(N G y z) then #(N G y z).offDiag else 0) ≤
      4 * G.degree y ^ 2 := by
    rw [← sum_filter]
    set Z : Finset V := {z | z ≠ y ∧ 4 ≤ #(N G y z)} with hZ
    have h1 : ∑ z ∈ Z, #(N G y z).offDiag =
        ∑ p ∈ (G.neighborFinset y).offDiag, #{z ∈ Z | p ∈ (N G y z).offDiag} := by
      refine (sum_congr rfl fun z _ ↦ congrArg _ ?_).trans
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun z p ↦ p ∈ (N G y z).offDiag)
      ext p
      simp only [bipartiteAbove, mem_filter, mem_offDiag, mem_N, mem_neighborFinset]
      tauto
    have h2 : ∀ p ∈ (G.neighborFinset y).offDiag, #{z ∈ Z | p ∈ (N G y z).offDiag} ≤ 4 := by
      rintro ⟨u, v⟩ hp
      by_contra! h
      obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #{z ∈ Z | (u, v) ∈ (N G y z).offDiag})
      simp only [hZ, mem_filter, mem_univ, true_and, mem_offDiag, mem_N] at hz
      have h3 : #(insert y ({z ∈ Z | (u, v) ∈ (N G y z).offDiag} : Finset V)) ≤ #(N G u v) := by
        refine card_le_card fun a ha ↦ ?_
        simp only [hZ, mem_insert, mem_filter, mem_univ, true_and, mem_offDiag, mem_N] at ha
        rw [mem_N]
        rcases ha with rfl | ha
        · exact ⟨hz.2.1.1.symm, hz.2.2.1.1.symm⟩
        · exact ⟨ha.2.1.2.symm, ha.2.2.1.2.symm⟩
      rw [card_insert_of_notMem (by simp [hZ])] at h3
      have c₁ := le_card_sdiff {u, v} (N G y z)
      have c₂ := le_card_sdiff {y, z} (N G u v)
      have c₃ := card_le_two (a := u) (b := v)
      have c₄ := card_le_two (a := y) (b := z)
      have := D_copy hG (x := y) (w := z) (z := u) (y := v) (P := N G y z \ {u, v})
        (R := N G u v \ {y, z}) hz.2.1.1 hz.2.2.1.2 hz.1.1.symm hz.2.2.2 hz.2.2.1.1.ne
        hz.2.1.2.ne' sdiff_subset sdiff_subset (by simp) (by simp) (by simp) (by simp)
        (by omega) (by omega)
      have := card_le_card (subset_union_right (s₁ := N G y z \ {u, v}) (s₂ := N G u v \ {y, z}))
      omega
    rw [h1]
    refine (sum_le_card_nsmul _ _ 4 h2).trans ?_
    rw [offDiag_card, card_neighborFinset_eq_degree, smul_eq_mul, sq]
    omega
  have hs' : ∑ z, (if z ≠ y ∧ 4 ≤ #(N G y z) then 2 * #(N G y z).offDiag else 0) =
      2 * ∑ z, (if z ≠ y ∧ 4 ≤ #(N G y z) then #(N G y z).offDiag else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  simp only [sum_add_distrib, hs', sum_const, card_univ, smul_eq_mul, sum_ite_eq', mem_univ,
    ite_true]
  omega

theorem sq_sum (hG : D.Free G) :
    (∑ x, ∑ w, (#(N G x w) : ℝ) ^ 2) ≤ 100 * (Fintype.card V : ℝ) ^ 2 ∧
      ∑ v, (G.degree v : ℝ) ^ 2 ≤ 10 * (Fintype.card V : ℝ) ^ 2 := by
  have h1 := sum_le_sum fun y (_ : y ∈ univ) ↦ sq_row hG y
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at h1
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun p ↦ #(N G p.1 p.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_N, card_univ, Fintype.card_prod] at h2
  have h3 : ∑ x, ∑ w, (#(N G x w) : ℝ) ^ 2 ≤ 9 * ∑ v, (G.degree v : ℝ) ^ 2 +
      Fintype.card V * (9 * Fintype.card V) := by exact_mod_cast h1
  have h4 : (∑ v, (G.degree v : ℝ) ^ 2) ^ 2 ≤ Fintype.card V * Fintype.card V *
      ∑ x, ∑ w, (#(N G x w) : ℝ) ^ 2 := by exact_mod_cast h2
  have h5 : 0 ≤ ∑ v, (G.degree v : ℝ) ^ 2 := by positivity
  set F := ∑ x, ∑ w, (#(N G x w) : ℝ) ^ 2
  set S := ∑ v, (G.degree v : ℝ) ^ 2
  set n := (Fintype.card V : ℝ)
  have hn : 0 ≤ n := by positivity
  have h6 : F ≤ 100 * n ^ 2 := by
    by_contra! h
    have h7 : (F - 9 * n ^ 2) ^ 2 ≤ (9 * S) ^ 2 := pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    nlinarith [mul_pos (lt_of_le_of_lt (by positivity) h) (sub_pos.2 h), sq_nonneg (n ^ 2),
      mul_nonneg (sq_nonneg n) (le_trans (by positivity) h.le)]
  refine ⟨h6, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
  nlinarith [sq_nonneg n]

theorem exc (hG : D.Free G) {x z w y : V} (h₁ : G.Adj x z) (h₂ : G.Adj w y) (hxw : x ≠ w)
    (hzy : z ≠ y) (hxy : x ≠ y) (hzw : z ≠ w) (ha : 2 ≤ #(N G x w)) (hb : 2 ≤ #(N G z y)) :
    #(N G x w) * #(N G z y) ≤ 9 * #(N G x w ∩ N G z y) +
      (if G.Adj x y ∨ G.Adj z w then 5 * (#(N G x w) + #(N G z y)) else 0) := by
  split_ifs with h
  · by_contra! h'
    have h6 : 6 ≤ #(N G x w) ∧ 6 ≤ #(N G z y) := by
      constructor <;> by_contra! h''
      · have : #(N G x w) * #(N G z y) ≤ 5 * #(N G z y) := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : #(N G x w) * #(N G z y) ≤ #(N G x w) * 5 := Nat.mul_le_mul_left _ (by omega)
        omega
    have c₁ := le_card_sdiff {z, y} (N G x w)
    have c₂ := le_card_sdiff {x, w} (N G z y)
    have c₃ := card_le_two (a := z) (b := y)
    have c₄ := card_le_two (a := x) (b := w)
    have := D_copy hG h₁ h₂ hxw hzy hxy hzw (P := N G x w \ {z, y})
      (R := N G z y \ {x, w}) sdiff_subset sdiff_subset (by simp) (by simp) (by simp) (by simp)
      (by omega) (by omega)
    have := card_le_card (subset_union_left (s₁ := N G x w \ {z, y}) (s₂ := N G z y \ {x, w}))
    omega
  · rw [not_or] at h
    have := D_copy hG h₁ h₂ hxw hzy hxy hzw subset_rfl subset_rfl
      (by simp [mem_N, G.adj_comm w z, h.2]) (by simp [mem_N, h.1])
      (by simp [mem_N, G.adj_comm y x, h.1]) (by simp [mem_N, h.2]) ha hb
    have := card_union_add_card_inter (N G x w) (N G z y)
    have := card_le_card (subset_union_left (s₁ := N G x w) (s₂ := N G z y))
    have := card_le_card (subset_union_right (s₁ := N G x w) (s₂ := N G z y))
    have : #(N G x w) * #(N G z y) ≤ 3 * 3 := Nat.mul_le_mul (by omega) (by omega)
    omega

open Matrix in
theorem spectral {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : ∃ μ : ℝ, 0 ≤ μ ∧ μ ^ 6 ≤ (A ^ 6).trace ∧
      (A ^ 8).trace ≤ μ ^ 2 * (A ^ 6).trace ∧
      ∀ v : ι → ℝ, v ⬝ᵥ (A ^ 4 *ᵥ v) ≤ μ ^ 4 * (v ⬝ᵥ v) ∧
        v ⬝ᵥ (A ^ 2 *ᵥ v) ≤ μ ^ 2 * (v ⬝ᵥ v) ∧ v ⬝ᵥ (A ^ 1 *ᵥ v) ≤ μ ^ 1 * (v ⬝ᵥ v) := by
  set l := hA.eigenvalues
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hp : ∀ k, A ^ k = U * diagonal (fun i ↦ l i ^ k) * star U := by
    intro k
    conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, diagonal_pow]
    rfl
  have ht : ∀ k, (A ^ k).trace = ∑ i, l i ^ k := by
    intro k
    rw [hp, Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul, trace_diagonal]
  have hs (v : ι → ℝ) : v ᵥ* U = star U *ᵥ v := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
  have hq : ∀ k (v : ι → ℝ), v ⬝ᵥ (A ^ k *ᵥ v) = ∑ i, l i ^ k * (star U *ᵥ v) i ^ 2 := by
    intro k v
    rw [hp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hs]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ ↦ by ring
  obtain ⟨j, hj⟩ := Finite.exists_max (|l ·|)
  have hl (i) (k : ℕ) : l i ^ k ≤ |l j| ^ k :=
    (le_abs_self _).trans (abs_pow (l i) k ▸ pow_le_pow_left₀ (abs_nonneg _) (hj i) k)
  have hk : ∀ k (v : ι → ℝ), v ⬝ᵥ (A ^ k *ᵥ v) ≤ |l j| ^ k * (v ⬝ᵥ v) := by
    intro k v
    have h0 := hq 0 v
    simp only [pow_zero, one_mulVec, one_mul] at h0
    rw [hq, h0, mul_sum]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hl i k) (sq_nonneg _)
  refine ⟨|l j|, abs_nonneg _, ?_, ?_, fun v ↦ ⟨hk 4 v, hk 2 v, hk 1 v⟩⟩
  · rw [ht, Even.pow_abs (by decide)]
    exact single_le_sum (f := fun i ↦ l i ^ 6) (fun i _ ↦ Even.pow_nonneg (by decide) _)
      (mem_univ j)
  · rw [ht, ht, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (hl i 2) (Even.pow_nonneg (by decide) (l i) : 0 ≤ l i ^ 6)
    nlinarith

theorem root_le {c r y : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h : y ^ 2 ≤ r * c ^ 2) :
    y ≤ c * (r / 1.02 + 0.255) := by
  obtain ⟨u, rfl⟩ : ∃ u, r = 1.02 * u := ⟨r / 1.02, by ring⟩
  have hu : 0 ≤ u := by linarith
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  refine abs_le_of_sq_le_sq' (h.trans ?_) (by positivity) |>.2
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - 0.255)]) (sq_nonneg c)

theorem poly {c : ℝ} (hc : 1.7212 ≤ c) : 2 * c ^ 2 - c ^ 3 + 1 / 1000 +
    c * ((1 - (c ^ 2 - 2 / 1000) / 4) / 1.02 + 0.255) < 1.7212 := by
  obtain ⟨u, rfl⟩ : ∃ u, c = 1.7212 + u := ⟨c - 1.7212, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h2 : 0 ≤ u ^ 2 := by positivity
  have h3 : 0 ≤ u ^ 3 := by positivity
  ring_nf
  linarith

theorem numeric {c g τ w p q s x : ℝ} (hτ : c ^ 3 ≤ τ) (h₁ : τ ≤ 2 * w - p + 1 / 1000)
    (h₂ : τ ≤ 2 * x + 1 / 1000) (hx : x ^ 2 ≤ q * (c * τ)) (hw : w ≤ c ^ 2) (hs0 : 0 ≤ s)
    (hs : s ≤ c) (hg : g ≤ c) (hq : q ≤ 1) (hp : (g - p) ^ 2 ≤ (1 - q) * s ^ 2) :
    g < 1.7212 := by
  by_contra! h
  have hc : 1.7212 ≤ c := h.trans hg
  have hc0 : 0 < c := by linarith
  have hc3 : 5 ≤ c ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc 3)
  have hτ0 : 0 < τ := by linarith
  have a₀ : (τ - 1 / 1000) ^ 2 ≤ (2 * x) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a₁ : τ * (τ - 2 / 1000) ≤ τ * (4 * (q * c)) := by linarith
  have a₂ := le_of_mul_le_mul_left a₁ hτ0
  have a₄ : c * (c ^ 2 - 2 / 1000) ≤ c * (4 * q) := by linarith
  have a₅ := le_of_mul_le_mul_left a₄ hc0
  have a₆ : (1 - q) * s ^ 2 ≤ (1 - q) * c ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) (by linarith)
  have a₇ := root_le hc0.le (sub_nonneg.2 hq) (hp.trans a₆)
  have a₈ : c * ((1 - q) / 1.02 + 0.255) ≤
      c * ((1 - (c ^ 2 - 2 / 1000) / 4) / 1.02 + 0.255) :=
    by gcongr; linarith
  linarith [poly hc]

def al (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ := if G.Adj x y then 1 else 0

def co (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V) : ℝ := #(N G x w)

theorem al_symm (x y : V) : al G x y = al G y x := by simp only [al, G.adj_comm x y]

theorem al_nonneg (x y : V) : 0 ≤ al G x y := by unfold al; split_ifs <;> norm_num

theorem al_le (x y : V) : al G x y ≤ 1 := by unfold al; split_ifs <;> norm_num

theorem co_symm (x w : V) : co G x w = co G w x := by rw [co, co, N_symm]

theorem co_nonneg (x w : V) : 0 ≤ co G x w := Nat.cast_nonneg _

theorem sum_al (x : V) : ∑ y, al G x y = G.degree x := by
  simp [al, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

theorem co_eq (x w : V) : ∑ v, al G x v * al G w v = co G x w := by
  rw [co, N, card_filter]
  push_cast
  exact sum_congr rfl fun v _ ↦ by unfold al; split_ifs <;> simp_all

theorem swap₁ (φ : V → V → V → V → ℝ) :
    ∑ x, ∑ z, ∑ w, ∑ y, φ z x y w = ∑ x, ∑ z, ∑ w, ∑ y, φ x z w y := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm

theorem swap₂ (φ : V → V → V → V → ℝ) :
    ∑ x, ∑ z, ∑ w, ∑ y, φ w y x z = ∑ x, ∑ z, ∑ w, ∑ y, φ x z w y := by
  have h (f : V → V → ℝ) : ∑ x, ∑ z, f x z = ∑ p : V × V, f p.1 p.2 :=
    (Fintype.sum_prod_type' f).symm
  rw [h, h]
  simp_rw [h fun a b ↦ φ a b _ _, h fun a b ↦ φ _ _ a b]
  exact sum_comm

theorem base {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∑ x, ∑ z, ∑ w, al G x z * co G x w ^ 2 ≤ Δ * ∑ x, ∑ w, co G x w ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_mul_sum, sum_al]
  exact mul_le_mul_of_nonneg_right (hΔ x) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem U₁ {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (if x = w then co G x w * co G z y else 0) ≤
      Δ * ∑ x, ∑ w, co G x w ^ 2 := by
  have h : ∀ x z, ∑ w, ∑ y, al G x z * al G w y *
      (if x = w then co G x w * co G z y else 0) ≤
        ∑ y, Δ * (al G z x * al G y x * co G z y) := by
    intro x z
    rw [Fintype.sum_eq_single x fun w hw ↦ by simp [Ne.symm hw]]
    refine sum_le_sum fun y _ ↦ ?_
    rw [ite_eq_left rfl, al_symm z x, al_symm y x]
    have h1 : co G x x ≤ Δ := by rw [co, N_self]; exact hΔ x
    have h2 := mul_nonneg (mul_nonneg (al_nonneg (G := G) x z) (al_nonneg (G := G) x y))
      (co_nonneg (G := G) z y)
    nlinarith
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ h x z).trans (le_of_eq ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum, ← sum_mul, co_eq, sq]

theorem U₃ {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (if x = y then co G x w ^ 2 else 0) ≤
      Δ * ∑ x, ∑ w, co G x w ^ 2 := by
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun w _ ↦ ?_).trans (base hΔ)
  rw [Fintype.sum_eq_single x fun y hy ↦ by simp [Ne.symm hy], ite_eq_left rfl]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (al_nonneg _ _) (al_le _ _))
    (sq_nonneg _)

theorem U₆ {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (al G x y * co G x w) ≤
      Δ * ∑ x, ∑ w, co G x w ^ 2 := by
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun w _ ↦ ?_).trans (base hΔ)
  rw [sq, ← mul_assoc]
  nth_rw 2 [← co_eq]
  rw [mul_sum, sum_mul]
  exact le_of_eq (sum_congr rfl fun y _ ↦ by ring)

theorem U₅ {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * #(N G x w ∩ N G z y) ≤
      Δ * ∑ x, ∑ w, co G x w ^ 2 := by
  have h0 (x z w y : V) : (#(N G x w ∩ N G z y) : ℝ) =
      ∑ c, al G x c * al G w c * (al G z c * al G y c) := by
    rw [N, N, ← filter_and, card_filter]
    push_cast
    exact sum_congr rfl fun v _ ↦ by unfold al; split_ifs <;> simp_all
  have h1 (x w c : V) : ∑ z, ∑ y, al G x z * al G w y *
      (al G x c * al G w c * (al G z c * al G y c)) =
        al G c x * co G c x * (al G c w * co G c w) := by
    rw [← co_eq c x, ← co_eq c w, mul_sum, mul_sum, sum_mul_sum]
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [al_symm c x, al_symm c w, al_symm c z, al_symm c y]
    ring
  calc ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * #(N G x w ∩ N G z y)
      = ∑ x, ∑ w, ∑ z, ∑ y, ∑ c, al G x z * al G w y *
          (al G x c * al G w c * (al G z c * al G y c)) :=
        sum_congr rfl fun x _ ↦ sum_comm.trans (sum_congr rfl fun w _ ↦ sum_congr rfl fun z _ ↦
          sum_congr rfl fun y _ ↦ by rw [h0, mul_sum])
    _ = ∑ x, ∑ w, ∑ c, al G c x * co G c x * (al G c w * co G c w) :=
        sum_congr rfl fun x _ ↦ sum_congr rfl fun w _ ↦
          ((sum_congr rfl fun z _ ↦ sum_comm).trans sum_comm).trans
            (sum_congr rfl fun c _ ↦ h1 x w c)
    _ = ∑ c, (∑ x, al G c x * co G c x) ^ 2 := by
        rw [(sum_congr rfl fun x _ ↦ sum_comm).trans sum_comm]
        exact sum_congr rfl fun c _ ↦ by rw [sq, sum_mul_sum]
    _ ≤ ∑ c, Δ * ∑ x, co G c x ^ 2 := by
        refine sum_le_sum fun c _ ↦ (sum_mul_sq_le_sq_mul_sq _ _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
        refine le_trans (le_of_eq ?_) (hΔ c)
        rw [← sum_al]
        exact sum_congr rfl fun x _ ↦ by unfold al; split_ifs <;> norm_num
    _ = _ := by rw [mul_sum]

def Φ (G : SimpleGraph V) [DecidableRel G.Adj] (x z w y : V) : ℝ :=
  (if x = w then co G x w * co G z y else 0) + (if x = y then co G x w ^ 2 else 0) +
    9 * #(N G x w ∩ N G z y) + 5 * (al G x y * co G x w)

theorem Φ_nonneg (x z w y : V) : 0 ≤ Φ G x z w y := by
  have h1 := mul_nonneg (co_nonneg (G := G) x w) (co_nonneg (G := G) z y)
  have h2 := mul_nonneg (al_nonneg (G := G) x y) (co_nonneg (G := G) x w)
  unfold Φ
  split_ifs <;> positivity

def ex (G : SimpleGraph V) [DecidableRel G.Adj] (x z w y : V) : ℝ :=
  if 2 ≤ #(N G x w) ∧ 2 ≤ #(N G z y) then co G x w * co G z y else 0

theorem ex_le (hG : D.Free G) (x z w y : V) : al G x z * al G w y * ex G x z w y ≤
    al G x z * al G w y * Φ G x z w y + al G z x * al G y w * Φ G z x y w +
      (al G w y * al G x z * Φ G w y x z + al G y w * al G z x * Φ G y w z x) := by
  rw [al_symm z x, al_symm y w]
  by_cases h1 : G.Adj x z
  swap
  · simp [al, h1]
  by_cases h2 : G.Adj w y
  swap
  · simp [al, h2]
  have e1 : al G x z = 1 := by simp [al, h1]
  have e2 : al G w y = 1 := by simp [al, h2]
  rw [e1, e2]
  have p1 := Φ_nonneg (G := G) x z w y
  have p2 := Φ_nonneg (G := G) z x y w
  have p3 := Φ_nonneg (G := G) w y x z
  have p4 := Φ_nonneg (G := G) y w z x
  rw [ex]
  split_ifs with h
  swap
  · linarith
  have a0 := co_nonneg (G := G) x w
  have b0 := co_nonneg (G := G) z y
  have q0 := mul_nonneg a0 b0
  have i0 : (0 : ℝ) ≤ #(N G x w ∩ N G z y) := Nat.cast_nonneg _
  have s1 : ∀ a b : V, 0 ≤ al G a b * co G x w := fun a b ↦ mul_nonneg (al_nonneg _ _) a0
  have s2 : ∀ a b : V, 0 ≤ al G a b * co G z y := fun a b ↦ mul_nonneg (al_nonneg _ _) b0
  by_cases h3 : x = w
  · have : co G x w * co G z y ≤ Φ G x z w y := by
      have := s1 x y
      rw [Φ, ite_eq_left h3]
      split_ifs <;> nlinarith
    linarith
  by_cases h4 : z = y
  · have : co G x w * co G z y ≤ Φ G z x y w := by
      have := s2 z w
      have : (0 : ℝ) ≤ #(N G z y ∩ N G x w) := Nat.cast_nonneg _
      rw [Φ, ite_eq_left h4]
      split_ifs <;> nlinarith
    linarith
  by_cases h5 : x = y
  · have h6 : co G x w ^ 2 ≤ Φ G x z w y := by
      have := s1 x y
      rw [Φ, ite_eq_left h5]
      split_ifs <;> nlinarith
    have h7 : co G z y ^ 2 ≤ Φ G y w z x := by
      have := s2 y x
      have : (0 : ℝ) ≤ #(N G y z ∩ N G w x) := Nat.cast_nonneg _
      rw [Φ, ite_eq_left h5.symm, co_symm y z, co_symm w x]
      split_ifs <;> nlinarith
    nlinarith [sq_nonneg (co G x w - co G z y)]
  by_cases h6 : z = w
  · have h7 : co G x w ^ 2 ≤ Φ G w y x z := by
      have := s1 w z
      have : (0 : ℝ) ≤ #(N G w x ∩ N G y z) := Nat.cast_nonneg _
      rw [Φ, ite_eq_left h6.symm, co_symm y z, co_symm w x]
      split_ifs <;> nlinarith
    have h8 : co G z y ^ 2 ≤ Φ G z x y w := by
      have := s2 z w
      have : (0 : ℝ) ≤ #(N G z y ∩ N G x w) := Nat.cast_nonneg _
      rw [Φ, ite_eq_left h6]
      split_ifs <;> nlinarith
    nlinarith [sq_nonneg (co G x w - co G z y)]
  have h7 := exc hG h1 h2 h3 h4 h5 h6 h.1 h.2
  have h8 : co G x w * co G z y ≤ 9 * #(N G x w ∩ N G z y) +
      if G.Adj x y ∨ G.Adj z w then 5 * (co G x w + co G z y) else 0 := by
    unfold co
    exact_mod_cast h7
  have g1 : Φ G x z w y = 9 * #(N G x w ∩ N G z y) + 5 * (al G x y * co G x w) := by
    rw [Φ, ite_eq_right h3, ite_eq_right h5]; ring
  have g2 : 5 * (al G z w * co G z y) ≤ Φ G z x y w := by
    rw [Φ, ite_eq_right h4, ite_eq_right h6, zero_add, zero_add]
    exact le_add_of_nonneg_left (by positivity)
  have g3 : 5 * (al G z w * co G x w) ≤ Φ G w y x z := by
    rw [Φ, ite_eq_right (Ne.symm h3), ite_eq_right (Ne.symm h6), zero_add, zero_add, al_symm w z,
      co_symm w x]
    exact le_add_of_nonneg_left (by positivity)
  have g4 : 5 * (al G x y * co G z y) ≤ Φ G y w z x := by
    rw [Φ, ite_eq_right (Ne.symm h4), ite_eq_right (Ne.symm h5), zero_add, zero_add, al_symm y x,
      co_symm y z]
    exact le_add_of_nonneg_left (by positivity)
  have t1 := s1 x y
  have t2 := s1 z w
  have t3 := s2 x y
  have t4 := s2 z w
  split_ifs at h8 with h9
  · rcases h9 with h9 | h9
    · have e3 : al G x y = 1 := by simp [al, h9]
      rw [e3] at g1 g4
      linarith
    · have e3 : al G z w = 1 := by simp [al, h9]
      rw [e3] at g2 g3
      linarith
  · linarith

theorem ex_sum (hG : D.Free G) {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * ex G x z w y ≤
      64 * (Δ * ∑ x, ∑ w, co G x w ^ 2) := by
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun w _ ↦ sum_le_sum fun y _ ↦
    ex_le hG x z w y).trans ?_
  simp only [sum_add_distrib]
  rw [swap₁ fun x z w y ↦ al G x z * al G w y * Φ G x z w y,
    swap₂ fun x z w y ↦ al G x z * al G w y * Φ G x z w y,
    swap₁ fun x z w y ↦ al G w y * al G x z * Φ G w y x z,
    swap₂ fun x z w y ↦ al G x z * al G w y * Φ G x z w y]
  have h : ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * Φ G x z w y =
      ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (if x = w then co G x w * co G z y else 0) +
      ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (if x = y then co G x w ^ 2 else 0) +
      9 * ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * #(N G x w ∩ N G z y) +
      5 * ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (al G x y * co G x w) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦
      sum_congr rfl fun y _ ↦ ?_
    rw [Φ]
    ring
  rw [h]
  linarith [U₁ hΔ, U₃ hΔ, U₅ hΔ, U₆ hΔ]

theorem prod_sum (f : V → V → ℝ) : ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * f x w =
    ∑ x, ∑ w, (G.degree x : ℝ) * G.degree w * f x w := by
  refine sum_congr rfl fun x _ ↦ sum_comm.trans (sum_congr rfl fun w _ ↦ ?_)
  rw [← sum_al, ← sum_al, sum_mul_sum, sum_mul]
  exact sum_congr rfl fun z _ ↦ (sum_mul _ _ _).symm

theorem prod_sum' (f : V → V → ℝ) : ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * f z y =
    ∑ x, ∑ w, (G.degree x : ℝ) * G.degree w * f x w := by
  rw [← prod_sum]
  refine Eq.trans ?_ (swap₁ fun x z w y ↦ al G x z * al G w y * f x w)
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦
    sum_congr rfl fun y _ ↦ by rw [al_symm z x, al_symm y w]

theorem adj_sq : G.adjMatrix ℝ * G.adjMatrix ℝ = Matrix.of (co G) := by
  ext x w
  rw [Matrix.mul_apply, Matrix.of_apply, ← co_eq]
  exact sum_congr rfl fun v _ ↦ by rw [al_symm w v]; rfl

theorem pow_four (x w : V) :
    (G.adjMatrix ℝ ^ 4) x w = ∑ z, ∑ y, al G x z * al G w y * co G z y := by
  have h : G.adjMatrix ℝ ^ 4 = G.adjMatrix ℝ * ((G.adjMatrix ℝ * G.adjMatrix ℝ) * G.adjMatrix ℝ) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h, adj_sq, Matrix.mul_apply]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [al_symm w y, Matrix.of_apply, show G.adjMatrix ℝ x z = al G x z from rfl,
    show G.adjMatrix ℝ y w = al G y w from rfl]
  ring

theorem trace_six : (G.adjMatrix ℝ ^ 6).trace =
    ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (co G x w * co G z y) := by
  have h : G.adjMatrix ℝ ^ 6 = G.adjMatrix ℝ * ((G.adjMatrix ℝ * G.adjMatrix ℝ) *
      (G.adjMatrix ℝ * (G.adjMatrix ℝ * G.adjMatrix ℝ))) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h, adj_sq]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_apply, mul_sum, sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mul_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [al_symm w y, co_symm x w, Matrix.of_apply, Matrix.of_apply,
    show G.adjMatrix ℝ x z = al G x z from rfl, show G.adjMatrix ℝ y w = al G y w from rfl]
  ring

theorem trace_eight :
    (G.adjMatrix ℝ ^ 8).trace = ∑ x, ∑ w, (G.adjMatrix ℝ ^ 4) x w ^ 2 := by
  have h : G.adjMatrix ℝ ^ 8 = G.adjMatrix ℝ ^ 4 * G.adjMatrix ℝ ^ 4 := by rw [← pow_add]
  rw [h]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sq, ((G.isSymm_adjMatrix (α := ℝ)).pow 4).apply]

def qo (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V) : ℝ := if #(N G x w) = 1 then 1 else 0

theorem point (x z w y : V) :
    co G x w * co G z y ≤ co G x w + co G z y - qo G x w + ex G x z w y ∧
      co G x w * co G z y ≤ qo G x w * co G z y + qo G z y * co G x w + ex G x z w y := by
  unfold co qo ex co
  generalize #(N G x w) = a
  generalize #(N G z y) = b
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | h1
  · simp only [Nat.cast_zero]
    norm_num <;> split_ifs <;> positivity
  · simp only [Nat.cast_one]
    norm_num
    split_ifs <;> positivity
  · rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | h2
    · have : a ≠ 1 := by omega
      simp [this]
    · have : a ≠ 1 := by omega
      simp [this]
    · have h3 : a ≠ 1 := by omega
      have h4 : b ≠ 1 := by omega
      simp only [h1, h2, h3, h4, and_self, ite_true, ite_false]
      constructor <;> nlinarith

theorem X_sum : ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (qo G x w * co G z y) =
    ∑ x, ∑ w, qo G x w * (G.adjMatrix ℝ ^ 4) x w := by
  refine sum_congr rfl fun x _ ↦ sum_comm.trans (sum_congr rfl fun w _ ↦ ?_)
  rw [pow_four, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ ↦ by ring

theorem X_sum' : ∑ x, ∑ z, ∑ w, ∑ y, al G x z * al G w y * (qo G z y * co G x w) =
    ∑ x, ∑ w, qo G x w * (G.adjMatrix ℝ ^ 4) x w := by
  rw [← X_sum]
  refine Eq.trans ?_ (swap₁ fun x z w y ↦ al G x z * al G w y * (qo G x w * co G z y))
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦
    sum_congr rfl fun y _ ↦ by rw [al_symm z x, al_symm y w]

theorem facts (hG : D.Free G) [Nonempty V] {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∃ μ T W P Q X S : ℝ, 0 ≤ μ ∧ 0 ≤ S ∧ Q ≤ (Fintype.card V : ℝ) ^ 2 ∧ μ ^ 6 ≤ T ∧
      W ≤ μ ^ 4 * Fintype.card V ∧ S ≤ μ ^ 2 * Fintype.card V ∧
      2 * (#G.edgeFinset : ℝ) ≤ μ * Fintype.card V ∧
      T ≤ 2 * W - P + 6400 * Δ * (Fintype.card V : ℝ) ^ 2 ∧
      T ≤ 2 * X + 6400 * Δ * (Fintype.card V : ℝ) ^ 2 ∧ X ^ 2 ≤ Q * (μ ^ 2 * T) ∧
      ((2 * (#G.edgeFinset : ℝ)) ^ 2 - P) ^ 2 ≤ ((Fintype.card V : ℝ) ^ 2 - Q) * S ^ 2 := by
  obtain ⟨μ, h0, h1, h2, h3⟩ := spectral (A := G.adjMatrix ℝ) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_adjMatrix])
  obtain ⟨h4, h5, h6⟩ := h3 fun _ ↦ 1
  have hone (M : Matrix V V ℝ) : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (M.mulVec fun _ ↦ 1) = ∑ x, ∑ w, M x w := by
    simp [dotProduct, Matrix.mulVec]
  have hcard : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = Fintype.card V := by simp [dotProduct]
  rw [hone, hcard] at h4 h5 h6
  have hq01 (x w : V) : qo G x w = 0 ∨ qo G x w = 1 := by unfold qo; split_ifs <;> simp
  have hdeg : ∑ x, (G.degree x : ℝ) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hF : 64 * (Δ * ∑ x, ∑ w, co G x w ^ 2) ≤ 6400 * Δ * (Fintype.card V : ℝ) ^ 2 := by
    have := (sq_sum hG).1
    have hΔ0 : 0 ≤ Δ := (Nat.cast_nonneg _).trans (hΔ (Classical.arbitrary V))
    have := mul_le_mul_of_nonneg_left this hΔ0
    unfold co
    linarith
  have hE := (ex_sum hG hΔ).trans hF
  refine ⟨μ, (G.adjMatrix ℝ ^ 6).trace, ∑ x, ∑ w, (G.degree x : ℝ) * G.degree w * co G x w,
    ∑ x, ∑ w, (G.degree x : ℝ) * G.degree w * qo G x w, ∑ x, ∑ w, qo G x w,
    ∑ x, ∑ w, qo G x w * (G.adjMatrix ℝ ^ 4) x w, ∑ v, (G.degree v : ℝ) ^ 2, h0, by positivity,
    ?_, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (sum_le_sum fun x _ ↦ sum_le_sum fun w _ ↦
      (hq01 x w).elim (fun h ↦ h.trans_le zero_le_one) fun h ↦ h.le).trans (le_of_eq ?_)
    simp [sq]
  · refine le_trans (le_of_eq ?_) h4
    rw [← prod_sum']
    exact sum_congr rfl fun x _ ↦ sum_comm.trans (sum_congr rfl fun w _ ↦ (pow_four x w).symm)
  · refine le_trans (le_of_eq ?_) h5
    rw [sq, adj_sq]
    have := sum_N (G := G)
    simp only [Matrix.of_apply, co]
    exact_mod_cast this.symm
  · rw [pow_one, pow_one] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [← hdeg]
    exact sum_congr rfl fun x _ ↦ (sum_al x).symm
  · have h := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun z (_ : z ∈ univ) ↦
      sum_le_sum fun w (_ : w ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦
        mul_le_mul_of_nonneg_left (point (G := G) x z w y).1
          (mul_nonneg (al_nonneg (G := G) x z) (al_nonneg (G := G) w y))
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at h
    rw [← trace_six, prod_sum (co G), prod_sum' (co G), prod_sum (qo G)] at h
    linarith
  · have h := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun z (_ : z ∈ univ) ↦
      sum_le_sum fun w (_ : w ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦
        mul_le_mul_of_nonneg_left (point (G := G) x z w y).2
          (mul_nonneg (al_nonneg (G := G) x z) (al_nonneg (G := G) w y))
    simp only [mul_add, sum_add_distrib] at h
    rw [← trace_six, X_sum, X_sum'] at h
    linarith
  · rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [Fintype.sum_prod_type' fun x w ↦ (G.adjMatrix ℝ ^ 4) x w ^ 2, ← trace_eight]
    refine mul_le_mul (le_of_eq (sum_congr rfl fun p _ ↦ ?_)) h2 ?_ ?_
    · rcases hq01 p.1 p.2 with h | h <;> rw [h] <;> norm_num
    · rw [trace_eight]
      positivity
    · exact sum_nonneg fun p _ ↦ by rcases hq01 p.1 p.2 with h | h <;> rw [h]; norm_num
  · have e1 : (2 * (#G.edgeFinset : ℝ)) ^ 2 - ∑ x, ∑ w, (G.degree x : ℝ) * G.degree w * qo G x w =
        ∑ p : V × V, (1 - qo G p.1 p.2) * ((G.degree p.1 : ℝ) * G.degree p.2) := by
      rw [← hdeg, sq, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        ← sum_sub_distrib]
      exact sum_congr rfl fun p _ ↦ by ring
    have e2 : (Fintype.card V : ℝ) ^ 2 - ∑ x, ∑ w, qo G x w =
        ∑ p : V × V, (1 - qo G p.1 p.2) ^ 2 := by
      have : ∑ p : V × V, (1 - qo G p.1 p.2) ^ 2 = ∑ p : V × V, (1 - qo G p.1 p.2) :=
        sum_congr rfl fun p _ ↦ by rcases hq01 p.1 p.2 with h | h <;> rw [h] <;> norm_num
      rw [this, sum_sub_distrib, ← Fintype.sum_prod_type']
      simp [sq]
    have e3 : (∑ v, (G.degree v : ℝ) ^ 2) ^ 2 =
        ∑ p : V × V, ((G.degree p.1 : ℝ) * G.degree p.2) ^ 2 := by
      rw [sq, sum_mul_sum, ← Fintype.sum_prod_type']
      exact sum_congr rfl fun p _ ↦ by ring
    rw [e1, e2, e3]
    exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem trim (hG : D.Free G) {Θ : ℝ} (hΘ : 0 < Θ) : ∃ H : SimpleGraph V,
    ∃ _ : DecidableRel H.Adj, D.Free H ∧ (∀ v, (H.degree v : ℝ) ≤ Θ) ∧
      (#G.edgeFinset : ℝ) ≤ #H.edgeFinset + 10 * (Fintype.card V : ℝ) ^ 2 / Θ := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ (G.degree x : ℝ) ≤ Θ ∧ (G.degree y : ℝ) ≤ Θ
      symm := ⟨fun x y h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h ↦ h.1.ne rfl⟩ }
  have hH : H ≤ G := fun x y h ↦ h.1
  refine ⟨H, inferInstance, fun h ↦ hG (h.mono_right hH), fun v ↦ ?_, ?_⟩
  · by_cases hv : (G.degree v : ℝ) ≤ Θ
    · refine le_trans ?_ hv
      rw [← sum_al, ← sum_al]
      refine sum_le_sum fun y _ ↦ ?_
      unfold al
      split_ifs with h1 h2 <;> first | exact absurd (hH h1) h2 | norm_num
    · rw [← sum_al, sum_eq_zero fun y _ ↦ ?_]
      · exact hΘ.le
      · have : ¬H.Adj v y := fun h ↦ hv h.2.1
        simp [al, this]
  · have h1 : ∀ x y, al G x y ≤ al H x y + (if Θ < G.degree x then al G x y else 0) +
        (if Θ < G.degree y then al G y x else 0) := by
      intro x y
      rw [al_symm (G := G) y x]
      by_cases h1 : Θ < G.degree x
      · have := al_nonneg (G := H) x y
        have := al_nonneg (G := G) x y
        rw [ite_eq_left h1]
        split_ifs <;> linarith
      by_cases h2 : Θ < G.degree y
      · have := al_nonneg (G := H) x y
        rw [ite_eq_right h1, ite_eq_left h2]
        linarith
      rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
      by_cases h3 : G.Adj x y
      · have : H.Adj x y := ⟨h3, not_lt.1 h1, not_lt.1 h2⟩
        simp [al, this, h3]
      · simp only [al, h3, ite_false]
        split_ifs <;> norm_num
    have h2 := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦ h1 x y
    have h3 : ∀ x, ∑ y, (if Θ < G.degree x then al G x y else 0) ≤
        (G.degree x : ℝ) ^ 2 / Θ := by
      intro x
      split_ifs with h
      · rw [sum_al, le_div_iff₀ hΘ, sq]
        exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)
      · rw [sum_const_zero]
        positivity
    have h4 : ∑ x, ∑ y, (if Θ < G.degree x then al G x y else 0) ≤
        10 * (Fintype.card V : ℝ) ^ 2 / Θ := by
      refine (sum_le_sum fun x _ ↦ h3 x).trans ?_
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (sq_sum hG).2 hΘ.le
    have h5 (K : SimpleGraph V) [DecidableRel K.Adj] :
        ∑ x, ∑ y, al K x y = 2 * #K.edgeFinset := by
      simp_rw [sum_al]
      exact_mod_cast K.sum_degrees_eq_twice_card_edges
    simp only [sum_add_distrib] at h2
    rw [h5, h5, sum_comm (f := fun x y ↦ if Θ < G.degree y then al G y x else 0)] at h2
    linarith

theorem B_edges {n : ℕ} (hn : 10 ^ 26 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : D.Free G) : (#G.edgeFinset : ℝ) ≤ 0.656 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn' : (10 : ℝ) ^ 26 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn'
  have : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast hn0⟩⟩
  obtain ⟨H, _, hH, hd, he⟩ := trim hG (Θ := (n : ℝ) / 6400000) (by positivity)
  obtain ⟨μ, T, W, P, Q, X, S, h0, hS, hQ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := facts hH hd
  rw [Fintype.card_fin] at *
  set m : ℝ := (#H.edgeFinset : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ : ∃ c, μ ^ 2 = c * n := ⟨μ ^ 2 / n, by field_simp⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, T = τ * n ^ 3 := ⟨T / n ^ 3, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, W = w * n ^ 3 := ⟨W / n ^ 3, by field_simp⟩
  obtain ⟨p, rfl⟩ : ∃ p, P = p * n ^ 3 := ⟨P / n ^ 3, by field_simp⟩
  obtain ⟨x, rfl⟩ : ∃ x, X = x * n ^ 3 := ⟨X / n ^ 3, by field_simp⟩
  obtain ⟨q, rfl⟩ : ∃ q, Q = q * n ^ 2 := ⟨Q / n ^ 2, by field_simp⟩
  obtain ⟨s, rfl⟩ : ∃ s, S = s * n ^ 2 := ⟨S / n ^ 2, by field_simp⟩
  obtain ⟨g, hg⟩ : ∃ g, (2 * m) ^ 2 = g * n ^ 3 := ⟨(2 * m) ^ 2 / n ^ 3, by field_simp⟩
  have p2 := pow_pos hn0 2
  have p3 := pow_pos hn0 3
  have p6 := pow_pos hn0 6
  have c6 : μ ^ 6 = (c * n) ^ 3 := by rw [← hc]; ring
  have c4 : μ ^ 4 = (c * n) ^ 2 := by rw [← hc]; ring
  rw [c6] at h1
  rw [c4] at h2
  rw [hc] at h3 h7
  rw [hg] at h8
  have h9 : (2 * m) ^ 2 ≤ (μ * n) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  rw [hg, mul_pow, hc] at h9
  have key : g < 1.7212 := by
    refine numeric (c := c) (τ := τ) (w := w) (p := p) (q := q) (s := s) (x := x)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le_of_mul_le_mul_right (by linarith) p3
    · exact le_of_mul_le_mul_right (by linarith) p3
    · exact le_of_mul_le_mul_right (by linarith) p3
    · exact le_of_mul_le_mul_right (by linarith) p6
    · exact le_of_mul_le_mul_right (by linarith) p3
    · exact le_of_mul_le_mul_right (by linarith) p2
    · exact le_of_mul_le_mul_right (by linarith) p2
    · exact le_of_mul_le_mul_right (by linarith) p3
    · exact le_of_mul_le_mul_right (by linarith) p2
    · exact le_of_mul_le_mul_right (by linarith) p6
  set r := √(n : ℝ)
  have hr : r ^ 2 = n := Real.sq_sqrt hn0.le
  have hr3 : (n : ℝ) ^ (3 / 2 : ℝ) = r ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num, Real.rpow_mul hn0.le, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
  have hr0 : (10 : ℝ) ^ 13 ≤ r := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hn')
  rw [hr3]
  by_contra! h
  have e1 : 10 * (n : ℝ) ^ 2 / (n / 6400000) = 64000000 * r ^ 2 := by
    rw [hr]
    field_simp
    norm_num
  rw [e1] at he
  have e2 : 64000000 * r ^ 2 ≤ 0.00001 * r ^ 3 := by nlinarith [sq_nonneg r]
  have e3 : 1.31198 * r ^ 3 ≤ 2 * m := by linarith
  have e4 : (1.31198 * r ^ 3) ^ 2 ≤ (2 * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) e3 2
  have e5 : (1.31198 * r ^ 3) ^ 2 = 1.31198 ^ 2 * (n : ℝ) ^ 3 := by rw [← hr]; ring
  rw [e5, hg] at e4
  have e6 := le_of_mul_le_mul_right e4 p3
  norm_num at e6 key
  linarith

theorem upper_bounds :
    (∀ t : ℕ, 2 ≤ t → Even t → ∃ K : ℝ, ∀ n : ℕ,
      (extremalNumber n (glued t) : ℝ) ≤ √t / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + K * n) ∧
    ∀ᶠ n : ℕ in atTop, (extremalNumber n D : ℝ) ≤ 0.656 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  refine ⟨fun t h2 ht ↦
    ⟨(2 + (2 * t + 1) + (2 * t + 1) * (2 * t * (2 * t + 2))) / 2, fun n ↦ ?_⟩, ?_⟩
  · have h := extremalNumber_le_iff_of_nonneg (V := Fin n) (glued t)
      (m := √t / 2 * (n : ℝ) ^ (3 / 2 : ℝ) +
        (2 + (2 * t + 1) + (2 * t + 1) * (2 * t * (2 * t + 2))) / 2 * n) (by positivity)
    rw [Fintype.card_fin] at h
    refine h.2 fun G _ hG ↦ ?_
    simpa only [Fintype.card_fin] using A_edges hG ht h2
  · filter_upwards [eventually_ge_atTop (10 ^ 26)] with n hn
    have h := extremalNumber_le_iff_of_nonneg (V := Fin n) D
      (m := 0.656 * (n : ℝ) ^ (3 / 2 : ℝ)) (by positivity)
    rw [Fintype.card_fin] at h
    exact h.2 fun G _ hG ↦ B_edges hn hG

def bg {α β : Type*} (r : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl a, .inr b => r a b
    | .inr b, .inl a => r a b
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem bg_copy {α β : Type*} {r : α → β → Prop} {a : α → V} {b : β → V} (ha : a.Injective)
    (hb : b.Injective) (hab : ∀ i j, a i ≠ b j) (h : ∀ i j, r i j → G.Adj (a i) (b j)) :
    bg r ⊑ G := by
  refine ⟨⟨⟨Sum.elim a b, ?_⟩, ha.sumElim hb hab⟩⟩
  rintro (i | i) (j | j) hij
  · exact hij.elim
  · exact h i j hij
  · exact (h j i hij).symm
  · exact hij.elim

def Qv : SimpleGraph (Fin 3 ⊕ Fin 4) := bg fun i j ↦ j ≠ i.succ

def Cube : SimpleGraph (Fin 4 ⊕ Fin 4) := bg fun i j ↦ i ≠ j

def miss (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a : V) : Finset V :=
  {b ∈ B | ¬G.Adj a b}

theorem sum_miss {A B : Finset V} (h : G.IsBipartiteWith ↑A ↑B) :
    ∑ a ∈ A, #(miss G B a) + #G.edgeFinset = #A * #B := by
  rw [← isBipartiteWith_sum_degrees_eq_card_edges h, ← sum_add_distrib, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset h ha, add_comm]
  exact card_filter_add_card_filter_not _

theorem K_rows {B : Finset V} (L M : Finset V) {s t : ℕ} (hL : #L = s)
    (hM : ∀ a ∈ L, miss G B a ⊆ M) (h : #M + t ≤ #B) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G := by
  have h1 := le_card_sdiff M B
  obtain ⟨R, hR, hR'⟩ := exists_subset_card_eq (show t ≤ #(B \ M) by omega)
  refine completeBipartiteGraph_isContained_iff.2 ⟨L, R, by simpa using hL, by simpa using hR',
    fun a ha b hb ↦ ?_⟩
  have h2 := mem_sdiff.1 (hR hb)
  by_contra h3
  exact h2.2 (hM a ha (mem_filter.2 ⟨h2.1, h3⟩))

omit [Fintype V] in
theorem adj_of_miss {B : Finset V} {a c b : V} (h : miss G B a = {c}) (hb : b ∈ B) (hbc : b ≠ c) :
    G.Adj a b := by
  by_contra h1
  have : b ∈ miss G B a := mem_filter.2 ⟨hb, h1⟩
  rw [h, mem_singleton] at this
  exact hbc this

omit [Fintype V] [DecidableRel G.Adj] in
theorem J_copy {a₁ a₂ a₃ b₁ b₂ b₃ b₄ : V} (hn : [a₁, a₂, a₃, b₁, b₂, b₃, b₄].Nodup)
    (h₁ : G.Adj a₃ b₁) (h₂ : G.Adj a₃ b₂) (h₃ : G.Adj a₃ b₃) (h₄ : G.Adj a₃ b₄)
    (h₅ : G.Adj a₁ b₂) (h₆ : G.Adj a₁ b₃) (h₇ : G.Adj a₁ b₄) (h₈ : G.Adj a₂ b₁)
    (h₉ : G.Adj a₂ b₃) (h₀ : G.Adj a₂ b₄) : K34MinusTwoDisjointEdges ⊑ G := by
  refine isContained_iff_exists_le_comap.2 ⟨⟨_, List.nodup_iff_injective_get.1 hn⟩, ?_⟩
  rw [K34MinusTwoDisjointEdges, fromEdgeSet_le]
  rintro e ⟨he, -⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀]

omit [Fintype V] in
theorem rows {A : Finset V} {k : ℕ} (h : #A = k) : ∃ a : Fin k → V, a.Injective ∧
    (∀ i, a i ∈ A) ∧ ∀ f : V → ℕ, ∑ x ∈ A, f x = ∑ i, f (a i) := by
  let e := (A.equivFinOfCardEq h).symm
  refine ⟨fun i ↦ e i, Subtype.val_injective.comp e.injective, fun i ↦ (e i).2, fun f ↦ ?_⟩
  rw [← sum_coe_sort A f]
  exact (Equiv.sum_comp e fun x : A ↦ f x).symm

theorem class11 {A B : Finset V} (h : G.IsBipartiteWith ↑A ↑B) (hc : #A + #B = 8)
    (hAB : #A ≤ #B) (he : #G.edgeFinset = 11) :
    completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G ∨ Qv ⊑ G := by
  by_contra hn
  simp only [not_or] at hn
  have hs := sum_miss h
  rw [he] at hs
  have hp : ∀ a a', a ≠ a' → ∀ M, miss G B a ⊆ M → miss G B a' ⊆ M → #B < #M + 3 := by
    intro a a' haa M h1 h2
    by_contra! h3
    exact hn.1 (K_rows {a, a'} M (card_pair haa) (by simp [h1, h2]) h3)
  have hp' : ∀ a a', a ≠ a' → #B < #(miss G B a) + #(miss G B a') + 3 := fun a a' haa ↦
    (hp a a' haa _ subset_union_left subset_union_right).trans_le
      (Nat.add_le_add_right (card_union_le _ _) 3)
  have hdis : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb hab ↦
    Set.disjoint_left.1 h.disjoint (mem_coe.2 ha) (mem_coe.2 (hab ▸ hb))
  obtain ⟨k, hk⟩ : ∃ k, #A = k := ⟨_, rfl⟩
  obtain ⟨a, ha, haA, hf⟩ := rows hk
  rw [hf] at hs
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · simp [hk] at hs
  · rw [hk] at hs
    omega
  · have := hp' _ _ (ha.ne (show (0 : Fin 2) ≠ 1 by decide))
    rw [Fin.sum_univ_two, hk] at hs
    omega
  · have := hp' _ _ (ha.ne (show (0 : Fin 3) ≠ 1 by decide))
    have := hp' _ _ (ha.ne (show (0 : Fin 3) ≠ 2 by decide))
    have := hp' _ _ (ha.ne (show (1 : Fin 3) ≠ 2 by decide))
    rw [Fin.sum_univ_three, hk] at hs
    omega
  have sub : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → #(miss G B (a i)) = 1 → #(miss G B (a j)) = 1 →
      #(miss G B (a l)) = 1 → False := by
    intro i j l hij hil hjl h1 h2 h3
    obtain ⟨c₁, h1⟩ := card_eq_one.1 h1
    obtain ⟨c₂, h2⟩ := card_eq_one.1 h2
    obtain ⟨c₃, h3⟩ := card_eq_one.1 h3
    have hB : ∀ {x c}, miss G B x = {c} → c ∈ B := fun hx ↦
      (mem_filter.1 (hx ▸ mem_singleton_self _ : _ ∈ miss G B _)).1
    have hne : ∀ {x y c d}, x ≠ y → miss G B x = {c} → miss G B y = {d} → c ≠ d := by
      rintro x y c d hxy hx hy rfl
      have := hp _ _ hxy {c} hx.subset hy.subset
      rw [card_singleton] at this
      omega
    have h12 := hne (ha.ne hij) h1 h2
    have h13 := hne (ha.ne hil) h1 h3
    have h23 := hne (ha.ne hjl) h2 h3
    have := le_card_sdiff {c₁, c₂, c₃} B
    have := card_le_three (a := c₁) (b := c₂) (c := c₃)
    obtain ⟨c₀, hc₀⟩ := card_pos.1 (show 0 < #(B \ {c₁, c₂, c₃}) by omega)
    simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at hc₀
    have b₁ := hB h1
    have b₂ := hB h2
    have b₃ := hB h3
    refine hn.2 (bg_copy (a := ![a i, a j, a l]) (b := ![c₀, c₁, c₂, c₃]) ?_ ?_ ?_ ?_)
    · have := ha.ne hij
      have := ha.ne hil
      have := ha.ne hjl
      intro x y
      fin_cases x <;> fin_cases y <;> simp <;> grind
    · intro x y
      fin_cases x <;> fin_cases y <;> simp <;> grind
    · intro x y
      have hx : ![a i, a j, a l] x ∈ A := by fin_cases x <;> simp [haA]
      have hy : ![c₀, c₁, c₂, c₃] y ∈ B := by fin_cases y <;> simp [*]
      exact hdis _ hx _ hy
    · intro x y hxy
      have hy : ![c₀, c₁, c₂, c₃] y ∈ B := by fin_cases y <;> simp [*]
      fin_cases x
      · refine adj_of_miss h1 hy ?_
        fin_cases y <;> simp_all <;> grind
      · refine adj_of_miss h2 hy ?_
        fin_cases y <;> simp_all <;> grind
      · refine adj_of_miss h3 hy ?_
        fin_cases y <;> simp_all <;> grind
  have p₁ := hp' _ _ (ha.ne (show (0 : Fin 4) ≠ 1 by decide))
  have p₂ := hp' _ _ (ha.ne (show (0 : Fin 4) ≠ 2 by decide))
  have p₃ := hp' _ _ (ha.ne (show (0 : Fin 4) ≠ 3 by decide))
  have p₄ := hp' _ _ (ha.ne (show (1 : Fin 4) ≠ 2 by decide))
  have p₅ := hp' _ _ (ha.ne (show (1 : Fin 4) ≠ 3 by decide))
  have p₆ := hp' _ _ (ha.ne (show (2 : Fin 4) ≠ 3 by decide))
  rw [Fin.sum_univ_four, hk] at hs
  have s₀ := sub 0 1 2 (by decide) (by decide) (by decide)
  have s₁ := sub 0 1 3 (by decide) (by decide) (by decide)
  have s₂ := sub 0 2 3 (by decide) (by decide) (by decide)
  have s₃ := sub 1 2 3 (by decide) (by decide) (by decide)
  by_cases e₀ : #(miss G B (a 0)) = 1 <;> by_cases e₁ : #(miss G B (a 1)) = 1 <;>
    by_cases e₂ : #(miss G B (a 2)) = 1 <;> by_cases e₃ : #(miss G B (a 3)) = 1 <;>
    first | exact s₀ e₀ e₁ e₂ | exact s₁ e₀ e₁ e₃ | exact s₂ e₀ e₂ e₃ | exact s₃ e₁ e₂ e₃ | omega

theorem J_rows {A B : Finset V} (h : G.IsBipartiteWith ↑A ↑B) {p q o c d : V} (hp : p ∈ A)
    (hq : q ∈ A) (ho : o ∈ A) (hpq : p ≠ q) (hpo : p ≠ o) (hqo : q ≠ o) (hc : miss G B p = {c})
    (hd : miss G B q = {d}) (hcd : c ≠ d) (hoc : c ∉ miss G B o) (hod : d ∉ miss G B o)
    (hB : 4 + #(miss G B o) ≤ #B) : K34MinusTwoDisjointEdges ⊑ G := by
  have hB' : ∀ {x c}, miss G B x = {c} → c ∈ B := fun hx ↦
    (mem_filter.1 (hx ▸ mem_singleton_self _ : _ ∈ miss G B _)).1
  have hdis : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb hab ↦
    Set.disjoint_left.1 h.disjoint (mem_coe.2 ha) (mem_coe.2 (hab ▸ hb))
  have ho' : ∀ b ∈ B, b ∉ miss G B o → G.Adj o b := fun b hb h1 ↦ by
    by_contra h2
    exact h1 (mem_filter.2 ⟨hb, h2⟩)
  have h1 := le_card_sdiff (insert c (insert d (miss G B o))) B
  have h2 := card_insert_le c (insert d (miss G B o))
  have h3 := card_insert_le d (miss G B o)
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.1
    (show 1 < #(B \ insert c (insert d (miss G B o))) by omega)
  simp only [Finset.mem_sdiff, mem_insert, not_or] at he hf
  have hcB := hB' hc
  have hdB := hB' hd
  refine J_copy (a₁ := p) (a₂ := q) (a₃ := o) (b₁ := c) (b₂ := d) (b₃ := e) (b₄ := f) ?_
    (ho' _ hcB hoc) (ho' _ hdB hod) (ho' _ he.1 he.2.2.2) (ho' _ hf.1 hf.2.2.2)
    (adj_of_miss hc hdB hcd.symm) (adj_of_miss hc he.1 he.2.1) (adj_of_miss hc hf.1 hf.2.1)
    (adj_of_miss hd hcB hcd) (adj_of_miss hd he.1 he.2.2.1) (adj_of_miss hd hf.1 hf.2.2.1)
  grind

theorem full_row {A B : Finset V} (h : G.IsBipartiteWith ↑A ↑B) (hA : #A = 4) (hB : #B = 4)
    (he : #G.edgeFinset = 12) {o : V} (ho : o ∈ A) (hm : miss G B o = ∅) :
    completeBipartiteGraph (Fin 2) (Fin 4) ⊑ G ∨ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G ∨
      K34MinusTwoDisjointEdges ⊑ G := by
  by_contra hn
  simp only [not_or] at hn
  have hs := sum_miss h
  rw [he, hA, hB, ← add_sum_erase _ _ ho, hm, card_empty] at hs
  obtain ⟨x, y, z, hxy, hxz, hyz, hE⟩ := card_eq_three.1
    (show #(A.erase o) = 3 by rw [card_erase_of_mem ho, hA])
  have hx : x ∈ A.erase o := by simp [hE]
  have hy : y ∈ A.erase o := by simp [hE]
  have hz : z ∈ A.erase o := by simp [hE]
  rw [mem_erase] at hx hy hz
  rw [hE, sum_insert (by simp [hxy, hxz]), sum_pair hyz] at hs
  have hp : ∀ p, p ≠ o → 0 < #(miss G B p) := by
    intro p hp
    by_contra! h1
    rw [Nat.le_zero, card_eq_zero] at h1
    exact hn.1 (K_rows (B := B) {p, o} ∅ (card_pair hp) (by simp [h1, hm]) (by simp [hB]))
  have sub : ∀ p q, p ∈ A → q ∈ A → p ≠ o → q ≠ o → p ≠ q → #(miss G B p) = 1 →
      #(miss G B q) = 1 → False := by
    intro p q hpA hqA hpo hqo hpq h1 h2
    obtain ⟨c, h1⟩ := card_eq_one.1 h1
    obtain ⟨d, h2⟩ := card_eq_one.1 h2
    by_cases hcd : c = d
    · subst hcd
      exact hn.2.1 (K_rows (B := B) {p, q, o} {c} (card_eq_three.2 ⟨p, q, o, hpq, hpo, hqo, rfl⟩)
        (by simp [h1, h2, hm]) (by simp [hB]))
    · exact hn.2.2 (J_rows h hpA hqA ho hpq hpo hqo h1 h2 hcd (by simp [hm]) (by simp [hm])
        (by simp [hm, hB]))
  have h1 := hp x hx.1
  have h2 := hp y hy.1
  have h3 := hp z hz.1
  have s₀ := sub x y hx.2 hy.2 hx.1 hy.1 hxy
  have s₁ := sub x z hx.2 hz.2 hx.1 hz.1 hxz
  have s₂ := sub y z hy.2 hz.2 hy.1 hz.1 hyz
  by_cases e₀ : #(miss G B x) = 1 <;> by_cases e₁ : #(miss G B y) = 1 <;>
    by_cases e₂ : #(miss G B z) = 1 <;>
    first | exact s₀ e₀ e₁ | exact s₁ e₀ e₂ | exact s₂ e₁ e₂ | omega

theorem class12 {A B : Finset V} (h : G.IsBipartiteWith ↑A ↑B) (hc : #A + #B = 8)
    (hAB : #A ≤ #B) (he : #G.edgeFinset = 12) :
    completeBipartiteGraph (Fin 2) (Fin 4) ⊑ G ∨ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G ∨
      K34MinusTwoDisjointEdges ⊑ G ∨ Cube ⊑ G := by
  by_contra hn
  simp only [not_or] at hn
  have hs := sum_miss h
  have hs' := sum_miss h.symm
  rw [he] at hs hs'
  have hp : ∀ a a', a ≠ a' → ∀ M, miss G B a ⊆ M → miss G B a' ⊆ M → #B < #M + 4 := by
    intro a a' haa M h1 h2
    by_contra! h3
    exact hn.1 (K_rows {a, a'} M (card_pair haa) (by simp [h1, h2]) h3)
  have hp' : ∀ a a', a ≠ a' → #B < #(miss G B a) + #(miss G B a') + 4 := fun a a' haa ↦
    (hp a a' haa _ subset_union_left subset_union_right).trans_le
      (Nat.add_le_add_right (card_union_le _ _) 4)
  have hdis : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb hab ↦
    Set.disjoint_left.1 h.disjoint (mem_coe.2 ha) (mem_coe.2 (hab ▸ hb))
  obtain ⟨k, hk⟩ : ∃ k, #A = k := ⟨_, rfl⟩
  obtain ⟨a, ha, haA, hf⟩ := rows hk
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · simp [hk] at hs
  · rw [hk] at hs
    omega
  · have := hp' _ _ (ha.ne (show (0 : Fin 2) ≠ 1 by decide))
    rw [hf, Fin.sum_univ_two, hk] at hs
    omega
  · have := hp' _ _ (ha.ne (show (0 : Fin 3) ≠ 1 by decide))
    have := hp' _ _ (ha.ne (show (0 : Fin 3) ≠ 2 by decide))
    have := hp' _ _ (ha.ne (show (1 : Fin 3) ≠ 2 by decide))
    rw [hf, Fin.sum_univ_three, hk] at hs
    obtain ⟨c₁, h1⟩ := card_eq_one.1 (show #(miss G B (a 0)) = 1 by omega)
    obtain ⟨c₂, h2⟩ := card_eq_one.1 (show #(miss G B (a 1)) = 1 by omega)
    obtain ⟨c₃, h3⟩ := card_eq_one.1 (show #(miss G B (a 2)) = 1 by omega)
    have hne : ∀ {x y c d}, x ≠ y → miss G B x = {c} → miss G B y = {d} → c ≠ d := by
      rintro x y c d hxy hx hy rfl
      have := hp _ _ hxy {c} hx.subset hy.subset
      rw [card_singleton] at this
      omega
    refine hn.2.2.1 (J_rows h (haA 0) (haA 1) (haA 2) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) h1 h2 (hne (ha.ne (by decide)) h1 h2) ?_ ?_ ?_)
    · rw [h3, mem_singleton]
      exact hne (ha.ne (by decide)) h1 h3
    · rw [h3, mem_singleton]
      exact hne (ha.ne (by decide)) h2 h3
    · rw [h3, card_singleton]
      omega
  have hB : #B = 4 := by omega
  have pos : ∀ x ∈ A, 1 ≤ #(miss G B x) := by
    intro x hx
    by_contra! h1
    rw [Nat.lt_one_iff, card_eq_zero] at h1
    have := full_row h hk hB he hx h1
    tauto
  have pos' : ∀ x ∈ B, 1 ≤ #(miss G A x) := by
    intro x hx
    by_contra! h1
    rw [Nat.lt_one_iff, card_eq_zero] at h1
    have := full_row h.symm hB hk he hx h1
    tauto
  have h1 : ∀ i, #(miss G B (a i)) = 1 := by
    rw [hf, Fin.sum_univ_four, hk, hB] at hs
    have := pos _ (haA 0)
    have := pos _ (haA 1)
    have := pos _ (haA 2)
    have := pos _ (haA 3)
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  choose c hc' using fun i ↦ card_eq_one.1 (h1 i)
  have hcB (i) : c i ∈ B ∧ ¬G.Adj (a i) (c i) :=
    mem_filter.1 (hc' i ▸ mem_singleton_self _ : c i ∈ miss G B (a i))
  have hci : c.Injective := by
    intro i j hij
    by_contra hne
    have h2 : 1 < #(miss G A (c i)) := by
      refine one_lt_card.2 ⟨a i, mem_filter.2 ⟨haA i, fun h ↦ (hcB i).2 h.symm⟩, a j,
        mem_filter.2 ⟨haA j, fun h ↦ (hcB j).2 (hij ▸ h.symm)⟩, ha.ne hne⟩
    have h3 := sum_lt_sum (f := fun _ ↦ 1) pos' ⟨c i, (hcB i).1, h2⟩
    rw [sum_const, smul_eq_mul, hB] at h3
    rw [hk, hB] at hs'
    omega
  exact hn.2.2.2 (bg_copy ha hci (fun i j ↦ hdis _ (haA i) _ (hcB j).1) fun i j hij ↦
    adj_of_miss (hc' i) (hcB j).1 (hci.ne hij.symm))

theorem no_c4 {W : Type*} {H : SimpleGraph W}
    (h : (completeBipartiteGraph (Fin 2) (Fin 2)).Free H) {a b c d : W} (h₁ : H.Adj a b)
    (h₂ : H.Adj b c) (h₃ : H.Adj c d) (h₄ : H.Adj d a) : a = c ∨ b = d := by
  classical
  by_contra hn
  rw [not_or] at hn
  refine h (completeBipartiteGraph_isContained_iff.2
    ⟨{a, c}, {b, d}, by simp [card_pair hn.1], by simp [card_pair hn.2], ?_⟩)
  intro x hx y hy
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [h₁, h₄.symm, h₂.symm, h₃]

def blow {m : ℕ} (H : SimpleGraph (Fin m)) (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ∃ (hi : i.1 / 2 < m) (hj : j.1 / 2 < m), H.Adj ⟨i.1 / 2, hi⟩ ⟨j.1 / 2, hj⟩
  symm := ⟨fun _ _ ⟨hi, hj, h⟩ ↦ ⟨hj, hi, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩

theorem blow_free {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : (completeBipartiteGraph (Fin 2) (Fin 2)).Free H) (n : ℕ) : Qv.Free (blow H n) := by
  rintro ⟨f⟩
  have ha : ∀ i j, j ≠ i.succ → (blow H n).Adj (f (.inl i)) (f (.inr j)) := fun i j hij ↦
    f.toHom.map_adj (v := .inl i) (w := .inr j) hij
  have hc : ∀ i j k l, (blow H n).Adj i j → (blow H n).Adj j k → (blow H n).Adj k l →
      (blow H n).Adj l i → i.1 / 2 = k.1 / 2 ∨ j.1 / 2 = l.1 / 2 := by
    rintro i j k l ⟨_, _, h1⟩ ⟨_, _, h2⟩ ⟨_, _, h3⟩ ⟨_, _, h4⟩
    simpa only [Fin.mk.injEq] using no_c4 h h1 h2 h3 h4
  have hl : ∀ i j, i ≠ j → (f (.inl i)).1 ≠ (f (.inl j)).1 := fun i j hij h ↦
    hij (Sum.inl_injective (f.injective (Fin.ext h)))
  have hr : ∀ i j, i ≠ j → (f (.inr i)).1 ≠ (f (.inr j)).1 := fun i j hij h ↦
    hij (Sum.inr_injective (f.injective (Fin.ext h)))
  have c₁ := hc _ _ _ _ (ha 1 0 (by decide)).symm (ha 1 1 (by decide)) (ha 2 1 (by decide)).symm
    (ha 2 0 (by decide))
  have c₂ := hc _ _ _ _ (ha 0 0 (by decide)).symm (ha 0 2 (by decide)) (ha 2 2 (by decide)).symm
    (ha 2 0 (by decide))
  have c₃ := hc _ _ _ _ (ha 0 0 (by decide)).symm (ha 0 3 (by decide)) (ha 1 3 (by decide)).symm
    (ha 1 0 (by decide))
  have := hl 0 1 (by decide)
  have := hl 0 2 (by decide)
  have := hl 1 2 (by decide)
  have := hr 0 1 (by decide)
  have := hr 0 2 (by decide)
  have := hr 0 3 (by decide)
  have := hr 1 2 (by decide)
  have := hr 1 3 (by decide)
  have := hr 2 3 (by decide)
  omega

theorem card_pairs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #({p | G.Adj p.1 p.2} : Finset (V × V)) = 2 * #G.edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges, ← univ_product_univ, card_filter, sum_product]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]

theorem blow_edges {m n : ℕ} (hmn : 2 * m ≤ n) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    [DecidableRel (blow H n).Adj] : 4 * #H.edgeFinset ≤ #(blow H n).edgeFinset := by
  have h := card_le_card_of_injOn
    (s := ({p | H.Adj p.1 p.2} : Finset (Fin m × Fin m)) ×ˢ (univ : Finset (Fin 2 × Fin 2)))
    (t := ({p | (blow H n).Adj p.1 p.2} : Finset (Fin n × Fin n)))
    (fun q ↦ (⟨2 * q.1.1 + q.2.1, by omega⟩, ⟨2 * q.1.2 + q.2.2, by omega⟩)) ?_ ?_
  · rw [card_product, card_pairs, card_pairs, card_univ, Fintype.card_prod, Fintype.card_fin] at h
    omega
  · rintro ⟨⟨a, b⟩, s, t⟩ hq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true]
      at hq ⊢
    have e₁ : (2 * a.1 + s.1) / 2 = a.1 := by omega
    have e₂ : (2 * b.1 + t.1) / 2 = b.1 := by omega
    refine ⟨by simp only [e₁]; exact a.2, by simp only [e₂]; exact b.2, ?_⟩
    simpa only [e₁, e₂] using hq
  · rintro ⟨⟨a, b⟩, s, t⟩ - ⟨⟨a', b'⟩, s', t'⟩ - h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢
    omega

theorem ex_Qv (n : ℕ) : 4 * extremalNumber (n / 2) (completeBipartiteGraph (Fin 2) (Fin 2)) ≤
    extremalNumber n Qv := by
  classical
  obtain ⟨H, _, hH⟩ := exists_isExtremal_free (V := Fin (n / 2))
    (H := completeBipartiteGraph (Fin 2) (Fin 2)) (by
      intro h
      have : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inr 0) := by simp
      rw [h] at this
      exact this)
  rw [isExtremal_free_iff, Fintype.card_fin] at hH
  rw [← hH.2]
  refine (blow_edges (n := n) (by omega) H).trans ?_
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber (blow_free hH.1 n)

theorem nonbip {W : Type*} {G : SimpleGraph W} (h : ¬G.IsBipartite) (n : ℕ) :
    n / 2 * (n - n / 2) ≤ extremalNumber n G := by
  classical
  have hF : G.Free (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))) := fun ⟨f⟩ ↦
    h (.of_hom f.toHom (IsBipartite.completeBipartiteGraph _ _))
  have h1 := card_edgeFinset_le_extremalNumber hF
  have h2 := encard_edgeSet_completeBipartiteGraph (W₁ := Fin (n / 2)) (W₂ := Fin (n - n / 2))
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin] at h2
  have h3 : #(completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))).edgeFinset =
      n / 2 * (n - n / 2) := by exact_mod_cast h2
  rwa [h3, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    show n / 2 + (n - n / 2) = n by omega] at h1

def Qe : SimpleGraph (Fin 4 ⊕ Fin 4) := bg fun i j ↦ i ≠ j ∧ ¬(i = 0 ∧ j = 1)

theorem cube_edge {n : ℕ} (hn : 8 ≤ n) : extremalNumber n Qe + 1 ≤ extremalNumber n Cube := by
  classical
  obtain ⟨H, _, hH⟩ := exists_isExtremal_free (V := Fin n) (H := Qe) (by
      intro h
      have : Qe.Adj (.inl 2) (.inr 0) := by simp [Qe, bg]
      rw [h] at this
      exact this)
  rw [isExtremal_free_iff, Fintype.card_fin] at hH
  obtain ⟨u, v, huv, hna⟩ : ∃ u v, u ≠ v ∧ ¬H.Adj u v := by
    by_contra! h
    refine hH.1 (bg_copy (a := fun i : Fin 4 ↦ (⟨i, by omega⟩ : Fin n))
      (b := fun j : Fin 4 ↦ (⟨4 + j, by omega⟩ : Fin n)) ?_ ?_ ?_ fun i j _ ↦ h _ _ ?_)
    · intro i j hij
      simpa [Fin.ext_iff] using hij
    · intro i j hij
      simpa [Fin.ext_iff] using hij
    · intro i j hij
      simp only [Fin.mk.injEq] at hij
      omega
    · intro hij
      simp only [Fin.mk.injEq] at hij
      omega
  have hF : Cube.Free (H ⊔ edge u v) := by
    rintro ⟨f⟩
    have hl : ∀ {i j}, f (.inl i) = f (.inl j) → i = j := fun h ↦
      Sum.inl_injective (f.injective h)
    have hr : ∀ {i j}, f (.inr i) = f (.inr j) → i = j := fun h ↦
      Sum.inr_injective (f.injective h)
    have hlr : ∀ {i j}, f (.inl i) ≠ f (.inr j) := fun h ↦ Sum.inl_ne_inr (f.injective h)
    have ha : ∀ i j, i ≠ j → ¬H.Adj (f (.inl i)) (f (.inr j)) →
        f (.inl i) = u ∧ f (.inr j) = v ∨ f (.inl i) = v ∧ f (.inr j) = u := by
      intro i j hij h
      have h1 : (H ⊔ edge u v).Adj (f (.inl i)) (f (.inr j)) :=
        f.toHom.map_adj (v := .inl i) (w := .inr j) hij
      rw [sup_adj, edge_adj] at h1
      exact (h1.resolve_left h).1
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), ∀ a b, a ≠ b → ¬(a = 0 ∧ b = 1) →
        H.Adj (f (.inl (σ a))) (f (.inr (σ b))) := by
      by_cases hex : ∃ i j, i ≠ j ∧ ¬H.Adj (f (.inl i)) (f (.inr j))
      · obtain ⟨i, j, hij, h1⟩ := hex
        have hτ : Equiv.swap 0 i j ≠ 0 := by
          intro h
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
          exact hij h.symm
        refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j), fun a b hab hab' ↦ ?_⟩
        set σ := Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j) with hσ
        have s0 : σ 0 = i := by
          rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hτ.symm,
            Equiv.swap_apply_left]
        have s1 : σ 1 = j := by
          rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
        by_contra h2
        have p1 := ha _ _ hij h1
        have p2 := ha _ _ (σ.injective.ne hab) h2
        rcases p1 with ⟨p1, p1'⟩ | ⟨p1, p1'⟩ <;> rcases p2 with ⟨p2, p2'⟩ | ⟨p2, p2'⟩
        · exact hab' ⟨σ.injective ((hl (p2.trans p1.symm)).trans s0.symm),
            σ.injective ((hr (p2'.trans p1'.symm)).trans s1.symm)⟩
        · exact hlr (p2.trans p1'.symm)
        · exact hlr (p2.trans p1'.symm)
        · exact hab' ⟨σ.injective ((hl (p2.trans p1.symm)).trans s0.symm),
            σ.injective ((hr (p2'.trans p1'.symm)).trans s1.symm)⟩
      · push Not at hex
        exact ⟨1, fun a b hab _ ↦ hex a b hab⟩
    exact hH.1 (bg_copy (a := fun i ↦ f (.inl (σ i))) (b := fun j ↦ f (.inr (σ j)))
      (fun i j h ↦ σ.injective (hl h)) (fun i j h ↦ σ.injective (hr h)) (fun _ _ ↦ hlr)
      fun a b h ↦ hσ a b h.1 h.2)
  have h1 := card_edgeFinset_le_extremalNumber hF
  have h2 := card_edgeFinset_sup_edge H hna huv
  rw [hH.2] at h2
  rw [Fintype.card_fin] at h1
  rw [← h2]
  convert h1

theorem min_le {W : Type*} {G : SimpleGraph W} {G' : SimpleGraph (Fin 8)} {n l : ℕ} (h : G' ⊑ G)
    (hl : G'.edgeSet.ncard = l) : minExtremalNumber n 8 l ≤ extremalNumber n G :=
  (iInf₂_le G' hl).trans (by exact_mod_cast h.extremalNumber_le)

theorem min_eq {G' : SimpleGraph (Fin 8)} {l : ℕ} (hl : G'.edgeSet.ncard = l) (n : ℕ) :
    ∃ G : SimpleGraph (Fin 8), G.edgeSet.ncard = l ∧
      minExtremalNumber n 8 l = extremalNumber n G := by
  have : Nonempty {G : SimpleGraph (Fin 8) // G.edgeSet.ncard = l} := ⟨⟨G', hl⟩⟩
  obtain ⟨G, hG⟩ := ciInf_mem fun G : {G : SimpleGraph (Fin 8) // G.edgeSet.ncard = l} ↦
    (extremalNumber n G.1 : ℕ∞)
  refine ⟨G.1, G.2, ?_⟩
  rw [minExtremalNumber, iInf_subtype']
  exact hG.symm

theorem ncard_from (s : Finset (Sym2 (Fin 8))) (hs : ∀ e ∈ s, ¬e.IsDiag) :
    (fromEdgeSet (s : Set (Sym2 (Fin 8)))).edgeSet.ncard = #s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left.2, Set.ncard_coe_finset]
  exact Set.disjoint_left.2 fun e he h ↦ hs e he h

theorem D_ncard : D.edgeSet.ncard = 10 := by
  have := ncard_from {s(0, 2), s(1, 3), s(0, 4), s(0, 5), s(1, 4), s(1, 5), s(2, 6), s(2, 7),
    s(3, 6), s(3, 7)} (by decide)
  push_cast at this
  exact this

def L' : SimpleGraph (Fin 8) := fromEdgeSet (({s(0, 1), s(0, 4), s(0, 5), s(0, 6), s(0, 7),
  s(1, 2), s(1, 3), s(2, 4), s(2, 5), s(3, 6), s(3, 7)} : Finset (Sym2 (Fin 8))) : Set _)

def Qe' : SimpleGraph (Fin 8) := fromEdgeSet (({s(0, 6), s(0, 7), s(1, 4), s(1, 6), s(1, 7),
  s(2, 4), s(2, 5), s(2, 7), s(3, 4), s(3, 5), s(3, 6)} : Finset (Sym2 (Fin 8))) : Set _)

def Cube' : SimpleGraph (Fin 8) := fromEdgeSet (({s(0, 5), s(0, 6), s(0, 7), s(1, 4), s(1, 6),
  s(1, 7), s(2, 4), s(2, 5), s(2, 7), s(3, 4), s(3, 5), s(3, 6)} : Finset (Sym2 (Fin 8))) : Set _)

theorem L_ncard : L'.edgeSet.ncard = 11 := ncard_from _ (by decide)

theorem Qe_ncard : Qe'.edgeSet.ncard = 11 := ncard_from _ (by decide)

theorem Cube_ncard : Cube'.edgeSet.ncard = 12 := ncard_from _ (by decide)

theorem L_le : L' ⊑ glued 2 := by
  refine isContained_iff_exists_le_comap.2 ⟨⟨![.inl 0, .inl 1, .inl 2, .inl 3, .inr (0, 0),
    .inr (0, 1), .inr (1, 0), .inr (1, 1)], by decide⟩, ?_⟩
  rw [L', fromEdgeSet_le]
  rintro e ⟨he, -⟩
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [glued, gluedAdj]

theorem Qe_le : Qe' ⊑ Qe := by
  refine isContained_iff_exists_le_comap.2 ⟨⟨![.inl 0, .inl 1, .inl 2, .inl 3, .inr 0,
    .inr 1, .inr 2, .inr 3], by decide⟩, ?_⟩
  rw [Qe', fromEdgeSet_le]
  rintro e ⟨he, -⟩
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Qe, bg]

theorem bip_sets {G : SimpleGraph (Fin 8)} (h : G.IsBipartite) :
    ∃ A B : Finset (Fin 8), G.IsBipartiteWith ↑A ↑B ∧ #A + #B = 8 ∧ #A ≤ #B := by
  classical
  obtain ⟨s, t, hst⟩ := h.exists_isBipartiteWith
  have h1 : G.IsBipartiteWith ↑s.toFinset ↑(s.toFinsetᶜ) := by
    refine ⟨by simpa using disjoint_compl_right, fun v w hvw ↦ ?_⟩
    have hd := Set.disjoint_right.1 hst.disjoint
    have := hst.mem_of_adj hvw
    simp only [coe_compl, Set.coe_toFinset, Set.mem_compl_iff]
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, hd h2⟩
    · exact .inr ⟨hd h1, h2⟩
  have h2 : #s.toFinset + #(s.toFinsetᶜ) = 8 := by simpa using card_add_card_compl s.toFinset
  rcases le_total #s.toFinset #(s.toFinsetᶜ) with h3 | h3
  · exact ⟨_, _, h1, h2, h3⟩
  · exact ⟨_, _, h1.symm, by omega, h3⟩

theorem list11 {G : SimpleGraph (Fin 8)} (h : G.edgeSet.ncard = 11) : ¬G.IsBipartite ∨
    completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G ∨ Qv ⊑ G := by
  classical
  by_cases hb : G.IsBipartite
  · obtain ⟨A, B, h1, h2, h3⟩ := bip_sets hb
    exact .inr (class11 h1 h2 h3 (by rw [← h, Set.ncard_eq_toFinset_card']; rfl))
  · exact .inl hb

theorem list12 {G : SimpleGraph (Fin 8)} (h : G.edgeSet.ncard = 12) : ¬G.IsBipartite ∨
    completeBipartiteGraph (Fin 2) (Fin 4) ⊑ G ∨ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G ∨
      K34MinusTwoDisjointEdges ⊑ G ∨ Cube ⊑ G := by
  classical
  by_cases hb : G.IsBipartite
  · obtain ⟨A, B, h1, h2, h3⟩ := bip_sets hb
    exact .inr (class12 h1 h2 h3 (by rw [← h, Set.ncard_eq_toFinset_card']; rfl))
  · exact .inl hb

theorem rpow_eq (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = √(n : ℝ) ^ 3 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num, Real.rpow_mul (Nat.cast_nonneg n),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow]

theorem large (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < √(n : ℝ) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop a

theorem above {f : ℕ → ℝ} {L a : ℝ} {p : ℝ}
    (h : Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ p) atTop (𝓝 L)) (ha : a < L) :
    ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ p < f n := by
  filter_upwards [h.eventually_const_lt ha, eventually_gt_atTop 0] with n h1 h2
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast h2) _)).1 h1

theorem linear_small (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K * n < ε * (n : ℝ) ^ (3 / 2 : ℝ) := by
  filter_upwards [large (K / ε), large 0] with n h1 h2
  have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [rpow_eq, ← h3, Real.sqrt_sq h2.le]
  rw [div_lt_iff₀ hε] at h1
  nlinarith [mul_lt_mul_of_pos_right h1 (pow_pos h2 2)]

theorem nonbip_large (a : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin 8),
    ¬G.IsBipartite → a * (n : ℝ) ^ (3 / 2 : ℝ) < extremalNumber n G := by
  filter_upwards [large (8 * a), large 2] with n h1 h2 G hG
  have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h4 : ((n / 2 * (n - n / 2) : ℕ) : ℝ) ≤ extremalNumber n G := by exact_mod_cast nonbip hG n
  have h5 : n * n ≤ 4 * (n / 2 * (n - n / 2)) + 1 := by
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := n.even_or_odd
    · have e1 : n / 2 = k := by omega
      have e2 : n - n / 2 = k := by omega
      rw [e2, e1, hk]
      nlinarith
    · have e1 : n / 2 = k := by omega
      have e2 : n - n / 2 = k + 1 := by omega
      rw [e2, e1, hk]
      nlinarith
  have h6 : (n : ℝ) * n ≤ 4 * ((n / 2 * (n - n / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast h5
  refine lt_of_lt_of_le ?_ h4
  rw [rpow_eq]
  rw [← h3] at h6
  set s := √(n : ℝ)
  have h7 : 8 * a * s ^ 3 < s * s ^ 3 := mul_lt_mul_of_pos_right h1 (by positivity)
  have h8 : 2 ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) h2.le 4
  nlinarith

theorem Qv_lim (furedi : Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) /
        (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ ↦ ((4 * extremalNumber (n / 2) (completeBipartiteGraph (Fin 2) (Fin 2)) :
      ℕ) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (1 / √2)) := by
  have h1 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have h2 : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    have h3 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / n) atTop (𝓝 (1 / 2 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h4 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      rw [le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h4 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      rw [div_le_iff₀ hn']
      linarith
  have h5 := ((furedi.comp h1).mul (h2.rpow_const (p := 3 / 2) (by norm_num))).const_mul 4
  have h6 : (4 : ℝ) * (1 / 2 * (1 / 2) ^ (3 / 2 : ℝ)) = 1 / √2 := by
    have h7 : (0 : ℝ) < √2 := by positivity
    have h8 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp
    nlinarith
  rw [h6] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h7 : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast (by omega : 0 < n / 2)
  have h8 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h9 := (Real.rpow_pos_of_pos h7 (3 / 2)).ne'
  have h10 := (Real.rpow_pos_of_pos h8 (3 / 2)).ne'
  rw [Function.comp_apply, Real.div_rpow h7.le h8.le]
  push_cast
  field_simp

theorem low11 (furedi : ∀ r : ℕ, 1 ≤ r → Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1))) : ℝ) /
        (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (√r / 2))) {a : ℝ} (ha : a < 1 / √2) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin 8), G.edgeSet.ncard = 11 →
      a * (n : ℝ) ^ (3 / 2 : ℝ) < extremalNumber n G := by
  have h1 := furedi 1 le_rfl
  have h2 := furedi 2 (by norm_num)
  rw [Nat.cast_one, Real.sqrt_one] at h1
  have e : √((2 : ℕ) : ℝ) / 2 = 1 / √2 := by
    rw [Nat.cast_ofNat, Real.sqrt_div_self']
  rw [e] at h2
  filter_upwards [above h2 ha, above (Qv_lim h1) ha, nonbip_large a] with n h3 h4 h5 G hG
  rcases list11 hG with h | h | h
  · exact h5 G h
  · exact h3.trans_le (by exact_mod_cast h.extremalNumber_le)
  · exact h4.trans_le (by exact_mod_cast (ex_Qv n).trans h.extremalNumber_le)

theorem low12 (furedi : ∀ r : ℕ, 1 ≤ r → Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1))) : ℝ) /
        (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (√r / 2)))
    (brown : Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
        (n : ℝ) ^ (5 / 3 : ℝ)) atTop (𝓝 (1 / 2)))
    (sydgyu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (√3 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ extremalNumber n K34MinusTwoDisjointEdges) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin 8), G.edgeSet.ncard = 12 →
      Cube ⊑ G ∨ 0.75 * (n : ℝ) ^ (3 / 2 : ℝ) < extremalNumber n G := by
  have h1 := furedi 3 (by norm_num)
  have e : (1.7 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4
  filter_upwards [above h1 (a := 0.75) (by push_cast; linarith),
    above brown (a := 1 / 4) (by norm_num), sydgyu 0.05 (by norm_num), nonbip_large 0.75, h2,
    eventually_gt_atTop 0] with n h3 h4 h5 h6 h7 h8 G hG
  have h9 : (0 : ℝ) < n := by exact_mod_cast h8
  have h10 := Real.rpow_pos_of_pos h9 (3 / 2)
  rcases list12 hG with h | h | h | h | h
  · exact .inr (h6 G h)
  · exact .inr (h3.trans_le (by exact_mod_cast h.extremalNumber_le))
  · refine .inr (lt_trans ?_ (h4.trans_le (by exact_mod_cast h.extremalNumber_le)))
    rw [show (5 / 3 : ℝ) = 1 / 6 + 3 / 2 by norm_num, Real.rpow_add h9]
    nlinarith
  · refine .inr (lt_of_lt_of_le ?_ (h5.trans (by exact_mod_cast h.extremalNumber_le)))
    exact mul_lt_mul_of_pos_right (by linarith) h10
  · exact .inl h

theorem up11 {a : ℝ} (ha : 1 / √2 < a) : ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (glued 2) : ℝ) < a * (n : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK⟩ := upper_bounds.1 2 le_rfl even_two
  filter_upwards [linear_small K (sub_pos.2 ha)] with n h1
  have h2 := hK n
  rw [Nat.cast_ofNat, Real.sqrt_div_self'] at h2
  linarith

theorem steps
    (furedi : ∀ r : ℕ, 1 ≤ r → Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1))) : ℝ) /
        (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (√r / 2)))
    (brown : Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
        (n : ℝ) ^ (5 / 3 : ℝ)) atTop (𝓝 (1 / 2)))
    (sydgyu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (√3 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ extremalNumber n K34MinusTwoDisjointEdges) :
    (∀ᶠ n : ℕ in atTop, minExtremalNumber n 8 10 < minExtremalNumber n 8 11 ∧
      minExtremalNumber n 8 11 < minExtremalNumber n 8 12) ∧
    Tendsto (fun n : ℕ ↦ ((minExtremalNumber n 8 11).toNat : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 (1 / √2)) := by
  have hs : (0.7 : ℝ) < 1 / √2 ∧ 1 / √2 < 0.75 := by
    have h2 : (0 : ℝ) < √2 := by positivity
    rw [lt_div_iff₀ h2, div_lt_iff₀ h2]
    constructor
    · nlinarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 1.42 ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
    · nlinarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1.4 ^ 2 : ℝ) < 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
  refine ⟨?_, tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · filter_upwards [upper_bounds.2, low11 furedi hs.1, low12 furedi brown sydgyu, up11 hs.2,
      eventually_ge_atTop 8] with n h1 h2 h3 h4 h5
    have h6 : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    obtain ⟨G, hG, e₁⟩ := min_eq L_ncard n
    obtain ⟨G', hG', e₂⟩ := min_eq Cube_ncard n
    constructor
    · rw [e₁]
      refine (min_le .rfl D_ncard).trans_lt (Nat.cast_lt.2 ?_)
      have h7 := h2 G hG
      have : (extremalNumber n D : ℝ) < extremalNumber n G := by linarith
      exact_mod_cast this
    · rw [e₂]
      rcases h3 G' hG' with h | h
      · refine (min_le Qe_le Qe_ncard).trans_lt (Nat.cast_lt.2 ?_)
        have := cube_edge h5
        have := h.extremalNumber_le (n := n)
        omega
      · refine (min_le L_le L_ncard).trans_lt (Nat.cast_lt.2 ?_)
        exact_mod_cast h4.trans h
  · filter_upwards [low11 furedi ha, eventually_gt_atTop 0] with n h1 h2
    obtain ⟨G, hG, e₁⟩ := min_eq L_ncard n
    rw [e₁, ENat.toNat_natCast, lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast h2) _)]
    exact h1 G hG
  · filter_upwards [up11 ha, eventually_gt_atTop 0] with n h1 h2
    obtain ⟨G, hG, e₁⟩ := min_eq L_ncard n
    have h3 := min_le (n := n) L_le L_ncard
    rw [e₁, Nat.cast_le] at h3
    rw [e₁, ENat.toNat_natCast, div_lt_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast h2) _)]
    exact lt_of_le_of_lt (by exact_mod_cast h3) h1

theorem main_theorem
    (furedi : ∀ r : ℕ, 1 ≤ r → Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (r + 1))) : ℝ) /
        (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (√r / 2)))
    (brown : Tendsto (fun n : ℕ ↦
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
        (n : ℝ) ^ (5 / 3 : ℝ)) atTop (𝓝 (1 / 2)))
    (sydgyu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (√3 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ extremalNumber n K34MinusTwoDisjointEdges) :
    (∀ t : ℕ, 2 ≤ t → Even t → ∃ K : ℝ, ∀ n : ℕ,
      (extremalNumber n (glued t) : ℝ) ≤ √t / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + K * n) ∧
    (∀ᶠ n : ℕ in atTop, (extremalNumber n D : ℝ) ≤ 0.656 * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, minExtremalNumber n 8 10 < minExtremalNumber n 8 11 ∧
      minExtremalNumber n 8 11 < minExtremalNumber n 8 12) ∧
    Tendsto (fun n : ℕ ↦ ((minExtremalNumber n 8 11).toNat : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 (1 / √2)) :=
  ⟨upper_bounds.1, upper_bounds.2, steps furedi brown sydgyu⟩

end Erdos766.EightVertices
