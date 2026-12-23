import Mathlib

open Finset SimpleGraph Filter Topology

namespace Erdos766.DegreeTwo

section Tuples

variable {W : Type*} [Fintype W] [DecidableEq W] {r : W → W → Prop} [DecidableRel r]

def tuplesIn (r : W → W → Prop) [DecidableRel r] (k : ℕ) (X : Finset W) : Finset (Fin k → W) :=
  {f | (∀ i, f i ∈ X) ∧ ∀ i j, i ≠ j → r (f i) (f j)}

theorem cons_tuple (hr : ∀ x y, r x y → r y x) {k : ℕ} {X : Finset W} {x : W} (hx : x ∈ X)
    {f : Fin k → W} (hf : f ∈ tuplesIn r k {y ∈ X | r x y}) :
    (Fin.cons x f : Fin (k + 1) → W) ∈ tuplesIn r (k + 1) X := by
  simp only [tuplesIn, mem_filter, mem_univ, true_and] at hf ⊢
  refine ⟨fun i ↦ ?_, fun i j h ↦ ?_⟩
  · induction i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using (hf.1 i).1
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl h
      | succ j => simpa using (hf.1 j).2
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using hr _ _ (hf.1 i).2
      | succ j => simpa using hf.2 i j fun e ↦ h (by rw [e])

theorem sum_tuples (hr : ∀ x y, r x y → r y x) (k : ℕ) (X : Finset W) :
    ∑ x ∈ X, #(tuplesIn r k {y ∈ X | r x y}) ≤ #(tuplesIn r (k + 1) X) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_) fun p _ q _ h ↦ ?_
  · rw [mem_coe, mem_sigma] at hp
    exact cons_tuple hr hp.1 hp.2
  · obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h
    cases p
    cases q
    simp_all

theorem no_tuple (hr : ∀ x y, r x y → r y x) (k : ℕ) : ∀ X : Finset W, tuplesIn r k X = ∅ →
    #X ^ 2 ≤ 2 * k * #{p ∈ X ×ˢ X | ¬r p.1 p.2} := by
  induction k with
  | zero =>
    intro X h
    have : (Fin.elim0 : Fin 0 → W) ∈ tuplesIn r 0 X :=
      mem_filter.2 ⟨mem_univ _, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    simp [h] at this
  | succ k ih =>
    intro X h
    obtain rfl | hX := X.eq_empty_or_nonempty
    · simp
    obtain ⟨x, hx, hmax⟩ := exists_max_image X (fun x ↦ #{y ∈ X | r x y}) hX
    have h1 := ih {y ∈ X | r x y} (eq_empty_iff_forall_notMem.2 fun f hf ↦ by
      have := cons_tuple hr hx hf
      simp [h] at this)
    have h2 := card_le_card (filter_subset_filter (fun p : W × W ↦ ¬r p.1 p.2)
      (product_subset_product (filter_subset (r x) X) (filter_subset (r x) X)))
    have h3 : #X * #X ≤ #{p ∈ X ×ˢ X | ¬r p.1 p.2} + #X * #{y ∈ X | r x y} := by
      rw [card_filter, sum_product]
      simp_rw [← card_filter]
      calc #X * #X = ∑ y ∈ X, #X := by simp
        _ ≤ ∑ y ∈ X, (#{z ∈ X | ¬r y z} + #{z ∈ X | r x z}) := sum_le_sum fun y hy ↦ by
          have h4 : #{z ∈ X | r y z} + #{z ∈ X | ¬r y z} = #X :=
            card_filter_add_card_filter_not (r y)
          have h5 : #{z ∈ X | r y z} ≤ #{z ∈ X | r x z} := hmax y hy
          omega
        _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    have h4 := two_mul_le_add_sq #X #{y ∈ X | r x y}
    have h5 := Nat.mul_le_mul_left k h2
    nlinarith

theorem tuple_count {k : ℕ} {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (T : Finset (W × W × W)) : #{f : Fin k → W | (f i, f j, f l) ∈ T} * Fintype.card W ^ 3 ≤
      #T * Fintype.card W ^ k := by
  have h1 : Fintype.card W ^ 3 = #(univ : Finset (W × W × W)) := by
    simp only [card_univ, Fintype.card_prod]
    ring
  have h2 : Fintype.card W ^ k = #(univ : Finset (Fin k → W)) := by simp
  rw [h1, h2, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ ((p.1 i, p.1 j, p.1 l), Function.update
    (Function.update (Function.update p.1 i p.2.1) j p.2.2.1) l p.2.2.2)) (fun p hp ↦ ?_) ?_
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    exact hp
  · rintro ⟨f, a, b, c⟩ - ⟨g, a', b', c'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨e1, e2, e3⟩, h⟩ := h
    have h4 (x : Fin k) := congrFun h x
    have ha := h4 i
    have hb := h4 j
    have hc := h4 l
    simp only [Function.update_apply, hij, hil, hjl, ite_true, ite_false] at ha hb hc
    have hf : f = g := by
      funext x
      have := h4 x
      simp only [Function.update_apply] at this
      split_ifs at this <;> simp_all
    simp [hf, ha, hb, hc]

end Tuples

section Graphs

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

def nbrsIn (G : SimpleGraph W) [DecidableRel G.Adj] (X : Finset W) (v : W) : Finset W :=
  {x ∈ X | G.Adj v x}

def shared (G : SimpleGraph W) [DecidableRel G.Adj] (x y : W) : Finset W :=
  {u | G.Adj x u ∧ G.Adj y u}

abbrev RichPair (G : SimpleGraph W) [DecidableRel G.Adj] (a : ℕ) (x y : W) : Prop :=
  x ≠ y ∧ a ≤ #(shared G x y)

def HasCoarse (G : SimpleGraph W) [DecidableRel G.Adj] (C : ℝ) : Prop :=
  ∀ X Y : Finset W, ∑ v ∈ Y, (#(nbrsIn G X v) : ℝ) ^ 2 ≤ C * ((#X : ℝ) ^ 2 + #Y)

theorem shared_symm (x y : W) : shared G x y = shared G y x := by
  ext
  simp [shared, and_comm]

theorem rich_symm (a : ℕ) (x y : W) (h : RichPair G a x y) : RichPair G a y x :=
  ⟨h.1.symm, by rw [shared_symm]; exact h.2⟩

theorem coarse {a k : ℕ} (hk : tuplesIn (RichPair G a) k univ = ∅) :
    HasCoarse G (4 * k * (a + k)) := by
  intro X Y
  let P : Finset (W × W) := {p ∈ X ×ˢ X | p.1 ≠ p.2 ∧ #(shared G p.1 p.2) < a}
  have h1 (v : W) : #(nbrsIn G X v) ^ 2 ≤
      4 * k * #{p ∈ P | G.Adj v p.1 ∧ G.Adj v p.2} + 4 * k ^ 2 := by
    have h := no_tuple (rich_symm (G := G) a) k (nbrsIn G X v) (subset_empty.1 (hk ▸ by
      intro f hf
      simp only [tuplesIn, mem_filter, mem_univ, true_and, implies_true] at hf ⊢
      exact hf.2))
    have h' : #{p ∈ nbrsIn G X v ×ˢ nbrsIn G X v | ¬RichPair G a p.1 p.2} ≤
        #(nbrsIn G X v) + #{p ∈ P | G.Adj v p.1 ∧ G.Adj v p.2} := by
      rw [← diag_card (nbrsIn G X v)]
      refine (card_le_card ?_).trans (card_union_le _ _)
      rintro ⟨x, y⟩ hp
      simp only [nbrsIn, P, RichPair, mem_filter, mem_product, mem_union, mem_diag, not_and,
        not_le] at hp ⊢
      by_cases hxy : x = y
      · exact .inl ⟨hp.1.1, hxy⟩
      · exact .inr ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hxy, hp.2 hxy⟩, hp.1.1.2, hp.1.2.2⟩
    have h3 := two_mul_le_add_sq (2 * k) #(nbrsIn G X v)
    have h4 := Nat.mul_le_mul_left (2 * k) h'
    nlinarith
  have h2 : ∑ v ∈ Y, #{p ∈ P | G.Adj v p.1 ∧ G.Adj v p.2} ≤ #X ^ 2 * a := by
    calc _ = ∑ p ∈ P, #{v ∈ Y | G.Adj v p.1 ∧ G.Adj v p.2} := by
          simp_rw [card_filter]
          exact sum_comm
      _ ≤ ∑ p ∈ P, a := sum_le_sum fun p hp ↦ by
          refine (card_le_card fun v hv ↦ ?_).trans (mem_filter.1 hp).2.2.le
          simpa [shared, G.adj_comm] using (mem_filter.1 hv).2
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul, sq, ← card_product]
          exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have h3 := sum_le_sum fun v (_ : v ∈ Y) ↦ h1 v
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h3
  have h4 := Nat.mul_le_mul_left (4 * k) h2
  have : ∑ v ∈ Y, #(nbrsIn G X v) ^ 2 ≤ 4 * k * (a + k) * (#X ^ 2 + #Y) := by
    nlinarith [Nat.zero_le (4 * k * k * #X ^ 2), Nat.zero_le (4 * k * a * #Y)]
  exact_mod_cast this

theorem sum_degree_eq (X : Finset W) : ∑ x ∈ X, G.degree x = ∑ v, #(nbrsIn G X v) := by
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, nbrsIn, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun x _ ↦ by simp only [G.adj_comm x v]

theorem sum_sq_eq (X : Finset W) :
    ∑ v, #(nbrsIn G X v) ^ 2 = ∑ x ∈ X, ∑ y ∈ X, #(shared G x y) := by
  have h (x y : W) : #(shared G x y) =
      ∑ v, (if G.Adj v x then 1 else 0) * if G.Adj v y then 1 else 0 := by
    rw [shared, card_filter]
    exact sum_congr rfl fun v _ ↦ by
      simp only [G.adj_comm x v, G.adj_comm y v]
      split_ifs <;> simp_all
  simp_rw [h, nbrsIn, card_filter, sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_comm

theorem nbrs_univ (v : W) : #(nbrsIn G univ v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, nbrsIn]

theorem degree_sum_sq (X : Finset W) : (∑ x ∈ X, (G.degree x : ℝ)) ^ 2 ≤
    Fintype.card W * ∑ v, (#(nbrsIn G X v) : ℝ) ^ 2 := by
  have h : ∑ x ∈ X, (G.degree x : ℝ) = ∑ v, (#(nbrsIn G X v) : ℝ) := by
    exact_mod_cast sum_degree_eq X
  rw [h, ← card_univ]
  exact sq_sum_le_card_mul_sum_sq

theorem square_degrees {C : ℝ} (h : HasCoarse G C) (hC : 0 ≤ C) :
    ∑ v, (G.degree v : ℝ) ^ 2 ≤ 2 * C * (Fintype.card W : ℝ) ^ 2 := by
  have h1 := h univ univ
  simp_rw [nbrs_univ, card_univ] at h1
  have h2 : (Fintype.card W : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  nlinarith

end Graphs

theorem few_vertices_bound {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], HasCoarse G C → 1 ≤ δ * n →
      ∀ X : Finset (Fin n), (#X : ℝ) ≤ δ * n →
        ∑ x ∈ X, (G.degree x : ℝ) ≤ ε * (n * √(n : ℝ)) := by
  have hK : 0 < 2 * C + 1 := by linarith
  refine ⟨min 1 (ε ^ 2 / (2 * C + 1)), by positivity, fun n G _ h hn X hX ↦ ?_⟩
  set δ := min 1 (ε ^ 2 / (2 * C + 1))
  have hδ : 0 < δ := by positivity
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ * (2 * C + 1) ≤ ε ^ 2 := (le_div_iff₀ hK).1 (min_le_right _ _)
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have h3 := degree_sum_sq (G := G) X
  have h4 := h X univ
  rw [card_univ] at h4
  rw [Fintype.card_fin] at h3 h4
  have h5 : (#X : ℝ) ^ 2 ≤ δ * n ^ 2 := by
    calc (#X : ℝ) ^ 2 ≤ (δ * n) ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
      _ = δ * (δ * n ^ 2) := by ring
      _ ≤ 1 * (δ * n ^ 2) := by gcongr
      _ = _ := one_mul _
  have h6 : (n : ℝ) ≤ δ * n ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc _ ≤ _ := h3
    _ ≤ n * (C * (δ * n ^ 2 + δ * n ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
      gcongr
    _ = (δ * (2 * C)) * n ^ 3 := by ring
    _ ≤ ε ^ 2 * n ^ 3 := by gcongr; linarith
    _ = _ := by rw [mul_pow, mul_pow, hs]; ring

theorem sparse_bound {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (n t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], HasCoarse G C → 1 ≤ δ * n →
      ∀ X : Finset (Fin n), ∑ x ∈ X, (#{y ∈ X | RichPair G (t + 1) x y} : ℝ) ≤ δ * n ^ 2 →
        ∑ x ∈ X, (G.degree x : ℝ) ≤ √(t : ℝ) * #X * √(n : ℝ) + ε * (n * √(n : ℝ)) := by
  have hK : 0 < 2 * C ^ 2 + 3 * C + 1 := by positivity
  obtain ⟨μ, hμ, h1, h2⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ * (2 * C ^ 2 + 3 * C + 1) ≤ ε ^ 2 :=
    ⟨min 1 (ε ^ 2 / (2 * C ^ 2 + 3 * C + 1)), by positivity, min_le_left _ _,
      (le_div_iff₀ hK).1 (min_le_right _ _)⟩
  refine ⟨μ ^ 2, by positivity, fun n t G _ h hn X hX ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0
  have ht : √(t : ℝ) ^ 2 = t := Real.sq_sqrt (Nat.cast_nonneg t)
  have hnn : (n : ℝ) ≤ μ ^ 2 * n ^ 2 := by nlinarith
  have am (z : ℝ) : z ≤ μ * z ^ 2 + 1 / (4 * μ) := by
    have : μ * z ^ 2 + 1 / (4 * μ) - z = μ * (z - 1 / (2 * μ)) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ μ * (z - 1 / (2 * μ)) ^ 2 := by positivity
    linarith
  have hD := square_degrees h hC
  rw [Fintype.card_fin] at hD
  have e1 (x : Fin n) (hx : x ∈ X) : ∑ y ∈ X, (#(shared G x y) : ℝ) ≤
      G.degree x + t * #X + ∑ y ∈ X with RichPair G (t + 1) x y, (#(shared G x y) : ℝ) := by
    have : ∑ y ∈ X, (#(shared G x y) : ℝ) ≤ ∑ y ∈ X, ((if x = y then (G.degree x : ℝ) else 0) +
        t + if RichPair G (t + 1) x y then (#(shared G x y) : ℝ) else 0) := by
      refine sum_le_sum fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        have : #(shared G x x) = G.degree x := by rw [← nbrs_univ]; simp [shared, nbrsIn]
        rw [ite_eq_left rfl, ite_eq_right fun h ↦ h.1 rfl, this]
        have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        linarith
      · rw [ite_eq_right hxy]
        split_ifs with hr
        · have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          linarith
        · have : #(shared G x y) ≤ t := by
            by_contra! h'
            exact hr ⟨hxy, h'⟩
          have : (#(shared G x y) : ℝ) ≤ t := by exact_mod_cast this
          linarith
    refine this.trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hx, sum_const, nsmul_eq_mul,
      sum_filter]
    ring
  have e2 (x : Fin n) : ∑ y ∈ X with RichPair G (t + 1) x y, (#(shared G x y) : ℝ) ≤
      μ * (C * ((G.degree x : ℝ) ^ 2 + #{y ∈ X | RichPair G (t + 1) x y})) +
        #{y ∈ X | RichPair G (t + 1) x y} * (1 / (4 * μ)) := by
    have h3 := h (nbrsIn G univ x) {y ∈ X | RichPair G (t + 1) x y}
    rw [nbrs_univ] at h3
    refine (sum_le_sum fun y _ ↦ am _).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    gcongr
    refine le_trans (le_of_eq ?_) h3
    refine sum_congr rfl fun y _ ↦ ?_
    congr 3
    ext v
    simp [shared, nbrsIn]
  have e3 : ∑ v, (#(nbrsIn G X v) : ℝ) ^ 2 ≤ t * #X ^ 2 + ε ^ 2 * n ^ 2 := by
    have h3 : ∑ v, (#(nbrsIn G X v) : ℝ) ^ 2 = ∑ x ∈ X, ∑ y ∈ X, (#(shared G x y) : ℝ) := by
      exact_mod_cast sum_sq_eq X
    have h4 := sum_le_sum fun x (hx : x ∈ X) ↦ (e1 x hx).trans (add_le_add_right (e2 x) _)
    have h5 : ∑ x ∈ X, (G.degree x : ℝ) ≤ μ * (2 * C * n ^ 2) + n * (1 / (4 * μ)) := by
      calc _ ≤ ∑ x, (G.degree x : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ ∑ x, (μ * (G.degree x : ℝ) ^ 2 + 1 / (4 * μ)) := sum_le_sum fun x _ ↦ am _
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, card_univ, Fintype.card_fin]
          gcongr
    have h6 : ∑ x ∈ X, (G.degree x : ℝ) ^ 2 ≤ 2 * C * n ^ 2 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity).trans hD
    rw [← h3, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← sum_mul, ← mul_sum, ← mul_sum, sum_add_distrib] at h4
    set p := ∑ x ∈ X, (#{y ∈ X | RichPair G (t + 1) x y} : ℝ)
    have h7 : (n : ℝ) * (1 / (4 * μ)) ≤ μ / 4 * n ^ 2 := by
      calc _ ≤ μ ^ 2 * n ^ 2 * (1 / (4 * μ)) := by gcongr
        _ = _ := by field_simp
    have h8 : p * (1 / (4 * μ)) ≤ μ / 4 * n ^ 2 := by
      calc _ ≤ μ ^ 2 * n ^ 2 * (1 / (4 * μ)) := by gcongr
        _ = _ := by field_simp
    have h9 : μ * (C * (∑ x ∈ X, (G.degree x : ℝ) ^ 2 + p)) ≤
        μ * (C * (2 * C * n ^ 2 + 1 * n ^ 2)) := by
      have : μ ^ 2 * (n : ℝ) ^ 2 ≤ 1 * n ^ 2 := by
        gcongr
        exact pow_le_one₀ hμ.le h1
      gcongr
      linarith
    have h10 : μ * (2 * C ^ 2 + 3 * C + 1) * (n : ℝ) ^ 2 ≤ ε ^ 2 * n ^ 2 := by gcongr
    have h11 : (0 : ℝ) ≤ μ * n ^ 2 := by positivity
    nlinarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have h3 := degree_sum_sq (G := G) X
  rw [Fintype.card_fin] at h3
  calc _ ≤ _ := h3
    _ ≤ n * (t * #X ^ 2 + ε ^ 2 * n ^ 2) := by gcongr
    _ = (√(t : ℝ) * #X * √(n : ℝ)) ^ 2 + (ε * (n * √(n : ℝ))) ^ 2 := by
      simp only [mul_pow, hs, ht]
      ring
    _ ≤ _ := by
      have : 0 ≤ (√(t : ℝ) * #X * √(n : ℝ)) * (ε * (n * √(n : ℝ))) := by positivity
      linarith [add_sq (√(t : ℝ) * #X * √(n : ℝ)) (ε * (n * √(n : ℝ)))]

theorem clique_bound {C : ℝ} (hC : 0 ≤ C) (t j : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], HasCoarse G C → 1 ≤ δ * n →
      ∀ X : Finset (Fin n), (#(tuplesIn (RichPair G (t + 1)) j X) : ℝ) ≤ δ * n ^ j →
        ∑ x ∈ X, (G.degree x : ℝ) ≤ √(t : ℝ) * #X * √(n : ℝ) + ε * (n * √(n : ℝ)) := by
  induction j with
  | zero =>
    refine fun ε hε ↦ ⟨1 / 2, by norm_num, fun n G _ _ _ X hX ↦ ?_⟩
    have h1 : (Fin.elim0 : Fin 0 → Fin n) ∈ tuplesIn (RichPair G (t + 1)) 0 X :=
      mem_filter.2 ⟨mem_univ _, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    have h2 : (1 : ℝ) ≤ #(tuplesIn (RichPair G (t + 1)) 0 X) := by
      exact_mod_cast card_pos.2 ⟨_, h1⟩
    norm_num at hX
    linarith
  | succ j ih =>
    intro ε hε
    obtain ⟨a, ha, hS⟩ := sparse_bound hC (show 0 < ε / 3 by positivity)
    obtain ⟨b, hb, hB⟩ := few_vertices_bound hC (show 0 < ε / 3 by positivity)
    obtain ⟨c, hc, hI⟩ := ih (ε / 3 * a) (by positivity)
    refine ⟨min (min a b) (min c (c * b)), by positivity, fun n G _ h hn X hX ↦ ?_⟩
    set δ := min (min a b) (min c (c * b))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha' : 1 ≤ a * n := hn.trans (by gcongr; exact (min_le_left _ _).trans (min_le_left _ _))
    have hb' : 1 ≤ b * n := hn.trans (by gcongr; exact (min_le_left _ _).trans (min_le_right _ _))
    have hc' : 1 ≤ c * n := hn.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
    have hcb : δ ≤ c * b := (min_le_right _ _).trans (min_le_right _ _)
    have hnp : (0 : ℝ) < n := by
      by_contra! h'
      have : (n : ℝ) = 0 := le_antisymm h' hn0
      rw [this] at ha'
      linarith
    set r := RichPair G (t + 1)
    let X₀ : Finset (Fin n) := {x ∈ X | c * (n : ℝ) ^ j < #(tuplesIn r j {y ∈ X | r x y})}
    have h0 : (#X₀ : ℝ) ≤ b * n := by
      have h1 : (#X₀ : ℝ) * (c * n ^ j) ≤ ∑ x ∈ X₀, (#(tuplesIn r j {y ∈ X | r x y}) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx ↦ (mem_filter.1 hx).2.le
      have h2 : ∑ x ∈ X₀, (#(tuplesIn r j {y ∈ X | r x y}) : ℝ) ≤ #(tuplesIn r (j + 1) X) := by
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ X)
          fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
        exact_mod_cast sum_tuples (rich_symm (t + 1)) j X
      have h3 : δ * (n : ℝ) ^ (j + 1) ≤ c * b * n ^ (j + 1) := by gcongr
      refine le_of_mul_le_mul_right (a := c * (n : ℝ) ^ j) ?_ (by positivity)
      calc _ ≤ _ := h1.trans (h2.trans (hX.trans h3))
        _ = _ := by ring
    have hE := hB n G h hb' X₀ h0
    have hR : ∀ R : Finset (Fin n), R ⊆ X \ X₀ → ∑ x ∈ R, (G.degree x : ℝ) ≤
        (√(t : ℝ) + ε / 3) * #R * √(n : ℝ) + ε / 3 * (n * √(n : ℝ)) := by
      intro R
      induction R using Finset.strongInduction with
      | H R ihR =>
        intro hRX
        by_cases hv : ∃ v ∈ R, a * n ≤ #{y ∈ R | r v y}
        · obtain ⟨v, hvR, hva⟩ := hv
          have hvX := mem_sdiff.1 (hRX hvR)
          set B : Finset (Fin n) := {y ∈ R | r v y}
          have hBR : B ⊆ R := filter_subset _ _
          have hB0 : B.Nonempty := by
            rw [← card_pos]
            exact_mod_cast lt_of_lt_of_le one_pos (ha'.trans hva)
          have h1 := ihR (R \ B) (sdiff_ssubset hBR hB0) (sdiff_subset.trans hRX)
          have h2 := hI n G h hc' B (by
            have h3 : #(tuplesIn r j B) ≤ #(tuplesIn r j {y ∈ X | r v y}) := by
              refine card_le_card fun f hf ↦ ?_
              simp only [tuplesIn, mem_filter, mem_univ, true_and, B] at hf ⊢
              exact ⟨fun i ↦ ⟨(mem_sdiff.1 (hRX (hf.1 i).1)).1, (hf.1 i).2⟩, hf.2⟩
            have h4 : ¬c * (n : ℝ) ^ j < #(tuplesIn r j {y ∈ X | r v y}) := fun h' ↦
              hvX.2 (mem_filter.2 ⟨hvX.1, h'⟩)
            exact le_trans (by exact_mod_cast h3) (not_lt.1 h4))
          have h3 : ε / 3 * a * (n * √(n : ℝ)) ≤ ε / 3 * #B * √(n : ℝ) := by
            calc _ = ε / 3 * (a * n) * √(n : ℝ) := by ring
              _ ≤ _ := by gcongr
          have h4 : (#R : ℝ) = #(R \ B) + #B := by exact_mod_cast (card_sdiff_add_card_eq_card hBR).symm
          rw [← sum_sdiff hBR, h4]
          nlinarith
        · push Not at hv
          have h1 := hS n t G h ha' R (by
            refine (sum_le_sum fun x hx ↦ (hv x hx).le).trans ?_
            rw [sum_const, nsmul_eq_mul]
            have : (#R : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le R
            calc _ ≤ (n : ℝ) * (a * n) := by gcongr
              _ = _ := by ring)
          have h2 : 0 ≤ ε / 3 * #R * √(n : ℝ) := by positivity
          nlinarith
    have h1 := hR _ Subset.rfl
    have hXX : X₀ ⊆ X := filter_subset _ _
    have h2 : (#(X \ X₀) : ℝ) ≤ #X := by exact_mod_cast card_le_card sdiff_subset
    have h3 : (#(X \ X₀) : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le _
    have h4 : √(t : ℝ) * #(X \ X₀) * √(n : ℝ) ≤ √(t : ℝ) * #X * √(n : ℝ) := by gcongr
    have h5 : ε / 3 * #(X \ X₀) * √(n : ℝ) ≤ ε / 3 * n * √(n : ℝ) := by gcongr
    rw [← sum_sdiff hXX]
    nlinarith

section Copies

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {A : Set V} {W : Type*} [Fintype W]
  [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

theorem assign_pairs {m : ℕ} (hm : 2 ≤ m)
    (bipartite : ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A))
    (degree_two : ∀ b, b ∉ A → (H.neighborSet b).ncard ≤ 2)
    (at_most : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (H.commonNeighbors x y).ncard ≤ m) :
    ∃ e : V → Sym2 (V ⊕ V), (∀ b, ¬(e b).IsDiag) ∧
      (∀ b, b ∉ A → ∀ x, H.Adj b x → .inl x ∈ e b) ∧
      ∀ z, {b | b ∉ A ∧ e b = z}.ncard ≤ m := by
  have key (b : V) : ∃ z : Sym2 (V ⊕ V), ¬z.IsDiag ∧ (b ∉ A → (∀ x, H.Adj b x → .inl x ∈ z) ∧
      ((∃ x, z = s(.inl x, .inr b)) ∨
        ∃ x y, x ≠ y ∧ z = s(.inl x, .inl y) ∧ H.Adj b x ∧ H.Adj b y)) := by
    by_cases hb : b ∈ A
    · exact ⟨s(.inl b, .inr b), by simp, fun h ↦ absurd hb h⟩
    by_cases h : ∃ x y, x ≠ y ∧ H.Adj b x ∧ H.Adj b y
    · obtain ⟨x, y, hxy, hx, hy⟩ := h
      refine ⟨s(.inl x, .inl y), by simpa using hxy, fun _ ↦ ⟨fun z hz ↦ ?_,
        .inr ⟨x, y, hxy, rfl, hx, hy⟩⟩⟩
      by_contra hn
      simp only [Sym2.mem_iff, Sum.inl.injEq, not_or] at hn
      have h1 : ({x, y, z} : Set V).ncard = 3 :=
        Set.ncard_eq_three.2 ⟨x, y, z, hxy, Ne.symm hn.1, Ne.symm hn.2, rfl⟩
      have h2 : ({x, y, z} : Set V) ⊆ H.neighborSet b := by
        rintro w (rfl | rfl | rfl) <;> assumption
      have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
      have := degree_two b hb
      omega
    · push Not at h
      by_cases hx : ∃ x, H.Adj b x
      · obtain ⟨x, hx⟩ := hx
        refine ⟨s(.inl x, .inr b), by simp, fun _ ↦ ⟨fun z hz ↦ ?_, .inl ⟨x, rfl⟩⟩⟩
        by_cases hxz : x = z
        · simp [hxz]
        · exact absurd hz (h x z hxz hx)
      · push Not at hx
        exact ⟨s(.inl b, .inr b), by simp, fun _ ↦ ⟨fun z hz ↦ absurd hz (hx z), .inl ⟨b, rfl⟩⟩⟩
  choose e he using key
  refine ⟨e, fun b ↦ (he b).1, fun b hb ↦ ((he b).2 hb).1, fun z ↦ ?_⟩
  by_cases h : ∃ b x, z = s(.inl x, .inr b)
  · obtain ⟨b, x, rfl⟩ := h
    have : {b' | b' ∉ A ∧ e b' = s(.inl x, .inr b)} ⊆ {b} := by
      rintro b' ⟨hb', h'⟩
      obtain ⟨x', h1⟩ | ⟨x', y', -, h1, -⟩ := ((he b').2 hb').2
      · rw [h'] at h1
        simp at h1
        exact h1.2.symm
      · rw [h'] at h1
        simp at h1
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_singleton] at this
    omega
  · obtain h0 | ⟨b, hb, rfl⟩ := {b | b ∉ A ∧ e b = z}.eq_empty_or_nonempty
    · simp [h0]
    obtain ⟨x, h1⟩ | ⟨x, y, hxy, h1, hx, hy⟩ := ((he b).2 hb).2
    · exact absurd ⟨b, x, h1⟩ h
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (at_most x (by_contra fun h' ↦ hb ((bipartite b x hx).2 h'))
        y (by_contra fun h' ↦ hb ((bipartite b y hy).2 h')) hxy)
    rintro b' ⟨hb', h'⟩
    obtain ⟨x', h2⟩ | ⟨x', y', -, h2, hx', hy'⟩ := ((he b').2 hb').2
    · exact absurd ⟨b', x', h'.symm.trans h2⟩ h
    · rw [h', h1] at h2
      simp only [Sym2.eq_iff, Sum.inl.injEq] at h2
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h2
      · exact ⟨hx'.symm, hy'.symm⟩
      · exact ⟨hy'.symm, hx'.symm⟩

theorem copy_of_roots (bipartite : ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A)) {e : V → Sym2 (V ⊕ V)}
    (he : ∀ b, b ∉ A → ∀ x, H.Adj b x → .inl x ∈ e b) {ρ : V ⊕ V → W} (hρ : ρ.Injective)
    {T : V → Finset W} (hT : ∀ b, ∀ w ∈ T b, (∀ i ∈ e b, G.Adj (ρ i) w) ∧ ∀ i, ρ i ≠ w)
    (hall : ∀ s : Finset {b // b ∉ A}, #s ≤ #(s.biUnion fun b ↦ T b)) : H ⊑ G := by
  classical
  obtain ⟨f, hf, hfT⟩ :=
    (all_card_le_biUnion_card_iff_exists_injective fun b : {b // b ∉ A} ↦ T b).1 hall
  let φ : V → W := fun x ↦ if h : x ∈ A then ρ (.inl x) else f ⟨x, h⟩
  have h1 (x) (h : x ∈ A) : φ x = ρ (.inl x) := dite_eq_left h
  have h2 (x) (h : x ∉ A) : φ x = f ⟨x, h⟩ := dite_eq_right h
  have h3 (x y) (hx : x ∈ A) (h : H.Adj x y) : G.Adj (φ x) (φ y) := by
    have hy := (bipartite x y h).1 hx
    rw [h1 x hx, h2 y hy]
    exact (hT y _ (hfT ⟨y, hy⟩)).1 _ (he y hy x h.symm)
  refine ⟨⟨⟨φ, fun {x y} h ↦ ?_⟩, fun x y h ↦ ?_⟩⟩
  · by_cases hx : x ∈ A
    · exact h3 x y hx h
    · exact (h3 y x (by_contra fun h' ↦ hx ((bipartite x y h).2 h')) h.symm).symm
  · change φ x = φ y at h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [h1 x hx, h1 y hy] at h
      exact Sum.inl_injective (hρ h)
    · rw [h1 x hx, h2 y hy] at h
      exact absurd h ((hT y _ (hfT ⟨y, hy⟩)).2 _)
    · rw [h2 x hx, h1 y hy] at h
      exact absurd h.symm ((hT x _ (hfT ⟨x, hx⟩)).2 _)
    · rw [h2 x hx, h2 y hy] at h
      exact congrArg Subtype.val (hf h)

def badTriples (G : SimpleGraph W) [DecidableRel G.Adj] : Finset (W × W × W) :=
  {p | (∃ u, G.Adj p.1 u ∧ G.Adj p.2.1 u ∧ G.Adj p.2.2 u) ∨ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2}

theorem card_bad : #(badTriples G) ≤ ∑ u, G.degree u ^ 3 + ∑ u, G.degree u ^ 2 := by
  let N := G.neighborFinset
  have h : badTriples G ⊆ (univ.biUnion fun u ↦ N u ×ˢ N u ×ˢ N u) ∪
      univ.biUnion fun u ↦ N u ×ˢ N u ×ˢ {u} := by
    rintro ⟨x, y, z⟩ hp
    simp only [badTriples, mem_filter, mem_univ, true_and] at hp
    simp only [N, mem_union, mem_biUnion, mem_univ, true_and, mem_product, mem_neighborFinset,
      mem_singleton]
    obtain ⟨u, h1, h2, h3⟩ | ⟨h1, h2⟩ := hp
    · exact .inl ⟨u, h1.symm, h2.symm, h3.symm⟩
    · exact .inr ⟨z, h1.symm, h2.symm, rfl⟩
  refine (card_le_card h).trans ((card_union_le _ _).trans (add_le_add ?_ ?_)) <;>
  · refine card_biUnion_le.trans (sum_le_sum fun u _ ↦ le_of_eq ?_)
    simp only [N, card_product, card_neighborFinset_eq_degree, card_singleton]
    ring

theorem bad_tuple {m k : ℕ} (hfree : H.Free G)
    (bipartite : ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A)) {e : V → Sym2 (V ⊕ V)}
    (hd : ∀ b, ¬(e b).IsDiag) (he : ∀ b, b ∉ A → ∀ x, H.Adj b x → .inl x ∈ e b)
    (hm : ∀ z, {b | b ∉ A ∧ e b = z}.ncard ≤ m) (σ : V ⊕ V ≃ Fin k) {f : Fin k → W}
    (hf : f ∈ tuplesIn (RichPair G m) k univ) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (f i, f j, f l) ∈ badTriples G := by
  classical
  by_contra! hbad
  simp only [tuplesIn, mem_filter, mem_univ, true_and, implies_true] at hf
  simp only [badTriples, mem_filter, mem_univ, true_and, not_or, not_exists] at hbad
  have hρ : (f ∘ σ).Injective := fun i j h ↦ by
    by_contra hij
    exact (hf (σ i) (σ j) (σ.injective.ne hij)).1 h
  let T : Sym2 (V ⊕ V) → Finset W := fun z ↦ {w | ∀ i ∈ z, G.Adj ((f ∘ σ) i) w}
  have hTc (z) (hz : ¬z.IsDiag) : m ≤ #(T z) := by
    induction z with
    | h i j =>
      have := (hf (σ i) (σ j) (σ.injective.ne (by simpa using hz))).2
      simpa only [T, shared, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Function.comp_apply]
        using this
  have hTd (z z') (hz : ¬z.IsDiag) (hz' : ¬z'.IsDiag) (h : z ≠ z') : Disjoint (T z) (T z') := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [T, mem_filter, mem_univ, true_and] at h1 h2
    induction z with
    | h i j =>
      obtain ⟨l, hl, hl'⟩ : ∃ l ∈ z', l ∉ s(i, j) := by
        by_contra! hn
        induction z' with
        | h a b =>
          have ha := hn a (by simp)
          have hb := hn b (by simp)
          have hab : a ≠ b := by simpa using hz'
          rw [Sym2.mem_iff] at ha hb
          obtain rfl | rfl := ha <;> obtain rfl | rfl := hb <;>
            first | exact hab rfl | exact h rfl | exact h Sym2.eq_swap
      simp only [Sym2.mem_iff, not_or] at hl'
      exact (hbad (σ i) (σ j) (σ l) (σ.injective.ne (by simpa using hz))
        (σ.injective.ne (Ne.symm hl'.1)) (σ.injective.ne (Ne.symm hl'.2))).1 w
          ⟨h1 i (by simp), h1 j (by simp), h2 l hl⟩
  refine hfree (copy_of_roots bipartite he hρ (T := fun b ↦ T (e b)) (fun b w hw ↦ ?_) fun s ↦ ?_)
  · simp only [T, mem_filter, mem_univ, true_and] at hw
    refine ⟨hw, ?_⟩
    rintro l rfl
    have hdb := hd b
    generalize e b = z at hw hdb
    induction z with
    | h i j =>
      have hi := hw i (by simp)
      have hj := hw j (by simp)
      refine (hbad (σ i) (σ j) (σ l) (σ.injective.ne (by simpa using hdb)) ?_ ?_).2 ⟨hi, hj⟩
      · intro h
        exact hi.ne (congrArg f h)
      · intro h
        exact hj.ne (congrArg f h)
  · have h1 : #s ≤ m * #(s.image fun b : {b // b ∉ A} ↦ e b) := by
      refine card_le_mul_card_image s m fun z _ ↦ ?_
      refine le_trans ?_ (hm z)
      rw [Set.ncard_eq_toFinset_card', ← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun b hb ↦ ?_
      simp only [Finset.mem_map, mem_filter, Function.Embedding.subtype_apply] at hb
      obtain ⟨b', ⟨-, h2⟩, rfl⟩ := hb
      simpa using ⟨b'.2, h2⟩
    have h2 : (s.biUnion fun b ↦ T (e b)) = (s.image fun b : {b // b ∉ A} ↦ e b).biUnion T := image_biUnion.symm
    rw [h2, card_biUnion]
    · refine h1.trans ?_
      rw [mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun z hz ↦ ?_
      obtain ⟨b, -, rfl⟩ := mem_image.1 hz
      exact hTc _ (hd b)
    · intro z hz z' hz' h
      obtain ⟨b, -, rfl⟩ := mem_image.1 hz
      obtain ⟨b', -, rfl⟩ := mem_image.1 hz'
      exact hTd _ _ (hd b) (hd b') h

theorem heavy_empty {k : ℕ} (hfree : H.Free G)
    (bipartite : ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A)) {e : V → Sym2 (V ⊕ V)}
    (hd : ∀ b, ¬(e b).IsDiag) (he : ∀ b, b ∉ A → ∀ x, H.Adj b x → .inl x ∈ e b)
    (σ : V ⊕ V ≃ Fin k) : tuplesIn (RichPair G (Fintype.card V + k)) k univ = ∅ := by
  classical
  refine eq_empty_iff_forall_notMem.2 fun f hf ↦ ?_
  simp only [tuplesIn, mem_filter, mem_univ, true_and, implies_true] at hf
  have hρ : (f ∘ σ).Injective := fun i j h ↦ by
    by_contra hij
    exact (hf (σ i) (σ j) (σ.injective.ne hij)).1 h
  let T : Sym2 (V ⊕ V) → Finset W := fun z ↦ {w | ∀ i ∈ z, G.Adj ((f ∘ σ) i) w}
  have hTc (z) (hz : ¬z.IsDiag) : Fintype.card V ≤ #(T z \ univ.image f) := by
    have h1 : Fintype.card V + k ≤ #(T z) := by
      induction z with
      | h i j =>
        have := (hf (σ i) (σ j) (σ.injective.ne (by simpa using hz))).2
        simpa only [T, shared, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Function.comp_apply]
        using this
    have h2 := le_card_sdiff (univ.image f) (T z)
    have h3 : #(univ.image f) ≤ k := card_image_le.trans (by simp)
    omega
  refine hfree (copy_of_roots bipartite he hρ (T := fun b ↦ T (e b) \ univ.image f)
    (fun b w hw ↦ ?_) fun s ↦ ?_)
  · simp only [T, Finset.mem_sdiff, mem_filter, mem_univ, true_and, mem_image, not_exists] at hw
    exact ⟨hw.1, fun i ↦ hw.2 (σ i)⟩
  · obtain rfl | ⟨b, hb⟩ := s.eq_empty_or_nonempty
    · simp
    calc #s ≤ Fintype.card {b // b ∉ A} := card_le_univ s
      _ ≤ Fintype.card V := Fintype.card_subtype_le _
      _ ≤ _ := hTc _ (hd b)
      _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun b : {b // b ∉ A} ↦ T (e b) \ univ.image f) hb)

theorem tuple_bound {m k : ℕ} (h : ∀ f ∈ tuplesIn (RichPair G m) k univ,
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (f i, f j, f l) ∈ badTriples G) :
    #(tuplesIn (RichPair G m) k univ) * Fintype.card W ^ 3 ≤
      k ^ 3 * ((∑ u, G.degree u ^ 3 + ∑ u, G.degree u ^ 2) * Fintype.card W ^ k) := by
  let D : Finset (Fin k × Fin k × Fin k) := {p | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  have h1 : tuplesIn (RichPair G m) k univ ⊆
      D.biUnion fun p ↦ {f | (f p.1, f p.2.1, f p.2.2) ∈ badTriples G} := by
    intro f hf
    obtain ⟨i, j, l, h1, h2, h3, h4⟩ := h f hf
    exact mem_biUnion.2 ⟨(i, j, l), by simp [D, h1, h2, h3], by simpa using h4⟩
  have h2 : #D ≤ k ^ 3 := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  calc _ ≤ (∑ p ∈ D, #{f : Fin k → W | (f p.1, f p.2.1, f p.2.2) ∈ badTriples G}) *
        Fintype.card W ^ 3 := Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ p ∈ D, #(badTriples G) * Fintype.card W ^ k := by
      rw [sum_mul]
      refine sum_le_sum fun p hp ↦ ?_
      simp only [D, mem_filter, mem_univ, true_and] at hp
      exact tuple_count hp.1 hp.2.1 hp.2.2 _
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ card_bad)

end Copies

theorem trim_degrees {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {Θ : ℝ}
    (hΘ : 0 < Θ) : ∃ G' : SimpleGraph W, ∃ _ : DecidableRel G'.Adj, G' ≤ G ∧
      (∀ v, (G'.degree v : ℝ) ≤ Θ) ∧
      2 * (#G.edgeFinset : ℝ) ≤ 2 * #G'.edgeFinset + 2 * (∑ v, (G.degree v : ℝ) ^ 2) / Θ := by
  classical
  let G' : SimpleGraph W :=
    { Adj := fun x y ↦ G.Adj x y ∧ (G.degree x : ℝ) ≤ Θ ∧ (G.degree y : ℝ) ≤ Θ
      symm := ⟨fun x y h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h ↦ h.1.ne rfl⟩ }
  have hG : G' ≤ G := fun x y h ↦ h.1
  let al : W → W → ℝ := fun x y ↦ if G.Adj x y then 1 else 0
  let bl : W → W → ℝ := fun x y ↦ if G'.Adj x y then 1 else 0
  have ha (x) : ∑ y, al x y = G.degree x := by
    simp only [al, sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hb (x) : ∑ y, bl x y = G'.degree x := by
    simp only [bl, sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hs (x y) : al x y = al y x := by simp only [al, G.adj_comm x y]
  have h0 (x y) : 0 ≤ al x y := by positivity
  have h0' (x y) : 0 ≤ bl x y := by positivity
  refine ⟨G', inferInstance, hG, fun v ↦ ?_, ?_⟩
  · by_cases hv : (G.degree v : ℝ) ≤ Θ
    · exact le_trans (by exact_mod_cast degree_le_of_le hG) hv
    · rw [← hb, sum_eq_zero fun y _ ↦ ?_]
      · exact hΘ.le
      · exact ite_eq_right fun h : G'.Adj v y ↦ hv h.2.1
  · have h1 (x y) : al x y ≤ bl x y + (if Θ < G.degree x then al x y else 0) +
        (if Θ < G.degree y then al y x else 0) := by
      rw [hs y x]
      have := h0 x y
      have := h0' x y
      by_cases h1 : Θ < G.degree x
      · rw [ite_eq_left h1]
        split_ifs <;> linarith
      by_cases h2 : Θ < G.degree y
      · rw [ite_eq_right h1, ite_eq_left h2]
        linarith
      rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
      by_cases h3 : G.Adj x y
      · have h4 : G'.Adj x y := ⟨h3, not_lt.1 h1, not_lt.1 h2⟩
        simp only [al, bl, h3, h4, ite_true, le_refl]
      · simpa only [al, h3, ite_false] using h0' x y
    have h2 := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦ h1 x y
    have h4 : ∑ x, ∑ y, (if Θ < G.degree x then al x y else 0) ≤
        (∑ v, (G.degree v : ℝ) ^ 2) / Θ := by
      rw [sum_div]
      refine sum_le_sum fun x _ ↦ ?_
      split_ifs with h
      · rw [ha, le_div_iff₀ hΘ, sq]
        exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)
      · rw [sum_const_zero]
        positivity
    have h5 : ∑ x, (G.degree x : ℝ) = 2 * #G.edgeFinset := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h6 : ∑ x, (G'.degree x : ℝ) = 2 * #G'.edgeFinset := by
      exact_mod_cast G'.sum_degrees_eq_twice_card_edges
    simp only [sum_add_distrib] at h2
    rw [sum_comm (f := fun x y ↦ if Θ < G.degree y then al y x else 0)] at h2
    simp only [ha, hb, h5, h6] at h2
    have h7 : 2 * (∑ v, (G.degree v : ℝ) ^ 2) / Θ =
        (∑ v, (G.degree v : ℝ) ^ 2) / Θ + (∑ v, (G.degree v : ℝ) ^ 2) / Θ := by ring
    linarith

theorem rpow_eq_mul_sqrt (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
  have h : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num, Real.rpow_mul (Nat.cast_nonneg n),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, pow_succ, h]

theorem degree_two_upper_bound {V : Type*} [Fintype V] (H : SimpleGraph V) (A : Set V) (t : ℕ)
    (hm : 2 ≤ t + 1)
    (bipartite : ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A))
    (degree_two : ∀ b, b ∉ A → (H.neighborSet b).ncard ≤ 2)
    (at_most : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (H.commonNeighbors x y).ncard ≤ t + 1)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n H : ℝ) ≤ (√(t : ℝ) / 2 + ε) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨e, hd, he, hf⟩ := assign_pairs hm bipartite degree_two at_most
  let k := Fintype.card (V ⊕ V)
  let σ : V ⊕ V ≃ Fin k := Fintype.equivFin _
  have hco {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : H.Free G) :=
    coarse (heavy_empty h bipartite hd he σ)
  set C : ℝ := 4 * k * ((Fintype.card V + k : ℕ) + k)
  have hC : 0 ≤ C := by positivity
  obtain ⟨δ, hδ, hcl⟩ := clique_bound hC t k ε hε
  let K : ℝ := k ^ 3 * (2 * C)
  have hK : 0 ≤ K := by positivity
  let θ : ℝ := δ / (2 * K + 1)
  have hθ : 0 < θ := by positivity
  have hθK : θ * (2 * K + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have ev1 : ∀ᶠ n : ℕ in atTop, 1 / δ < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have ev2 : ∀ᶠ n : ℕ in atTop, 1 / θ < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have ev3 : ∀ᶠ n : ℕ in atTop, 4 * C / θ / ε < √(n : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  filter_upwards [ev1, ev2, ev3] with n h1 h2 h3
  rw [div_lt_iff₀' hδ] at h1
  rw [div_lt_iff₀' hθ] at h2
  rw [div_lt_iff₀' hε] at h3
  have hn : (0 : ℝ) < n := by
    by_contra! h
    nlinarith
  rw [rpow_eq_mul_sqrt]
  have key : (extremalNumber (Fintype.card (Fin n)) H : ℝ) ≤
      (√(t : ℝ) / 2 + ε) * (n * √(n : ℝ)) := by
    rw [extremalNumber_le_iff_of_nonneg H (by positivity)]
    intro G _ hG
    obtain ⟨G', _, hle, hdeg, hed⟩ := trim_degrees (G := G) (Θ := θ * n) (by positivity)
    have hG' : H.Free G' := fun h ↦ hG (h.mono_right hle)
    have c1 := square_degrees (hco G hG) hC
    have c2 := square_degrees (hco G' hG') hC
    have b1 := tuple_bound fun f hF ↦ bad_tuple hG' bipartite hd he hf σ hF
    rw [Fintype.card_fin] at c1 c2 b1
    have b2 : (#(tuplesIn (RichPair G' (t + 1)) k univ) : ℝ) * n ^ 3 ≤
        k ^ 3 * ((∑ u, (G'.degree u : ℝ) ^ 3 + ∑ u, (G'.degree u : ℝ) ^ 2) * n ^ k) := by
      exact_mod_cast b1
    have b3 : ∑ u, (G'.degree u : ℝ) ^ 3 ≤ θ * n * (2 * C * n ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left c2 (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun u _ ↦ ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (hdeg u) (by positivity)
    have b4 : ∑ u, (G'.degree u : ℝ) ^ 2 ≤ θ * n * (2 * C * n ^ 2) :=
      c2.trans (le_mul_of_one_le_left (by positivity) h2.le)
    have b5 : (#(tuplesIn (RichPair G' (t + 1)) k univ) : ℝ) ≤ δ * n ^ k := by
      refine le_of_mul_le_mul_right (b2.trans ?_) (pow_pos hn 3)
      calc _ ≤ (k : ℝ) ^ 3 * ((θ * n * (2 * C * n ^ 2) + θ * n * (2 * C * n ^ 2)) * n ^ k) := by
            gcongr
        _ = θ * (2 * K) * n ^ k * n ^ 3 := by
            simp only [K]
            ring
        _ ≤ δ * n ^ k * n ^ 3 := by
            gcongr
            linarith
    have b6 := hcl n G' (hco G' hG') h1.le univ b5
    have b7 : ∑ x, (G'.degree x : ℝ) = 2 * #G'.edgeFinset := by
      exact_mod_cast G'.sum_degrees_eq_twice_card_edges
    rw [b7, card_univ, Fintype.card_fin] at b6
    have b8 : 2 * (∑ v, (G.degree v : ℝ) ^ 2) / (θ * n) ≤ ε * (n * √(n : ℝ)) := by
      calc _ ≤ 2 * (2 * C * n ^ 2) / (θ * n) := by gcongr
        _ = 4 * C / θ * n := by
            field_simp
            ring
        _ ≤ ε * √(n : ℝ) * n := by gcongr
        _ = _ := by ring
    linarith
  rwa [Fintype.card_fin] at key

theorem main_theorem {V : Type*} [Fintype V] (H : SimpleGraph V) (A : Set V) (m : ℕ)
    (hm : 2 ≤ m)
    (bipartite : ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A))
    (degree_two : ∀ b, b ∉ A → (H.neighborSet b).ncard ≤ 2)
    (at_most : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (H.commonNeighbors x y).ncard ≤ m)
    (attained : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (H.commonNeighbors x y).ncard = m) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (extremalNumber n H : ℝ) ≤ (√((m : ℝ) - 1) / 2 + ε) * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    (Tendsto (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin m)) : ℝ) /
        (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 (√((m : ℝ) - 1) / 2)) →
      Tendsto (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop
        (𝓝 (√((m : ℝ) - 1) / 2))) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have h1 : ((t + 1 : ℕ) : ℝ) - 1 = t := by push_cast; ring
  rw [h1]
  have h2 := degree_two_upper_bound H A t hm bipartite degree_two at_most
  refine ⟨h2, fun h3 ↦ ?_⟩
  have h4 : completeBipartiteGraph (Fin 2) (Fin (t + 1)) ⊑ H := by
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := attained
    have hc' : Nat.card (H.commonNeighbors x y) = t + 1 := hc
    obtain ⟨g⟩ : Nonempty (Fin (t + 1) ≃ H.commonNeighbors x y) := ⟨(Finite.equivFinOfCardEq hc').symm⟩
    have hg (i) : H.Adj x (g i) ∧ H.Adj y (g i) := (g i).2
    refine ⟨⟨⟨Sum.elim ![x, y] fun i ↦ g i, ?_⟩, ?_⟩⟩
    · rintro (i | i) (j | j) h
      · simp at h
      · fin_cases i
        · exact (hg j).1
        · exact (hg j).2
      · fin_cases j
        · exact (hg i).1.symm
        · exact (hg i).2.symm
      · simp at h
    · refine Function.Injective.sumElim ?_ (Subtype.val_injective.comp g.injective) ?_
      · intro i j h
        fin_cases i <;> fin_cases j <;> simp_all
      · intro i j h
        fin_cases i
        · exact (hg j).1.ne h
        · exact (hg j).2.ne h
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 h3).1 a ha] with n hn
    refine hn.trans_le ?_
    gcongr
    exact h4.extremalNumber_le
  · filter_upwards [h2 ((a - √(t : ℝ) / 2) / 2) (by linarith), eventually_gt_atTop 0] with n hn hn0
    have : (0 : ℝ) < n ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
    rw [div_lt_iff₀ this]
    refine hn.trans_lt ?_
    gcongr
    linarith

end Erdos766.DegreeTwo
