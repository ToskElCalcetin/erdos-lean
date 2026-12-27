import Mathlib

open Finset

namespace Erdos712.BalancedTuples

structure PartiteHypergraph (r M : ℕ) where
  edges : Finset (Finset (Fin (r + 1) × Fin M))
  uniform : ∀ e ∈ edges, #e = r
  partite : ∀ e ∈ edges, ∀ v ∈ e, ∀ w ∈ e, v.1 = w.1 → v = w

namespace PartiteHypergraph

variable {r M : ℕ}

def HasComplete (G : PartiteHypergraph r M) : Prop :=
  ∃ S : Finset (Fin (r + 1) × Fin M), #S = r + 1 ∧ ∀ e ⊆ S, #e = r → e ∈ G.edges

def density (G : PartiteHypergraph r M) (i : Fin (r + 1)) : ℚ :=
  #{e ∈ G.edges | ∀ v ∈ e, v.1 ≠ i} / (M : ℚ) ^ r

def degree (G : PartiteHypergraph r M) (g : Finset (Fin (r + 1) × Fin M)) (i : Fin (r + 1)) : ℕ :=
  #{e ∈ G.edges | g ⊆ e ∧ ∀ v ∈ e, v.1 ≠ i}

def TuplesBalanced (G : PartiteHypergraph r M) (l : ℕ) : Prop :=
  ∀ g : Finset (Fin (r + 1) × Fin M), #g = l → (∀ v ∈ g, ∀ w ∈ g, v.1 = w.1 → v = w) →
    ∀ i j, (∀ v ∈ g, v.1 ≠ i) → (∀ v ∈ g, v.1 ≠ j) → G.degree g i = G.degree g j

end PartiteHypergraph

variable {r M : ℕ}

def tuple (L : Finset (Fin (r + 1))) (x : Fin (r + 1) → Fin M) : Finset (Fin (r + 1) × Fin M) :=
  L.image fun j => (j, x j)

lemma mem_tuple {L : Finset (Fin (r + 1))} {x : Fin (r + 1) → Fin M} {v : Fin (r + 1) × Fin M} :
    v ∈ tuple L x ↔ v.1 ∈ L ∧ x v.1 = v.2 := by
  obtain ⟨j, u⟩ := v
  simp only [tuple, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨hk, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨j, h, rfl, rfl⟩

lemma card_tuple (L : Finset (Fin (r + 1))) (x : Fin (r + 1) → Fin M) : #(tuple L x) = #L :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

lemma tuple_congr {L : Finset (Fin (r + 1))} {x y : Fin (r + 1) → Fin M}
    (h : ∀ j ∈ L, x j = y j) : tuple L x = tuple L y := by
  ext v
  rw [mem_tuple, mem_tuple]
  exact and_congr_right fun hv => by rw [h _ hv]

lemma tuple_subset {L K : Finset (Fin (r + 1))} (hLK : L ⊆ K) {x y : Fin (r + 1) → Fin M} :
    tuple L y ⊆ tuple K x ↔ ∀ j ∈ L, x j = y j := by
  constructor
  · intro h j hj
    exact (mem_tuple.1 (h (mem_tuple.2 ⟨hj, rfl⟩ : (j, y j) ∈ tuple L y))).2
  · intro h v hv
    rw [mem_tuple] at hv ⊢
    exact ⟨hLK hv.1, by rw [h _ hv.1, hv.2]⟩

lemma exists_tuple (x : Fin (r + 1) → Fin M) (g : Finset (Fin (r + 1) × Fin M))
    (hg : ∀ v ∈ g, ∀ w ∈ g, v.1 = w.1 → v = w) :
    ∃ L y, tuple L y = g ∧ #L = #g ∧ ∀ j, j ∈ L ↔ ∃ v ∈ g, v.1 = j := by
  classical
  refine ⟨g.image Prod.fst, fun j => if h : ∃ v ∈ g, v.1 = j then h.choose.2 else x j, ?_, ?_, ?_⟩
  · ext v
    simp only [mem_tuple, mem_image]
    constructor
    · rintro ⟨h, hv⟩
      rw [dite_eq_left h] at hv
      have : h.choose = v := Prod.ext h.choose_spec.2 hv
      exact this ▸ h.choose_spec.1
    · intro hv
      have h : ∃ w ∈ g, w.1 = v.1 := ⟨v, hv, rfl⟩
      refine ⟨h, ?_⟩
      rw [dite_eq_left h, hg _ h.choose_spec.1 v hv h.choose_spec.2]
  · exact card_image_of_injOn fun v hv w hw h => hg v hv w hw h
  · simp

lemma exists_face (x : Fin (r + 1) → Fin M) (e : Finset (Fin (r + 1) × Fin M)) (he : #e = r)
    (hp : ∀ v ∈ e, ∀ w ∈ e, v.1 = w.1 → v = w) (i : Fin (r + 1)) (hi : ∀ v ∈ e, v.1 ≠ i) :
    ∃ y, tuple (univ.erase i) y = e := by
  obtain ⟨L, y, rfl, hL, hm⟩ := exists_tuple x e hp
  have : L = univ.erase i := by
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := (hm j).1 hj
      exact mem_erase.2 ⟨hi v hv, mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hL, he, Nat.add_sub_cancel]
  exact ⟨y, by rw [this]⟩

lemma degree_mul (G : PartiteHypergraph r M) (L : Finset (Fin (r + 1))) (y : Fin (r + 1) → Fin M)
    (i : Fin (r + 1)) (hi : i ∉ L) :
    M * G.degree (tuple L y) i =
      #{x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ tuple (univ.erase i) x ∈ G.edges} := by
  classical
  have hLi : L ⊆ univ.erase i := fun j hj => mem_erase.2 ⟨fun h => hi (h ▸ hj), mem_univ _⟩
  symm
  rw [PartiteHypergraph.degree, card_eq_sum_card_fiberwise (f := fun x => tuple (univ.erase i) x)
    (t := {e ∈ G.edges | tuple L y ⊆ e ∧ ∀ v ∈ e, v.1 ≠ i})]
  · rw [sum_const_nat (m := M), mul_comm]
    intro e he
    obtain ⟨he, hge, hei⟩ := mem_filter.1 he
    obtain ⟨z, rfl⟩ := exists_face y e (G.uniform e he) (G.partite e he) i hei
    have : ({x ∈ ({x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧
        tuple (univ.erase i) x ∈ G.edges} : Finset _) | tuple (univ.erase i) x =
          tuple (univ.erase i) z} : Finset _) = univ.image fun v => Function.update z i v := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨x i, funext fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          simp
        · rw [Function.update_of_ne hj]
          exact (tuple_subset subset_rfl).1 h.le j (mem_erase.2 ⟨hj, mem_univ _⟩)
      · rintro ⟨v, rfl⟩
        have hz : tuple (univ.erase i) (Function.update z i v) = tuple (univ.erase i) z :=
          tuple_congr fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
        refine ⟨⟨fun j hj => ?_, hz ▸ he⟩, hz⟩
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact (tuple_subset hLi).1 hge j hj
    rw [this, card_image_of_injective _ (Function.update_injective z i), card_univ,
      Fintype.card_fin]
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨h2, (tuple_subset hLi).2 h1, fun v hv => ?_⟩
    exact ne_of_mem_erase (mem_tuple.1 hv).1

lemma density_mul (G : PartiteHypergraph r M) (hM : 0 < M) (i : Fin (r + 1)) :
    G.density i * (M : ℚ) ^ (r + 1) =
      #{x : Fin (r + 1) → Fin M | tuple (univ.erase i) x ∈ G.edges} := by
  have h := degree_mul G ∅ (fun _ => ⟨0, hM⟩) i (notMem_empty i)
  have h0 : G.degree (tuple ∅ fun _ => ⟨0, hM⟩) i = #{e ∈ G.edges | ∀ v ∈ e, v.1 ≠ i} := by
    simp [PartiteHypergraph.degree, tuple]
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_and] at h
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [PartiteHypergraph.density, ← h, h0]
  push_cast
  field_simp
  ring

lemma complete_of_faces (G : PartiteHypergraph r M) (x : Fin (r + 1) → Fin M)
    (h : ∀ i, tuple (univ.erase i) x ∈ G.edges) : G.HasComplete := by
  refine ⟨tuple univ x, by rw [card_tuple, card_univ, Fintype.card_fin], fun e he hr => ?_⟩
  obtain ⟨v, hv, hve⟩ : ∃ v ∈ tuple univ x, v ∉ e := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [card_tuple, card_univ, Fintype.card_fin, hr]
    exact Nat.lt_succ_self r
  have : e = tuple (univ.erase v.1) x := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · have hw' := mem_tuple.1 (he hw)
      refine mem_tuple.2 ⟨mem_erase.2 ⟨fun h => hve ?_, mem_univ _⟩, hw'.2⟩
      have : v = w := Prod.ext h.symm (by rw [← (mem_tuple.1 hv).2, ← hw'.2, h])
      exact this ▸ hw
    · rw [card_tuple, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hr,
        Nat.add_sub_cancel]
  exact this ▸ h v.1

lemma faces_of_complete (hr : 2 ≤ r) (G : PartiteHypergraph r M) (h : G.HasComplete) :
    ∃ x : Fin (r + 1) → Fin M, ∀ i, tuple (univ.erase i) x ∈ G.edges := by
  obtain ⟨S, hS, hE⟩ := h
  have hne : 0 < #S := by omega
  obtain ⟨v₀, -⟩ := card_pos.1 hne
  have hp : ∀ v ∈ S, ∀ w ∈ S, v.1 = w.1 → v = w := by
    intro v hv w hw hvw
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ S, u ∉ ({v, w} : Finset _) := by
      refine exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt card_le_two ?_)
      omega
    simp only [mem_insert, mem_singleton, not_or] at hu'
    refine G.partite (S.erase u) (hE _ (erase_subset _ _) ?_) v ?_ w ?_ hvw
    · rw [card_erase_of_mem hu, hS, Nat.add_sub_cancel]
    · exact mem_erase.2 ⟨fun h => hu'.1 h.symm, hv⟩
    · exact mem_erase.2 ⟨fun h => hu'.2 h.symm, hw⟩
  obtain ⟨L, y, rfl, hL, -⟩ := exists_tuple (fun _ => v₀.2) S hp
  have hL' : L = univ := by
    rw [← card_eq_iff_eq_univ, hL, hS, Fintype.card_fin]
  subst hL'
  refine ⟨y, fun i => hE _ ((tuple_subset (erase_subset _ _)).2 fun _ _ => rfl) ?_⟩
  rw [card_tuple, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

lemma exists_graph (Z : (Fin (r + 1) → Fin M) → Fin (r + 1) → Prop)
    (hZ : ∀ x y i, (∀ j, j ≠ i → x j = y j) → Z x i → Z y i) :
    ∃ G : PartiteHypergraph r M, ∀ x i, tuple (univ.erase i) x ∈ G.edges ↔ ¬ Z x i := by
  classical
  refine ⟨⟨(univ.filter fun p : (Fin (r + 1) → Fin M) × Fin (r + 1) => ¬ Z p.1 p.2).image
    fun p => tuple (univ.erase p.2) p.1, ?_, ?_⟩, fun x i => ?_⟩
  · intro e he
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    rw [card_tuple, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  · intro e he v hv w hw hvw
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    exact Prod.ext hvw (by rw [← (mem_tuple.1 hv).2, ← (mem_tuple.1 hw).2, hvw])
  · simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨y, j, hy, h⟩ hx
      have hji : j = i := by
        by_contra hne
        have h1 : (i, y i) ∈ tuple (univ.erase j) y :=
          mem_tuple.2 ⟨mem_erase.2 ⟨fun h => hne h.symm, mem_univ _⟩, rfl⟩
        rw [h] at h1
        exact (mem_erase.1 (mem_tuple.1 h1).1).1 rfl
      subst hji
      refine hy (hZ x y j (fun k hk => ?_) hx)
      exact ((tuple_subset subset_rfl).1 h.le k (mem_erase.2 ⟨hk, mem_univ _⟩))
    · exact fun h => ⟨x, i, h, rfl⟩

lemma graph_of_count (hr : 2 ≤ r) (hM : 0 < M) (Z : (Fin (r + 1) → Fin M) → Fin (r + 1) → Prop)
    [∀ x i, Decidable (Z x i)]
    (hZ : ∀ x y i, (∀ j, j ≠ i → x j = y j) → Z x i → Z y i) (hc : ∀ x, ∃ i, Z x i)
    (q : ℕ) (hq : 0 < q) (hd : ∀ i, q * #{x | Z x i} = M ^ (r + 1)) :
    ∃ G : PartiteHypergraph r M, ¬ G.HasComplete ∧ (∀ i, G.density i = 1 - 1 / (q : ℚ)) ∧
      ∀ l, (∀ (L : Finset (Fin (r + 1))) (y : Fin (r + 1) → Fin M) (i j : Fin (r + 1)),
        #L = l → i ∉ L → j ∉ L → #{x : Fin (r + 1) → Fin M | (∀ k ∈ L, x k = y k) ∧ Z x i} =
          #{x : Fin (r + 1) → Fin M | (∀ k ∈ L, x k = y k) ∧ Z x j}) → G.TuplesBalanced l := by
  obtain ⟨G, hG⟩ := exists_graph Z hZ
  refine ⟨G, fun h => ?_, fun i => ?_, fun l hl g hgl hgp i j hi hj => ?_⟩
  · obtain ⟨x, hx⟩ := faces_of_complete hr G h
    obtain ⟨i, hi⟩ := hc x
    exact (hG x i).1 (hx i) hi
  · have h1 := density_mul G hM i
    simp only [hG] at h1
    have h2 := card_filter_add_card_filter_not (s := univ) (fun x : Fin (r + 1) → Fin M => Z x i)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
    have h3 : (q : ℚ) * #{x | Z x i} = (M : ℚ) ^ (r + 1) := by exact_mod_cast hd i
    have h4 : (#{x | Z x i} : ℚ) + #{x | ¬ Z x i} = (M : ℚ) ^ (r + 1) := by exact_mod_cast h2
    have hM' : (M : ℚ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    apply mul_right_cancel₀ hM'
    rw [h1, eq_sub_of_add_eq' h4, sub_mul, one_mul, ← h3]
    field_simp
  · obtain ⟨L, y, rfl, hL, hm⟩ := exists_tuple (fun _ => ⟨0, hM⟩) g hgp
    have out : ∀ i, (∀ v ∈ tuple L y, v.1 ≠ i) → i ∉ L := fun i hi hiL => by
      obtain ⟨v, hv, h⟩ := (hm i).1 hiL
      exact hi v hv h
    have split : ∀ i, #{x : Fin (r + 1) → Fin M | (∀ k ∈ L, x k = y k) ∧ Z x i} +
        #{x : Fin (r + 1) → Fin M | (∀ k ∈ L, x k = y k) ∧ ¬ Z x i} =
          #{x : Fin (r + 1) → Fin M | ∀ k ∈ L, x k = y k} := fun i => by
      rw [← filter_filter, ← filter_filter]
      exact card_filter_add_card_filter_not _
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [degree_mul G L y i (out i hi), degree_mul G L y j (out j hj)]
    simp only [hG]
    have h1 := split i
    have h2 := split j
    have h3 := hl L y i j (hL.trans hgl) (out i hi) (out j hj)
    omega

lemma fiber_card {A K : Type} [AddCommGroup A] [AddCommGroup K]
    [Fintype K] [DecidableEq K] (e : Fin M ≃ A) (φ : (Fin (r + 1) → A) →+ K)
    (L : Finset (Fin (r + 1))) (y : Fin (r + 1) → Fin M)
    (h : ∀ γ, ∃ z : Fin (r + 1) → A, (∀ j ∈ L, z j = 0) ∧ φ z = γ) (γ : K) :
    Fintype.card K * #{x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ φ (fun j => e (x j)) = γ} =
      #{x : Fin (r + 1) → Fin M | ∀ j ∈ L, x j = y j} := by
  have key : ∀ γ δ : K, #{x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ φ (fun j => e (x j)) = γ} ≤
      #{x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ φ (fun j => e (x j)) = δ} := by
    intro γ δ
    obtain ⟨z, hz, hφ⟩ := h (δ - γ)
    refine card_le_card_of_injOn (fun x j => e.symm (e (x j) + z j)) ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, fun j hj => ?_, ?_⟩
      · simp [hz j hj, h1 j hj]
      · have : (fun j => e (e.symm (e (x j) + z j))) = (fun j => e (x j)) + z := by
          ext j
          simp
        rw [this, map_add, h2, hφ, add_sub_cancel]
    · intro x _ x' _ hxx
      funext j
      simpa using congrFun hxx j
  rw [card_eq_sum_card_fiberwise (s := {x : Fin (r + 1) → Fin M | ∀ j ∈ L, x j = y j})
    (f := fun x => φ (fun j => e (x j))) (t := univ) (fun _ _ => mem_univ _)]
  simp only [filter_filter]
  rw [sum_const_nat (fun δ _ => le_antisymm (key δ γ) (key γ δ)), card_univ]

lemma exists_form (F : Type) [Field F] [Algebra (ZMod 2) F] :
    ∃ f : F →ₗ[ZMod 2] ZMod 2, f 1 = 1 := by
  by_contra! h
  refine one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).1 fun f => ?_)
  have h01 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  exact h01 _ (h f)

lemma hyperplane_add {F : Type} [Field F] [Algebra (ZMod 2) F] (f : F →ₗ[ZMod 2] ZMod 2)
    (hf : f 1 = 1) {c c' : F} (hc : c ≠ 0) (hc' : c' ≠ 0) (hne : c ≠ c') (γ : F) :
    ∃ u v : LinearMap.ker f, c * u + c' * v = γ := by
  have h01 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  obtain ⟨h, h1, h2⟩ : ∃ h, f h = 0 ∧ f (c / c' * h) = 1 := by
    by_contra! H
    have key : ∀ x, f (c / c' * x) = f x * f (c / c') := by
      intro x
      have := h01 _ (H (x - f x • 1) (by simp [hf]))
      rw [mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, smul_eq_mul] at this
      exact sub_eq_zero.1 this
    by_cases hw : f (c / c') = 1
    · have hw1 : c / c' - 1 ≠ 0 := sub_ne_zero.2 fun h => hne ((div_eq_one_iff_eq hc').1 h)
      have h3 := key (c / c' - 1)⁻¹
      rw [hw, mul_one, ← sub_eq_zero, ← map_sub] at h3
      have h4 : c / c' * (c / c' - 1)⁻¹ - (c / c' - 1)⁻¹ = 1 := by
        rw [← sub_one_mul, mul_inv_cancel₀ hw1]
      rw [h4, hf] at h3
      exact one_ne_zero h3
    · have h3 := key (c / c')⁻¹
      rw [h01 _ hw, mul_zero, mul_inv_cancel₀ (div_ne_zero hc hc'), hf] at h3
      exact one_ne_zero h3
  by_cases hγ : f (γ / c') = 1
  · refine ⟨⟨h, h1⟩, ⟨γ / c' - c / c' * h, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hγ, h2, sub_self]
    · field_simp
      ring
  · refine ⟨0, ⟨γ / c', h01 _ hγ⟩, ?_⟩
    simp [mul_div_cancel₀ _ hc']

section Blocks

variable {F : Type} [Fintype F] [DecidableEq F] {k t : ℕ}

def twin (a : F) : (F × Fin k) ⊕ Fin t → (F × Fin k) ⊕ Fin t :=
  Sum.map (fun p => (a, p.2)) id

lemma twin_fiber {R : Type} [Fintype R] [DecidableEq R] (ρ : R ≃ (F × Fin k) ⊕ Fin t)
    (i : (F × Fin k) ⊕ Fin t) :
    #{p : F × R | twin p.1 (ρ p.2) = i} = Fintype.card F := by
  rw [← card_univ]
  symm
  rcases i with ⟨b, κ⟩ | ν
  · refine card_bij (fun a _ => (b, ρ.symm (.inl (a, κ)))) (fun a _ => mem_filter.2 ⟨mem_univ _, by simp [twin]⟩)
      (fun a _ a' _ h => by simpa using h) fun p hp => ?_
    replace hp := (mem_filter.1 hp).2
    obtain ⟨c, s⟩ := p
    obtain ⟨j, rfl⟩ := ρ.symm.surjective s
    rcases j with ⟨a, κ'⟩ | ν' <;> simp [twin] at hp ⊢
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, rfl⟩
  · refine card_bij (fun a _ => (a, ρ.symm (.inr ν))) (fun a _ => mem_filter.2 ⟨mem_univ _, by simp [twin]⟩)
      (fun a _ a' _ h => by simpa using h) fun p hp => ?_
    replace hp := (mem_filter.1 hp).2
    obtain ⟨c, s⟩ := p
    obtain ⟨j, rfl⟩ := ρ.symm.surjective s
    rcases j with ⟨a, κ'⟩ | ν' <;> simp [twin] at hp ⊢
    exact hp.symm

lemma two_blocks (S : Finset ((F × Fin k) ⊕ Fin t)) (hS : #S < (Fintype.card F - 2) * k) (a : F) :
    ∃ b b' : F, b ≠ b' ∧ b ≠ a ∧ b' ≠ a ∧ (∃ κ, .inl (b, κ) ∉ S) ∧ ∃ κ, .inl (b', κ) ∉ S := by
  classical
  set B : Finset F := {b | ∀ κ, .inl (b, κ) ∈ S} with hB
  have h1 : #B * k ≤ #S := by
    calc #B * k = #(B ×ˢ (univ : Finset (Fin k))) := by simp
      _ ≤ #S := card_le_card_of_injOn (fun p => .inl p)
        (fun p hp => by
          have := (mem_product.1 hp).1
          rw [hB, mem_filter] at this
          exact this.2 p.2) (fun p _ p' _ h => Sum.inl.inj h)
  have h2 : #B < Fintype.card F - 2 := lt_of_mul_lt_mul_right (h1.trans_lt hS) (Nat.zero_le k)
  have h3 : 1 < #(insert a B)ᶜ := by
    have := card_insert_le a B
    rw [card_compl]
    omega
  obtain ⟨b, hb, b', hb', hne⟩ := one_lt_card.1 h3
  simp only [hB, mem_compl, mem_insert, mem_filter, mem_univ, true_and, not_or, not_forall]
    at hb hb'
  exact ⟨b, b', hne, hb.1, hb'.1, hb.2, hb'.2⟩

variable [Field F]

def coeffT (a : F) : (F × Fin k) ⊕ Fin t → F := Sum.elim (fun p => p.1 - a) fun _ => 0

def coeffZ (n : ℕ) (a : F) : (F × Fin k) ⊕ Fin t → ZMod n :=
  Sum.elim (fun p => if p.1 = a then 0 else 1) fun _ => 0

variable [Algebra (ZMod 2) F] (f : F →ₗ[ZMod 2] ZMod 2) (N : ℕ)
  (ι : Fin (r + 1) ≃ (F × Fin k) ⊕ Fin t)

def blockForm (a : F) : (Fin (r + 1) → LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1)) →+
    F × ZMod (r + 1) :=
  AddMonoidHom.mk' (fun z => (∑ j, coeffT a (ι j) * (z j).1, ∑ j, coeffZ (r + 1) a (ι j) * (z j).2.1))
    fun z z' => by simp [mul_add, sum_add_distrib]

omit [Fintype F] in
lemma blockForm_apply (a : F) (z : Fin (r + 1) → LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1)) :
    blockForm f N ι a z =
      (∑ j, coeffT a (ι j) * (z j).1, ∑ j, coeffZ (r + 1) a (ι j) * (z j).2.1) := rfl

omit [Fintype F] in
lemma blockForm_congr {a : F} {i : Fin (r + 1)} {s : (F × Fin k) ⊕ Fin t} (h : twin a s = ι i)
    (z z' : Fin (r + 1) → LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1))
    (hz : ∀ j, j ≠ i → z j = z' j) : blockForm f N ι a z = blockForm f N ι a z' := by
  have h0 : coeffT a (ι i) = 0 ∧ coeffZ (r + 1) a (ι i) = 0 := by
    rw [← h]
    rcases s with ⟨b, κ⟩ | ν <;> simp [twin, coeffT, coeffZ]
  rw [blockForm_apply, blockForm_apply]
  refine congrArg₂ Prod.mk (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_) <;>
    by_cases hj : j = i
  · rw [hj, h0.1, zero_mul, zero_mul]
  · rw [hz j hj]
  · rw [hj, h0.2, zero_mul, zero_mul]
  · rw [hz j hj]

omit [Fintype F] in
lemma blockForm_eq (hf : f 1 = 1) (z : Fin (r + 1) → LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1)) :
    ∃ c, ∀ a, (blockForm f N ι a z).1 = a ↔ c = a := by
  set σ : LinearMap.ker f := ∑ j, Sum.elim (fun _ => (z j).1) (fun _ => 0) (ι j) with hσ
  set μ : F := ∑ j, Sum.elim (fun p => p.1) (fun _ => 0) (ι j) * ((z j).1 : F) with hμ
  have hσ' : (σ : F) = ∑ j, ((Sum.elim (fun _ => (z j).1) (fun _ => 0) (ι j) : LinearMap.ker f) : F) :=
    Submodule.coe_sum (LinearMap.ker f) _ _
  have h0 : 1 + (σ : F) ≠ 0 := by
    intro h
    have := congrArg f h
    rw [map_add, hf, LinearMap.mem_ker.1 σ.2, map_zero, add_zero] at this
    exact one_ne_zero this
  have h1 : ∀ a, (blockForm f N ι a z).1 = μ - a * σ := by
    intro a
    simp only [blockForm_apply, hσ', hμ, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases ι j with p | ν <;> simp [coeffT, sub_mul]
  refine ⟨μ / (1 + σ), fun a => ?_⟩
  rw [h1, div_eq_iff h0, mul_add, mul_one, sub_eq_iff_eq_add]

lemma blockForm_surjective (hf : f 1 = 1) (L : Finset (Fin (r + 1)))
    (hL : #L < (Fintype.card F - 2) * k) (a : F) (γ : F × ZMod (r + 1)) :
    ∃ z, (∀ j ∈ L, z j = 0) ∧ blockForm f N ι a z = γ := by
  classical
  obtain ⟨b, b', hne, hb, hb', ⟨κ, h1⟩, κ', h1'⟩ :=
    two_blocks (L.map ι.toEmbedding) (by rwa [card_map]) a
  obtain ⟨u, v, huv⟩ := hyperplane_add f hf (sub_ne_zero.2 hb) (sub_ne_zero.2 hb')
    (fun h => hne (sub_left_injective h)) γ.1
  have h2 : ∀ {s}, s ∉ L.map ι.toEmbedding → ι.symm s ∉ L := fun hs hL => hs
    (mem_map.2 ⟨_, hL, by simp⟩)
  refine ⟨Pi.single (ι.symm (.inl (b, κ))) (u, γ.2, 0) + Pi.single (ι.symm (.inl (b', κ'))) (v, 0, 0),
    fun j hj => ?_, ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj (h2 h1)),
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj (h2 h1')), add_zero]
  · have h3 : ∀ (s : (F × Fin k) ⊕ Fin t) (w : LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1)),
        blockForm f N ι a (Pi.single (ι.symm s) w) =
          (coeffT a s * w.1, coeffZ (r + 1) a s * w.2.1) := by
      intro s w
      rw [blockForm_apply]
      refine Prod.ext ?_ ?_
      · refine (sum_eq_single (ι.symm s) (fun j _ hj => ?_) (fun h => absurd (mem_univ _) h)).trans ?_
        · rw [Pi.single_eq_of_ne hj]
          simp
        · simp
      · refine (sum_eq_single (ι.symm s) (fun j _ hj => ?_) (fun h => absurd (mem_univ _) h)).trans ?_
        · rw [Pi.single_eq_of_ne hj]
          simp
        · simp
    rw [map_add, h3, h3]
    refine Prod.ext ?_ ?_
    · simpa [coeffT] using huv
    · simp [coeffZ, hb]

end Blocks

lemma exists_blocks (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hF : 4 ≤ Fintype.card F) {k : ℕ} (hk : 1 ≤ k) (hr : Fintype.card F * k ≤ r + 1) (N : ℕ) :
    ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M, ¬ G.HasComplete ∧
      (∀ i, G.density i = 1 - 1 / ((r + 1 : ℕ) : ℚ)) ∧
      ∀ l, l < (Fintype.card F - 2) * k → G.TuplesBalanced l := by
  obtain ⟨f, hf⟩ := exists_form F
  let _ : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  have hcard : Fintype.card ((F × Fin k) ⊕ Fin (r + 1 - Fintype.card F * k)) = r + 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hr2 : 2 ≤ r := by nlinarith
  let ι : Fin (r + 1) ≃ (F × Fin k) ⊕ Fin (r + 1 - Fintype.card F * k) :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let ρ : ZMod (r + 1) ≃ (F × Fin k) ⊕ Fin (r + 1 - Fintype.card F * k) :=
    Fintype.equivOfCardEq (by rw [hcard, ZMod.card])
  obtain ⟨M, hMc⟩ : ∃ M, M = Fintype.card (LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1)) :=
    ⟨_, rfl⟩
  have hM : N < M := by
    rw [hMc, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    have h1 : 0 < Fintype.card (LinearMap.ker f) := Fintype.card_pos
    calc N < 1 * (1 * (N + 1)) := by omega
      _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le r)) le_rfl)
  let e : Fin M ≃ LinearMap.ker f × ZMod (r + 1) × ZMod (N + 1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hMc])
  let φ : F → (Fin (r + 1) → Fin M) → F × ZMod (r + 1) := fun a x =>
    blockForm f N ι a fun j => e (x j)
  let Z : (Fin (r + 1) → Fin M) → Fin (r + 1) → Prop := fun x i =>
    ∃ a, (φ a x).1 = a ∧ twin a (ρ (φ a x).2) = ι i
  let _ : ∀ x i, Decidable (Z x i) := fun _ _ => Classical.propDecidable _
  have uniq : ∀ x, ∃ c, ∀ a, (φ a x).1 = a ↔ c = a := fun x => blockForm_eq f N ι hf _
  have count : ∀ (L : Finset (Fin (r + 1))) (y : Fin (r + 1) → Fin M) (i : Fin (r + 1)),
      #L < (Fintype.card F - 2) * k →
      (r + 1) * #{x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ Z x i} =
        #{x : Fin (r + 1) → Fin M | ∀ j ∈ L, x j = y j} := by
    intro L y i hL
    have hu : ({x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ Z x i} : Finset _) =
        ({p : F × ZMod (r + 1) | twin p.1 (ρ p.2) = ι i} : Finset _).biUnion fun p =>
          {x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ φ p.1 x = p} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, Prod.exists]
      constructor
      · rintro ⟨h, a, h1, h2⟩
        exact ⟨a, (φ a x).2, h2, h, Prod.ext h1 rfl⟩
      · rintro ⟨a, s, h2, h, h1⟩
        exact ⟨h, a, by rw [h1], by rw [h1]; exact h2⟩
    have hd : ∀ p ∈ ({p : F × ZMod (r + 1) | twin p.1 (ρ p.2) = ι i} : Finset _),
        ∀ p' ∈ ({p : F × ZMod (r + 1) | twin p.1 (ρ p.2) = ι i} : Finset _), p ≠ p' →
        Disjoint ({x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ φ p.1 x = p} : Finset _)
          ({x : Fin (r + 1) → Fin M | (∀ j ∈ L, x j = y j) ∧ φ p'.1 x = p'} : Finset _) := by
      intro p _ p' _ hne
      refine disjoint_left.2 fun x hx hx' => hne ?_
      have h1 := (mem_filter.1 hx).2.2
      have h2 := (mem_filter.1 hx').2.2
      obtain ⟨c, hc⟩ := uniq x
      have h3 := (hc p.1).1 (congrArg Prod.fst h1)
      have h4 := (hc p'.1).1 (congrArg Prod.fst h2)
      rw [← h1, ← h2, ← h3, ← h4]
    have hK : Fintype.card F * (r + 1) = Fintype.card (F × ZMod (r + 1)) := by
      rw [Fintype.card_prod, ZMod.card]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card F by omega)
    rw [hu, card_biUnion hd, ← mul_assoc, hK, mul_sum, sum_congr rfl fun p _ =>
      show _ = #{x : Fin (r + 1) → Fin M | ∀ j ∈ L, x j = y j} from
        fiber_card e (blockForm f N ι p.1) L y (blockForm_surjective f N ι hf L hL p.1) p,
      sum_const, twin_fiber, smul_eq_mul]
  have hind : ∀ x y i, (∀ j, j ≠ i → x j = y j) → Z x i → Z y i := by
    rintro x y i hxy ⟨a, h1, h2⟩
    have : φ a x = φ a y := blockForm_congr f N ι h2 _ _ fun j hj => by rw [hxy j hj]
    exact ⟨a, this ▸ h1, this ▸ h2⟩
  have hcov : ∀ x, ∃ i, Z x i := by
    intro x
    obtain ⟨c, hc⟩ := uniq x
    exact ⟨ι.symm (twin c (ρ (φ c x).2)), c, (hc c).2 rfl, by simp⟩
  have hden : ∀ i, (r + 1) * #{x | Z x i} = M ^ (r + 1) := by
    intro i
    have := count ∅ (fun _ => ⟨0, Nat.zero_lt_of_lt hM⟩) i
      (by rw [card_empty]; exact Nat.mul_pos (by omega) hk)
    simpa using this
  obtain ⟨G, h1, h2, h3⟩ := graph_of_count hr2 (Nat.zero_lt_of_lt hM) Z hind hcov (r + 1)
    (Nat.succ_pos r) hden
  refine ⟨M, hM, G, h1, h2, fun l hl => h3 l fun L y i j hL _ _ => ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r)
    ((count L y i (hL ▸ hl)).trans (count L y j (hL ▸ hl)).symm)

section Lines

variable {F : Type} [Field F]

def vec (a : Option F) : F × F := a.elim (0, 1) fun c => (1, c)

def cross (a b : Option F) : F := (vec a).1 * (vec b).2 - (vec a).2 * (vec b).1

lemma cross_self (a : Option F) : cross a a = 0 := by
  rw [cross, mul_comm, sub_self]

lemma cross_ne {a b : Option F} (h : a ≠ b) : cross a b ≠ 0 := by
  rcases a with - | a <;> rcases b with - | b <;> simp_all [cross, vec, sub_eq_zero, eq_comm]

def lineForm (N : ℕ) (π : Fin (r + 1) → Option F) (a : Option F) :
    (Fin (r + 1) → F × ZMod (N + 1)) →+ F :=
  AddMonoidHom.mk' (fun z => ∑ j, cross a (π j) * (z j).1)
    fun z z' => by simp [mul_add, sum_add_distrib]

lemma lineForm_apply (N : ℕ) (π : Fin (r + 1) → Option F) (a : Option F)
    (z : Fin (r + 1) → F × ZMod (N + 1)) :
    lineForm N π a z = ∑ j, cross a (π j) * (z j).1 := rfl

lemma lineForm_zero (N : ℕ) (π : Fin (r + 1) → Option F) (z : Fin (r + 1) → F × ZMod (N + 1)) :
    ∃ a, lineForm N π a z = 0 := by
  have h : ∀ a, lineForm N π a z =
      (vec a).1 * ∑ j, (vec (π j)).2 * (z j).1 - (vec a).2 * ∑ j, (vec (π j)).1 * (z j).1 := by
    intro a
    rw [lineForm_apply, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [cross]; ring
  by_cases h1 : ∑ j, (vec (π j)).1 * (z j).1 = 0
  · exact ⟨none, by rw [h, h1]; simp [vec]⟩
  · refine ⟨some ((∑ j, (vec (π j)).2 * (z j).1) / ∑ j, (vec (π j)).1 * (z j).1), ?_⟩
    rw [h]
    exact sub_eq_zero.2 ((one_mul _).trans (div_mul_cancel₀ _ h1).symm)

end Lines

lemma exists_lines (F : Type) [Field F] [Fintype F] [DecidableEq F] (hr : Fintype.card F ≤ r)
    (N : ℕ) : ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M, ¬ G.HasComplete ∧
      (∀ i, G.density i = 1 - 1 / (Fintype.card F : ℚ)) ∧ ∀ l, G.TuplesBalanced l := by
  have h2 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨π, hπ⟩ : ∃ π : Fin (r + 1) → Option F, Function.Surjective π := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Option F) ≤ Fintype.card (Fin (r + 1)) by
        rw [Fintype.card_option, Fintype.card_fin]; omega)
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩
  obtain ⟨M, hMc⟩ : ∃ M, M = Fintype.card (F × ZMod (N + 1)) := ⟨_, rfl⟩
  have hM : N < M := by
    rw [hMc, Fintype.card_prod, ZMod.card]
    nlinarith
  let e : Fin M ≃ F × ZMod (N + 1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hMc])
  have count : ∀ (L : Finset (Fin (r + 1))) (y : Fin (r + 1) → Fin M) (i j : Fin (r + 1)),
      j ∉ L → π i ≠ π j → Fintype.card F * #{x : Fin (r + 1) → Fin M |
        (∀ j ∈ L, x j = y j) ∧ lineForm N π (π i) (fun j => e (x j)) = 0} =
        #{x : Fin (r + 1) → Fin M | ∀ j ∈ L, x j = y j} := by
    intro L y i j hj hij
    refine fiber_card e (lineForm N π (π i)) L y (fun γ => ?_) 0
    refine ⟨Pi.single j (γ / cross (π i) (π j), 0), fun k hk => ?_, ?_⟩
    · rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hj)]
    · rw [lineForm_apply, sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp)
        (fun h => absurd (mem_univ _) h), Pi.single_eq_same, mul_div_cancel₀ _ (cross_ne hij)]
  have hind : ∀ (x y : Fin (r + 1) → Fin M) (i : Fin (r + 1)), (∀ j, j ≠ i → x j = y j) →
      lineForm N π (π i) (fun j => e (x j)) = 0 → lineForm N π (π i) (fun j => e (y j)) = 0 := by
    intro x y i hxy h
    rw [← h, lineForm_apply, lineForm_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, cross_self, zero_mul, zero_mul]
    · rw [hxy j hj]
  have hcov : ∀ x : Fin (r + 1) → Fin M, ∃ i, lineForm N π (π i) (fun j => e (x j)) = 0 := by
    intro x
    obtain ⟨a, ha⟩ := lineForm_zero N π fun j => e (x j)
    obtain ⟨i, rfl⟩ := hπ a
    exact ⟨i, ha⟩
  have hden : ∀ i, Fintype.card F * #{x : Fin (r + 1) → Fin M |
      lineForm N π (π i) (fun j => e (x j)) = 0} = M ^ (r + 1) := by
    intro i
    obtain ⟨b, hb⟩ := exists_ne (π i)
    obtain ⟨j, rfl⟩ := hπ b
    simpa using count ∅ (fun _ => ⟨0, Nat.zero_lt_of_lt hM⟩) i j (notMem_empty j) (Ne.symm hb)
  obtain ⟨G, h1, h3, h4⟩ := graph_of_count (h2.trans_le hr) (Nat.zero_lt_of_lt hM)
    (fun x i => lineForm N π (π i) (fun j => e (x j)) = 0) hind hcov (Fintype.card F)
    (Nat.zero_lt_of_lt h2) hden
  refine ⟨M, hM, G, h1, h3, fun l => h4 l fun L y i j _ hi hj => ?_⟩
  by_cases hij : π i = π j
  · rw [hij]
  · exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt h2)
      ((count L y i j hj hij).trans (count L y j i hi (Ne.symm hij)).symm)

def faceInd (G : PartiteHypergraph r M) (i : Fin (r + 1)) (x : Fin (r + 1) → Fin M) : ℕ :=
  if tuple (univ.erase i) x ∈ G.edges then 1 else 0

lemma faceInd_congr (G : PartiteHypergraph r M) {i : Fin (r + 1)} {x y : Fin (r + 1) → Fin M}
    (h : ∀ j, j ≠ i → x j = y j) : faceInd G i x = faceInd G i y := by
  rw [faceInd, faceInd, tuple_congr fun j hj => h j (ne_of_mem_erase hj)]

lemma density_sum (G : PartiteHypergraph r M) (hM : 0 < M) (i : Fin (r + 1)) :
    G.density i * (M : ℚ) ^ (r + 1) = (∑ x, faceInd G i x : ℕ) := by
  rw [density_mul G hM i, card_filter]
  rfl

lemma sum_faceInd_le (G : PartiteHypergraph r M) (hc : ¬ G.HasComplete)
    (x : Fin (r + 1) → Fin M) : ∑ i, faceInd G i x ≤ r := by
  obtain ⟨i, hi⟩ : ∃ i, tuple (univ.erase i) x ∉ G.edges := by
    by_contra! h
    exact hc (complete_of_faces G x h)
  rw [← add_sum_erase _ _ (mem_univ i), show faceInd G i x = 0 from ite_eq_right hi, zero_add]
  refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_
  · rw [faceInd]
    split_ifs <;> simp
  · simp

lemma density_forces (hr : 2 ≤ r) (G : PartiteHypergraph r M) (d : ℚ) (hd : ∀ i, G.density i = d)
    (h : (r : ℚ) / (r + 1) < d) : G.HasComplete := by
  by_contra hc
  have hr' : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : d = 0 := by
      rw [← hd 0, PartiteHypergraph.density, Nat.cast_zero, zero_pow (by omega), div_zero]
    rw [h0] at h
    exact absurd h (not_lt.2 (by positivity))
  · have h1 : ∑ i, ∑ x, faceInd G i x ≤ M ^ (r + 1) * r := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ r fun x _ => sum_faceInd_le G hc x).trans ?_
      simp
    have h2 : ((r : ℚ) + 1) * (d * (M : ℚ) ^ (r + 1)) = (∑ i, ∑ x, faceInd G i x : ℕ) := by
      rw [Nat.cast_sum, sum_congr rfl fun i _ => (density_sum G hM i).symm]
      simp [hd]
    have h3 : ((∑ i, ∑ x, faceInd G i x : ℕ) : ℚ) ≤ (M : ℚ) ^ (r + 1) * r := by exact_mod_cast h1
    have hM' : (0 : ℚ) < (M : ℚ) ^ (r + 1) := by positivity
    rw [div_lt_iff₀ hr'] at h
    nlinarith

lemma sum_update (j : Fin (r + 1)) (g : (Fin (r + 1) → Fin M) → ℕ) :
    ∑ x, ∑ v, g (Function.update x j v) = M * ∑ x, g x := by
  have hinv : Function.Involutive fun p : (Fin (r + 1) → Fin M) × Fin M =>
      (Function.update p.1 j p.2, p.1 j) := fun p => by simp
  calc ∑ x, ∑ v, g (Function.update x j v)
      = ∑ p : (Fin (r + 1) → Fin M) × Fin M, g (Function.update p.1 j p.2) :=
        (Fintype.sum_prod_type' fun x v => g (Function.update x j v)).symm
    _ = ∑ p : (Fin (r + 1) → Fin M) × Fin M, g p.1 :=
        Equiv.sum_comp hinv.toPerm fun p => g p.1
    _ = ∑ x, ∑ _v : Fin M, g x := Fintype.sum_prod_type' fun x _ => g x
    _ = M * ∑ x, g x := by simp [mul_sum]

lemma degree_eq_sum (G : PartiteHypergraph r M) {i j : Fin (r + 1)} (hij : j ≠ i)
    (x : Fin (r + 1) → Fin M) :
    G.degree (tuple ((univ.erase i).erase j) x) i = ∑ v, faceInd G i (Function.update x j v) := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij, mem_univ _⟩
  simp only [faceInd]
  rw [← card_filter, PartiteHypergraph.degree]
  symm
  refine card_bij (fun v _ => tuple (univ.erase i) (Function.update x j v)) (fun v hv => ?_)
    (fun v _ v' _ h => ?_) fun e he => ?_
  · refine mem_filter.2 ⟨(mem_filter.1 hv).2, (tuple_subset (erase_subset _ _)).2 fun k hk => ?_,
      fun w hw => ne_of_mem_erase (mem_tuple.1 hw).1⟩
    exact Function.update_of_ne (ne_of_mem_erase hk) _ _
  · simpa using ((tuple_subset subset_rfl).1 h.le j hj).symm
  · obtain ⟨he, hge, hei⟩ := mem_filter.1 he
    obtain ⟨y, rfl⟩ := exists_face x e (G.uniform e he) (G.partite e he) i hei
    have h : tuple (univ.erase i) (Function.update x j (y j)) = tuple (univ.erase i) y := by
      refine tuple_congr fun k hk => ?_
      by_cases hkj : k = j
      · rw [hkj, Function.update_self]
      · rw [Function.update_of_ne hkj]
        exact ((tuple_subset (erase_subset _ _)).1 hge k (mem_erase.2 ⟨hkj, hk⟩)).symm
    exact ⟨y j, mem_filter.2 ⟨mem_univ _, h ▸ he⟩, h⟩

lemma sq_le_pairs (G : PartiteHypergraph r M) (hM : 0 < M) (hB : G.TuplesBalanced (r - 1))
    {i j : Fin (r + 1)} (hij : j ≠ i) :
    (∑ x, faceInd G i x) ^ 2 ≤ M ^ (r + 1) * ∑ x, faceInd G i x * faceInd G j x := by
  set D : (Fin (r + 1) → Fin M) → ℕ := fun x => G.degree (tuple ((univ.erase i).erase j) x) i
    with hD
  have hDi : ∀ x, D x = ∑ v, faceInd G i (Function.update x j v) := degree_eq_sum G hij
  have hDj : ∀ x, D x = ∑ u, faceInd G j (Function.update x i u) := by
    intro x
    rw [← degree_eq_sum G hij.symm, erase_right_comm]
    refine hB _ ?_ ?_ i j ?_ ?_
    · rw [card_tuple, card_erase_of_mem (mem_erase.2 ⟨hij, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    · intro v hv w hw h
      exact Prod.ext h (by rw [← (mem_tuple.1 hv).2, ← (mem_tuple.1 hw).2, h])
    · exact fun v hv => ne_of_mem_erase (mem_of_mem_erase (mem_tuple.1 hv).1)
    · exact fun v hv => ne_of_mem_erase (mem_tuple.1 hv).1
  have h1 : ∑ x, D x = M * ∑ x, faceInd G i x := by
    rw [sum_congr rfl fun x _ => hDi x, sum_update]
  have h2 : ∑ x, D x ^ 2 = M * (M * ∑ x, faceInd G i x * faceInd G j x) := by
    rw [← sum_update j, ← sum_update i]
    refine sum_congr rfl fun x _ => ?_
    rw [sq]
    nth_rw 1 [hDj x]
    rw [hDi x, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [mul_comm, Function.update_comm hij.symm]
    refine congrArg₂ _ (faceInd_congr G fun k hk => ?_) ?_
    · rw [Function.update_of_ne hk]
    · rw [Function.update_comm hij]
      exact faceInd_congr G fun k hk => by rw [Function.update_of_ne hk]
  have h3 := sq_sum_le_card_mul_sum_sq (s := univ) (f := D)
  rw [h1, h2, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h3
  refine Nat.le_of_mul_le_mul_left (?_ : M ^ 2 * _ ≤ M ^ 2 * _) (by positivity)
  linarith [h3]

lemma density_le_of_balanced (hr : 2 ≤ r) (hM : 0 < M) (G : PartiteHypergraph r M)
    (hB : G.TuplesBalanced (r - 1)) (hc : ¬ G.HasComplete) (i : Fin (r + 1)) :
    G.density i ≤ 1 - 1 / (r : ℚ) := by
  set n := ∑ x, faceInd G i x with hn
  have h1 : r * n ^ 2 ≤ M ^ (r + 1) * ((r - 1) * n) := by
    calc r * n ^ 2 = ∑ _j ∈ univ.erase i, n ^ 2 := by simp
      _ ≤ ∑ j ∈ univ.erase i, M ^ (r + 1) * ∑ x, faceInd G i x * faceInd G j x :=
        sum_le_sum fun j hj => sq_le_pairs G hM hB (ne_of_mem_erase hj)
      _ = M ^ (r + 1) * ∑ x, faceInd G i x * ∑ j ∈ univ.erase i, faceInd G j x := by
        rw [← mul_sum, sum_comm]
        simp only [mul_sum]
      _ ≤ M ^ (r + 1) * ((r - 1) * n) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [hn, mul_sum]
        refine sum_le_sum fun x _ => ?_
        have h := sum_faceInd_le G hc x
        rw [← add_sum_erase _ _ (mem_univ i)] at h
        rw [mul_comm]
        by_cases hx : tuple (univ.erase i) x ∈ G.edges
        · rw [show faceInd G i x = 1 from ite_eq_left hx] at h ⊢
          omega
        · rw [show faceInd G i x = 0 from ite_eq_right hx, mul_zero, mul_zero]
  have hr' : (0 : ℚ) < r := by positivity
  have hM' : (0 : ℚ) < (M : ℚ) ^ (r + 1) := by positivity
  have h2 : r * n ≤ M ^ (r + 1) * (r - 1) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, mul_zero]
      exact Nat.zero_le _
    · refine Nat.le_of_mul_le_mul_right (?_ : _ * n ≤ _ * n) h0
      calc r * n * n = r * n ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring
  have h3 : (r : ℚ) * n ≤ (M : ℚ) ^ (r + 1) * (r - 1) := by
    have h4 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h4]
    exact_mod_cast h2
  refine le_of_mul_le_mul_right ?_ hM'
  rw [density_sum G hM i, ← hn, one_sub_div hr'.ne', div_mul_eq_mul_div, le_div_iff₀ hr']
  linarith

theorem balanced_tuples_threshold :
    (∀ r m N : ℕ, 2 ≤ m → r + 1 = 2 ^ m → ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M,
      ¬ G.HasComplete ∧ (∀ i, G.density i = r / (r + 1)) ∧ ∀ l, l ≤ r - 2 → G.TuplesBalanced l) ∧
    (∀ r m k N : ℕ, 2 ≤ m → 1 ≤ k → 2 ^ m * k ≤ r + 1 →
      ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M, ¬ G.HasComplete ∧
        (∀ i, G.density i = r / (r + 1)) ∧ ∀ l, l ≤ (2 ^ m - 2) * k - 1 → G.TuplesBalanced l) ∧
    (∀ r M : ℕ, 2 ≤ r → ∀ (G : PartiteHypergraph r M) (d : ℚ), (∀ i, G.density i = d) →
      r / (r + 1) < d → G.HasComplete) ∧
    (∀ r M : ℕ, 2 ≤ r → 0 < M → ∀ G : PartiteHypergraph r M, G.TuplesBalanced (r - 1) →
      ¬ G.HasComplete → ∀ i, G.density i ≤ 1 - 1 / r) ∧
    (∀ r q N : ℕ, IsPrimePow q → q ≤ r → ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M,
      ¬ G.HasComplete ∧ (∀ i, G.density i = 1 - 1 / q) ∧ ∀ l, G.TuplesBalanced l) ∧
    (∀ r : ℕ, IsPrimePow r → IsGreatest {d : ℚ | ∃ M, 0 < M ∧ ∃ G : PartiteHypergraph r M,
      ¬ G.HasComplete ∧ (∀ i, G.density i = d) ∧ G.TuplesBalanced (r - 1)} (1 - 1 / r)) := by
  have part2 : ∀ r m k N : ℕ, 2 ≤ m → 1 ≤ k → 2 ^ m * k ≤ r + 1 →
      ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M, ¬ G.HasComplete ∧
        (∀ i, G.density i = r / (r + 1)) ∧ ∀ l, l ≤ (2 ^ m - 2) * k - 1 → G.TuplesBalanced l := by
    intro r m k N hm hk hr
    classical
    let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hF : Fintype.card (GaloisField 2 m) = 2 ^ m := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
    have h4 : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
    obtain ⟨M, hM, G, h1, h2, h3⟩ := exists_blocks (r := r) (GaloisField 2 m) (hF ▸ h4) hk
      (by rwa [hF]) N
    refine ⟨M, hM, G, h1, fun i => ?_, fun l hl => h3 l ?_⟩
    · have : (r : ℚ) + 1 ≠ 0 := by positivity
      rw [h2]
      push_cast
      field_simp
      ring
    · rw [hF]
      have : 0 < (2 ^ m - 2) * k := Nat.mul_pos (by omega) hk
      omega
  have part5 : ∀ r q N : ℕ, IsPrimePow q → q ≤ r → ∃ M, N < M ∧ ∃ G : PartiteHypergraph r M,
      ¬ G.HasComplete ∧ (∀ i, G.density i = 1 - 1 / q) ∧ ∀ l, G.TuplesBalanced l := by
    intro r q N hq hqr
    classical
    obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).1 hq
    have : Fact p.Prime := ⟨hp⟩
    let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
    have hF : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]
    have := exists_lines (r := r) (GaloisField p n) (hF ▸ hqr) N
    rwa [hF] at this
  refine ⟨fun r m N hm hr => ?_, part2, fun r M hr G d => density_forces hr G d,
    fun r M hr hM G => density_le_of_balanced hr hM G, part5, fun r hr => ⟨?_, ?_⟩⟩
  · obtain ⟨M, hM, G, h1, h2, h3⟩ := part2 r m 1 N hm le_rfl (by omega)
    exact ⟨M, hM, G, h1, h2, fun l hl => h3 l (by omega)⟩
  · obtain ⟨M, hM, G, h1, h2, h3⟩ := part5 r r 0 hr le_rfl
    exact ⟨M, hM, G, h1, h2, h3 _⟩
  · rintro d ⟨M, hM, G, h1, h2, h3⟩
    exact h2 0 ▸ density_le_of_balanced hr.two_le hM G h3 h1 0

end Erdos712.BalancedTuples
