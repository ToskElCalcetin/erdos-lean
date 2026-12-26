import Mathlib

namespace Erdos274.LargestIndexOnce

def IsUniformCover {G : Type} [AddCommGroup G] (m : ℕ) {k : ℕ} (g : Fin k → G)
    (H : Fin k → AddSubgroup G) : Prop :=
  ∀ x : G, {i : Fin k | -g i + x ∈ H i}.ncard = m

def LargestIndexRepeats (G : Type) [AddCommGroup G] : Prop :=
  ∀ (m k : ℕ) (g : Fin k → G) (H : Fin k → AddSubgroup G), 1 ≤ m → IsUniformCover m g H →
    (∃ i, H i ≠ ⊤) → ∀ i₀, (∀ i, (H i).index ≤ (H i₀).index) →
      (H i₀).index.minFac ≤ {i : Fin k | (H i).index = (H i₀).index}.ncard

theorem exists_direction {V W I : Type} [AddCommGroup V] [AddCommGroup W]
    (L : I → AddSubgroup V) (M : I → AddSubgroup W) (L₀ : AddSubgroup V) (M₀ : AddSubgroup W)
    (dL : ∀ i j x, x ∈ L i → x ∈ L j → x ≠ 0 → i = j)
    (dM : ∀ i j y, y ∈ M i → y ∈ M j → y ≠ 0 → i = j) :
    ∃ φ : V × W → AddSubgroup (V × W),
      φ (0, 0) = ⊥ ∧
      (∀ i x y, x ∈ L i → x ≠ 0 → y ∈ M i → φ (x, y) = (⊥ : AddSubgroup V).prod (M i)) ∧
      (∀ i y, y ∈ M i → y ≠ 0 → φ (0, y) = (⊥ : AddSubgroup V).prod M₀) ∧
      (∀ i x y, y ∈ M i → y ≠ 0 → x ∉ L i → φ (x, y) = (L i).prod ⊥) ∧
      (∀ x y, y ≠ 0 → (∀ i, y ∉ M i) → φ (x, y) = L₀.prod ⊥) ∧
      (∀ x, x ≠ 0 → (∀ i, x ∉ L i) → φ (x, 0) = L₀.prod ⊥) := by
  classical
  refine ⟨fun z => if z.1 = 0 ∧ z.2 = 0 then ⊥
    else if h : ∃ i, z.1 ∈ L i ∧ z.1 ≠ 0 ∧ z.2 ∈ M i then (⊥ : AddSubgroup V).prod (M h.choose)
    else if z.1 = 0 ∧ ∃ i, z.2 ∈ M i then (⊥ : AddSubgroup V).prod M₀
    else if h : ∃ i, z.2 ∈ M i ∧ z.2 ≠ 0 then (L h.choose).prod ⊥
    else L₀.prod ⊥, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro i x y hx h0 hy
    have h : ∃ i, x ∈ L i ∧ x ≠ 0 ∧ y ∈ M i := ⟨i, hx, h0, hy⟩
    have e : h.choose = i := dL _ _ x h.choose_spec.1 hx h0
    have h1 : ¬(x = 0 ∧ y = 0) := fun h => h0 h.1
    simp only [ite_eq_right h1, dite_eq_left h, e]
  · intro i y hy h0
    have h1 : ¬((0 : V) = 0 ∧ y = 0) := fun h => h0 h.2
    have h2 : ¬∃ i, (0 : V) ∈ L i ∧ (0 : V) ≠ 0 ∧ y ∈ M i := fun ⟨_, _, h, _⟩ => h rfl
    have h3 : (0 : V) = 0 ∧ ∃ i, y ∈ M i := ⟨rfl, i, hy⟩
    exact (ite_eq_right h1).trans ((dite_eq_right h2).trans (ite_eq_left h3))
  · intro i x y hy h0 hx
    have h1 : ¬(x = 0 ∧ y = 0) := fun h => h0 h.2
    have h2 : ¬∃ i, x ∈ L i ∧ x ≠ 0 ∧ y ∈ M i := fun ⟨j, hj, _, hj'⟩ =>
      hx (dM _ _ y hj' hy h0 ▸ hj)
    have h3 : ¬(x = 0 ∧ ∃ i, y ∈ M i) := fun h => hx (h.1 ▸ (L i).zero_mem)
    have h4 : ∃ i, y ∈ M i ∧ y ≠ 0 := ⟨i, hy, h0⟩
    have e : h4.choose = i := dM _ _ y h4.choose_spec.1 hy h0
    simp only [ite_eq_right h1, dite_eq_right h2, ite_eq_right h3, dite_eq_left h4, e]
  · intro x y h0 hy
    have h1 : ¬(x = 0 ∧ y = 0) := fun h => h0 h.2
    have h2 : ¬∃ i, x ∈ L i ∧ x ≠ 0 ∧ y ∈ M i := fun ⟨j, _, _, hj⟩ => hy j hj
    have h3 : ¬(x = 0 ∧ ∃ i, y ∈ M i) := fun ⟨_, j, hj⟩ => hy j hj
    have h4 : ¬∃ i, y ∈ M i ∧ y ≠ 0 := fun ⟨j, hj, _⟩ => hy j hj
    simp only [ite_eq_right h1, dite_eq_right h2, ite_eq_right h3, dite_eq_right h4]
  · intro x h0 hx
    have h1 : ¬(x = 0 ∧ (0 : W) = 0) := fun h => h0 h.1
    have h2 : ¬∃ i, x ∈ L i ∧ x ≠ 0 ∧ (0 : W) ∈ M i := fun ⟨j, hj, _⟩ => hx j hj
    have h3 : ¬(x = 0 ∧ ∃ i, (0 : W) ∈ M i) := fun h => h0 h.1
    have h4 : ¬∃ i, (0 : W) ∈ M i ∧ (0 : W) ≠ 0 := fun ⟨_, _, h⟩ => h rfl
    exact (ite_eq_right h1).trans ((dite_eq_right h2).trans ((ite_eq_right h3).trans (dite_eq_right h4)))

theorem exists_invariant_direction {V W I : Type} [AddCommGroup V] [AddCommGroup W] [Nonempty I]
    (L : I → AddSubgroup V) (M : I → AddSubgroup W) (L₀ : AddSubgroup V) (M₀ : AddSubgroup W)
    (nL : ∀ i, L i ≠ ⊥) (nM : ∀ i, M i ≠ ⊥) (nL₀ : L₀ ≠ ⊥) (nM₀ : M₀ ≠ ⊥)
    (dL : ∀ i j x, x ∈ L i → x ∈ L j → x ≠ 0 → i = j)
    (dM : ∀ i j y, y ∈ M i → y ∈ M j → y ≠ 0 → i = j)
    (sL : ∀ i x a, x ∈ L i → a ∈ L₀ → ∃ j, x + a ∈ L j)
    (sM : ∀ i y b, y ∈ M i → y ≠ 0 → b ∈ M₀ → ∃ j, y + b ∈ M j ∧ y + b ≠ 0) :
    ∃ φ : V × W → AddSubgroup (V × W), φ 0 = ⊥ ∧ (∀ z, z ≠ 0 → φ z ≠ ⊥) ∧
      ∀ z, ∀ h ∈ φ z, φ (z + h) = φ z := by
  obtain ⟨φ, r0, r1, r2, r3, r4, r5⟩ := exists_direction L M L₀ M₀ dL dM
  have key : ∀ z : V × W, z ≠ 0 → φ z ≠ ⊥ ∧ ∀ h ∈ φ z, φ (z + h) = φ z := by
    rintro ⟨x, y⟩ hz
    have left : ∀ K : AddSubgroup V, K ≠ ⊥ → K.prod (⊥ : AddSubgroup W) ≠ ⊥ :=
      fun K hK h => hK (AddSubgroup.prod_eq_bot_iff.1 h).1
    have right : ∀ K : AddSubgroup W, K ≠ ⊥ → (⊥ : AddSubgroup V).prod K ≠ ⊥ :=
      fun K hK h => hK (AddSubgroup.prod_eq_bot_iff.1 h).2
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := fun h => hz (by rw [h]; rfl)
      by_cases hi : ∃ i, x ∈ L i
      · obtain ⟨i, hi⟩ := hi
        rw [r1 i x 0 hi hx (M i).zero_mem]
        refine ⟨right _ (nM i), ?_⟩
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain rfl : a = 0 := ha
        rw [Prod.mk_add_mk, add_zero]
        exact r1 i x _ hi hx ((M i).add_mem (M i).zero_mem hb)
      · push Not at hi
        rw [r5 x hx hi]
        refine ⟨left _ nL₀, ?_⟩
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain rfl : b = 0 := hb
        rw [Prod.mk_add_mk, add_zero]
        have h : ∀ i, x + a ∉ L i := by
          intro i h
          obtain ⟨j, hj⟩ := sL i _ (-a) h (L₀.neg_mem ha)
          rw [add_neg_cancel_right] at hj
          exact hi j hj
        exact r5 _ (fun h' => h (Classical.arbitrary I) (h' ▸ (L _).zero_mem)) h
    · by_cases hi : ∃ i, y ∈ M i
      · obtain ⟨i, hi⟩ := hi
        by_cases hx : x ∈ L i
        · by_cases hx0 : x = 0
          · subst hx0
            rw [r2 i y hi hy]
            refine ⟨right _ nM₀, ?_⟩
            rintro ⟨a, b⟩ ⟨ha, hb⟩
            obtain rfl : a = 0 := ha
            obtain ⟨j, hj, hj0⟩ := sM i y b hi hy hb
            rw [Prod.mk_add_mk, add_zero]
            exact r2 j _ hj hj0
          · rw [r1 i x y hx hx0 hi]
            refine ⟨right _ (nM i), ?_⟩
            rintro ⟨a, b⟩ ⟨ha, hb⟩
            obtain rfl : a = 0 := ha
            rw [Prod.mk_add_mk, add_zero]
            exact r1 i x _ hx hx0 ((M i).add_mem hi hb)
        · rw [r3 i x y hi hy hx]
          refine ⟨left _ (nL i), ?_⟩
          rintro ⟨a, b⟩ ⟨ha, hb⟩
          obtain rfl : b = 0 := hb
          rw [Prod.mk_add_mk, add_zero]
          exact r3 i _ y hi hy fun h => hx (((L i).add_mem_cancel_right ha).1 h)
      · push Not at hi
        rw [r4 x y hy hi]
        refine ⟨left _ nL₀, ?_⟩
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain rfl : b = 0 := hb
        rw [Prod.mk_add_mk, add_zero]
        exact r4 _ y hy hi
  refine ⟨φ, r0, fun z hz => (key z hz).1, fun z h hh => ?_⟩
  by_cases hz : z = 0
  · subst hz
    have e : φ 0 = ⊥ := r0
    rw [e] at hh
    rw [AddSubgroup.mem_bot.1 hh, add_zero]
  · exact (key z hz).2 h hh

theorem exists_cover_of_direction {G : Type} [AddCommGroup G] [Finite G] (φ : G → AddSubgroup G)
    (h0 : φ 0 = ⊥) (h1 : ∀ z, z ≠ 0 → φ z ≠ ⊥) (h2 : ∀ z, ∀ h ∈ φ z, φ (z + h) = φ z) :
    ∃ (k : ℕ) (g : Fin k → G) (H : Fin k → AddSubgroup G), IsUniformCover 1 g H ∧
      ∃ i₀, H i₀ = ⊥ ∧ ∀ i, i ≠ i₀ → H i ≠ ⊥ := by
  classical
  let s : Setoid G :=
    { r := fun x y => φ x = φ y ∧ -x + y ∈ φ x
      iseqv :=
        { refl := fun x => ⟨rfl, by simp⟩
          symm := fun {x y} h => ⟨h.1.symm, by
            have := (φ x).neg_mem h.2
            rwa [neg_add_rev, neg_neg, h.1] at this⟩
          trans := fun {x y z} h h' => ⟨h.1.trans h'.1, by
            have := (φ x).add_mem h.2 (h.1 ▸ h'.2)
            rwa [add_assoc, add_neg_cancel_left] at this⟩ } }
  have rel : ∀ x y : G, (⟦x⟧ : Quotient s) = ⟦y⟧ ↔ φ x = φ y ∧ -x + y ∈ φ x :=
    fun x y => Quotient.eq
  let e : Fin (Nat.card (Quotient s)) ≃ Quotient s := (Finite.equivFin (Quotient s)).symm
  refine ⟨_, fun i => (e i).out, fun i => φ (e i).out, ?_, e.symm ⟦0⟧, ?_, ?_⟩
  · intro x
    refine Set.ncard_eq_one.2 ⟨e.symm ⟦x⟧, Set.ext fun i => ?_⟩
    have hq : (⟦(e i).out⟧ : Quotient s) = e i := Quotient.out_eq _
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Equiv.eq_symm_apply]
    rw [← hq, rel, hq]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have := h2 _ _ h
    rw [add_neg_cancel_left] at this
    exact this.symm
  · have hq : (⟦(⟦0⟧ : Quotient s).out⟧ : Quotient s) = ⟦0⟧ := Quotient.out_eq _
    simp only [Equiv.apply_symm_apply]
    rw [((rel _ _).1 hq).1, h0]
  · intro i hi h
    apply hi
    rw [Equiv.eq_symm_apply, ← Quotient.out_eq (e i)]
    by_contra hne
    refine h1 _ (fun h' => hne ?_) h
    rw [h']

def line (n h : ℕ) (u : Fin h × ZMod n) : AddSubgroup (Fin (h + 1) → ZMod n) where
  carrier := {v | v 0 = u.2 * v u.1.succ ∧ ∀ j, j ≠ u.1 → v j.succ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Pi.add_apply, hv, hw, mul_add]
    · simp only [Pi.add_apply, hv' j hj, hw' j hj, add_zero]
  neg_mem' := by
    rintro v ⟨hv, hv'⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Pi.neg_apply, hv, mul_neg]
    · simp only [Pi.neg_apply, hv' j hj, neg_zero]

def spine (n h : ℕ) : AddSubgroup (Fin (h + 1) → ZMod n) where
  carrier := {v | ∀ j : Fin h, v j.succ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j
    simp only [Pi.add_apply, hv j, hw j, add_zero]
  neg_mem' := by
    intro v hv j
    simp only [Pi.neg_apply, hv j, neg_zero]

section Lines

variable {n h : ℕ} [Fact n.Prime]

theorem line_ne_bot (u : Fin h × ZMod n) : line n h u ≠ ⊥ := by
  intro hb
  have hm : (Fin.cons u.2 (Pi.single u.1 1) : Fin (h + 1) → ZMod n) ∈ line n h u := by
    refine ⟨by simp, fun j hj => ?_⟩
    simp [Pi.single_eq_of_ne hj]
  rw [hb, AddSubgroup.mem_bot] at hm
  have := congrFun hm u.1.succ
  simp at this

theorem spine_ne_bot : spine n h ≠ ⊥ := by
  intro hb
  have hm : (Fin.cons 1 0 : Fin (h + 1) → ZMod n) ∈ spine n h := fun j => by simp
  rw [hb, AddSubgroup.mem_bot] at hm
  have := congrFun hm 0
  simp at this

theorem ne_zero_of_mem_line {u : Fin h × ZMod n} {v : Fin (h + 1) → ZMod n}
    (hv : v ∈ line n h u) (h0 : v ≠ 0) : v u.1.succ ≠ 0 := by
  intro h
  apply h0
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [hv.1, h, mul_zero, Pi.zero_apply]
  · by_cases hj : j = u.1
    · rw [hj, h, Pi.zero_apply]
    · rw [hv.2 j hj, Pi.zero_apply]

theorem line_unique (u u' : Fin h × ZMod n) (v : Fin (h + 1) → ZMod n) (hv : v ∈ line n h u)
    (hv' : v ∈ line n h u') (h0 : v ≠ 0) : u = u' := by
  have h1 := ne_zero_of_mem_line hv h0
  have h2 : u.1 = u'.1 := by
    by_contra hne
    exact h1 (hv'.2 _ hne)
  refine Prod.ext h2 (mul_right_cancel₀ h1 ?_)
  rw [← hv.1, hv'.1, h2]

theorem line_add_spine (u : Fin h × ZMod n) (v b : Fin (h + 1) → ZMod n) (hv : v ∈ line n h u)
    (h0 : v ≠ 0) (hb : b ∈ spine n h) : ∃ u', v + b ∈ line n h u' ∧ v + b ≠ 0 := by
  have h1 := ne_zero_of_mem_line hv h0
  have hs : ∀ j : Fin h, (v + b) j.succ = v j.succ := fun j => by
    rw [Pi.add_apply, hb j, add_zero]
  refine ⟨(u.1, (v + b) 0 / v u.1.succ), ⟨?_, fun j hj => ?_⟩, fun h => h1 ?_⟩
  · rw [hs, div_mul_cancel₀ _ h1]
  · rw [hs, hv.2 j hj]
  · rw [← hs, h, Pi.zero_apply]

theorem eq_zero_of_mem_line_of_mem_spine {u : Fin h × ZMod n} {v : Fin (h + 1) → ZMod n}
    (hv : v ∈ line n h u) (hb : v ∈ spine n h) : v = 0 := by
  by_contra h0
  exact ne_zero_of_mem_line hv h0 (hb _)

end Lines

theorem exists_cover {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q * s = p * r + 1) :
    ∃ (k : ℕ) (g : Fin k → (Fin (r + 1) → ZMod p) × (Fin (s + 1) → ZMod q))
      (H : Fin k → AddSubgroup ((Fin (r + 1) → ZMod p) × (Fin (s + 1) → ZMod q))),
      IsUniformCover 1 g H ∧ ∃ i₀, H i₀ = ⊥ ∧ ∀ i, i ≠ i₀ → H i ≠ ⊥ := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hc : Fintype.card (Option (Fin r × ZMod p)) = Fintype.card (Fin s × ZMod q) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    linarith [mul_comm r p, mul_comm s q]
  let σ := Fintype.equivOfCardEq hc
  obtain ⟨φ, h0, h1, h2⟩ := exists_invariant_direction
    (fun i : Option (Fin r × ZMod p) => i.elim (spine p r) (line p r)) (fun i => line q s (σ i))
    (spine p r) (spine q s)
    (by rintro (_ | u); exacts [spine_ne_bot, line_ne_bot u]) (fun i => line_ne_bot _)
    spine_ne_bot spine_ne_bot
    (by
      rintro (_ | u) (_ | u') x hx hx' hx0
      · rfl
      · exact absurd (eq_zero_of_mem_line_of_mem_spine hx' hx) hx0
      · exact absurd (eq_zero_of_mem_line_of_mem_spine hx hx') hx0
      · exact congrArg some (line_unique u u' x hx hx' hx0))
    (fun i j y hy hy' h0 => σ.injective (line_unique _ _ y hy hy' h0))
    (by
      rintro i x a hx ha
      by_cases hx0 : x = 0
      · exact ⟨none, by rw [hx0, zero_add]; exact ha⟩
      · rcases i with _ | u
        · exact ⟨none, (spine p r).add_mem hx ha⟩
        · obtain ⟨u', hu', _⟩ := line_add_spine u x a hx hx0 ha
          exact ⟨some u', hu'⟩)
    (by
      intro i y b hy hy0 hb
      obtain ⟨u', hu', h'⟩ := line_add_spine _ y b hy hy0 hb
      exact ⟨σ.symm u', by simpa using hu', h'⟩)
  exact exists_cover_of_direction φ h0 h1 h2

theorem card_group {p q : ℕ} (r s : ℕ) (hp : p.Prime) (hq : q.Prime) :
    Nat.card ((Fin (r + 1) → ZMod p) × (Fin (s + 1) → ZMod q)) = p ^ (r + 1) * q ^ (s + 1) := by
  have := Fact.mk hp
  have := Fact.mk hq
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem two_mul_index_le {G : Type} [AddCommGroup G] [Finite G] (H : AddSubgroup G) (h : H ≠ ⊥) :
    2 * H.index ≤ Nat.card G := by
  rw [← H.card_mul_index]
  exact Nat.mul_le_mul_right _ ((AddSubgroup.one_lt_card_iff_ne_bot H).2 h)

theorem exists_numbers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ q * s = p * r + 1 := by
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.coprime_primes hq hp).2 hpq.symm) hp.one_lt
  have hd := Nat.div_add_mod (q * s) p
  rw [hs] at hd
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  refine ⟨q * s / p, s, ?_, Nat.one_le_iff_ne_zero.2 hs0, hd.symm⟩
  rw [Nat.one_le_iff_ne_zero]
  intro h
  rw [h, mul_zero, zero_add] at hd
  exact hq.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right hd.symm)

theorem sum_card_eq {G : Type} [AddCommGroup G] [Finite G] {m k : ℕ} {g : Fin k → G}
    {H : Fin k → AddSubgroup G} (h : IsUniformCover m g H) :
    ∑ i, Nat.card (H i) = m * Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have h1 : ∀ i, Nat.card (H i) = ∑ x : G, if -g i + x ∈ H i then 1 else 0 := by
    intro i
    rw [← Equiv.sum_comp (Equiv.addLeft (g i))]
    simp only [Equiv.coe_addLeft, neg_add_cancel_left, Finset.sum_boole, Nat.cast_id]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : ∀ x : G, (∑ i, if -g i + x ∈ H i then 1 else 0) = m := by
    intro x
    rw [← h x, Set.ncard_eq_toFinset_card', Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, Finset.sum_congr rfl fun x _ => h2 x]
  simp [Nat.card_eq_fintype_card, mul_comm]

theorem largestIndexRepeats_of_card {G : Type} [AddCommGroup G] [Finite G] {p e : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ e) : LargestIndexRepeats G := by
  classical
  rintro m k g H - hc ⟨i₁, hi₁⟩ i₀ hmax
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ (H i₀).index_dvd_card)
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := hmax i₁
    rw [ha, pow_zero] at h1
    have h2 : (H i₁).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    exact hi₁ (AddSubgroup.index_eq_one.1 (by omega))
  have hd : ∀ i, ∃ d, (H i₀).index = (H i).index * d := by
    intro i
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ (H i).index_dvd_card)
    have h1 := hmax i
    rw [ha, hb] at h1
    rw [ha, hb]
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 h1)
  choose d hd using hd
  have hn : (H i₀).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have hcard : ∀ i, Nat.card (H i) = Nat.card (H i₀) * d i := by
    intro i
    have h1 := (H i).card_mul_index
    rw [← (H i₀).card_mul_index, hd i] at h1
    have h2 : (H i).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h2)
    rw [h1]
    ring
  have hsum : ∑ i, d i = m * (H i₀).index := by
    have h1 := sum_card_eq hc
    rw [Finset.sum_congr rfl fun i _ => hcard i, ← Finset.mul_sum,
      ← (H i₀).card_mul_index] at h1
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H i₀))
    rw [h1]
    ring
  have hone : ∀ i, (H i).index = (H i₀).index → d i = 1 := by
    intro i h
    have h1 := hd i
    rw [h] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by rw [mul_one]; exact h1.symm)
  have hdvd : ∀ i, (H i).index ≠ (H i₀).index → p ∣ d i := by
    intro i h
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 (ha ▸ Dvd.intro_left _ (hd i).symm)
    rw [hb]
    refine dvd_pow_self p ?_
    rintro rfl
    apply h
    rw [hd i, hb, pow_zero, mul_one]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => (H i).index = (H i₀).index) d
  rw [Finset.sum_congr rfl fun i hi => hone i (Finset.mem_filter.1 hi).2, hsum] at hsplit
  have hrest : p ∣ ∑ i with ¬(H i).index = (H i₀).index, d i :=
    Finset.dvd_sum fun i hi => hdvd i (Finset.mem_filter.1 hi).2
  have hall : p ∣ m * (H i₀).index := by
    rw [ha]
    exact (dvd_pow_self p ha0).mul_left m
  rw [← hsplit, Nat.dvd_add_left hrest] at hall
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hall
  rw [ha, hp.pow_minFac ha0, ← ha, Set.ncard_eq_toFinset_card']
  refine Nat.le_of_dvd (Finset.card_pos.2 ⟨i₀, by simp⟩) ?_
  convert hall using 2
  ext i
  simp

theorem not_largestIndexRepeats {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q * s = p * r + 1) :
    ¬LargestIndexRepeats ((Fin (r + 1) → ZMod p) × (Fin (s + 1) → ZMod q)) := by
  have := Fact.mk hp
  have := Fact.mk hq
  intro hl
  obtain ⟨k, g, H, hc, i₀, h0, h1⟩ := exists_cover hp hq h
  have hG := card_group r s hp hq
  have hi : (H i₀).index = p ^ (r + 1) * q ^ (s + 1) := by
    rw [h0, AddSubgroup.index_bot, hG]
  have hlt : 1 < p ^ (r + 1) * q ^ (s + 1) :=
    one_lt_mul_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega)) (Nat.one_le_pow _ _ hq.pos)
  have hsmall : ∀ i, i ≠ i₀ → 2 * (H i).index ≤ p ^ (r + 1) * q ^ (s + 1) := fun i hne =>
    hG ▸ two_mul_index_le _ (h1 i hne)
  have hmax : ∀ i, (H i).index ≤ (H i₀).index := by
    intro i
    by_cases hne : i = i₀
    · rw [hne]
    · have := hsmall i hne
      omega
  have := hl 1 k g H le_rfl hc ⟨i₀, fun h' => by
    rw [h', AddSubgroup.index_top] at hi
    omega⟩ i₀ hmax
  have hone : {i : Fin k | (H i).index = (H i₀).index} = {i₀} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h' => ?_, fun h' => by rw [h']⟩
    by_contra hne
    have := hsmall i hne
    omega
  rw [hone, Set.ncard_singleton] at this
  have h2 := (Nat.minFac_prime (n := (H i₀).index) (by omega)).two_le
  omega

def rep : Fin 16 → (Fin 2 → ZMod 2) × (Fin 2 → ZMod 3) :=
  ![(![0, 0], ![0, 0]), (![0, 0], ![0, 1]), (![0, 0], ![0, 2]), (![1, 0], ![0, 0]),
    (![0, 1], ![0, 0]), (![1, 1], ![0, 0]), (![0, 1], ![0, 1]), (![0, 1], ![0, 2]),
    (![1, 0], ![1, 1]), (![1, 0], ![2, 2]), (![1, 0], ![2, 1]), (![1, 0], ![1, 2]),
    (![0, 0], ![1, 0]), (![0, 1], ![1, 0]), (![0, 0], ![2, 0]), (![0, 1], ![2, 0])]

def gen : Fin 16 → (Fin 2 → ZMod 2) × (Fin 2 → ZMod 3) :=
  ![(![0, 0], ![0, 0]), (![0, 0], ![1, 0]), (![0, 0], ![1, 0]), (![0, 0], ![0, 1]),
    (![0, 0], ![1, 1]), (![0, 0], ![2, 1]), (![1, 0], ![0, 0]), (![1, 0], ![0, 0]),
    (![0, 1], ![0, 0]), (![0, 1], ![0, 0]), (![1, 1], ![0, 0]), (![1, 1], ![0, 0]),
    (![1, 0], ![0, 0]), (![1, 0], ![0, 0]), (![1, 0], ![0, 0]), (![1, 0], ![0, 0])]

def size : Fin 16 → ℕ := ![1, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

theorem mem_zmultiples_iff_small (v x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 3)) :
    x ∈ AddSubgroup.zmultiples v ↔ ∃ n : Fin 6, n.val • v = x := by
  have h6 : ∀ v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 3), 6 • v = 0 := by decide +kernel
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨(n % 6).toNat, by omega⟩, ?_⟩
    have h1 : ((n % 6).toNat : ℤ) = n % 6 := Int.toNat_of_nonneg (by omega)
    have h2 : n • v = (n % 6 + 6 * (n / 6)) • v := by rw [Int.emod_add_mul_ediv]
    have h3 : (6 : ℤ) • v = 0 := by exact_mod_cast h6 v
    rw [h2, add_zsmul, mul_comm, mul_zsmul, h3, zsmul_zero, add_zero, ← natCast_zsmul]
    simp only [h1]
  · rintro ⟨n, rfl⟩
    exact ⟨n.val, natCast_zsmul _ _⟩

theorem cover_thirty_six : IsUniformCover 1 rep fun i => AddSubgroup.zmultiples (gen i) := by
  have h : ∀ x, ∃ i, ∀ j, (∃ n : Fin 6, n.val • gen j = -rep j + x) ↔ j = i := by
    decide +kernel
  intro x
  obtain ⟨i, hi⟩ := h x
  refine Set.ncard_eq_one.2 ⟨i, Set.ext fun j => ?_⟩
  rw [Set.mem_ofPred_eq, mem_zmultiples_iff_small, hi, Set.mem_singleton_iff]

theorem index_thirty_six (i : Fin 16) : (AddSubgroup.zmultiples (gen i)).index = 36 / size i := by
  have h : ∀ i, 0 < size i ∧ size i • gen i = 0 ∧ ∀ m < size i, 0 < m → m • gen i ≠ 0 := by
    decide +kernel
  have h1 : Nat.card (AddSubgroup.zmultiples (gen i)) = size i := by
    rw [Nat.card_zmultiples, addOrderOf_eq_iff (h i).1]
    exact (h i).2
  have h2 := (AddSubgroup.zmultiples (gen i)).card_mul_index
  have h3 := card_group 1 1 Nat.prime_two Nat.prime_three
  rw [h1] at h2
  refine Nat.eq_div_of_mul_eq_right (h i).1.ne' (h2.trans ?_)
  exact h3

theorem counts_thirty_six :
    {i | (AddSubgroup.zmultiples (gen i)).index = 36}.ncard = 1 ∧
      {i | (AddSubgroup.zmultiples (gen i)).index = 18}.ncard = 10 ∧
        {i | (AddSubgroup.zmultiples (gen i)).index = 12}.ncard = 5 := by
  simp only [index_thirty_six]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Set.ncard_eq_toFinset_card'] <;> decide +kernel

theorem largest_index_once :
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      (∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ q * s = p * r + 1) ∧
      ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → q * s = p * r + 1 →
        ∃ (k : ℕ) (g : Fin k → (Fin (r + 1) → ZMod p) × (Fin (s + 1) → ZMod q))
          (H : Fin k → AddSubgroup ((Fin (r + 1) → ZMod p) × (Fin (s + 1) → ZMod q))),
          IsUniformCover 1 g H ∧ ∃ i₀, (H i₀).index = p ^ (r + 1) * q ^ (s + 1) ∧
            ∀ i, i ≠ i₀ → 2 * (H i).index ≤ p ^ (r + 1) * q ^ (s + 1)) ∧
    (∀ S : Set ℕ, S.Nonempty → (∀ p ∈ S, p.Prime) →
      ((∀ (G : Type) [AddCommGroup G] [Finite G],
        (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ S) → LargestIndexRepeats G) ↔
          ∃ p, S = {p})) ∧
    ∃ (g : Fin 16 → (Fin 2 → ZMod 2) × (Fin 2 → ZMod 3))
      (H : Fin 16 → AddSubgroup ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 3))),
      IsUniformCover 1 g H ∧ {i | (H i).index = 36}.ncard = 1 ∧
        {i | (H i).index = 18}.ncard = 10 ∧ {i | (H i).index = 12}.ncard = 5 := by
  refine ⟨fun p q hp hq hpq => ⟨exists_numbers hp hq hpq, fun r s _ _ h => ?_⟩, ?_, ?_⟩
  · have := Fact.mk hp
    have := Fact.mk hq
    obtain ⟨k, g, H, hc, i₀, h0, h1⟩ := exists_cover hp hq h
    have hG := card_group r s hp hq
    exact ⟨k, g, H, hc, i₀, by rw [h0, AddSubgroup.index_bot, hG],
      fun i hi => hG ▸ two_mul_index_le _ (h1 i hi)⟩
  · intro S hne hS
    constructor
    · intro hall
      obtain ⟨p, hpS⟩ := hne
      refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hpS, fun q hqS => ?_⟩⟩
      by_contra hqp
      have hp := hS p hpS
      have hq := hS q hqS
      have := Fact.mk hp
      have := Fact.mk hq
      obtain ⟨r, s, _, _, h⟩ := exists_numbers hp hq (Ne.symm hqp)
      refine not_largestIndexRepeats hp hq h (hall _ fun t ht htd => ?_)
      rw [card_group r s hp hq] at htd
      rcases (Nat.Prime.dvd_mul ht).1 htd with h' | h'
      · exact (Nat.prime_dvd_prime_iff_eq ht hp).1 (ht.dvd_of_dvd_pow h') ▸ hpS
      · exact (Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h') ▸ hqS
    · rintro ⟨p, rfl⟩ G _ _ hG
      have hp := hS p rfl
      exact largestIndexRepeats_of_card hp
        (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {t} ht htd => hG t ht htd)
  · exact ⟨rep, fun i => AddSubgroup.zmultiples (gen i), cover_thirty_six, counts_thirty_six⟩

end Erdos274.LargestIndexOnce
