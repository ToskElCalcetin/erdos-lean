import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

namespace Erdos702.PlaneUniqueness

universe u v w

set_option linter.unusedSectionVars false

section Core

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem exchange {β : Type v} {W : Finset V} {m : ℕ} (φ : Finset V → β)
    (h : ∀ (R : Finset V) (u v : V), R ⊆ W → R.card = m → u ∈ W → v ∈ W → u ∉ R → v ∉ R →
      φ (insert u R) = φ (insert v R)) :
    ∀ (d : ℕ) (A B : Finset V), (A \ B).card = d → A ⊆ W → B ⊆ W → A.card = m + 1 →
      B.card = m + 1 → φ A = φ B := by
  intro d
  induction d with
  | zero =>
    intro A B hd _ _ hA hB
    have hAB : A ⊆ B := by
      rw [Finset.card_eq_zero] at hd
      exact Finset.sdiff_eq_empty_iff_subset.mp hd
    rw [Finset.eq_of_subset_of_card_le hAB (by omega)]
  | succ d ih =>
    intro A B hd hAW hBW hA hB
    obtain ⟨x, hx⟩ : (A \ B).Nonempty := Finset.card_pos.mp (by omega)
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    obtain ⟨y, hy⟩ : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hx hy
    have hxy : x ≠ y := fun e => hy.2 (e ▸ hx.1)
    have hR : (A.erase x).card = m := by rw [Finset.card_erase_of_mem hx.1]; omega
    have hRW : A.erase x ⊆ W := (Finset.erase_subset _ _).trans hAW
    have hy' : y ∉ A.erase x := fun hh => hy.2 (Finset.mem_of_mem_erase hh)
    have step := h (A.erase x) x y hRW hR (hAW hx.1) (hBW hy.1) (Finset.notMem_erase _ _) hy'
    rw [Finset.insert_erase hx.1] at step
    rw [step]
    apply ih
    · have : insert y (A.erase x) \ B = (A \ B).erase x := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hz, hzB⟩
          · exact absurd hy.1 hzB
          · exact ⟨hz.1, hz.2, hzB⟩
        · rintro ⟨hz, hzA, hzB⟩
          exact ⟨Or.inr ⟨hz, hzA⟩, hzB⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx)]
      omega
    · exact Finset.insert_subset (hBW hy.1) hRW
    · exact hBW
    · rw [Finset.card_insert_of_notMem hy', hR]
    · exact hB

theorem room (A : Finset V) (m : ℕ) (h : A.card + m ≤ Fintype.card V) :
    ∃ T : Finset V, T.card = m ∧ ∀ x ∈ T, x ∉ A := by
  have : m ≤ Aᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq this
  exact ⟨T, hc, fun x hx => Finset.mem_compl.mp (hT hx)⟩

theorem card_four (a b c d : V) : ({a, b, c, d} : Finset V).card ≤ 4 := Finset.card_le_four

def ind (F : Finset (Finset V)) (S : Finset V) : ℤ := if S ∈ F then 1 else 0

def cross (F : Finset (Finset V)) (a b c d : V) (T : Finset V) : ℤ :=
  ind F (insert a (insert c T)) - ind F (insert b (insert c T))
    - ind F (insert a (insert d T)) + ind F (insert b (insert d T))

theorem ind_cases (F : Finset (Finset V)) (S : Finset V) :
    (S ∈ F ∧ ind F S = 1) ∨ (S ∉ F ∧ ind F S = 0) := by
  unfold ind
  by_cases h : S ∈ F <;> simp [h]

theorem two_disjoint {r : ℕ} (hV : 2 * r + 6 ≤ Fintype.card V) (x y : V) :
    ∃ R R' : Finset V, R.card = r + 2 ∧ R'.card = r + 2 ∧ (∀ z ∈ R, z ≠ x ∧ z ≠ y) ∧
      (∀ z ∈ R', z ≠ x ∧ z ≠ y) ∧ (insert x R ∩ insert x R').card = 1 := by
  have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  obtain ⟨R, hR, hRd⟩ := room ({x, y} : Finset V) (r + 2) (by omega)
  have h3 := Finset.card_union_le ({x, y} : Finset V) R
  obtain ⟨R', hR', hRd'⟩ := room ({x, y} ∪ R) (r + 2) (by omega)
  refine ⟨R, R', hR, hR', fun z hz => ?_, fun z hz => ?_, ?_⟩
  · simpa using hRd z hz
  · have := hRd' z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.1
  · rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd (Finset.mem_union_right _ h) (hRd' z h')
    · intro h
      exact ⟨Or.inl h, Or.inl h⟩

theorem exists_cross_ne_zero {r : ℕ} (hV : 2 * r + 6 ≤ Fintype.card V)
    {F : Finset (Finset V)} (hk : ∀ S ∈ F, S.card = r + 3)
    (hF : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1) (hne : F.Nonempty) :
    ∃ (a b c d : V) (T : Finset V), [a, b, c, d].Nodup ∧ T.card = r + 1 ∧
      (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) ∧ cross F a b c d T ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S₀, hS₀⟩ := hne
  have hsplit : ∃ (R : Finset V) (x y : V), R.card = r + 2 ∧ x ∉ R ∧ y ∉ R ∧
      insert x R ∈ F ∧ insert y R ∉ F := by
    by_contra hno
    push Not at hno
    have key : ∀ S : Finset V, S.card = r + 3 → S ∈ F := by
      intro S hS
      have := exchange (W := Finset.univ) (m := r + 2) (fun S => S ∈ F)
        (fun R x y _ hR _ _ hx hy => propext ⟨hno R x y hR hx hy, hno R y x hR hy hx⟩)
        _ S₀ S rfl (Finset.subset_univ _) (Finset.subset_univ _) (hk _ hS₀) hS
      exact this ▸ hS₀
    obtain ⟨x, -⟩ : S₀.Nonempty := Finset.card_pos.mp (by rw [hk _ hS₀]; omega)
    obtain ⟨R, R', hR, hR', hd, hd', h1⟩ := two_disjoint hV x x
    refine hF _ (key (insert x R) ?_) _ (key (insert x R') ?_) h1
    · rw [Finset.card_insert_of_notMem (fun h => (hd x h).1 rfl), hR]
    · rw [Finset.card_insert_of_notMem (fun h => (hd' x h).1 rfl), hR']
  obtain ⟨R₀, x, y, hR₀, hx₀, hy₀, hxF, hyF⟩ := hsplit
  have hxy : x ≠ y := fun e => hyF (e ▸ hxF)
  have hval : ∀ R : Finset V, R.card = r + 2 → (∀ z ∈ R, z ≠ x ∧ z ≠ y) → insert x R ∈ F := by
    intro R hR hd
    have hsub : ∀ Q : Finset V, (∀ z ∈ Q, z ≠ x ∧ z ≠ y) → Q ⊆ ({x, y} : Finset V)ᶜ := by
      intro Q hQ z hz
      simpa using hQ z hz
    have := exchange (W := ({x, y} : Finset V)ᶜ) (m := r + 1)
      (fun S => ind F (insert x S) - ind F (insert y S)) (by
        intro T c d hT hTc hc hd hcT hdT
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
        by_cases hcd : c = d
        · rw [hcd]
        have hnd : [x, y, c, d].Nodup := by
          simp [hxy, hcd, Ne.symm hc.1, Ne.symm hc.2, Ne.symm hd.1, Ne.symm hd.2]
        have h0 := hcon x y c d T hnd hTc (by
          intro z hz
          have hz' := hT hz
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz' ⊢
          exact ⟨hz'.1, hz'.2, fun e => hcT (e ▸ hz), fun e => hdT (e ▸ hz)⟩)
        unfold cross at h0
        show _ - _ = _ - _
        linarith) _ R₀ R rfl
      (hsub _ fun z hz => ⟨fun e => hx₀ (e ▸ hz), fun e => hy₀ (e ▸ hz)⟩) (hsub _ hd) hR₀ hR
    rcases ind_cases F (insert x R) with h | h
    · exact h.1
    · exfalso
      have e1 : ind F (insert x R₀) = 1 := ite_eq_left hxF
      have e2 : ind F (insert y R₀) = 0 := ite_eq_right hyF
      rcases ind_cases F (insert y R) with h' | h' <;> rw [e1, e2, h.2, h'.2] at this <;>
        norm_num at this
  obtain ⟨R, R', hR, hR', hd, hd', h1⟩ := two_disjoint hV x y
  exact hF _ (hval R hR hd) _ (hval R' hR' hd') h1

theorem meet_both {r : ℕ} (hr : 1 ≤ r) (E : Finset V) (hE : E.card ≤ 4)
    (hV : 3 * r + 6 ≤ Fintype.card V) (A B : Finset V) (hA : A.card = r + 1)
    (hB : B.card = r + 1) (hAE : ∀ z ∈ A, z ∉ E) (hBE : ∀ z ∈ B, z ∉ E) :
    ∃ T : Finset V, T.card = r + 1 ∧ (∀ z ∈ T, z ∉ E) ∧ (T ∩ A).card = 1 ∧ (T ∩ B).card = 1 := by
  have hU : (A ∪ B ∪ E).card ≤ 2 * r + 6 := by
    have h1 := Finset.card_union_le (A ∪ B) E
    have h2 := Finset.card_union_le A B
    omega
  by_cases hAB : (A ∩ B).Nonempty
  · obtain ⟨t, ht⟩ := hAB
    rw [Finset.mem_inter] at ht
    obtain ⟨X, hX, hXd⟩ := room (A ∪ B ∪ E) r (by omega)
    have hXd' : ∀ z ∈ X, z ∉ A ∧ z ∉ B ∧ z ∉ E := by
      intro z hz
      have := hXd z hz
      simp only [Finset.mem_union, not_or] at this
      tauto
    refine ⟨insert t X, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => (hXd' t h).1 ht.1), hX]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hAE _ ht.1
      · exact (hXd' z hz).2.2
    · rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (hXd' z h).1
      · rintro rfl
        exact ⟨Or.inl rfl, ht.1⟩
    · rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (hXd' z h).2.1
      · rintro rfl
        exact ⟨Or.inl rfl, ht.2⟩
  · have hdis : ∀ z ∈ A, z ∉ B := fun z hz hz' => hAB ⟨z, Finset.mem_inter.mpr ⟨hz, hz'⟩⟩
    obtain ⟨s, hs⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, ht⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have hst : s ≠ t := fun e => hdis s hs (e ▸ ht)
    obtain ⟨X, hX, hXd⟩ := room (A ∪ B ∪ E) (r - 1) (by omega)
    have hXd' : ∀ z ∈ X, z ∉ A ∧ z ∉ B ∧ z ∉ E := by
      intro z hz
      have := hXd z hz
      simp only [Finset.mem_union, not_or] at this
      tauto
    have htX : t ∉ X := fun h => (hXd' t h).2.1 ht
    have hsX : s ∉ insert t X := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hst, fun h => (hXd' s h).1 hs⟩
    refine ⟨insert s (insert t X), ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hsX, Finset.card_insert_of_notMem htX, hX]
      omega
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hAE _ hs
      · exact hBE _ ht
      · exact (hXd' z hz).2.2
    · rw [Finset.card_eq_one]
      refine ⟨s, ?_⟩
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, h'⟩
        · exact h
        · exact absurd (h ▸ ht) (hdis z h')
        · exact absurd h' (hXd' z h).1
      · rintro rfl
        exact ⟨Or.inl rfl, hs⟩
    · rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, h'⟩
        · exact absurd h' (h ▸ hdis s hs)
        · exact h
        · exact absurd h' (hXd' z h).2.1
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), ht⟩

theorem inside_star {r : ℕ} (hr : 1 ≤ r) (hV : 2 * r + 8 ≤ Fintype.card V)
    {F : Finset (Finset V)} (hk : ∀ S ∈ F, S.card = r + 3)
    (hF : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1) {a b c d : V}
    (hall : ∀ T : Finset V, T.card = r + 1 → (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) →
      insert a (insert c T) ∈ F) :
    ∀ S ∈ F, a ∈ S ∧ c ∈ S := by
  intro S hS
  have hSc := hk S hS
  have hE := card_four a b c d
  have hU : (S ∪ {a, b, c, d}).card ≤ r + 7 := by
    have := Finset.card_union_le S {a, b, c, d}
    omega
  have hone : ∀ x : V, x ∈ S → ∀ T : Finset V, T.card = r + 1 →
      (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) →
      (∀ z ∈ insert a (insert c T), z ∈ S → z = x) → x ∈ insert a (insert c T) → False := by
    intro x hx T hT hTE h1 h2
    refine hF _ (hall T hT hTE) _ hS (Finset.card_eq_one.mpr ⟨x, ?_⟩)
    ext z
    rw [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun h => h1 z h.1 h.2, fun h => h ▸ ⟨h2, hx⟩⟩
  by_cases hac : a ∈ S ∨ c ∈ S
  · obtain ⟨T, hT, hTd⟩ := room (S ∪ {a, b, c, d}) (r + 1) (by omega)
    have hTS : ∀ z ∈ T, z ∉ S := fun z hz h => hTd z hz (Finset.mem_union_left _ h)
    have hTE : ∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V) :=
      fun z hz h => hTd z hz (Finset.mem_union_right _ h)
    by_contra hnot
    rcases hac with ha | hc
    · have hc : c ∉ S := fun hc => hnot ⟨ha, hc⟩
      refine hone a ha T hT hTE ?_ (Finset.mem_insert_self _ _)
      intro z hz hzS
      simp only [Finset.mem_insert] at hz
      rcases hz with h | h | h
      · exact h
      · exact absurd (h ▸ hzS) hc
      · exact absurd hzS (hTS z h)
    · have ha : a ∉ S := fun ha => hnot ⟨ha, hc⟩
      refine hone c hc T hT hTE ?_ (by simp)
      intro z hz hzS
      simp only [Finset.mem_insert] at hz
      rcases hz with h | h | h
      · exact absurd (h ▸ hzS) ha
      · exact h
      · exact absurd hzS (hTS z h)
  · exfalso
    rw [not_or] at hac
    obtain ⟨s, hs⟩ : (S \ {b, d}).Nonempty := by
      apply Finset.card_pos.mp
      have h1 := Finset.le_card_sdiff ({b, d} : Finset V) S
      have h2 : ({b, d} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    obtain ⟨X, hX, hXd⟩ := room (S ∪ {a, b, c, d}) r (by omega)
    have hXS : ∀ z ∈ X, z ∉ S := fun z hz h => hXd z hz (Finset.mem_union_left _ h)
    have hXE : ∀ z ∈ X, z ∉ ({a, b, c, d} : Finset V) :=
      fun z hz h => hXd z hz (Finset.mem_union_right _ h)
    refine hone s hs.1 (insert s X) ?_ ?_ ?_ (by simp)
    · rw [Finset.card_insert_of_notMem (fun h => hXS s h hs.1), hX]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hac.1 (e ▸ hs.1), hs.2.1, fun e => hac.2 (e ▸ hs.1), hs.2.2⟩
      · exact hXE z hz
    · intro z hz hzS
      simp only [Finset.mem_insert] at hz
      rcases hz with h | h | h | h
      · exact absurd (h ▸ hzS) hac.1
      · exact absurd (h ▸ hzS) hac.2
      · exact h
      · exact absurd hzS (hXS z h)

theorem star_of_cross {r : ℕ} (hr : 1 ≤ r) (hV : Fintype.card V = r ^ 2 + 5 * r + 7)
    {F : Finset (Finset V)} (hk : ∀ S ∈ F, S.card = r + 3)
    (hF : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1) (hne : F.Nonempty)
    (hcross : ∀ (a b c d x y : V) (R : Finset V), [a, b, c, d, x, y].Nodup → R.card = r →
      (∀ z ∈ R, z ∉ ({a, b, c, d} : Finset V)) → x ∉ R → y ∉ R →
      cross F a b c d (insert x R) = cross F a b c d (insert y R)) :
    ∃ a c : V, a ≠ c ∧ ∀ S ∈ F, a ∈ S ∧ c ∈ S := by
  have hsq : r ≤ r ^ 2 := by nlinarith
  obtain ⟨a, b, c, d, T₀, hnd, hT₀, hT₀E, h0⟩ :=
    exists_cross_ne_zero (r := r) (by omega) hk hF hne
  wlog hpos : 0 < cross F a b c d T₀ generalizing a b
  · refine this b a ?_ ?_ ?_ ?_
    · exact (List.Perm.swap b a [c, d]).nodup_iff.mp hnd
    · rw [Finset.insert_comm b a]
      exact hT₀E
    · unfold cross at h0 ⊢
      intro h
      apply h0
      linarith
    · unfold cross at h0 hpos ⊢
      omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hnd
  have hconst : ∀ T : Finset V, T.card = r + 1 → (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) →
      0 < cross F a b c d T := by
    intro T hT hTE
    have := exchange (W := ({a, b, c, d} : Finset V)ᶜ) (m := r) (cross F a b c d) (by
      intro R x y hR hRc hx hy hxR hyR
      by_cases hxy : x = y
      · rw [hxy]
      refine hcross a b c d x y R ?_ hRc (fun z hz => Finset.mem_compl.mp (hR hz)) hxR hyR
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
      simp [hab, hac, had, hbc, hbd, hcd, hxy, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1,
        Ne.symm hx.2.2.2, Ne.symm hy.1, Ne.symm hy.2.1, Ne.symm hy.2.2.1,
        Ne.symm hy.2.2.2]) _ T₀ T rfl
      (fun z hz => Finset.mem_compl.mpr (hT₀E z hz))
      (fun z hz => Finset.mem_compl.mpr (hTE z hz)) hT₀ hT
    rw [← this]
    exact hpos
  have hor : ∀ T : Finset V, T.card = r + 1 → (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) →
      insert a (insert c T) ∈ F ∨ insert b (insert d T) ∈ F := by
    intro T hT hTE
    have h := hconst T hT hTE
    unfold cross at h
    rcases ind_cases F (insert a (insert c T)) with h1 | h1
    · exact Or.inl h1.1
    rcases ind_cases F (insert b (insert d T)) with h2 | h2
    · exact Or.inr h2.1
    exfalso
    rw [h1.2, h2.2] at h
    rcases ind_cases F (insert b (insert c T)) with h3 | h3 <;>
      rcases ind_cases F (insert a (insert d T)) with h4 | h4 <;>
      rw [h3.2, h4.2] at h <;> norm_num at h
  have hclash : ∀ T T' : Finset V, (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) →
      (∀ z ∈ T', z ∉ ({a, b, c, d} : Finset V)) → (T ∩ T').card = 1 →
      insert a (insert c T) ∈ F → insert b (insert d T') ∈ F → False := by
    intro T T' hT hT' h1 h2 h3
    refine hF _ h2 _ h3 ?_
    rw [← h1]
    congr 1
    ext z
    have p1 := hT z
    have p2 := hT' z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at p1 p2 ⊢
    constructor
    · rintro ⟨h | h | h, h' | h' | h'⟩
      · exact absurd (h.symm.trans h') hab
      · exact absurd (h.symm.trans h') had
      · exact absurd (Or.inl h) (p2 h')
      · exact absurd (h'.symm.trans h) hbc
      · exact absurd (h.symm.trans h') hcd
      · exact absurd (Or.inr (Or.inr (Or.inl h))) (p2 h')
      · exact absurd (Or.inr (Or.inl h')) (p1 h)
      · exact absurd (Or.inr (Or.inr (Or.inr h'))) (p1 h)
      · exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨Or.inr (Or.inr h), Or.inr (Or.inr h')⟩
  by_cases hall : ∀ T : Finset V, T.card = r + 1 →
      (∀ z ∈ T, z ∉ ({a, b, c, d} : Finset V)) → insert a (insert c T) ∈ F
  · exact ⟨a, c, hac, inside_star hr (by omega) hk hF hall⟩
  · push Not at hall
    obtain ⟨T₁, hT₁, hT₁E, h1⟩ := hall
    have h1' := (hor T₁ hT₁ hT₁E).resolve_left h1
    refine ⟨b, d, hbd, inside_star (b := a) (d := c) hr (by omega) hk hF ?_⟩
    intro T₂ hT₂ hT₂E'
    have hT₂E : ∀ z ∈ T₂, z ∉ ({a, b, c, d} : Finset V) := by
      intro z hz
      have := hT₂E' z hz
      rw [Finset.insert_comm b a, Finset.pair_comm d c] at this
      exact this
    by_contra h2
    have h2' := (hor T₂ hT₂ hT₂E).resolve_right h2
    obtain ⟨T₃, hT₃, hT₃E, m1, m2⟩ := meet_both hr {a, b, c, d} (card_four a b c d)
      (by omega) T₁ T₂ hT₁ hT₂ hT₁E hT₂E
    rcases hor T₃ hT₃ hT₃E with h3 | h3
    · exact hclash T₃ T₁ hT₃E hT₁E m1 h3 h1'
    · exact hclash T₂ T₃ hT₂E hT₃E (by rw [Finset.inter_comm]; exact m2) h2' h3

end Core

section Plane

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem mem_image_perm (σ : Equiv.Perm V) (S : Finset V) (x : V) :
    x ∈ S.image σ ↔ σ.symm x ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, Equiv.apply_symm_apply _ _⟩

theorem image_mul (π σ : Equiv.Perm V) (S : Finset V) :
    S.image (π * σ : Equiv.Perm V) = (S.image σ).image π := by
  rw [Finset.image_image, Equiv.Perm.coe_mul]

theorem image_swap_fixed {a b : V} {S : Finset V} (h : a ∈ S ↔ b ∈ S) :
    S.image (Equiv.swap a b) = S := by
  ext x
  rw [mem_image_perm, Equiv.symm_swap]
  rcases eq_or_ne x a with rfl | ha
  · rw [Equiv.swap_apply_left]
    exact h.symm
  rcases eq_or_ne x b with rfl | hb
  · rw [Equiv.swap_apply_right]
    exact h
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem mem_image_swap {a b x : V} (ha : x ≠ a) (hb : x ≠ b) (S : Finset V) :
    x ∈ S.image (Equiv.swap a b) ↔ x ∈ S := by
  rw [mem_image_perm, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne ha hb]

def alt (F : Finset (Finset V)) (a b c d : V) (S : Finset V) : ℤ :=
  ind F S - ind F (S.image (Equiv.swap a b)) - ind F (S.image (Equiv.swap c d))
    + ind F ((S.image (Equiv.swap c d)).image (Equiv.swap a b))

theorem alt_eq_zero (F : Finset (Finset V)) {a b c d : V} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) {S : Finset V}
    (h : (a ∈ S ↔ b ∈ S) ∨ (c ∈ S ↔ d ∈ S)) : alt F a b c d S = 0 := by
  unfold alt
  rcases h with h | h
  · have h' : a ∈ S.image (Equiv.swap c d) ↔ b ∈ S.image (Equiv.swap c d) := by
      rw [mem_image_swap hac had, mem_image_swap hbc hbd]
      exact h
    rw [image_swap_fixed h, image_swap_fixed h']
    ring
  · rw [image_swap_fixed h]
    ring

theorem alt_insert (F : Finset (Finset V)) {a b c d : V} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) {T : Finset V} (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T)
    (hd : d ∉ T) : alt F a b c d (insert a (insert c T)) = cross F a b c d T := by
  have h1 : T.image (Equiv.swap a b) = T := image_swap_fixed (by tauto)
  have h2 : T.image (Equiv.swap c d) = T := image_swap_fixed (by tauto)
  unfold alt cross
  simp only [Finset.image_insert, h1, h2, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
    Equiv.swap_apply_of_ne_of_ne hac had]

variable {ι : Type w} [Fintype ι]

theorem sum_alt {F : Finset (Finset V)} {ln : ι → Finset V}
    (hone : ∀ σ : Equiv.Perm V, ∑ i, ind F ((ln i).image σ) = 1) (a b c d : V)
    (σ : Equiv.Perm V) : ∑ i, alt F a b c d ((ln i).image σ) = 0 := by
  have h1 := hone σ
  have h2 := hone (Equiv.swap a b * σ)
  have h3 := hone (Equiv.swap c d * σ)
  have h4 := hone (Equiv.swap a b * (Equiv.swap c d * σ))
  simp only [image_mul] at h2 h3 h4
  simp only [alt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring

theorem exists_perm_image {A B : Finset V} (h : A.card = B.card) :
    ∃ σ : Equiv.Perm V, A.image σ = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact e.extendSubtype_mem y hy
  · rw [Finset.card_image_of_injective _ (Equiv.injective _), h]

theorem adjust {A B : Finset V} {σ : Equiv.Perm V} (h : A.image σ = B) {x y : V}
    (hxy : x ∈ A ↔ y ∈ B) :
    ∃ τ : Equiv.Perm V, A.image τ = B ∧ τ x = y ∧ ∀ z, z ≠ x → σ z ≠ y → τ z = σ z := by
  refine ⟨Equiv.swap (σ x) y * σ, ?_, ?_, ?_⟩
  · rw [image_mul, h, image_swap_fixed]
    rw [← hxy, ← h, mem_image_perm, Equiv.symm_apply_apply]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · intro z hz hzy
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hz) hzy]

theorem not_both {A B : Finset V} (h : (A ∩ B).card = 1) {s t : V} (hs : s ∈ B) (ht : t ∈ B)
    (hst : s ≠ t) : ¬(s ∈ A ∧ t ∈ A) := by
  rintro ⟨h1, h2⟩
  exact hst (Finset.card_le_one.mp h.le s (Finset.mem_inter.mpr ⟨h1, hs⟩) t
    (Finset.mem_inter.mpr ⟨h2, ht⟩))

theorem cross_exchange {r : ℕ} (hr : 1 ≤ r) {F : Finset (Finset V)} {ln : ι → Finset V}
    (hcard : ∀ i, (ln i).card = r + 3) (hinter : ∀ i j, i ≠ j → (ln i ∩ ln j).card = 1)
    {i j : ι} (hij : i ≠ j) (hone : ∀ σ : Equiv.Perm V, ∑ i, ind F ((ln i).image σ) = 1)
    (a b c d x y : V) (R : Finset V) (hnd : [a, b, c, d, x, y].Nodup) (hR : R.card = r)
    (hRE : ∀ z ∈ R, z ∉ ({a, b, c, d} : Finset V)) (hxR : x ∉ R) (hyR : y ∉ R) :
    cross F a b c d (insert x R) = cross F a b c d (insert y R) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had, hax, hay⟩, ⟨hbc, hbd, hbx, hby⟩, ⟨hcd, hcx, hcy⟩, ⟨hdx, hdy⟩, hxy, -⟩ :=
    hnd
  have haR : a ∉ R := fun h => hRE a h (by simp)
  have hbR : b ∉ R := fun h => hRE b h (by simp)
  have hcR : c ∉ R := fun h => hRE c h (by simp)
  have hdR : d ∉ R := fun h => hRE d h (by simp)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hinter i j hij)
  have hpi : p ∈ ln i ∧ p ∈ ln j := Finset.mem_inter.mp (hp ▸ Finset.mem_singleton_self p)
  have hM : 2 < (ln j \ ln i).card := by
    have h1 := Finset.card_sdiff_add_card_inter (ln j) (ln i)
    rw [Finset.inter_comm, hinter i j hij, hcard j] at h1
    omega
  obtain ⟨m₁, h1, m₂, h2, m₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hM
  rw [Finset.mem_sdiff] at h1 h2 h3
  have hp1 : p ≠ m₁ := fun e => h1.2 (e ▸ hpi.1)
  have hp2 : p ≠ m₂ := fun e => h2.2 (e ▸ hpi.1)
  have hp3 : p ≠ m₃ := fun e => h3.2 (e ▸ hpi.1)
  have hB : (insert a (insert c (insert x R))).card = r + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hac, hax, haR]),
      Finset.card_insert_of_notMem (by simp [hcx, hcR]), Finset.card_insert_of_notMem hxR, hR]
  obtain ⟨σ₀, k0⟩ := exists_perm_image ((hcard i).trans hB.symm)
  obtain ⟨σ₁, k1, q1, -⟩ := adjust k0 (x := p) (y := a) (iff_of_true hpi.1 (by simp))
  obtain ⟨σ₂, k2, q2, t2⟩ := adjust k1 (x := m₁) (y := b)
    (iff_of_false h1.2 (by simp [Ne.symm hab, hbc, hbx, hbR]))
  obtain ⟨σ₃, k3, q3, t3⟩ := adjust k2 (x := m₂) (y := d)
    (iff_of_false h2.2 (by simp [Ne.symm had, Ne.symm hcd, hdx, hdR]))
  obtain ⟨σ, k, q4, t4⟩ := adjust k3 (x := m₃) (y := y)
    (iff_of_false h3.2 (by simp [Ne.symm hay, Ne.symm hcy, Ne.symm hxy, hyR]))
  have ep2 : σ₂ p = a := by rw [t2 p hp1 (by rw [q1]; exact hab), q1]
  have ep3 : σ₃ p = a := by rw [t3 p hp2 (by rw [ep2]; exact had), ep2]
  have ep : σ p = a := by rw [t4 p hp3 (by rw [ep3]; exact hay), ep3]
  have e13 : σ₃ m₁ = b := by rw [t3 m₁ h12 (by rw [q2]; exact hbd), q2]
  have e1 : σ m₁ = b := by rw [t4 m₁ h13 (by rw [e13]; exact hby), e13]
  have e2 : σ m₂ = d := by rw [t4 m₂ h23 (by rw [q3]; exact hdy), q3]
  have haM : a ∈ (ln j).image σ := ep ▸ Finset.mem_image_of_mem σ hpi.2
  have hbM : b ∈ (ln j).image σ := e1 ▸ Finset.mem_image_of_mem σ h1.1
  have hdM : d ∈ (ln j).image σ := e2 ▸ Finset.mem_image_of_mem σ h2.1
  have hyM : y ∈ (ln j).image σ := q4 ▸ Finset.mem_image_of_mem σ h3.1
  have haL : a ∈ (ln i).image σ := by rw [k]; simp
  have hcL : c ∈ (ln i).image σ := by rw [k]; simp
  have hxL : x ∈ (ln i).image σ := by rw [k]; simp
  have hint : ∀ s t, s ≠ t → ((ln s).image σ ∩ (ln t).image σ).card = 1 := by
    intro s t hst
    rw [← Finset.image_inter _ _ σ.injective, Finset.card_image_of_injective _ σ.injective]
    exact hinter s t hst
  have hzero : ∀ s, s ≠ i → alt F a b c d ((ln s).image σ)
      - alt F a b c d (((ln s).image σ).image (Equiv.swap x y)) = 0 := by
    intro s hs
    have hcases : ((a ∈ (ln s).image σ ↔ b ∈ (ln s).image σ) ∨
        (c ∈ (ln s).image σ ↔ d ∈ (ln s).image σ)) ∨
        (x ∈ (ln s).image σ ↔ y ∈ (ln s).image σ) := by
      by_cases hsj : s = j
      · subst hsj
        exact Or.inl (Or.inl (iff_of_true haM hbM))
      · have n1 := not_both (hint s i hs) haL hcL hac
        have n2 := not_both (hint s i hs) hcL hxL hcx
        have n3 := not_both (hint s j hsj) haM hdM had
        have n4 := not_both (hint s j hsj) hbM hdM hbd
        have n5 := not_both (hint s j hsj) hbM hyM hby
        by_cases ha : a ∈ (ln s).image σ
        · exact Or.inl (Or.inr (iff_of_false (fun h => n1 ⟨ha, h⟩) (fun h => n3 ⟨ha, h⟩)))
        by_cases hb : b ∈ (ln s).image σ
        · by_cases hc : c ∈ (ln s).image σ
          · exact Or.inr (iff_of_false (fun h => n2 ⟨hc, h⟩) (fun h => n5 ⟨hb, h⟩))
          · exact Or.inl (Or.inr (iff_of_false hc (fun h => n4 ⟨hb, h⟩)))
        · exact Or.inl (Or.inl (iff_of_false ha hb))
    rcases hcases with h | h
    · rw [alt_eq_zero F hac had hbc hbd h, alt_eq_zero F hac had hbc hbd, sub_zero]
      rw [mem_image_swap hax hay, mem_image_swap hbx hby, mem_image_swap hcx hcy,
        mem_image_swap hdx hdy]
      exact h
    · rw [image_swap_fixed h, sub_self]
  have hsum : ∑ s, (alt F a b c d ((ln s).image σ)
      - alt F a b c d (((ln s).image σ).image (Equiv.swap x y))) = 0 := by
    have s1 := sum_alt hone a b c d σ
    have s2 := sum_alt hone a b c d (Equiv.swap x y * σ)
    simp only [image_mul] at s2
    rw [Finset.sum_sub_distrib, s1, s2, sub_zero]
  rw [Finset.sum_eq_single i (fun s _ hs => hzero s hs)
    (fun h => absurd (Finset.mem_univ i) h), k] at hsum
  have himg : (insert a (insert c (insert x R))).image (Equiv.swap x y) =
      insert a (insert c (insert y R)) := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hcx hcy,
      image_swap_fixed (iff_of_false hxR hyR)]
  rw [himg, alt_insert F hac had hbc hbd (by simp [hax, haR]) (by simp [hbx, hbR])
    (by simp [hcx, hcR]) (by simp [hdx, hdR]), alt_insert F hac had hbc hbd (by simp [hay, haR])
    (by simp [hby, hbR]) (by simp [hcy, hcR]) (by simp [hdy, hdR])] at hsum
  linarith

def cnt (A B : Finset V) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm V => A.image σ = B).card

theorem cnt_eq {A A' B B' : Finset V} (hA : A'.card = A.card) (hB : B.card = B'.card) :
    cnt A B = cnt A' B' := by
  obtain ⟨α, hα⟩ := exists_perm_image hA
  obtain ⟨β, hβ⟩ := exists_perm_image hB
  refine Finset.card_equiv ((Equiv.mulLeft β).trans (Equiv.mulRight α)) fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, Equiv.coe_mulLeft,
    Equiv.coe_mulRight]
  rw [image_mul, hα, image_mul, ← hβ, (Finset.image_injective β.injective).eq_iff]

theorem cnt_pos (A : Finset V) : 0 < cnt A A := by
  apply Finset.card_pos.mpr
  exact ⟨1, by simp⟩

theorem sum_ind {k : ℕ} {A : Finset V} (hA : A.card = k) {F : Finset (Finset V)}
    (hF : ∀ S ∈ F, S.card = k) :
    ∑ σ : Equiv.Perm V, ind F (A.image σ) = (F.card : ℤ) * (cnt A A : ℤ) := by
  have h1 : ∀ σ : Equiv.Perm V,
      ind F (A.image σ) = ∑ S ∈ F, if A.image σ = S then (1 : ℤ) else 0 := by
    intro σ
    rw [Finset.sum_ite_eq]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ S ∈ F, (∑ σ : Equiv.Perm V, if A.image σ = S then (1 : ℤ) else 0) = (cnt A A : ℤ) := by
    intro S hS
    rw [Finset.sum_boole, cnt_eq (A' := A) (B' := S) rfl (hA.trans (hF S hS).symm)]
    rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

theorem hits_le_one {F : Finset (Finset V)} (hF : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1)
    {ln : ι → Finset V} (hinter : ∀ i j, i ≠ j → (ln i ∩ ln j).card = 1) (σ : Equiv.Perm V) :
    ∑ i, ind F ((ln i).image σ) ≤ 1 := by
  have h1 : ∑ i, ind F ((ln i).image σ) =
      ((Finset.univ.filter fun i => (ln i).image σ ∈ F).card : ℤ) := by
    rw [← Finset.sum_boole]
    rfl
  rw [h1]
  have : (Finset.univ.filter fun i => (ln i).image σ ∈ F).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    by_contra hij
    apply hF _ hi.2 _ hj.2
    rw [← Finset.image_inter _ _ σ.injective, Finset.card_image_of_injective _ σ.injective]
    exact hinter i j hij
  exact_mod_cast this

theorem average {k N : ℕ} {F : Finset (Finset V)} (hk : ∀ S ∈ F, S.card = k)
    {ln : ι → Finset V} (hcard : ∀ i, (ln i).card = k) (i₀ : ι)
    (hN : (Fintype.card V).choose k = Fintype.card ι * N) :
    ∑ σ : Equiv.Perm V, (1 - ∑ i, ind F ((ln i).image σ)) =
      (Fintype.card ι : ℤ) * (cnt (ln i₀) (ln i₀) : ℤ) * ((N : ℤ) - F.card) := by
  have h1 : ∑ σ : Equiv.Perm V, (1 : ℤ) =
      ((Fintype.card ι * N : ℕ) : ℤ) * (cnt (ln i₀) (ln i₀) : ℤ) := by
    have := sum_ind (hcard i₀) (F := Finset.powersetCard k Finset.univ)
      (fun S hS => (Finset.mem_powersetCard.mp hS).2)
    rw [Finset.card_powersetCard, Finset.card_univ, hN] at this
    rw [← this]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hm : (ln i₀).image σ ∈ Finset.powersetCard k Finset.univ := by
      rw [Finset.mem_powersetCard, Finset.card_image_of_injective _ σ.injective]
      exact ⟨Finset.subset_univ _, hcard i₀⟩
    unfold ind
    simp only [hm, ite_true]
  rw [Finset.sum_sub_distrib, h1, Finset.sum_comm]
  have h2 : ∀ i ∈ (Finset.univ : Finset ι), ∑ σ : Equiv.Perm V, ind F ((ln i).image σ) =
      (F.card : ℤ) * (cnt (ln i₀) (ln i₀) : ℤ) := by
    intro i _
    rw [sum_ind (hcard i) hk, cnt_eq ((hcard i₀).trans (hcard i).symm)
      ((hcard i).trans (hcard i₀).symm)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

theorem star_card {a c : V} (hac : a ≠ c) (m : ℕ) :
    ((Finset.univ.powersetCard (m + 2)).filter fun S : Finset V => a ∈ S ∧ c ∈ S).card =
      (Fintype.card V - 2).choose m := by
  have h0 : ((({a, c} : Finset V)ᶜ).powersetCard m).card = (Fintype.card V - 2).choose m := by
    rw [Finset.card_powersetCard, Finset.card_compl, Finset.card_pair hac]
  rw [← h0]
  symm
  have hout : ∀ T ∈ (({a, c} : Finset V)ᶜ).powersetCard m, a ∉ insert c T ∧ c ∉ T ∧ T.card = m := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have h1 : a ∉ T := fun h => by simpa using hT.1 h
    have h2 : c ∉ T := fun h => by simpa using hT.1 h
    exact ⟨by simp [hac, h1], h2, hT.2⟩
  refine Finset.card_bij (fun T _ => insert a (insert c T)) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := hout T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, h3]
    exact ⟨⟨Finset.subset_univ _, rfl⟩, by simp, by simp⟩
  · intro T hT T' hT' h
    obtain ⟨h1, h2, -⟩ := hout T hT
    obtain ⟨h1', h2', -⟩ := hout T' hT'
    have := congrArg (fun S => (Finset.erase S a).erase c) h
    simpa only [Finset.erase_insert h1, Finset.erase_insert h2, Finset.erase_insert h1',
      Finset.erase_insert h2'] using this
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hc : c ∈ S.erase a := Finset.mem_erase.mpr ⟨hac.symm, hS.2.2⟩
    refine ⟨(S.erase a).erase c, ?_, ?_⟩
    · rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hS.2.1,
        hS.1.2]
      refine ⟨fun z hz => ?_, by omega⟩
      simp only [Finset.mem_erase] at hz
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hz.2.1, hz.1⟩
    · rw [Finset.insert_erase hc, Finset.insert_erase hS.2.1]

theorem choose_identity (r : ℕ) : (r ^ 2 + 5 * r + 7).choose (r + 3) =
    (r ^ 2 + 5 * r + 7) * (r ^ 2 + 5 * r + 5).choose (r + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (r ^ 2 + 5 * r + 5) (r + 1)
  have h2 := Nat.add_one_mul_choose_eq (r ^ 2 + 5 * r + 6) (r + 2)
  have h3 : (r ^ 2 + 5 * r + 5 + 1).choose (r + 1 + 1) =
      (r + 3) * (r ^ 2 + 5 * r + 5).choose (r + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < r + 1 + 1 by omega)
    rw [← h1]
    ring
  have h4 : r ^ 2 + 5 * r + 5 + 1 = r ^ 2 + 5 * r + 6 := rfl
  rw [h4] at h3
  apply Nat.eq_of_mul_eq_mul_right (show 0 < r + 2 + 1 by omega)
  rw [← h2, h3]
  ring

theorem design_extremal {r : ℕ} (hr : 1 ≤ r) (hV : Fintype.card V = r ^ 2 + 5 * r + 7)
    {ln : ι → Finset V} (hcard : ∀ i, (ln i).card = r + 3)
    (hinter : ∀ i j, i ≠ j → (ln i ∩ ln j).card = 1) (hι : Fintype.card ι = Fintype.card V)
    {F : Finset (Finset V)} (hk : ∀ S ∈ F, S.card = r + 3)
    (hF : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1) :
    F.card ≤ (r ^ 2 + 5 * r + 5).choose (r + 1) ∧
      (F.card = (r ^ 2 + 5 * r + 5).choose (r + 1) →
        ∃ a c : V, a ≠ c ∧ ∀ S, S ∈ F ↔ S.card = r + 3 ∧ a ∈ S ∧ c ∈ S) := by
  obtain ⟨i, j, hij⟩ : ∃ i j : ι, i ≠ j :=
    Fintype.exists_pair_of_one_lt_card (by rw [hι, hV]; omega)
  have havg := average hk hcard i (N := (r ^ 2 + 5 * r + 5).choose (r + 1))
    (by rw [hι, hV]; exact choose_identity r)
  have hnn : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm V)),
      0 ≤ 1 - ∑ i, ind F ((ln i).image σ) := by
    intro σ _
    have := hits_le_one hF hinter σ
    linarith
  have hpos : (0 : ℤ) < (Fintype.card ι : ℤ) * (cnt (ln i) (ln i) : ℤ) := by
    have h1 : 0 < Fintype.card ι := by rw [hι, hV]; omega
    have h2 := cnt_pos (ln i)
    exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun heq => ?_⟩
  · have h := Finset.sum_nonneg hnn
    rw [havg] at h
    have := nonneg_of_mul_nonneg_right h hpos
    have h' : (F.card : ℤ) ≤ ((r ^ 2 + 5 * r + 5).choose (r + 1) : ℕ) := by linarith
    exact_mod_cast h'
  · rw [heq, sub_self, mul_zero, Finset.sum_eq_zero_iff_of_nonneg hnn] at havg
    have hone : ∀ σ : Equiv.Perm V, ∑ i, ind F ((ln i).image σ) = 1 := by
      intro σ
      have := havg σ (Finset.mem_univ _)
      linarith
    have hne : F.Nonempty := by
      rw [← Finset.card_pos, heq]
      exact Nat.choose_pos (by nlinarith)
    obtain ⟨a, c, hac, hst⟩ := star_of_cross hr hV hk hF hne
      (cross_exchange hr hcard hinter hij hone)
    refine ⟨a, c, hac, ?_⟩
    have hsub : F ⊆ (Finset.univ.powersetCard (r + 1 + 2)).filter
        fun S : Finset V => a ∈ S ∧ c ∈ S := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hk S hS⟩, hst S hS⟩
    have hE := Finset.eq_of_subset_of_card_le hsub (by
      rw [star_card hac, hV, heq]
      exact le_of_eq rfl)
    intro S
    rw [hE, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨Finset.subset_univ _, h⟩, h'⟩

end Plane

def meetOnceGraph (V : Type u) [DecidableEq V] (k : ℕ) :
    SimpleGraph {S : Finset V // S.card = k} where
  Adj S T := S ≠ T ∧ (S.1 ∩ T.1).card = 1
  symm := ⟨fun S T h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem design_colors {V : Type u} [Fintype V] [DecidableEq V] {ι : Type w} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hV : Fintype.card V = r ^ 2 + 5 * r + 7) {ln : ι → Finset V}
    (hcard : ∀ i, (ln i).card = r + 3) (hinter : ∀ i j, i ≠ j → (ln i ∩ ln j).card = 1)
    (hι : Fintype.card ι = Fintype.card V) {m : ℕ}
    (C : (meetOnceGraph V (r + 3)).Coloring (Fin m)) : r ^ 2 + 5 * r + 8 ≤ m := by
  by_contra hm
  let cls : Fin m → Finset (Finset V) := fun i =>
    (Finset.univ.filter fun x => C x = i).map (Function.Embedding.subtype _)
  have hmem : ∀ i S, S ∈ cls i ↔ ∃ h : S.card = r + 3, C ⟨S, h⟩ = i := by
    intro i S
    simp [cls]
  have hk : ∀ i, ∀ S ∈ cls i, S.card = r + 3 := fun i S hS => ((hmem i S).mp hS).1
  have hF : ∀ i, ∀ S ∈ cls i, ∀ T ∈ cls i, (S ∩ T).card ≠ 1 := by
    intro i S hS T hT h1
    obtain ⟨hSc, hSi⟩ := (hmem i S).mp hS
    obtain ⟨hTc, hTi⟩ := (hmem i T).mp hT
    refine C.valid (v := ⟨S, hSc⟩) (w := ⟨T, hTc⟩) ⟨fun e => ?_, h1⟩ (hSi.trans hTi.symm)
    have e' : S = T := congrArg Subtype.val e
    subst e'
    rw [Finset.inter_self] at h1
    omega
  have hD := fun i => design_extremal hr hV hcard hinter hι (hk i) (hF i)
  have htot : (r ^ 2 + 5 * r + 7) * (r ^ 2 + 5 * r + 5).choose (r + 1) = ∑ i, (cls i).card := by
    rw [← choose_identity, ← hV, ← Fintype.card_finset_len, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ) (fun _ _ => by simp)]
    exact Finset.sum_congr rfl fun i _ => (Finset.card_map _).symm
  have hpos : 0 < (r ^ 2 + 5 * r + 5).choose (r + 1) := Nat.choose_pos (by nlinarith)
  have hle : ∑ i, (cls i).card ≤ m * (r ^ 2 + 5 * r + 5).choose (r + 1) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => (cls i).card) _ fun i _ => (hD i).1
    simpa using this
  have hmeq : m = r ^ 2 + 5 * r + 7 := by
    have h1 : r ^ 2 + 5 * r + 7 ≤ m :=
      Nat.le_of_mul_le_mul_right (htot.le.trans hle) hpos
    omega
  have hall : ∀ i, (cls i).card = (r ^ 2 + 5 * r + 5).choose (r + 1) := by
    have h1 : ∑ i, (cls i).card = ∑ _i : Fin m, (r ^ 2 + 5 * r + 5).choose (r + 1) := by
      rw [← htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hmeq]
    intro i
    exact (Finset.sum_eq_sum_iff_of_le fun i _ => (hD i).1).mp h1 i (Finset.mem_univ i)
  obtain ⟨a, c, -, h0⟩ := (hD ⟨0, by omega⟩).2 (hall _)
  obtain ⟨a', c', -, h1⟩ := (hD ⟨1, by omega⟩).2 (hall _)
  obtain ⟨S, hS, hSc⟩ := Finset.exists_superset_card_eq
    (s := ({a, c, a', c'} : Finset V)) (n := r + 3) (Finset.card_le_four.trans (by omega))
    (by rw [hV]; nlinarith)
  have m0 := (h0 S).mpr ⟨hSc, hS (by simp), hS (by simp)⟩
  have m1 := (h1 S).mpr ⟨hSc, hS (by simp), hS (by simp)⟩
  obtain ⟨_, e0⟩ := (hmem _ S).mp m0
  obtain ⟨_, e1⟩ := (hmem _ S).mp m1
  have := congrArg Fin.val (e0.symm.trans e1)
  simp at this

theorem lines_in {V : Type u} {P : Type v} {L : Type w} [Fintype V] [DecidableEq V] [Finite P]
    [Finite L] [Membership P L] [Configuration.ProjectivePlane P L] {q : ℕ}
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hV : Fintype.card V = q ^ 2 + q + 1) :
    ∃ ln : L → Finset V, (∀ l, (ln l).card = q + 1) ∧
      (∀ l l', l ≠ l' → (ln l ∩ ln l').card = 1) ∧ Nat.card L = Fintype.card V := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  have hP : Fintype.card P = Fintype.card V := by
    rw [Configuration.ProjectivePlane.card_points P L, horder, hV]
  have e : P ≃ V := Fintype.equivOfCardEq hP
  refine ⟨fun l => (Finset.univ.filter fun p => p ∈ l).image e, fun l => ?_, fun l l' hl => ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ e.injective, ← horder,
      ← Configuration.ProjectivePlane.pointCount_eq P l, Configuration.pointCount,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective,
      Finset.card_eq_one]
    obtain ⟨p, hp, hu⟩ := Configuration.HasPoints.existsUnique_point P L l l' hl
    refine ⟨p, ?_⟩
    ext z
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun h => hu z h, fun h => h ▸ hp⟩
  · rw [Nat.card_eq_fintype_card, ← hP, Configuration.ProjectivePlane.card_points_eq_card_lines P L]

theorem uniqueness_and_colors {V : Type u} {P : Type v} {L : Type w} [Fintype V] [DecidableEq V]
    [Finite P] [Finite L] [Membership P L] [Configuration.ProjectivePlane P L] (q : ℕ)
    (hq : 3 ≤ q) (horder : Configuration.ProjectivePlane.order P L = q)
    (hV : Fintype.card V = q ^ 2 + q + 1) :
    (∀ F : Finset (Finset V), (∀ S ∈ F, S.card = q + 1) →
      (∀ S ∈ F, ∀ T ∈ F, (S ∩ T).card ≠ 1) →
        F.card ≤ (q ^ 2 + q - 1).choose (q - 1) ∧
        (F.card = (q ^ 2 + q - 1).choose (q - 1) ↔
          ∃ a b : V, a ≠ b ∧ ∀ S, S ∈ F ↔ S.card = q + 1 ∧ a ∈ S ∧ b ∈ S)) ∧
      ((q ^ 2 + q + 2 : ℕ) : ℕ∞) ≤ (meetOnceGraph V (q + 1)).chromaticNumber := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : 1 ≤ r := by omega
  have := Fintype.ofFinite L
  obtain ⟨ln, hcard, hinter, hL⟩ := lines_in (V := V) horder hV
  rw [Nat.card_eq_fintype_card] at hL
  have hV' : Fintype.card V = r ^ 2 + 5 * r + 7 := by rw [hV]; ring
  have e1 : (r + 2) ^ 2 + (r + 2) - 1 = r ^ 2 + 5 * r + 5 := by
    have : (r + 2) ^ 2 + (r + 2) = r ^ 2 + 5 * r + 5 + 1 := by ring
    omega
  have e2 : r + 2 - 1 = r + 1 := rfl
  have e3 : (r + 2) ^ 2 + (r + 2) + 2 = r ^ 2 + 5 * r + 8 := by ring
  rw [e1, e2, e3]
  refine ⟨fun F hk hF => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := design_extremal hr hV' hcard hinter hL hk hF
    refine ⟨h1, h2, ?_⟩
    rintro ⟨a, b, hab, hS⟩
    have hE : F = (Finset.univ.powersetCard (r + 1 + 2)).filter
        fun S : Finset V => a ∈ S ∧ b ∈ S := by
      ext S
      rw [hS, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨⟨Finset.subset_univ _, h⟩, h'⟩
      · rintro ⟨⟨-, h⟩, h'⟩
        exact ⟨h, h'⟩
    rw [hE, star_card hab, hV']
    rfl
  · rw [SimpleGraph.le_chromaticNumber_iff_coloring]
    intro m C
    exact_mod_cast design_colors hr hV' hcard hinter hL C

end Erdos702.PlaneUniqueness
