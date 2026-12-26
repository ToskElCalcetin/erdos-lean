import Mathlib

namespace Erdos778.CliqueGameLargeCliqueNumber

universe u

open scoped Classical in
noncomputable def boardEdges {V : Type u} [Fintype V] (H : SimpleGraph V) : Finset (Sym2 V) :=
  H.edgeFinset

open scoped Classical in
def FirstWins {V : Type u} [Fintype V] (H : SimpleGraph V) (p q : ℕ)
    (win : Finset (Sym2 V) → Finset (Sym2 V) → Prop) :
    ℕ → Bool → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges H \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins H p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins H p q win fuel true red (blue ∪ S)

def BiasedFirstWins {V : Type u} [Fintype V] (H : SimpleGraph V) (p q : ℕ)
    (win : Finset (Sym2 V) → Finset (Sym2 V) → Prop) : Prop :=
  FirstWins H p q win (boardEdges H).card true ∅ ∅

abbrev graphOf {V : Type u} (s : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 V))

def AliceWinsClique {V : Type u} [Fintype V] (H : SimpleGraph V) : Prop :=
  BiasedFirstWins H 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum

open scoped Classical in
def Gana {V : Type u} [Fintype V] (H : SimpleGraph V)
    (win : Finset (Sym2 V) → Finset (Sym2 V) → Prop) (turno : Bool)
    (red blue : Finset (Sym2 V)) : Prop :=
  FirstWins H 1 1 win (boardEdges H \ (red ∪ blue)).card turno red blue

def Libre {V : Type u} [Fintype V] (H : SimpleGraph V) (red blue : Finset (Sym2 V))
    (e : Sym2 V) : Prop :=
  e ∈ boardEdges H ∧ e ∉ red ∧ e ∉ blue

theorem mem_boardEdges {V : Type u} [Fintype V] {H : SimpleGraph V} {x y : V} :
    s(x, y) ∈ boardEdges H ↔ H.Adj x y := by
  classical
  simp [boardEdges]

open scoped Classical in
theorem libre_iff {V : Type u} [Fintype V] {H : SimpleGraph V} {red blue : Finset (Sym2 V)}
    {e : Sym2 V} : e ∈ boardEdges H \ (red ∪ blue) ↔ Libre H red blue e := by
  simp [Libre]

theorem gana_fin {V : Type u} [Fintype V] {H : SimpleGraph V}
    {win : Finset (Sym2 V) → Finset (Sym2 V) → Prop} {turno : Bool}
    {red blue : Finset (Sym2 V)} (h : ∀ e, ¬ Libre H red blue e) (hw : win red blue) :
    Gana H win turno red blue := by
  classical
  have h0 : (boardEdges H \ (red ∪ blue)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact h e (libre_iff.1 he)
  unfold Gana
  rw [h0, FirstWins]
  exact hw

open scoped Classical in
theorem gana_alice {V : Type u} [Fintype V] {H : SimpleGraph V}
    {win : Finset (Sym2 V) → Finset (Sym2 V) → Prop}
    {red blue : Finset (Sym2 V)} (e : Sym2 V) (he : Libre H red blue e)
    (h : Gana H win false (red ∪ {e}) blue) : Gana H win true red blue := by
  have he' := libre_iff.2 he
  have h1 : boardEdges H \ (red ∪ {e} ∪ blue) = (boardEdges H \ (red ∪ blue)).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have h2 := Finset.card_erase_add_one he'
  unfold Gana at h ⊢
  rw [h1] at h
  rw [← h2, FirstWins]
  have h3 : boardEdges H \ (red ∪ blue) ≠ ∅ := Finset.ne_empty_of_mem he'
  simp only [h3, ite_false, ite_true]
  refine ⟨{e}, Finset.singleton_subset_iff.2 he', ?_, h⟩
  have := Finset.card_pos.2 ⟨e, he'⟩
  rw [Finset.card_singleton]
  omega

open scoped Classical in
theorem gana_bob {V : Type u} [Fintype V] {H : SimpleGraph V}
    {win : Finset (Sym2 V) → Finset (Sym2 V) → Prop}
    {red blue : Finset (Sym2 V)} (hf : ∃ e, Libre H red blue e)
    (h : ∀ e, Libre H red blue e → Gana H win true red (blue ∪ {e})) :
    Gana H win false red blue := by
  obtain ⟨e₀, he₀⟩ := hf
  have he₀' := libre_iff.2 he₀
  have hpos := Finset.card_pos.2 ⟨e₀, he₀'⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
  have hk' : (boardEdges H \ (red ∪ blue)).card = k + 1 := by omega
  have h3 : boardEdges H \ (red ∪ blue) ≠ ∅ := Finset.ne_empty_of_mem he₀'
  unfold Gana
  rw [hk', FirstWins]
  simp only [h3, ite_false, Bool.false_eq_true]
  intro S hS hc
  have hc1 : S.card = 1 := by omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hc1
  have he' := Finset.singleton_subset_iff.1 hS
  have h1 : boardEdges H \ (red ∪ (blue ∪ {e})) = (boardEdges H \ (red ∪ blue)).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have h2 := Finset.card_erase_add_one he'
  have h4 := h e (libre_iff.1 he')
  unfold Gana at h4
  rw [h1] at h4
  have h5 : ((boardEdges H \ (red ∪ blue)).erase e).card = k := by omega
  rwa [h5] at h4

open scoped Classical in
theorem parejas {V : Type u} [Fintype V] {H : SimpleGraph V}
    {win : Finset (Sym2 V) → Finset (Sym2 V) → Prop}
    (M : Sym2 V → Sym2 V → Prop) (hs : ∀ a b, M a b → M b a)
    (hu : ∀ a b c, M a b → M a c → b = c) (hi : ∀ a, ¬ M a a)
    (R₀ : Finset (Sym2 V)) (f : Sym2 V)
    (hwin : ∀ red blue, (∀ e, e ∈ boardEdges H ↔ e ∈ red ∨ e ∈ blue) →
      (∀ e, e ∈ red → e ∉ blue) → R₀ ⊆ red →
      (∀ a b, M a b → a ∈ boardEdges H → b ∈ boardEdges H → a ≠ f → b ≠ f →
        a ∈ red ∨ b ∈ red) → win red blue) :
    ∀ (n : ℕ) (red blue : Finset (Sym2 V)), (boardEdges H \ (red ∪ blue)).card = n →
      red ⊆ boardEdges H → blue ⊆ boardEdges H → (∀ e, e ∈ red → e ∉ blue) → R₀ ⊆ red →
      (∀ a b, M a b → a ∈ boardEdges H → b ∈ boardEdges H → a ≠ f → b ≠ f →
        a ∈ red ∨ b ∈ red ∨ (a ∉ blue ∧ b ∉ blue)) →
      Gana H win false red blue := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro red blue hn hr hb hd h0 hinv
    by_cases hf : ∃ e, Libre H red blue e
    · refine gana_bob hf ?_
      intro e he
      by_cases hf' : ∃ d, Libre H red (blue ∪ {e}) d
      · have hd' : ∃ d, Libre H red (blue ∪ {e}) d ∧
            ∀ b, M e b → Libre H red blue b → b = d := by
          by_cases hm : ∃ b, M e b ∧ Libre H red blue b
          · obtain ⟨b, hb1, hb2⟩ := hm
            refine ⟨b, ⟨hb2.1, hb2.2.1, ?_⟩, fun c hc _ => hu e c b hc hb1⟩
            simp only [Finset.mem_union, Finset.mem_singleton, not_or]
            refine ⟨hb2.2.2, ?_⟩
            rintro rfl
            exact hi _ hb1
          · obtain ⟨d, hd1⟩ := hf'
            exact ⟨d, hd1, fun b h1 h2 => (hm ⟨b, h1, h2⟩).elim⟩
        obtain ⟨d, hd1, hd2⟩ := hd'
        have hd3 : d ∉ blue ∧ d ≠ e := by
          have := hd1.2.2
          simpa only [Finset.mem_union, Finset.mem_singleton, not_or] using this
        refine gana_alice d hd1 ?_
        refine ih _ ?_ (red ∪ {d}) (blue ∪ {e}) rfl ?_ ?_ ?_ ?_ ?_
        · rw [← hn]
          apply Finset.card_lt_card
          refine ⟨?_, ?_⟩
          · intro x
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            tauto
          · intro hsub
            have := hsub (libre_iff.2 he)
            simp at this
        · intro x hx
          rcases Finset.mem_union.1 hx with h | h
          · exact hr h
          · rw [Finset.mem_singleton.1 h]
            exact hd1.1
        · intro x hx
          rcases Finset.mem_union.1 hx with h | h
          · exact hb h
          · rw [Finset.mem_singleton.1 h]
            exact he.1
        · intro x hx hx'
          rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_union.1 hx' with h' | h'
          · exact hd x h h'
          · rw [Finset.mem_singleton.1 h'] at h
            exact he.2.1 h
          · rw [Finset.mem_singleton.1 h] at h'
            exact hd3.1 h'
          · exact hd3.2 ((Finset.mem_singleton.1 h).symm.trans (Finset.mem_singleton.1 h'))
        · exact h0.trans Finset.subset_union_left
        · intro a b hab ha hb' haf hbf
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          rcases hinv a b hab ha hb' haf hbf with h | h | ⟨h1, h2⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
          · by_cases hae : a = e
            · subst hae
              by_cases hbr : b ∈ red
              · exact Or.inr (Or.inl (Or.inl hbr))
              · exact Or.inr (Or.inl (Or.inr (hd2 b hab ⟨hb', hbr, h2⟩)))
            · by_cases hbe : b = e
              · subst hbe
                by_cases har : a ∈ red
                · exact Or.inl (Or.inl har)
                · exact Or.inl (Or.inr (hd2 a (hs _ _ hab) ⟨ha, har, h1⟩))
              · exact Or.inr (Or.inr ⟨⟨h1, hae⟩, h2, hbe⟩)
      · refine gana_fin (fun d hd1 => hf' ⟨d, hd1⟩) ?_
        have hall : ∀ x ∈ boardEdges H, x ∉ red → x ∉ blue → x = e := by
          intro x hx h1 h2
          by_contra h3
          refine hf' ⟨x, hx, h1, ?_⟩
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨h2, h3⟩
        refine hwin _ _ ?_ ?_ h0 ?_
        · intro x
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases h1 : x ∈ red
            · exact Or.inl h1
            · by_cases h2 : x ∈ blue
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (hall x hx h1 h2))
          · rintro (h | h | h)
            · exact hr h
            · exact hb h
            · rw [h]
              exact he.1
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          refine ⟨hd x hx, ?_⟩
          rintro rfl
          exact he.2.1 hx
        · intro a b hab ha hb' haf hbf
          rcases hinv a b hab ha hb' haf hbf with h | h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr h
          · by_cases har : a ∈ red
            · exact Or.inl har
            · by_cases hbr : b ∈ red
              · exact Or.inr hbr
              · exfalso
                have e1 := hall a ha har h1
                have e2 := hall b hb' hbr h2
                rw [e1, e2] at hab
                exact hi _ hab
    · have hall : ∀ x ∈ boardEdges H, x ∉ red → x ∈ blue := by
        intro x hx h1
        by_contra h2
        exact hf ⟨x, hx, h1, h2⟩
      refine gana_fin (fun e he => hf ⟨e, he⟩) (hwin _ _ ?_ hd h0 ?_)
      · intro x
        constructor
        · intro hx
          by_cases h1 : x ∈ red
          · exact Or.inl h1
          · exact Or.inr (hall x hx h1)
        · rintro (h | h)
          · exact hr h
          · exact hb h
      · intro a b hab ha hb' haf hbf
        rcases hinv a b hab ha hb' haf hbf with h | h | ⟨h1, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · by_contra h3
          exact h1 (hall a ha (fun h => h3 (Or.inl h)))

open scoped Classical in
theorem apertura {V : Type u} [Fintype V] {H : SimpleGraph V}
    {win : Finset (Sym2 V) → Finset (Sym2 V) → Prop} {a b c : V}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c)
    (hP : ∀ p q r, (p = a ∧ q = b ∧ r = c) ∨ (p = b ∧ q = a ∧ r = c) →
      ∃ M : Sym2 V → Sym2 V → Prop, (∀ x y, M x y → M y x) ∧
        (∀ x y z, M x y → M x z → y = z) ∧ (∀ x, ¬ M x x) ∧
        ∀ (f : Sym2 V) (red blue : Finset (Sym2 V)), f ∈ boardEdges H →
          (∀ e, e ∈ boardEdges H ↔ e ∈ red ∨ e ∈ blue) → (∀ e, e ∈ red → e ∉ blue) →
          s(p, q) ∈ red → s(p, r) ∈ red →
          (∀ x y, M x y → x ∈ boardEdges H → y ∈ boardEdges H → x ≠ f → y ≠ f →
            x ∈ red ∨ y ∈ red) → win red blue) :
    BiasedFirstWins H 1 1 win := by
  have start : BiasedFirstWins H 1 1 win = Gana H win true ∅ ∅ := by
    unfold BiasedFirstWins Gana
    congr 2
    ext x
    simp
  rw [start]
  have ne1 : a ≠ b := hab.ne
  have ne2 : a ≠ c := hac.ne
  have ne3 : b ≠ c := hbc.ne
  have fin : ∀ p q r, (p = a ∧ q = b ∧ r = c) ∨ (p = b ∧ q = a ∧ r = c) → ∀ f,
      f ∈ boardEdges H → f ≠ s(p, q) → f ≠ s(p, r) → H.Adj p q → H.Adj p r →
      Gana H win false ({s(p, q)} ∪ {s(p, r)}) {f} := by
    intro p q r hpqr f hf h1 h2 h3 h4
    obtain ⟨M, m1, m2, m3, m4⟩ := hP p q r hpqr
    refine parejas M m1 m2 m3 ({s(p, q)} ∪ {s(p, r)}) f ?_ _ _ _ rfl ?_ ?_ ?_ subset_rfl ?_
    · intro red blue g1 g2 g3 g4
      exact m4 f red blue hf g1 g2 (g3 (by simp)) (g3 (by simp)) g4
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_boardEdges.2 h3
      · exact mem_boardEdges.2 h4
    · intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact hf
    · intro x hx hx'
      rw [Finset.mem_singleton.1 hx'] at hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      exact hx.elim h1 h2
    · intro x y _ _ _ hx hy
      exact Or.inr (Or.inr ⟨by simpa using hx, by simpa using hy⟩)
  refine gana_alice s(a, b) ⟨mem_boardEdges.2 hab, by simp, by simp⟩ ?_
  refine gana_bob ⟨s(a, c), mem_boardEdges.2 hac, ?_, by simp⟩ ?_
  · simp [ne1, ne2.symm, ne3.symm]
  · intro f hf
    have hf1 : f ≠ s(a, b) := by
      have := hf.2.1
      simpa using this
    by_cases hfc : f = s(a, c)
    · subst hfc
      refine gana_alice s(b, c) ⟨mem_boardEdges.2 hbc, ?_, ?_⟩ ?_
      · simp [ne1.symm, ne2.symm, ne3.symm]
      · simp [ne3, ne1.symm, ne2.symm]
      · have := fin b a c (Or.inr ⟨rfl, rfl, rfl⟩) s(a, c) (mem_boardEdges.2 hac)
          (by simp [ne1, ne2.symm, ne3.symm])
          (by simp [ne2, ne1, ne3.symm]) hab.symm hbc
        convert this using 2
        · simp [Sym2.eq_swap]
        · simp
    · refine gana_alice s(a, c) ⟨mem_boardEdges.2 hac, ?_, ?_⟩ ?_
      · simp [ne1, ne2.symm, ne3.symm]
      · simpa using fun h => hfc h.symm
      · have := fin a b c (Or.inl ⟨rfl, rfl, rfl⟩) f hf.1 hf1 hfc hab hac
        convert this using 2
        · simp
        · simp

theorem eleccion (n : ℕ) : ∀ (I : Type) [Fintype I],
    ∃ (V : Type) (_ : Fintype V) (φ : V → ℕ) (τ : V → V) (σ : V → V → V),
      (∀ x, φ (τ x) = φ x) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      (∀ x y, φ (σ x y) = φ y) ∧ (∀ x y, σ x (σ x y) = y) ∧
      ∀ (P : V → Prop) (R : V → V → Prop),
        (∀ x, P x ∨ P (τ x)) →
        (∀ x y, φ y < φ x → σ x y ≠ y → R x y ∨ R x (σ x y)) →
        ∃ v : ℕ → I → V, (∀ i < n, Function.Injective (v i)) ∧
          (∀ i < n, ∀ a, P (v i a)) ∧ (∀ i < n, ∀ a, φ (v i a) = i) ∧
          ∀ i < n, ∀ j < i, ∀ a b, R (v i a) (v j b) := by
  classical
  induction n with
  | zero =>
    intro I _
    refine ⟨Bool, inferInstance, fun _ => 0, fun b => !b, fun _ y => y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro P R _ _
      exact ⟨fun _ _ => true, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro I _
    obtain ⟨V, _, φ, τ, σ, h1, h2, h3, h4, h5, h6⟩ := ih (I × Bool)
    let T := Fin n × I × Bool
    let e : T → T := fun t => (t.1, t.2.1, !t.2.2)
    have he : ∀ t, e (e t) = t := by
      intro t
      simp [e]
    let K := {f : T → V // Function.Injective f ∧ ∀ t, φ (f t) = t.1}
    let G := Fin n × I → Bool
    let L := Fin (Fintype.card G * Fintype.card I)
    let s : K → V → V := fun f => Function.extend f.1 (f.1 ∘ e) id
    have s1 : ∀ (f : K) t, s f (f.1 t) = f.1 (e t) := by
      intro f t
      exact f.2.1.extend_apply _ _ _
    have s2 : ∀ (f : K) y, (¬ ∃ t, f.1 t = y) → s f y = y := by
      intro f y hy
      exact Function.extend_apply' _ _ _ hy
    let φ' : V ⊕ (K × L × Bool) → ℕ := Sum.elim φ (fun _ => n)
    let τ' : V ⊕ (K × L × Bool) → V ⊕ (K × L × Bool) :=
      Sum.elim (fun x => Sum.inl (τ x)) (fun x => Sum.inr (x.1, x.2.1, !x.2.2))
    let σ' : V ⊕ (K × L × Bool) → V ⊕ (K × L × Bool) → V ⊕ (K × L × Bool) :=
      fun x y => Sum.elim (fun y => Sum.inl (Sum.elim (fun x => σ x y) (fun x => s x.1 y) x))
        Sum.inr y
    refine ⟨V ⊕ (K × L × Bool), inferInstance, φ', τ', σ', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | x)
      · exact h1 x
      · rfl
    · rintro (x | x)
      · simp [τ', h2]
      · simp [τ']
    · rintro (x | ⟨f, l, b⟩)
      · simp [τ', h3]
      · simp [τ']
    · rintro (x | x) (y | y)
      · exact h4 x y
      · rfl
      · change φ (s x.1 y) = φ y
        by_cases hy : ∃ t, x.1.1 t = y
        · obtain ⟨t, rfl⟩ := hy
          rw [s1, x.1.2.2, x.1.2.2]
        · rw [s2 _ _ hy]
      · rfl
    · rintro (x | x) (y | y)
      · simp [σ', h5]
      · rfl
      · change Sum.inl (s x.1 (s x.1 y)) = Sum.inl y
        congr 1
        by_cases hy : ∃ t, x.1.1 t = y
        · obtain ⟨t, rfl⟩ := hy
          rw [s1, s1, he]
        · rw [s2 _ _ hy, s2 _ _ hy]
      · rfl
    · intro P R hP hR
      obtain ⟨v, v1, v2, v3, v4⟩ := h6 (fun x => P (Sum.inl x))
        (fun x y => R (Sum.inl x) (Sum.inl y)) (fun x => hP (Sum.inl x)) (by
          intro x y hxy hne
          exact hR (Sum.inl x) (Sum.inl y) hxy (fun h => hne (Sum.inl_injective h)))
      let f : K := ⟨fun t => v t.1 t.2, by
        rintro ⟨i, a⟩ ⟨j, b⟩ hab
        have hij : i = j := by
          have := congrArg φ hab
          simp only at this
          rw [v3 _ i.2, v3 _ j.2] at this
          exact Fin.ext this
        subst hij
        exact congrArg (Prod.mk i) (v1 _ i.2 hab), fun t => v3 _ t.1.2 _⟩
      have c1 : ∀ l : L, ∃ b, P (Sum.inr (f, l, b)) := by
        intro l
        rcases hP (Sum.inr (f, l, false)) with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      choose b hb using c1
      have c2 : ∀ (l : L) (p : Fin n × I), ∃ d : Bool,
          R (Sum.inr (f, l, b l)) (Sum.inl (v p.1 (p.2, d))) := by
        intro l p
        have key := hR (Sum.inr (f, l, b l)) (Sum.inl (f.1 (p.1, p.2, false))) (by
          change φ (f.1 _) < n
          rw [f.2.2]
          exact p.1.2) (by
          change Sum.inl (s f (f.1 _)) ≠ _
          rw [s1]
          intro h
          have := f.2.1 (Sum.inl_injective h)
          have h9 : true = false := (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2
          cases h9)
        rcases key with h | h
        · exact ⟨false, h⟩
        · refine ⟨true, ?_⟩
          change R _ (Sum.inl (s f (f.1 _))) at h
          rw [s1] at h
          exact h
      choose g hg using c2
      obtain ⟨g₀, hg₀⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := Fintype.card I)
        (g : L → G) (by rw [Fintype.card_fin])
      have c3 : Nonempty (I ↪ {l : L // g l = g₀}) := by
        apply Function.Embedding.nonempty_of_card_le
        rw [Fintype.card_subtype]
        exact hg₀
      obtain ⟨m⟩ := c3
      refine ⟨fun i a => if h : i < n then Sum.inl (v i (a, g₀ (⟨i, h⟩, a)))
        else Sum.inr (f, (m a).1, b (m a).1), ?_, ?_, ?_, ?_⟩
      · intro i hi a a' haa
        by_cases h : i < n
        · simp only [h, dite_eq_left] at haa
          have := v1 i h (Sum.inl_injective haa)
          exact (Prod.ext_iff.1 this).1
        · simp only [h, dite_eq_right, not_false_eq_true] at haa
          have := Sum.inr_injective haa
          have h2 := (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).1
          exact m.injective (Subtype.ext h2)
      · intro i hi a
        by_cases h : i < n
        · simp only [h, dite_eq_left]
          exact v2 i h _
        · simp only [h, dite_eq_right, not_false_eq_true]
          exact hb _
      · intro i hi a
        by_cases h : i < n
        · simp only [h, dite_eq_left]
          exact v3 i h _
        · simp only [h, dite_eq_right, not_false_eq_true]
          change n = i
          omega
      · intro i hi j hj a c
        have hjn : j < n := by omega
        by_cases h : i < n
        · simp only [h, hjn, dite_eq_left]
          exact v4 i h j hj _ _
        · simp only [h, hjn, dite_eq_left, dite_eq_right, not_false_eq_true]
          have := hg (m a).1 (⟨j, hjn⟩, c)
          rw [(m a).2] at this
          exact this

theorem card_le_of_map {α β : Type} {F : SimpleGraph β} {k : ℕ}
    (hF : F.CliqueFree (k + 1)) (t : Finset α) (g : α → β)
    (h : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → F.Adj (g x) (g y)) : t.card ≤ k := by
  classical
  by_contra hk
  have hinj : Set.InjOn g t := by
    intro x hx y hy hxy
    by_contra hne
    have := h x hx y hy hne
    rw [hxy] at this
    exact F.irrefl this
  refine hF.mono (by omega : k + 1 ≤ t.card) (t.image g) ⟨?_, Finset.card_image_of_injOn hinj⟩
  intro a ha b hb hab
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact h x hx y hy (fun e => hab (by rw [e]))

def paso {V : Type} (F : SimpleGraph V) (k : ℕ) :
    SimpleGraph (Unit ⊕ (Fin k ⊕ (Fin k × V))) where
  Adj x y := match x, y with
    | Sum.inl _, Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inl _ => True
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => i ≠ j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr p) => p.1 = i
    | Sum.inr (Sum.inr p), Sum.inr (Sum.inl i) => p.1 = i
    | Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) => p.1 = q.1 ∧ F.Adj p.2 q.2
    | _, _ => False
  symm := ⟨by
    rintro (x | x | x) (y | y | y) h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | x | x) h
    · exact h
    · exact h rfl
    · exact F.irrefl h.2⟩

theorem paso_cliqueFree {V : Type} {F : SimpleGraph V} {s : ℕ} (hF : F.CliqueFree (s + 1)) :
    (paso F (s + 1)).CliqueFree (s + 2) := by
  classical
  intro t ht
  have hc : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (paso F (s + 1)).Adj x y :=
    fun x hx y hy hne => ht.isClique hx hy hne
  have hcard := ht.card_eq
  have hsum := t.card_toLeft_add_card_toRight
  have hsum2 := t.toRight.card_toLeft_add_card_toRight
  have hU : t.toLeft.card ≤ 1 := by
    have := Finset.card_le_univ t.toLeft
    simpa using this
  have hK : t.toRight.toLeft.card ≤ s + 1 := by
    have := Finset.card_le_univ t.toRight.toLeft
    simpa using this
  by_cases hcop : ∃ p, Sum.inr (Sum.inr p) ∈ t
  · obtain ⟨p, hp⟩ := hcop
    have h1 : t.toRight.toRight.card ≤ s := by
      refine card_le_of_map hF _ Prod.snd ?_
      intro x hx y hy hne
      have := hc (Sum.inr (Sum.inr x)) (by simpa using hx) (Sum.inr (Sum.inr y))
        (by simpa using hy) (by simpa using hne)
      exact this.2
    have h2 : t.toRight.toLeft.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      have e1 : p.1 = i := hc (Sum.inr (Sum.inr p)) hp (Sum.inr (Sum.inl i))
        (by simpa using hi) (by simp)
      have e2 : p.1 = j := hc (Sum.inr (Sum.inr p)) hp (Sum.inr (Sum.inl j))
        (by simpa using hj) (by simp)
      exact e1.symm.trans e2
    have h3 : t.toLeft.card = 0 ∨ t.toRight.toLeft.card = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.1)
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.2)
      exact hc (Sum.inl z) (by simpa using hz) (Sum.inr (Sum.inl i)) (by simpa using hi)
        (by simp)
    omega
  · have h1 : t.toRight.toRight.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact hcop ⟨p, by simpa using hp⟩
    have h3 : t.toLeft.card = 0 ∨ t.toRight.toLeft.card = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.1)
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.2)
      exact hc (Sum.inl z) (by simpa using hz) (Sum.inr (Sum.inl i)) (by simpa using hi)
        (by simp)
    omega

theorem paso_color {V : Type} {F : SimpleGraph V} {s : ℕ}
    (hF : ∀ c : V → Prop, ∃ T : Finset V, F.IsNClique s T ∧
      ((∀ x ∈ T, c x) ∨ ∀ x ∈ T, ¬ c x))
    (c : Unit ⊕ (Fin (s + 1) ⊕ (Fin (s + 1) × V)) → Prop) :
    ∃ T, (paso F (s + 1)).IsNClique (s + 1) T ∧ ((∀ x ∈ T, c x) ∨ ∀ x ∈ T, ¬ c x) := by
  classical
  let z : Unit ⊕ (Fin (s + 1) ⊕ (Fin (s + 1) × V)) := Sum.inl ()
  let k : Fin (s + 1) → Unit ⊕ (Fin (s + 1) ⊕ (Fin (s + 1) × V)) := fun j => Sum.inr (Sum.inl j)
  have agrega : ∀ (j : Fin (s + 1)) (y : Unit ⊕ (Fin (s + 1) ⊕ (Fin (s + 1) × V)))
      (_ : ∀ v, (paso F (s + 1)).Adj y (Sum.inr (Sum.inr (j, v)))) (T : Finset V)
      (_ : F.IsNClique s T),
      (paso F (s + 1)).IsNClique (s + 1)
        (insert y (T.image fun v => Sum.inr (Sum.inr (j, v)))) := by
    intro j y hy T hT
    refine SimpleGraph.IsNClique.insert ⟨?_, ?_⟩ ?_
    · intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨v, hv, rfl⟩ := ha
      obtain ⟨v', hv', rfl⟩ := hb
      exact ⟨rfl, hT.isClique hv hv' (fun e => hab (by rw [e]))⟩
    · rw [Finset.card_image_of_injective, hT.card_eq]
      intro v v' h
      simpa using h
    · intro b hb
      simp only [Finset.mem_image] at hb
      obtain ⟨v, _, rfl⟩ := hb
      exact hy v
  by_cases hall : ∀ j, c (k j) ↔ c z
  · refine ⟨Finset.univ.image k, ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      intro e
      exact hab (by rw [e])
    · rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        simpa [k] using h
    · by_cases hz : c z
      · left
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact (hall j).2 hz
      · right
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact fun h => hz ((hall j).1 h)
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    obtain ⟨T, hT, hmono⟩ := hF (fun v => c (Sum.inr (Sum.inr (j, v))))
    have az := agrega j z (fun _ => trivial) T hT
    have aj := agrega j (k j) (fun _ => rfl) T hT
    have cierra : ∀ (y : Unit ⊕ (Fin (s + 1) ⊕ (Fin (s + 1) × V))) (Q : _ → Prop), Q y →
        (∀ v ∈ T, Q (Sum.inr (Sum.inr (j, v)))) →
        ∀ x ∈ insert y (T.image fun v => Sum.inr (Sum.inr (j, v))), Q x := by
      intro y Q h1 h2 x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h1
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact h2 v hv
    by_cases hz : c z
    · have hj' : ¬ c (k j) := by tauto
      rcases hmono with h | h
      · exact ⟨_, az, Or.inl (cierra z c hz h)⟩
      · exact ⟨_, aj, Or.inr (cierra (k j) (fun x => ¬ c x) hj' h)⟩
    · have hj' : c (k j) := by tauto
      rcases hmono with h | h
      · exact ⟨_, aj, Or.inl (cierra (k j) c hj' h)⟩
      · exact ⟨_, az, Or.inr (cierra z (fun x => ¬ c x) hz h)⟩

theorem folkman (s : ℕ) : ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
    F.CliqueFree (s + 1) ∧ ∀ c : V → Prop, ∃ T : Finset V, F.IsNClique s T ∧
      ((∀ x ∈ T, c x) ∨ ∀ x ∈ T, ¬ c x) := by
  induction s with
  | zero =>
    refine ⟨Empty, inferInstance, ⊥, ?_, fun c => ⟨∅, by simp, by simp⟩⟩
    intro t ht
    have := ht.card_eq
    rw [Finset.eq_empty_of_isEmpty t] at this
    simp at this
  | succ s ih =>
    obtain ⟨V, _, F, h1, h2⟩ := ih
    exact ⟨_, inferInstance, paso F (s + 1), paso_cliqueFree h1, paso_color h2⟩

theorem folkman_nat (w : ℕ) (hw : 1 ≤ w) : ∃ (n : ℕ) (F : SimpleGraph ℕ),
    F.CliqueFree (w + 1) ∧ ∀ c : ℕ → Prop, ∃ T : Finset ℕ, (∀ i ∈ T, i < n) ∧
      F.IsNClique w T ∧ ((∀ x ∈ T, c x) ∨ ∀ x ∈ T, ¬ c x) := by
  classical
  obtain ⟨V, _, F, h1, h2⟩ := folkman w
  let g : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  have hg : ∀ v, g v < Fintype.card V := fun v => ((Fintype.equivFin V) v).2
  have hne : Nonempty V := by
    obtain ⟨T, hT, _⟩ := h2 (fun _ => True)
    have : 0 < T.card := by
      rw [hT.card_eq]
      omega
    exact ⟨(Finset.card_pos.1 this).choose⟩
  refine ⟨Fintype.card V, F.map g, SimpleGraph.cliqueFree_map_iff.2 h1, ?_⟩
  intro c
  obtain ⟨T, hT, hc⟩ := h2 (fun v => c (g v))
  refine ⟨T.map g, ?_, hT.map, ?_⟩
  · intro i hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hi
    exact hg v
  · rcases hc with h | h
    · left
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hi
      exact h v hv
    · right
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hi
      exact h v hv

def afuera {V U : Type} (F : SimpleGraph ℕ) (φ : V → ℕ) (G : SimpleGraph U) :
    SimpleGraph ((Bool × V) ⊕ U) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inl q => p.1 = q.1 ∧ F.Adj (φ p.2) (φ q.2)
    | Sum.inr u, Sum.inr v => G.Adj u v
    | _, _ => False
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := G) h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact F.irrefl h.2
    · exact G.irrefl h⟩

def tablero {A : Type} (B : SimpleGraph A) : SimpleGraph (Fin 3 ⊕ A) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr x, Sum.inr y => B.Adj x y
    | _, _ => True
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := B) h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h rfl
    · exact B.irrefl h⟩

theorem afuera_cliqueFree {V U : Type} {F : SimpleGraph ℕ} {φ : V → ℕ} {G : SimpleGraph U}
    {w : ℕ} (hF : F.CliqueFree (w + 1)) (hG : G.CliqueFree (w + 1)) :
    (afuera F φ G).CliqueFree (w + 1) := by
  classical
  intro t ht
  have hc : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (afuera F φ G).Adj x y :=
    fun x hx y hy hne => ht.isClique hx hy hne
  have h1 : t.toLeft.card ≤ w := by
    refine card_le_of_map hF _ (fun p => φ p.2) ?_
    intro x hx y hy hne
    have := hc (Sum.inl x) (by simpa using hx) (Sum.inl y) (by simpa using hy)
      (by simpa using hne)
    exact this.2
  have h2 : t.toRight.card ≤ w := by
    refine card_le_of_map hG _ id ?_
    intro x hx y hy hne
    exact hc (Sum.inr x) (by simpa using hx) (Sum.inr y) (by simpa using hy)
      (by simpa using hne)
  have h3 : t.toLeft.card = 0 ∨ t.toRight.card = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.1)
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.2)
    exact hc (Sum.inl x) (by simpa using hx) (Sum.inr y) (by simpa using hy) (by simp)
  have h4 := t.card_toLeft_add_card_toRight
  have h5 := ht.card_eq
  omega

theorem tablero_toRight {A : Type} {B : SimpleGraph A} {w : ℕ} (hB : B.CliqueFree (w + 1))
    {K : Finset (Fin 3 ⊕ A)} (hK : (tablero B).IsClique K) : K.toRight.card ≤ w := by
  refine card_le_of_map hB _ id ?_
  intro x hx y hy hne
  have hx' : Sum.inr x ∈ K := by simpa using hx
  have hy' : Sum.inr y ∈ K := by simpa using hy
  exact hK hx' hy' (by simpa using hne)

theorem tablero_cliqueNum {V U : Type} [Fintype V] [Fintype U] {F : SimpleGraph ℕ}
    {φ : V → ℕ} {G : SimpleGraph U} (hF : F.CliqueFree (G.cliqueNum + 1)) :
    (tablero (afuera F φ G)).cliqueNum = G.cliqueNum + 3 := by
  classical
  have hG : G.CliqueFree (G.cliqueNum + 1) := by
    intro t ht
    have := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at this
    omega
  apply le_antisymm
  · obtain ⟨K, hK⟩ := (tablero (afuera F φ G)).exists_isNClique_cliqueNum
    have h1 := tablero_toRight (afuera_cliqueFree (φ := φ) hF hG) hK.isClique
    have h2 := K.card_toLeft_add_card_toRight
    have h3 : K.toLeft.card ≤ 3 := by
      have := Finset.card_le_univ K.toLeft
      simpa using this
    have h4 := hK.card_eq
    omega
  · obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
    let K : Finset (Fin 3 ⊕ ((Bool × V) ⊕ U)) :=
      (Finset.univ : Finset (Fin 3)).disjSum (T.map Function.Embedding.inr)
    have hK : (tablero (afuera F φ G)).IsClique K := by
      rintro (x | x | x) hx (y | y | y) hy hne
      · exact fun e => hne (by rw [e])
      · trivial
      · trivial
      · trivial
      · simp [K] at hx
      · simp [K] at hx
      · trivial
      · simp [K] at hy
      · refine hT.isClique ?_ ?_ (fun e => hne (by rw [e]))
        · simpa [K] using hx
        · simpa [K] using hy
    have h1 := hK.card_le_cliqueNum
    have h2 : K.card = 3 + G.cliqueNum := by
      rw [Finset.card_disjSum, Finset.card_map, hT.card_eq]
      simp
    omega

def Mate {V U : Type} (φ : V → ℕ) (τ : V → V) (σ : V → V → V) (p q r : Fin 3)
    (a b : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))) : Prop :=
  (∃ x, a = s(Sum.inl q, Sum.inr x) ∧ b = s(Sum.inl r, Sum.inr x)) ∨
  (∃ x, a = s(Sum.inl r, Sum.inr x) ∧ b = s(Sum.inl q, Sum.inr x)) ∨
  (∃ c x, a = s(Sum.inl p, Sum.inr (Sum.inl (c, x))) ∧
    b = s(Sum.inl p, Sum.inr (Sum.inl (c, τ x)))) ∨
  (∃ c x y, φ y < φ x ∧ σ x y ≠ y ∧
    a = s(Sum.inr (Sum.inl (c, x)), Sum.inr (Sum.inl (c, y))) ∧
    b = s(Sum.inr (Sum.inl (c, x)), Sum.inr (Sum.inl (c, σ x y))))

theorem mate_symm {V U : Type} {φ : V → ℕ} {τ : V → V} {σ : V → V → V} {p q r : Fin 3}
    (hτ : ∀ x, τ (τ x) = x) (hφ : ∀ x y, φ (σ x y) = φ y) (hσ : ∀ x y, σ x (σ x y) = y)
    (a b : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))) (h : Mate φ τ σ p q r a b) :
    Mate φ τ σ p q r b a := by
  rcases h with ⟨x, ha, hb⟩ | ⟨x, ha, hb⟩ | ⟨c, x, ha, hb⟩ | ⟨c, x, y, h1, h2, ha, hb⟩
  · exact Or.inr (Or.inl ⟨x, hb, ha⟩)
  · exact Or.inl ⟨x, hb, ha⟩
  · exact Or.inr (Or.inr (Or.inl ⟨c, τ x, hb, by rw [hτ, ha]⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨c, x, σ x y, ?_, ?_, hb, ?_⟩))
    · rw [hφ]
      exact h1
    · rw [hσ]
      exact h2.symm
    · rw [hσ, ha]

theorem mate_irrefl {V U : Type} {φ : V → ℕ} {τ : V → V} {σ : V → V → V} {p q r : Fin 3}
    (hqr : q ≠ r) (hτ : ∀ x, τ x ≠ x)
    (a : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))) : ¬ Mate φ τ σ p q r a a := by
  rintro (⟨x, rfl, h⟩ | ⟨x, rfl, h⟩ | ⟨c, x, rfl, h⟩ | ⟨c, x, y, h1, h2, rfl, h⟩)
  · simp [hqr] at h
  · simp [hqr.symm] at h
  · simp [(hτ x).symm] at h
  · simp only [Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h2 h.symm
    · rw [h] at h1
      exact lt_irrefl _ h1

theorem mate_unique {V U : Type} {φ : V → ℕ} {τ : V → V} {σ : V → V → V} {p q r : Fin 3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (a b c : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))) (h : Mate φ τ σ p q r a b)
    (h' : Mate φ τ σ p q r a c) : b = c := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨d, x, rfl, rfl⟩ | ⟨d, x, y, h1, h2, rfl, rfl⟩ <;>
  rcases h' with ⟨x', h, rfl⟩ | ⟨x', h, rfl⟩ | ⟨d', x', h, rfl⟩ | ⟨d', x', y', h1', h2', h, rfl⟩
  · simp at h
    rw [h]
  · simp [hqr] at h
  · simp [hpq.symm] at h
  · simp at h
  · simp [hqr.symm] at h
  · simp at h
    rw [h]
  · simp [hpr.symm] at h
  · simp at h
  · simp [hpq] at h
  · simp [hpr] at h
  · simp at h
    rw [h.1, h.2]
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp only [Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, _, rfl⟩ | ⟨⟨rfl, rfl⟩, _, rfl⟩
    · rfl
    · omega

theorem azul_le {V U : Type} [Fintype V] [Fintype U] {B : SimpleGraph ((Bool × V) ⊕ U)}
    {φ : V → ℕ} {τ : V → V} {σ : V → V → V} {p q r : Fin 3} {w : ℕ} (hw : 2 ≤ w)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hB : B.CliqueFree (w + 1))
    {f : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))}
    {red blue : Finset (Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U)))}
    (hall : ∀ e, e ∈ boardEdges (tablero B) ↔ e ∈ red ∨ e ∈ blue)
    (hdis : ∀ e, e ∈ red → e ∉ blue) (h1 : s(Sum.inl p, Sum.inl q) ∈ red)
    (h2 : s(Sum.inl p, Sum.inl r) ∈ red)
    (hM : ∀ x y, Mate φ τ σ p q r x y → x ∈ boardEdges (tablero B) →
      y ∈ boardEdges (tablero B) → x ≠ f → y ≠ f → x ∈ red ∨ y ∈ red) :
    (graphOf blue).cliqueNum ≤ w + 1 := by
  classical
  obtain ⟨K, hK⟩ := (graphOf blue).exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  have hb : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s(x, y) ∈ blue := by
    intro x hx y hy hne
    have := hK.isClique hx hy hne
    rw [SimpleGraph.fromEdgeSet_adj] at this
    exact this.1
  have hH : (tablero B).IsClique K := by
    intro x hx y hy hne
    exact mem_boardEdges.1 ((hall _).2 (Or.inr (hb x hx y hy hne)))
  have hR := tablero_toRight hB hH
  have hs := K.card_toLeft_add_card_toRight
  by_cases hL : K.toLeft.card ≤ 1
  · omega
  · have hp : Sum.inl p ∉ K := by
      intro hp
      have : 1 < K.toLeft.card := by omega
      obtain ⟨i, hi, hne⟩ := Finset.exists_mem_ne this p
      have hi' : Sum.inl i ∈ K := by simpa using hi
      have h3 := hb (Sum.inl p) hp (Sum.inl i) hi' (by simpa using hne.symm)
      have h4 : i = q ∨ i = r := by omega
      rcases h4 with rfl | rfl
      · exact hdis _ h1 h3
      · exact hdis _ h2 h3
    have hsub : K.toLeft ⊆ {q, r} := by
      intro i hi
      have hi' : Sum.inl i ∈ K := by simpa using hi
      have hip : i ≠ p := by
        rintro rfl
        exact hp hi'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hc2 : ({q, r} : Finset (Fin 3)).card = 2 := Finset.card_pair hqr
    have heq : K.toLeft = {q, r} := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hq : Sum.inl q ∈ K := by
      have : q ∈ K.toLeft := by
        rw [heq]
        simp
      simpa using this
    have hr : Sum.inl r ∈ K := by
      have : r ∈ K.toLeft := by
        rw [heq]
        simp
      simpa using this
    have hx : ∀ x ∈ K.toRight, f = s(Sum.inl q, Sum.inr x) ∨ f = s(Sum.inl r, Sum.inr x) := by
      intro x hx
      have hx' : Sum.inr x ∈ K := by simpa using hx
      have b1 := hb _ hq _ hx' (by simp)
      have b2 := hb _ hr _ hx' (by simp)
      by_contra hne
      push Not at hne
      rcases hM _ _ (Or.inl ⟨x, rfl, rfl⟩) ((hall _).2 (Or.inr b1)) ((hall _).2 (Or.inr b2))
        hne.1.symm hne.2.symm with h | h
      · exact hdis _ h b1
      · exact hdis _ h b2
    have hone : K.toRight.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx1 y hy1
      rcases hx x hx1 with h | h <;> rcases hx y hy1 with h' | h' <;> rw [h] at h'
      · simpa using h'
      · simp [hqr] at h'
      · simp [hqr.symm] at h'
      · simpa using h'
    have := Finset.card_le_card hsub
    omega

theorem copia_libre {V U : Type} {F : SimpleGraph ℕ} {φ : V → ℕ} {G : SimpleGraph U}
    [Fintype V] [Fintype U]
    {f : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))} (hf : f ∈ boardEdges (tablero (afuera F φ G))) :
    ∃ c : Bool, ∀ x : V, Sum.inr (Sum.inl (c, x)) ∉ f := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := hne false
  obtain ⟨y, hy⟩ := hne true
  have := (Sym2.mem_and_mem_iff (by simp)).1 ⟨hx, hy⟩
  rw [this, mem_boardEdges] at hf
  exact Bool.false_ne_true hf.1

theorem rojo_ge {V U : Type} [Fintype V] [Fintype U] {F : SimpleGraph ℕ} {G : SimpleGraph U}
    {φ : V → ℕ} {τ : V → V} {σ : V → V → V} {p q r : Fin 3} {w n : ℕ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hφ : ∀ x y, φ (σ x y) = φ y)
    (hF : ∀ c : ℕ → Prop, ∃ T : Finset ℕ, (∀ i ∈ T, i < n) ∧
      F.IsNClique w T ∧ ((∀ x ∈ T, c x) ∨ ∀ x ∈ T, ¬ c x))
    (hE : ∀ (P : V → Prop) (R : V → V → Prop),
        (∀ x, P x ∨ P (τ x)) →
        (∀ x y, φ y < φ x → σ x y ≠ y → R x y ∨ R x (σ x y)) →
        ∃ v : ℕ → Unit → V, (∀ i < n, Function.Injective (v i)) ∧
          (∀ i < n, ∀ a, P (v i a)) ∧ (∀ i < n, ∀ a, φ (v i a) = i) ∧
          ∀ i < n, ∀ j < i, ∀ a b, R (v i a) (v j b))
    {f : Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U))}
    {red : Finset (Sym2 (Fin 3 ⊕ ((Bool × V) ⊕ U)))}
    (hf : f ∈ boardEdges (tablero (afuera F φ G)))
    (h1 : s(Sum.inl p, Sum.inl q) ∈ red) (h2 : s(Sum.inl p, Sum.inl r) ∈ red)
    (hM : ∀ x y, Mate φ τ σ p q r x y → x ∈ boardEdges (tablero (afuera F φ G)) →
      y ∈ boardEdges (tablero (afuera F φ G)) → x ≠ f → y ≠ f → x ∈ red ∨ y ∈ red) :
    w + 2 ≤ (graphOf red).cliqueNum := by
  classical
  obtain ⟨c, hc⟩ := copia_libre hf
  have hcf : ∀ (x : V) z, s(z, Sum.inr (Sum.inl (c, x))) ≠ f := by
    intro x z h
    exact hc x (h ▸ Sym2.mem_mk_right _ _)
  have hcen : ∀ (i : Fin 3) (x : V),
      s(Sum.inl i, Sum.inr (Sum.inl (c, x))) ∈ boardEdges (tablero (afuera F φ G)) :=
    fun i x => mem_boardEdges.2 trivial
  obtain ⟨v, _, v2, v3, v4⟩ := hE
    (fun x => s(Sum.inl p, Sum.inr (Sum.inl (c, x))) ∈ red)
    (fun x y => F.Adj (φ x) (φ y) →
      s(Sum.inr (Sum.inl (c, x)), Sum.inr (Sum.inl (c, y))) ∈ red)
    (fun x => hM _ _ (Or.inr (Or.inr (Or.inl ⟨c, x, rfl, rfl⟩))) (hcen _ _) (hcen _ _)
      (hcf _ _) (hcf _ _))
    (by
      intro x y hxy hne
      by_cases hadj : F.Adj (φ x) (φ y)
      · have := hM _ _ (Or.inr (Or.inr (Or.inr ⟨c, x, y, hxy, hne, rfl, rfl⟩)))
          (mem_boardEdges.2 ⟨rfl, hadj⟩)
          (mem_boardEdges.2 ⟨rfl, by
            change F.Adj (φ x) (φ (σ x y))
            rw [hφ]
            exact hadj⟩) (hcf _ _) (hcf _ _)
        rcases this with h | h
        · exact Or.inl fun _ => h
        · exact Or.inr fun _ => h
      · exact Or.inl fun h => (hadj h).elim)
  obtain ⟨T, hT, hTc, hmono⟩ := hF
    (fun i => s(Sum.inl q, Sum.inr (Sum.inl (c, v i ()))) ∈ red)
  have hleaf : ∃ l : Fin 3, p ≠ l ∧ s(Sum.inl p, Sum.inl l) ∈ red ∧
      ∀ i ∈ T, s(Sum.inl l, Sum.inr (Sum.inl (c, v i ()))) ∈ red := by
    rcases hmono with h | h
    · exact ⟨q, hpq, h1, h⟩
    · refine ⟨r, hpr, h2, fun i hi => ?_⟩
      exact (hM _ _ (Or.inl ⟨Sum.inl (c, v i ()), rfl, rfl⟩) (hcen _ _) (hcen _ _)
        (hcf _ _) (hcf _ _)).resolve_left (h i hi)
  obtain ⟨l, hpl, hl1, hl2⟩ := hleaf
  let g : ℕ → (Bool × V) ⊕ U := fun i => Sum.inl (c, v i ())
  let K : Finset (Fin 3 ⊕ ((Bool × V) ⊕ U)) := ({p, l} : Finset (Fin 3)).disjSum (T.image g)
  have hinj : Set.InjOn g T := by
    intro i hi j hj hij
    have h3 : v i () = v j () := by simpa [g] using hij
    rw [← v3 i (hT i hi) (), ← v3 j (hT j hj) (), h3]
  have hK : K.card = w + 2 := by
    rw [Finset.card_disjSum, Finset.card_pair hpl, Finset.card_image_of_injOn hinj, hTc.card_eq]
    omega
  have hlow : ∀ i ∈ ({p, l} : Finset (Fin 3)), ∀ j ∈ T,
      s(Sum.inl i, Sum.inr (g j)) ∈ red := by
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact v2 j (hT j hj) ()
    · exact hl2 j hj
  have hclq : (graphOf red).IsClique K := by
    intro x hx y hy hne
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, hne⟩
    rw [Finset.mem_coe] at hx hy ⊢
    rcases Finset.mem_disjSum.1 hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    rcases Finset.mem_disjSum.1 hy with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hne rfl).elim
      · exact hl1
      · rw [Sym2.eq_swap]
        exact hl1
      · exact (hne rfl).elim
    · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
      exact hlow i hi j hj'
    · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
      rw [Sym2.eq_swap]
      exact hlow j hj i hi'
    · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
      have hij : i ≠ j := fun e => hne (by rw [e])
      have hadj := hTc.isClique hi' hj' hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [Sym2.eq_swap]
        refine v4 j (hT j hj') i h () () ?_
        rw [v3 j (hT j hj'), v3 i (hT i hi')]
        exact hadj.symm
      · refine v4 i (hT i hi') j h () () ?_
        rw [v3 j (hT j hj'), v3 i (hT i hi')]
        exact hadj
  have := hclq.card_le_cliqueNum
  omega

theorem exists_aliceWinsClique {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : 2 ≤ G.cliqueNum) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      Nonempty (G ↪g H) ∧ H.cliqueNum = G.cliqueNum + 3 ∧ AliceWinsClique H := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨n, F, hF1, hF2⟩ := folkman_nat G.cliqueNum (by omega)
  obtain ⟨X, _, φ, τ, σ, _, e2, e3, e4, e5, e6⟩ := eleccion n Unit
  have hGf : G.CliqueFree (G.cliqueNum + 1) := by
    intro t ht
    have := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at this
    omega
  refine ⟨Fin 3 ⊕ ((Bool × X) ⊕ V), inferInstance, tablero (afuera F φ G), ?_,
    tablero_cliqueNum hF1, ?_⟩
  · exact ⟨⟨⟨fun x => Sum.inr (Sum.inr x), fun x y h => by simpa using h⟩, Iff.rfl⟩⟩
  · unfold AliceWinsClique
    refine apertura (a := Sum.inl 0) (b := Sum.inl 1) (c := Sum.inl 2) ?_ ?_ ?_ ?_
    · change (0 : Fin 3) ≠ 1
      decide
    · change (0 : Fin 3) ≠ 2
      decide
    · change (1 : Fin 3) ≠ 2
      decide
    · intro p q r hpqr
      have key : ∃ p' q' r' : Fin 3, p = Sum.inl p' ∧ q = Sum.inl q' ∧ r = Sum.inl r' ∧
          p' ≠ q' ∧ p' ≠ r' ∧ q' ≠ r' := by
        rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨0, 1, 2, rfl, rfl, rfl, by decide, by decide, by decide⟩
        · exact ⟨1, 0, 2, rfl, rfl, rfl, by decide, by decide, by decide⟩
      obtain ⟨p', q', r', rfl, rfl, rfl, hpq, hpr, hqr⟩ := key
      refine ⟨Mate φ τ σ p' q' r', mate_symm e2 e4 e5, mate_unique hpq hpr hqr,
        mate_irrefl hqr e3, ?_⟩
      intro f red blue hf hall hdis h1 h2 hM
      have hblue := azul_le hG hpq hpr hqr (afuera_cliqueFree (φ := φ) hF1 hGf) hall hdis h1 h2 hM
      have hred := rojo_ge hpq hpr e4 hF2 e6 hf h1 h2 hM
      change (graphOf blue).cliqueNum < (graphOf red).cliqueNum
      omega

end Erdos778.CliqueGameLargeCliqueNumber
