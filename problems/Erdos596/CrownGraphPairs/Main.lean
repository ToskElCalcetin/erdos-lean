import Mathlib

set_option autoImplicit false

namespace Erdos596

open Function Set

def Crown (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := (∃ i j, i ≠ j ∧ x = Sum.inl i ∧ y = Sum.inr j) ∨
    (∃ i j, i ≠ j ∧ x = Sum.inr i ∧ y = Sum.inl j)
  symm := ⟨by
    rintro x y (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · exact Or.inr ⟨j, i, h.symm, rfl, rfl⟩
    · exact Or.inl ⟨j, i, h.symm, rfl, rfl⟩⟩
  loopless := ⟨by rintro x (⟨i, j, h, rfl, e⟩ | ⟨i, j, h, rfl, e⟩) <;> cases e⟩

def Root {n : ℕ} : Fin n ⊕ Fin n → Prop
  | Sum.inl i => i.val = 0
  | Sum.inr j => j.val = 1

def TwoCrowns (n : ℕ) :
    SimpleGraph {x : Bool × (Fin n ⊕ Fin n) // x.1 = false ∨ ¬ Root x.2} where
  Adj x y := (Crown n).Adj x.1.2 y.1.2 ∧ (x.1.1 = y.1.1 ∨ Root x.1.2 ∨ Root y.1.2)
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun x h => (Crown n).irrefl h.1⟩

def HasMonoCopy {V W K : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (χ : G.edgeSet → K) : Prop :=
  ∃ φ : SimpleGraph.Copy F G, ∃ k, ∀ a b, ∀ h : F.Adj a b,
    χ ⟨s(φ a, φ b), φ.toHom.map_adj h⟩ = k

def Ramsey (k q r N : ℕ) : Prop := ∀ χ : Finset (Fin N) → Fin r, ∃ H : Finset (Fin N),
  H.card = q ∧ ∃ c, ∀ T ⊆ H, T.card = k → χ T = c

def Conclusion (n R : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ χ : G.edgeSet → Fin R, HasMonoCopy (Crown n) G χ) ∧
  (∀ φ : SimpleGraph.Copy (Crown n) G, ∀ a b, G.Adj (φ a) (φ b) → (Crown n).Adj a b) ∧
  (∀ H₁ H₂ : G.Subgraph, Nonempty (Crown n ≃g H₁.coe) → Nonempty (Crown n ≃g H₂.coe) →
    H₁ ≠ H₂ → (∃ a b, H₁.Adj a b ∧ H₂.Adj a b) → (H₁.verts ∩ H₂.verts).ncard = 3) ∧
  (TwoCrowns n).Free G

def FinitelyUnavoidable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), G₁.Free H ∧
    ∀ χ : H.edgeSet → Fin R, HasMonoCopy G₂ H χ

def CountablyAvoidable.{u, v₁, v₂} {V₁ : Type v₁} {V₂ : Type v₂} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) : Prop :=
  ∀ (W : Type u) (H : SimpleGraph W), G₁.Free H → ∃ χ : H.edgeSet → ℕ, ¬ HasMonoCopy G₂ H χ

def Theorem1 : Prop := ∀ n R : ℕ, 4 ≤ n → 1 ≤ R →
  ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), Conclusion n R G

def Theorem1WithLabels : Prop := ∀ n R N : ℕ, 4 ≤ n → 1 ≤ R → Ramsey 3 (2 * n) R N →
  ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), Conclusion n R G ∧ G.Colorable N

def CountableHalf.{u, v₁, v₂} : Prop := ∀ (V₁ : Type v₁) (V₂ : Type v₂) [Finite V₁]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂), G₁.IsBipartite → ¬ G₂.IsAcyclic →
  CountablyAvoidable.{u} G₁ G₂

def Corollary2.{u, v} : Prop := ∀ (n : ℕ), 4 ≤ n → ∀ (V₁ : Type v) [Finite V₁]
  (G₁ : SimpleGraph V₁), G₁.IsBipartite → (TwoCrowns n).IsContained G₁ →
  FinitelyUnavoidable G₁ (Crown n) ∧ CountablyAvoidable.{u} G₁ (Crown n)

section Systems

variable {J Z V W : Type}

def supp (C : Set (J → Z)) : Set Z := {z | ∃ c ∈ C, z ∈ range c}

def cells {I : Type} (C : Set (J → Z)) (f : I → Z → V) : Set (J → V) :=
  {s | ∃ i, ∃ c ∈ C, f i ∘ c = s}

def Arrow {I : Type} (r : ℕ) (C : Set (J → Z)) (f : I → Z → V) : Prop :=
  ∀ χ : (J → V) → Fin r, ∃ i k, ∀ c ∈ C, χ (f i ∘ c) = k

def Strong {I : Type} (C : Set (J → Z)) (f : I → Z → V) : Prop :=
  ∀ s ∈ cells C f, ∀ i, ∃ c ∈ C, ∀ z ∈ supp C, f i z ∈ range s → z ∈ range c

def Clean {I : Type} (C : Set (J → Z)) (f : I → Z → V) : Prop :=
  ∀ i i', i ≠ i' → ∃ c ∈ C, ∀ z ∈ supp C, ∀ z' ∈ supp C, f i z = f i' z' → z ∈ range c

def rel (s s' : J → V) : J → J → Prop := fun j j' => s j = s' j'

structure Admissible (G : Set (J → J → Prop)) : Prop where
  empty_mem : (fun _ _ => False) ∈ G
  down : ∀ ρ ∈ G, ∀ σ : J → J → Prop, (∀ j j', σ j j' → ρ j j') → σ ∈ G
  comp : ∀ ρ ∈ G, ∀ σ ∈ G, Relation.Comp ρ σ ∈ G

def Control (G : Set (J → J → Prop)) (D : Set (J → V)) : Prop :=
  ∀ s ∈ D, ∀ s' ∈ D, s ≠ s' → rel s s' ∈ G

def Partite (D : Set (J → V)) : Prop :=
  ∀ s ∈ D, ∀ s' ∈ D, ∀ j j', s j = s' j' → j = j'

structure Horizontal (D : Set (J → V)) where
  H : Type
  N : Type
  pos : H → J
  U : N → V → H
  finH : Finite H
  finN : Finite N
  nonN : Nonempty N
  pos_U : ∀ u, ∀ s ∈ D, ∀ j, pos (U u (s j)) = j
  inj : ∀ u, InjOn (U u) (supp D)

theorem mem_supp {C : Set (J → Z)} {c : J → Z} (hc : c ∈ C) (j : J) : c j ∈ supp C :=
  ⟨c, hc, j, rfl⟩

theorem mem_cells {I : Type} {C : Set (J → Z)} (f : I → Z → V) {c : J → Z} (hc : c ∈ C) (i : I) :
    f i ∘ c ∈ cells C f := ⟨i, c, hc, rfl⟩

end Systems

section Pictures

variable {J Z Λ M : Type}

structure Picture (m : M → Z → Λ) where
  V : Type
  I : Type
  lam : V → Λ
  f : I → Z → V
  p : I → M
  finV : Finite V
  finI : Finite I
  hp : ∀ i z, lam (f i z) = m (p i) z
  surj : Surjective p

namespace Picture

variable {m : M → Z → Λ}

def pictureZero [Finite M] [Finite Z] (m : M → Z → Λ) : Picture m where
  V := M × Z
  I := M
  lam x := m x.1 x.2
  f i z := (i, z)
  p := id
  finV := inferInstance
  finI := inferInstance
  hp _ _ := rfl
  surj := surjective_id

def D (Q : Picture m) (C : Set (J → Z)) (τ : J → Λ) : Set (J → Q.V) :=
  {s | s ∈ cells C Q.f ∧ Q.lam ∘ s = τ}

open Classical in
noncomputable def phi (Q : Picture m) {C : Set (J → Z)} {τ : J → Λ} (h : Horizontal (Q.D C τ))
    (u : h.N) (v : Q.V) : h.H ⊕ (h.N × Q.V) :=
  if v ∈ supp (Q.D C τ) then Sum.inl (h.U u v) else Sum.inr (u, v)

variable (Q : Picture m) {C : Set (J → Z)} {τ : J → Λ} (h : Horizontal (Q.D C τ))

theorem phi_inside {u : h.N} {v : Q.V} (hv : v ∈ supp (Q.D C τ)) :
    Q.phi h u v = Sum.inl (h.U u v) := by simp [phi, hv]

theorem phi_outside {u : h.N} {v : Q.V} (hv : v ∉ supp (Q.D C τ)) :
    Q.phi h u v = Sum.inr (u, v) := by simp [phi, hv]

theorem lam_U {u : h.N} {v : Q.V} (hv : v ∈ supp (Q.D C τ)) : τ (h.pos (h.U u v)) = Q.lam v := by
  obtain ⟨s, hs, j, rfl⟩ := hv
  rw [h.pos_U u s hs j, ← hs.2]; rfl

theorem lam_phi (u : h.N) (v : Q.V) :
    Sum.elim (τ ∘ h.pos) (fun x : h.N × Q.V => Q.lam x.2) (Q.phi h u v) = Q.lam v := by
  by_cases hv : v ∈ supp (Q.D C τ)
  · rw [Q.phi_inside h hv]; exact Q.lam_U h hv
  · rw [Q.phi_outside h hv]; rfl

noncomputable def step : Picture m where
  V := h.H ⊕ (h.N × Q.V)
  I := h.N × Q.I
  lam := Sum.elim (τ ∘ h.pos) (fun x => Q.lam x.2)
  f i z := Q.phi h i.1 (Q.f i.2 z)
  p i := Q.p i.2
  finV := by
    have := h.finH; have := h.finN; have := Q.finV
    infer_instance
  finI := by
    have := h.finN; have := Q.finI
    infer_instance
  hp i z := by rw [Q.lam_phi h, Q.hp]
  surj x := by
    obtain ⟨u⟩ := h.nonN
    obtain ⟨i, hi⟩ := Q.surj x
    exact ⟨(u, i), hi⟩

theorem phi_inj (u : h.N) : Injective (Q.phi h u) := by
  intro v w e
  by_cases hv : v ∈ supp (Q.D C τ) <;> by_cases hw : w ∈ supp (Q.D C τ)
  · rw [Q.phi_inside h hv, Q.phi_inside h hw] at e
    exact h.inj u hv hw (Sum.inl.inj e)
  · rw [Q.phi_inside h hv, Q.phi_outside h hw] at e; cases e
  · rw [Q.phi_outside h hv, Q.phi_inside h hw] at e; cases e
  · rw [Q.phi_outside h hv, Q.phi_outside h hw] at e
    exact congrArg Prod.snd (Sum.inr.inj e)

theorem phi_eq {u u' : h.N} {v v' : Q.V} (hu : u ≠ u') (e : Q.phi h u v = Q.phi h u' v') :
    v ∈ supp (Q.D C τ) ∧ v' ∈ supp (Q.D C τ) ∧ h.U u v = h.U u' v' := by
  by_cases hv : v ∈ supp (Q.D C τ) <;> by_cases hw : v' ∈ supp (Q.D C τ)
  · rw [Q.phi_inside h hv, Q.phi_inside h hw] at e
    exact ⟨hv, hw, Sum.inl.inj e⟩
  · rw [Q.phi_inside h hv, Q.phi_outside h hw] at e; cases e
  · rw [Q.phi_outside h hv, Q.phi_inside h hw] at e; cases e
  · rw [Q.phi_outside h hv, Q.phi_outside h hw] at e
    exact absurd (congrArg Prod.fst (Sum.inr.inj e)) hu

theorem phi_inl {u : h.N} {v : Q.V} {x : h.H} (e : Q.phi h u v = Sum.inl x) :
    v ∈ supp (Q.D C τ) ∧ h.U u v = x := by
  by_cases hv : v ∈ supp (Q.D C τ)
  · rw [Q.phi_inside h hv] at e; exact ⟨hv, Sum.inl.inj e⟩
  · rw [Q.phi_outside h hv] at e; cases e

theorem phi_inr {u u' : h.N} {v v' : Q.V} (e : Q.phi h u v = Sum.inr (u', v')) :
    u = u' ∧ v = v' ∧ v ∉ supp (Q.D C τ) := by
  by_cases hv : v ∈ supp (Q.D C τ)
  · rw [Q.phi_inside h hv] at e; cases e
  · rw [Q.phi_outside h hv] at e
    have := Sum.inr.inj e
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this, hv⟩

theorem cells_step {s : J → (Q.step h).V} :
    s ∈ cells C (Q.step h).f ↔ ∃ u, ∃ s₀ ∈ cells C Q.f, Q.phi h u ∘ s₀ = s := by
  constructor
  · rintro ⟨⟨u, i⟩, c, hc, rfl⟩
    exact ⟨u, Q.f i ∘ c, ⟨i, c, hc, rfl⟩, rfl⟩
  · rintro ⟨u, _, ⟨i, c, hc, rfl⟩, rfl⟩
    exact ⟨(u, i), c, hc, rfl⟩

theorem phi_D {u : h.N} {s : J → Q.V} (hs : s ∈ Q.D C τ) :
    Q.phi h u ∘ s = Sum.inl ∘ (h.U u ∘ s) := by
  funext j; exact Q.phi_inside h (mem_supp hs j)

theorem lam_phi_comp (u : h.N) (s : J → Q.V) : (Q.step h).lam ∘ (Q.phi h u ∘ s) = Q.lam ∘ s := by
  funext j; exact Q.lam_phi h u (s j)

theorem mem_D_of_lam {u : h.N} {s : J → Q.V} (hs : s ∈ cells C Q.f)
    (e : (Q.step h).lam ∘ (Q.phi h u ∘ s) = τ) : s ∈ Q.D C τ :=
  ⟨hs, by rw [← e, Q.lam_phi_comp h]⟩

theorem lam_cells {s : J → Q.V} (hs : s ∈ cells C Q.f) : Q.lam ∘ s ∈ cells C m := by
  obtain ⟨i, c, hc, rfl⟩ := hs
  exact ⟨Q.p i, c, hc, by funext j; exact (Q.hp i (c j)).symm⟩

theorem D_nonempty (hτ : τ ∈ cells C m) : (Q.D C τ).Nonempty := by
  obtain ⟨a, c, hc, rfl⟩ := hτ
  obtain ⟨i, rfl⟩ := Q.surj a
  exact ⟨Q.f i ∘ c, ⟨i, c, hc, rfl⟩, by funext j; exact Q.hp i (c j)⟩

theorem D_partite (hτ : Injective τ) : Partite (Q.D C τ) := by
  intro s hs s' hs' j j' e
  apply hτ
  have h1 := congrFun hs.2 j
  have h2 := congrFun hs'.2 j'
  rw [← h1, ← h2]
  exact congrArg Q.lam e

theorem f_injOn (hm : ∀ a, InjOn (m a) (supp C)) (i : Q.I) : InjOn (Q.f i) (supp C) := by
  intro z hz w hw e
  exact hm (Q.p i) hz hw (by rw [← Q.hp, ← Q.hp, e])

theorem lam_injOn (hm : ∀ a, InjOn (m a) (supp C)) (i : Q.I) {z w : Z} (hz : z ∈ supp C)
    (hw : w ∈ supp C) (e : Q.lam (Q.f i z) = Q.lam (Q.f i w)) : z = w :=
  hm (Q.p i) hz hw (by rw [← Q.hp, ← Q.hp, e])

theorem strong (hF : Strong C m) : Strong C Q.f := by
  intro s hs i
  obtain ⟨c, hc, H⟩ := hF _ (Q.lam_cells hs) (Q.p i)
  refine ⟨c, hc, fun z hz ⟨j, hj⟩ => H z hz ⟨j, ?_⟩⟩
  rw [← Q.hp, ← hj]; rfl

theorem clean_step (hF : Strong C m) (hτ : τ ∈ cells C m) (hL : Clean C Q.f) :
    Clean C (Q.step h).f := by
  rintro ⟨u, i⟩ ⟨u', i'⟩ hne
  by_cases hu : u = u'
  · subst hu
    obtain ⟨c, hc, H⟩ := hL i i' (fun e => hne (by rw [e]))
    exact ⟨c, hc, fun z hz z' hz' e => H z hz z' hz' (Q.phi_inj h u e)⟩
  · obtain ⟨c, hc, H⟩ := hF τ hτ (Q.p i)
    refine ⟨c, hc, fun z hz z' _ e => H z hz ?_⟩
    obtain ⟨hv, -, -⟩ := Q.phi_eq h hu e
    rw [← Q.hp, ← Q.lam_U h (u := u) hv]
    exact ⟨_, rfl⟩

theorem clean_zero [Finite M] [Finite Z] (hC : C.Nonempty) : Clean C (pictureZero m).f := by
  intro i i' hne
  obtain ⟨c, hc⟩ := hC
  exact ⟨c, hc, fun z _ z' _ e => absurd (congrArg Prod.fst e) hne⟩

end Picture

theorem partite_construction [Finite J] [Finite Z] [Finite Λ] [Finite M] {m : M → Z → Λ}
    (C : Set (J → Z)) (r : ℕ) (hr0 : 0 < r) (hr : Arrow r C m)
    (Inv : Picture m → Set (J → Λ) → Prop) (h0 : Inv (Picture.pictureZero m) (cells C m))
    (hs : ∀ Q T, T ⊆ cells C m → Inv Q T → ∀ τ ∈ T, ∃ h : Horizontal (Q.D C τ),
      Arrow r (Q.D C τ) h.U ∧ Inv (Q.step h) (T \ {τ})) :
    ∃ Q, Inv Q ∅ ∧ Arrow r C Q.f := by
  let A : Picture m → Set (J → Λ) → Prop := fun Q T =>
    ∀ χ : (J → Q.V) → Fin r, ∃ g : M → Q.I, (∀ a, Q.p (g a) = a) ∧
      ∀ a, ∀ c ∈ C, ∀ a', ∀ c' ∈ C, m a ∘ c = m a' ∘ c' → m a ∘ c ∉ T →
        χ (Q.f (g a) ∘ c) = χ (Q.f (g a') ∘ c')
  have step : ∀ n : ℕ, ∀ Q T, T ⊆ cells C m → T.ncard = n → Inv Q T → A Q T →
      ∃ Q', Inv Q' ∅ ∧ A Q' ∅ := by
    intro n
    induction n with
    | zero =>
      intro Q T _ hn hI hA
      have : T = ∅ := (Set.ncard_eq_zero (Set.toFinite T)).1 hn
      subst this
      exact ⟨Q, hI, hA⟩
    | succ n ih =>
      intro Q T hT hn hI hA
      obtain ⟨τ, hτ⟩ : T.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty.1 hne] at hn
        simp at hn
      obtain ⟨h, hF, hI'⟩ := hs Q T hT hI τ hτ
      refine ih (Q.step h) (T \ {τ}) (fun x hx => hT hx.1) ?_ hI' ?_
      · have := Set.ncard_sdiff_singleton_add_one hτ (Set.toFinite T)
        omega
      · intro χ
        obtain ⟨u, k, hk⟩ := hF (fun s => χ (Sum.inl ∘ s))
        obtain ⟨g, h2, h3⟩ := hA (fun s => χ (Q.phi h u ∘ s))
        refine ⟨fun a => (u, g a), h2, ?_⟩
        intro a c hc a' c' hc' e hn
        by_cases ht : m a ∘ c = τ
        · have aux : ∀ b, ∀ d ∈ C, m b ∘ d = τ → χ ((Q.step h).f (u, g b) ∘ d) = k := by
            intro b d hd hb
            have hD : Q.f (g b) ∘ d ∈ Q.D C τ := by
              refine ⟨⟨g b, d, hd, rfl⟩, ?_⟩
              rw [← hb]; funext j
              exact (Q.hp (g b) (d j)).trans (by rw [h2]; rfl)
            have := hk _ hD
            rw [← this]
            exact congrArg χ (Q.phi_D h hD)
          rw [aux a c hc ht, aux a' c' hc' (e ▸ ht)]
        · exact h3 a c hc a' c' hc' e (fun hx => hn ⟨hx, ht⟩)
  have hA0 : A (Picture.pictureZero m) (cells C m) := by
    intro χ
    refine ⟨id, fun _ => rfl, ?_⟩
    intro a c hc a' c' _ _ hn
    exact absurd ⟨a, c, hc, rfl⟩ hn
  obtain ⟨Q, hQ, hAQ⟩ := step _ _ _ subset_rfl rfl h0 hA0
  refine ⟨Q, hQ, fun χ => ?_⟩
  obtain ⟨g, h2, h3⟩ := hAQ χ
  classical
  let θ : (J → Λ) → Fin r := fun t =>
    if ht : ∃ a, ∃ c ∈ C, m a ∘ c = t then
      χ (Q.f (g ht.choose) ∘ ht.choose_spec.choose) else ⟨0, hr0⟩
  obtain ⟨a, k, hk⟩ := hr θ
  refine ⟨g a, k, fun c hc => ?_⟩
  rw [← hk c hc]
  have ht : ∃ b, ∃ d ∈ C, m b ∘ d = m a ∘ c := ⟨a, c, hc, rfl⟩
  simp only [θ, dite_eq_left ht]
  exact h3 _ _ hc _ _ ht.choose_spec.choose_spec.1 ht.choose_spec.choose_spec.2.symm (by simp)

end Pictures

section Statements

def Good {V : Type} (D : Set (Fin 3 → V)) : Prop :=
  (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a 0 = b 0 → b 2 = c 2 → a 1 = c 1 → b 1 = a 1) ∧
  (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 →
    a 0 = c 0 ∨ a 2 = b 2)

def Neighbors {V H N : Type} (D : Set (Fin 3 → V)) (U : N → V → H) (E : Set (Fin 3 → H)) : Prop :=
  (∀ u, ∀ s ∈ E, ∀ s' ∈ E, s 2 = s' 2 → s 0 ≠ s' 0 → s 0 ∈ U u '' supp D → s' 0 ∈ U u '' supp D →
    ∃ d ∈ D, U u ∘ d = s) ∧
  (∀ u, ∀ s ∈ E, ∀ s' ∈ E, s 0 = s' 0 → s 2 ≠ s' 2 → s 2 ∈ U u '' supp D → s' 2 ∈ U u '' supp D →
    ∃ d ∈ D, U u ∘ d = s)

structure XiProperties {V : Type} {D : Set (Fin 3 → V)} (h : Horizontal D) (E : Set (Fin 3 → h.H)) : Prop where
  cells_sub : cells D h.U ⊆ E
  pos_E : ∀ s ∈ E, ∀ j, h.pos (s j) = j
  good : Good E
  x1 : ∀ s ∈ E, ∀ u, ∃ d ∈ D, ∀ v ∈ supp D, h.U u v ∈ range s → v ∈ range d
  x2 : Neighbors D h.U E
  x3 : ∀ u u', u ≠ u' → ∀ y ∈ supp D, ∀ y' ∈ supp D, ∀ w ∈ supp D, ∀ w' ∈ supp D,
    h.U u y = h.U u' y' → h.U u w = h.U u' w' → h.pos (h.U u y) = 2 → h.pos (h.U u w) = 1 →
    ∃ d ∈ D, d 2 = y ∧ d 1 = w
  x4 : ∀ u u', u ≠ u' → ∀ x ∈ supp D, ∀ x' ∈ supp D, ∀ w ∈ supp D, ∀ w' ∈ supp D,
    h.U u x = h.U u' x' → h.U u w = h.U u' w' → h.pos (h.U u x) = 0 → h.pos (h.U u w) = 1 →
    ∃ d ∈ D, ∃ e ∈ D, d 0 = x ∧ e 1 = w ∧ d 2 = e 2
  x5 : ∀ u u', u ≠ u' → ∀ x ∈ supp D, ∀ x' ∈ supp D, ∀ w ∈ supp D, ∀ w' ∈ supp D,
    h.U u x = h.U u' x' → h.U u w = h.U u' w' → h.pos (h.U u x) = 0 → h.pos (h.U u w) = 0 →
    x ≠ w → ∃ d ∈ D, ∃ e ∈ D, ∃ d' ∈ D, ∃ e' ∈ D, d 0 = x ∧ e 0 = w ∧ d 2 = e 2 ∧
      d' 0 = x' ∧ e' 0 = w' ∧ d' 2 = e' 2 ∧ h.U u (d 2) = h.U u' (d' 2)
  x6 : ∀ u u', u ≠ u' → ∀ y ∈ supp D, ∀ y' ∈ supp D, ∀ w ∈ supp D, ∀ w' ∈ supp D,
    h.U u y = h.U u' y' → h.U u w = h.U u' w' → h.pos (h.U u y) = 2 → h.pos (h.U u w) = 2 → y = w

structure CleaningProperties {V : Type} {D : Set (Fin 3 → V)} (h : Horizontal D) : Prop where
  h1 : ∀ s ∈ cells D h.U, ∀ s' ∈ cells D h.U, s 0 = s' 0 → s 2 = s' 2 → s = s'
  h2 : ∀ a ∈ cells D h.U, ∀ b ∈ cells D h.U, ∀ c ∈ cells D h.U, ∀ d ∈ cells D h.U,
    a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 → a 0 = c 0 ∨ a 2 = b 2
  h3 : Neighbors D h.U (cells D h.U)
  h4 : Clean D h.U
  h5 : ∀ v₁ v₂ v₃, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → h.pos v₁ = h.pos v₂ → h.pos v₂ = h.pos v₃ →
    ∀ u₁ u₂ u₃, v₂ ∈ h.U u₁ '' supp D → v₃ ∈ h.U u₁ '' supp D → v₁ ∈ h.U u₂ '' supp D →
      v₃ ∈ h.U u₂ '' supp D → v₁ ∈ h.U u₃ '' supp D → v₂ ∈ h.U u₃ '' supp D → u₁ = u₂ ∧ u₂ = u₃

def LemmaCPL : Prop := ∀ (J V : Type) [Finite J] [Nonempty J] [Finite V] (D : Set (J → V)), D.Nonempty →
  Partite D → ∀ r, 0 < r → ∃ h : Horizontal D, Arrow r D h.U ∧ Strong D h.U ∧ Clean D h.U ∧
    ∀ G, Admissible G → Control G D → Control G (cells D h.U)

def LemmaRamsey : Prop := ∀ k q r, 0 < r → ∃ N, Ramsey k q r N

def LemmaOmega : Prop := ∀ (J Z : Type) [Finite J] [Finite Z] [LinearOrder J] [LinearOrder Z]
  (C : Set (J → Z)), C.Nonempty → (∀ c ∈ C, StrictMono c) → ∀ r, 0 < r →
  ∀ N, Ramsey (Nat.card J) (Nat.card Z) r N →
  ∃ (V I : Type) (f : I → Z → V) (tag : V → Fin N), Finite V ∧ Finite I ∧ Nonempty I ∧
    (∀ i, StrictMono (tag ∘ f i)) ∧ Arrow r C f ∧ Strong C f ∧ Clean C f ∧
    ∀ G, Admissible G → Control G C → Control G (cells C f)

def LemmaXi : Prop := ∀ (V : Type) [Finite V] (D : Set (Fin 3 → V)), D.Nonempty → Partite D →
  Good D → ∀ r, 0 < r → ∃ h : Horizontal D, Arrow r D h.U ∧ ∃ E, XiProperties h E

def LemmaCleaning : Prop := ∀ (V : Type) [Finite V] (D : Set (Fin 3 → V)), D.Nonempty →
  Partite D → Good D → ∀ r, 0 < r → ∃ h : Horizontal D, Arrow r D h.U ∧ CleaningProperties h

def Triples (n : ℕ) : Set (Fin 3 → Fin n ⊕ Fin n) :=
  {c | ∃ l m, l < m ∧ (c = ![Sum.inl l, Sum.inl m, Sum.inr m] ∨
    c = ![Sum.inl m, Sum.inr m, Sum.inr l])}

structure Vertical (n r : ℕ) (Λ M : Type) (m : M → Fin n ⊕ Fin n → Λ) : Prop where
  inj : ∀ a, Injective (m a)
  arrow : Arrow r (Triples n) m
  strong : Strong (Triples n) m
  ends : ∀ t ∈ cells (Triples n) m, ∀ t' ∈ cells (Triples n) m,
    t 0 ∈ range t' → t 2 ∈ range t' → t = t'

def GraphOf (n : ℕ) {I V : Type} (f : I → Fin n ⊕ Fin n → V) (v w : V) : Prop :=
  ∃ i p q, (Crown n).Adj p q ∧ f i p = v ∧ f i q = w

structure FinalProperties (n r : ℕ) {I V : Type} (f : I → Fin n ⊕ Fin n → V) : Prop where
  inj : ∀ i, Injective (f i)
  arrow : Arrow r (Triples n) f
  together : ∀ i p q, GraphOf n f (f i p) (f i q) → (Crown n).Adj p q
  ends : ∀ s ∈ cells (Triples n) f, ∀ s' ∈ cells (Triples n) f,
    ((s 0 = s' 0 ∧ s 2 = s' 2) ∨ (s 0 = s' 2 ∧ s 2 = s' 0)) → s = s'
  clean : Clean (Triples n) f
  cube : ∀ a b : Fin 4 → V, Injective a → Injective b → (∀ i j, a i ≠ b j) →
    (∀ i j, i ≠ j → GraphOf n f (a i) (b j)) →
    ∃ i, (∀ k, a k ∈ range (f i)) ∧ ∀ k, b k ∈ range (f i)

def LemmaFinal : Prop := ∀ (n r : ℕ), 0 < r → 2 ≤ n → ∀ (Λ M : Type) [Finite Λ] [Finite M]
  (m : M → Fin n ⊕ Fin n → Λ), Vertical n r Λ M m →
  ∃ Q : Picture m, FinalProperties n r Q.f

end Statements

theorem cpl_pos {J V : Type} [Nonempty J] {D : Set (J → V)} (hD : Partite D) :
    ∃ pos : V → J, ∀ s ∈ D, ∀ j, pos (s j) = j := by
  have H : ∀ v, ∃ j, ∀ s ∈ D, ∀ j', s j' = v → j' = j := by
    intro v
    by_cases hv : ∃ s ∈ D, ∃ j, s j = v
    · obtain ⟨s, hs, j, rfl⟩ := hv
      exact ⟨j, fun s' hs' j' e => hD s' hs' s hs j' j e⟩
    · exact ⟨Classical.arbitrary J, fun s hs j e => absurd ⟨s, hs, j, e⟩ hv⟩
  choose pos hpos using H
  exact ⟨pos, fun s hs j => (hpos _ s hs j rfl).symm⟩

theorem cpl_hj {J V : Type} [Finite J] [Nonempty J] [Finite V] (D : Set (J → V))
    (hD : Partite D) (r : ℕ) (hr : 0 < r) :
    ∃ h : Horizontal D, Arrow r D h.U ∧ Strong D h.U ∧
      ∀ G : Set (J → J → Prop), Admissible G → Control G D → Control G (cells D h.U) := by
  obtain ⟨pos, hpos⟩ := cpl_pos hD
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension ↥D (Fin r)
  let U : {L : ι → Option ↥D // ∃ e, L e = none} → V → J × (ι → V) := fun L v =>
    (pos v, fun e => (L.1 e).elim v (fun s => s.1 (pos v)))
  let w : {L : ι → Option ↥D // ∃ e, L e = none} → ↥D → ι → ↥D := fun L d e => (L.1 e).getD d
  have hU : ∀ L, ∀ d : ↥D, U L ∘ d.1 = fun j => (j, fun e => (w L d e).1 j) := by
    intro L d
    funext j
    refine Prod.ext (hpos _ d.2 j) (funext fun e => ?_)
    show (L.1 e).elim (d.1 j) (fun s => s.1 (pos (d.1 j))) = ((L.1 e).getD d).1 j
    rw [hpos _ d.2 j]
    cases L.1 e <;> rfl
  have hno : ∀ L v, ∀ e, L.1 e = none → (U L v).2 e = v := by
    intro L v e he
    show (L.1 e).elim v _ = v
    rw [he]; rfl
  let h : Horizontal D :=
    { H := J × (ι → V)
      N := {L : ι → Option ↥D // ∃ e, L e = none}
      pos := Prod.fst
      U := U
      finH := inferInstance
      finN := inferInstance
      nonN := by
        obtain ⟨l, -⟩ := hι (fun _ => ⟨0, hr⟩)
        exact ⟨⟨l.idxFun, l.proper⟩⟩
      pos_U := fun u s hs j => hpos s hs j
      inj := by
        intro L v _ v' _ e
        obtain ⟨e₀, he⟩ := L.2
        rw [← hno L v e₀ he, ← hno L v' e₀ he, e] }
  refine ⟨h, ?_, ?_, ?_⟩
  · intro χ
    obtain ⟨l, k, hk⟩ := hι (fun x => χ (fun j => (j, fun e => (x e).1 j)))
    refine ⟨⟨l.idxFun, l.proper⟩, k, fun d hd => ?_⟩
    exact (congrArg χ (hU ⟨l.idxFun, l.proper⟩ ⟨d, hd⟩)).trans (hk ⟨d, hd⟩)
  · rintro _ ⟨L', d', hd', rfl⟩ L
    obtain ⟨e₀, he⟩ := L.2
    refine ⟨(w L' ⟨d', hd'⟩ e₀).1, (w L' ⟨d', hd'⟩ e₀).2, ?_⟩
    rintro v - ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h1 := (congrFun (hU L' ⟨d', hd'⟩) j).symm.trans hj
    exact (congrFun (congrArg Prod.snd h1) e₀).trans (hno L v e₀ he)
  · intro G hG hC
    rintro _ ⟨L, d, hd, rfl⟩ _ ⟨L', d', hd', rfl⟩ hne
    have h1 := hU L ⟨d, hd⟩
    have h2 := hU L' ⟨d', hd'⟩
    have h3 : ∃ e, w L ⟨d, hd⟩ e ≠ w L' ⟨d', hd'⟩ e := by
      by_contra hcon
      have h4 : w L ⟨d, hd⟩ = w L' ⟨d', hd'⟩ := funext fun e => by
        by_contra h5
        exact hcon ⟨e, h5⟩
      rw [h4] at h1
      exact hne (h1.trans h2.symm)
    obtain ⟨e, he⟩ := h3
    refine hG.down _ (hC _ (w L ⟨d, hd⟩ e).2 _ (w L' ⟨d', hd'⟩ e).2
      (fun q => he (Subtype.ext q))) _ ?_
    intro j j' hj
    have hj' := ((congrFun h1 j).symm.trans hj).trans (congrFun h2 j')
    exact congrFun (congrArg Prod.snd hj') e

theorem cpl_zero {J V Λ M : Type} [Finite M] [Finite V] {m : M → V → Λ} {C : Set (J → V)}
    {G : Set (J → J → Prop)} (hG : Admissible G) (hC : Control G C) :
    Control G (cells C (Picture.pictureZero m).f) := by
  rintro _ ⟨a, c, hc, rfl⟩ _ ⟨a', c', hc', rfl⟩ hne
  by_cases ha : a = a'
  · subst ha
    exact hG.down _ (hC c hc c' hc' (fun e => hne (by rw [e]))) _
      (fun j j' e => congrArg Prod.snd e)
  · exact hG.down _ hG.empty_mem _ (fun j j' e => ha (congrArg Prod.fst e))

theorem cpl_step {J V Λ M : Type} {m : M → V → Λ} (Q : Picture m) {C : Set (J → V)} {τ : J → Λ}
    (h : Horizontal (Q.D C τ)) {G : Set (J → J → Prop)} (hG : Admissible G)
    (hm : Control G (cells C m)) (hτ : τ ∈ cells C m) (hQ : Control G (cells C Q.f))
    (hh : Control G (Q.D C τ) → Control G (cells (Q.D C τ) h.U)) :
    Control G (cells C (Q.step h).f) := by
  intro s hs s' hs' hne
  rw [Q.cells_step h] at hs hs'
  obtain ⟨u, s, hs, rfl⟩ := hs
  obtain ⟨u', s', hs', rfl⟩ := hs'
  by_cases hu : u = u'
  · subst hu
    exact hG.down _ (hQ s hs s' hs' (fun e => hne (by rw [e]))) _
      (fun j j' e => Q.phi_inj h u e)
  have hσ := Q.lam_cells hs
  have hσ' := Q.lam_cells hs'
  by_cases e1 : Q.lam ∘ s = Q.lam ∘ s'
  · by_cases e2 : Q.lam ∘ s = τ
    · have hD : s ∈ Q.D C τ := ⟨hs, e2⟩
      have hD' : s' ∈ Q.D C τ := ⟨hs', e1.symm.trans e2⟩
      refine hG.down _ (hh (fun a ha b hb hab => hQ a ha.1 b hb.1 hab) _ (mem_cells h.U hD u) _
        (mem_cells h.U hD' u') ?_) _ ?_
      · intro e
        exact hne (by rw [Q.phi_D h hD, Q.phi_D h hD', e])
      · intro j j' e
        exact Sum.inl.inj ((congrFun (Q.phi_D h hD) j).symm.trans
          (Eq.trans e (congrFun (Q.phi_D h hD') j')))
    · refine hG.down _ (hG.comp _ (hm _ hσ _ hτ e2) _ (hm _ hτ _ hσ (Ne.symm e2))) _ ?_
      intro j j' e
      obtain ⟨hv, hv', e3⟩ := Q.phi_eq h hu e
      refine ⟨h.pos (h.U u (s j)), (Q.lam_U h hv).symm, ?_⟩
      have h4 := Q.lam_U h (u := u') hv'
      rw [← e3] at h4
      exact h4.trans (congrFun e1 j').symm
  · refine hG.down _ (hm _ hσ _ hσ' e1) _ (fun j j' e => ?_)
    have h5 := congrArg (Q.step h).lam e
    exact (Q.lam_phi h u (s j)).symm.trans (h5.trans (Q.lam_phi h u' (s' j')))

theorem lemma_cpl : LemmaCPL := by
  intro J V _ _ _ D hne hD r hr
  obtain ⟨hj, hA, hF, hG⟩ := cpl_hj D hD r hr
  have := hj.finH
  have := hj.finN
  have hτ : ∀ τ ∈ cells D hj.U, Injective τ := by
    rintro _ ⟨u, d, hd, rfl⟩ j j' e
    exact (hj.pos_U u d hd j).symm.trans ((congrArg hj.pos e).trans (hj.pos_U u d hd j'))
  have hs : ∀ (Q : Picture hj.U) (T : Set (J → hj.H)), T ⊆ cells D hj.U →
      (Clean D Q.f ∧ ∀ G, Admissible G → Control G D → Control G (cells D Q.f)) →
      ∀ τ ∈ T, ∃ h : Horizontal (Q.D D τ), Arrow r (Q.D D τ) h.U ∧ (Clean D (Q.step h).f ∧
        ∀ G, Admissible G → Control G D → Control G (cells D (Q.step h).f)) := by
    intro Q T hT hI τ ht
    have := Q.finV
    obtain ⟨h, h1, -, h3⟩ := cpl_hj (Q.D D τ) (Q.D_partite (hτ τ (hT ht))) r hr
    exact ⟨h, h1, Q.clean_step h hF (hT ht) hI.1, fun G hG' hGD =>
      cpl_step Q h hG' (hG G hG' hGD) (hT ht) (hI.2 G hG' hGD) (h3 G hG')⟩
  obtain ⟨Q, hI, hQ⟩ := partite_construction (m := hj.U) D r hr hA
    (fun Q _ => Clean D Q.f ∧ ∀ G, Admissible G → Control G D → Control G (cells D Q.f))
    ⟨Picture.clean_zero hne, fun G hG' hGD => cpl_zero hG' hGD⟩ hs
  let h : Horizontal D :=
    { H := Q.V
      N := Q.I
      pos := hj.pos ∘ Q.lam
      U := Q.f
      finH := Q.finV
      finN := Q.finI
      nonN := by
        obtain ⟨u⟩ := hj.nonN
        obtain ⟨i, -⟩ := Q.surj u
        exact ⟨i⟩
      pos_U := by
        intro i s hs j
        show hj.pos (Q.lam (Q.f i (s j))) = j
        rw [Q.hp]
        exact hj.pos_U _ s hs j
      inj := Q.f_injOn hj.inj }
  exact ⟨h, hQ, Q.strong hF, hI.1, hI.2⟩

def RamseyNat (k r : ℕ) : Prop := ∀ q, ∃ N, ∀ S : Finset ℕ, N ≤ S.card →
  ∀ χ : Finset ℕ → Fin r, ∃ H ⊆ S, H.card = q ∧ ∃ c, ∀ T ⊆ H, T.card = k → χ T = c

theorem ramsey_head {k r : ℕ} (hr : 0 < r) (P : RamseyNat k r) : ∀ l, ∃ N, ∀ S : Finset ℕ,
    N ≤ S.card → ∀ χ : Finset ℕ → Fin r, ∃ H ⊆ S, H.card = l ∧ ∃ g : ℕ → Fin r, ∀ x ∈ H,
      ∀ T ⊆ H, T.card = k → (∀ t ∈ T, x < t) → χ (insert x T) = g x := by
  intro l
  induction l with
  | zero => exact ⟨0, fun S _ χ => ⟨∅, by simp, rfl, fun _ => ⟨0, hr⟩, by simp⟩⟩
  | succ l ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨M, hM⟩ := P A
    refine ⟨M + 1, fun S hS χ => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hmin⟩ : ∃ x ∈ S, ∀ y ∈ S, x ≤ y :=
      ⟨S.min' hne, S.min'_mem hne, fun y hy => S.min'_le y hy⟩
    obtain ⟨H₁, h1, h2, c, hc⟩ := hM (S.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun T => χ (insert x T))
    obtain ⟨H₂, h3, h4, g, hg⟩ := hA H₁ h2.ge χ
    have hlt : ∀ y ∈ H₂, x < y := fun y hy => by
      have h5 := Finset.mem_erase.1 (h1 (h3 hy))
      exact lt_of_le_of_ne (hmin y h5.2) (Ne.symm h5.1)
    refine ⟨insert x H₂, Finset.insert_subset hx
      (fun y hy => Finset.mem_of_mem_erase (h1 (h3 hy))), ?_, update g x c, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hlt x h)), h4]
    · intro y hy T hT hTk hyT
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · rw [Function.update_self]
        exact hc T (fun t ht =>
          h3 ((Finset.mem_insert.1 (hT ht)).resolve_left (hyT t ht).ne')) hTk
      · rw [Function.update_of_ne (hlt y hy').ne']
        exact hg y hy' T (fun t ht => (Finset.mem_insert.1 (hT ht)).resolve_left
          ((hlt y hy').trans (hyT t ht)).ne') hTk hyT

theorem ramsey_nat {r : ℕ} (hr : 0 < r) (k : ℕ) : RamseyNat k r := by
  induction k with
  | zero =>
    intro q
    refine ⟨q, fun S hS χ => ?_⟩
    obtain ⟨H, h1, h2⟩ := Finset.exists_subset_card_eq hS
    exact ⟨H, h1, h2, χ ∅, fun T _ hT => by rw [Finset.card_eq_zero.1 hT]⟩
  | succ k ih =>
    intro q
    obtain ⟨N, hN⟩ := ramsey_head hr ih (r * q)
    refine ⟨N, fun S hS χ => ?_⟩
    obtain ⟨H, h1, h2, g, hg⟩ := hN S hS χ
    obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := H)
      (t := Finset.univ) (f := g) (n := q) (fun _ _ => Finset.mem_univ _)
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (by rw [Finset.card_univ, Fintype.card_fin, h2])
    obtain ⟨H', h3, h4⟩ := Finset.exists_subset_card_eq hc
    have h5 : ∀ x ∈ H', x ∈ H ∧ g x = c := fun x hx => Finset.mem_filter.1 (h3 hx)
    refine ⟨H', fun x hx => h1 (h5 x hx).1, h4, c, fun T hT hTk => ?_⟩
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    have hmem := T.min'_mem hne
    have e := hg _ (h5 _ (hT hmem)).1 (T.erase (T.min' hne))
      (fun t ht => (h5 t (hT (Finset.mem_of_mem_erase ht))).1)
      (by rw [Finset.card_erase_of_mem hmem]; omega)
      (fun t ht => T.min'_lt_of_mem_erase_min' hne ht)
    rw [Finset.insert_erase hmem] at e
    exact e.trans (h5 _ (hT hmem)).2

theorem lemma_ramsey : LemmaRamsey := by
  intro k q r hr
  obtain ⟨N, hN⟩ := ramsey_nat hr k q
  refine ⟨N, fun χ => ?_⟩
  obtain ⟨H, h1, h2, c, hc⟩ := hN (Finset.range N) (by simp)
    (fun T => χ (Finset.univ.filter (fun i : Fin N => i.val ∈ T)))
  have hmap : ∀ T : Finset (Fin N),
      Finset.univ.filter (fun i : Fin N => i.val ∈ T.map Fin.valEmbedding) = T := by
    intro T
    ext i
    rw [Finset.mem_filter, Finset.mem_map]
    exact ⟨fun ⟨_, a, ha, e⟩ => Fin.ext e ▸ ha, fun hi => ⟨Finset.mem_univ _, i, hi, rfl⟩⟩
  have hsub : ∀ T : Finset (Fin N), T ⊆ Finset.univ.filter (fun i : Fin N => i.val ∈ H) →
      T.map Fin.valEmbedding ⊆ H := by
    intro T hT x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    exact (Finset.mem_filter.1 (hT ha)).2
  refine ⟨Finset.univ.filter (fun i : Fin N => i.val ∈ H), ?_, c, ?_⟩
  · rw [← h2, ← Finset.card_map Fin.valEmbedding]
    refine congrArg Finset.card (Finset.Subset.antisymm (hsub _ (Finset.Subset.refl _)) ?_)
    intro x hx
    exact Finset.mem_map.2 ⟨⟨x, Finset.mem_range.1 (h1 hx)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  · intro T hT hTk
    have h6 := hc (T.map Fin.valEmbedding) (hsub T hT) (by rw [Finset.card_map, hTk])
    simp only [hmap] at h6
    exact h6

section Omega

variable {J Z Λ M : Type}

def OmegaInv {m : M → Z → Λ} (C : Set (J → Z)) (Q : Picture m) : Prop :=
  Strong C Q.f ∧ Clean C Q.f ∧ ∀ G, Admissible G → Control G C → Control G (cells C Q.f)

theorem omega_comp2 {G : Set (J → J → Prop)} (hG : Admissible G) {a b : J → J → Prop}
    (ha : a ∈ G ∨ ∀ j k, a j k → j = k) (hb : b ∈ G ∨ ∀ j k, b j k → j = k)
    (h : a ∈ G ∨ b ∈ G) : Relation.Comp a b ∈ G := by
  rcases h with h | h
  · rcases hb with hb | hb
    · exact hG.comp _ h _ hb
    · exact hG.down _ h _ (fun j j' ⟨k, h1, h2⟩ => hb _ _ h2 ▸ h1)
  · rcases ha with ha | ha
    · exact hG.comp _ ha _ h
    · exact hG.down _ h _ (fun j j' ⟨k, h1, h2⟩ => by rw [ha _ _ h1]; exact h2)

theorem omega_comp3 {G : Set (J → J → Prop)} (hG : Admissible G) {a b c ρ : J → J → Prop}
    (ha : a ∈ G ∨ ∀ j k, a j k → j = k) (hb : b ∈ G ∨ ∀ j k, b j k → j = k)
    (hc : c ∈ G ∨ ∀ j k, c j k → j = k) (h : a ∈ G ∨ b ∈ G ∨ c ∈ G)
    (hρ : ∀ j j', ρ j j' → ∃ k k', a j k ∧ b k k' ∧ c k' j') : ρ ∈ G := by
  have hab : Relation.Comp a b ∈ G ∨ ∀ j k, Relation.Comp a b j k → j = k := by
    by_cases h' : a ∈ G ∨ b ∈ G
    · exact Or.inl (omega_comp2 hG ha hb h')
    · refine Or.inr ?_
      rintro j l ⟨k, h1, h2⟩
      exact ((ha.resolve_left fun x => h' (Or.inl x)) _ _ h1).trans
        ((hb.resolve_left fun x => h' (Or.inr x)) _ _ h2)
  refine hG.down (Relation.Comp (Relation.Comp a b) c) (omega_comp2 hG hab hc ?_) ρ ?_
  · rcases h with h | h | h
    · exact Or.inl (omega_comp2 hG ha hb (Or.inl h))
    · exact Or.inl (omega_comp2 hG ha hb (Or.inr h))
    · exact Or.inr h
  · intro j j' e
    obtain ⟨k, k', h1, h2, h3⟩ := hρ j j' e
    exact ⟨k', ⟨k, h1, h2⟩, h3⟩

theorem omega_zero [Finite M] [Finite Z] {m : M → Z → Λ} {C : Set (J → Z)} (hC : C.Nonempty) :
    OmegaInv C (Picture.pictureZero m) := by
  refine ⟨?_, Picture.clean_zero hC, ?_⟩
  · rintro _ ⟨a, c, hc, rfl⟩ i
    exact ⟨c, hc, fun z _ ⟨j, hj⟩ => ⟨j, congrArg Prod.snd hj⟩⟩
  · rintro G hA hG _ ⟨a, c, hc, rfl⟩ _ ⟨a', c', hc', rfl⟩ hne
    by_cases ha : a = a'
    · subst ha
      exact hA.down _ (hG c hc c' hc' fun e => hne (by rw [e])) _
        (fun j j' e => congrArg Prod.snd e)
    · exact hA.down _ hA.empty_mem _ (fun j j' e => ha (congrArg Prod.fst e))

theorem omega_step {m : M → Z → Λ} {C : Set (J → Z)} {τ : J → Λ} (Q : Picture m)
    (h : Horizontal (Q.D C τ)) (hτ : Injective τ) (hL : Clean (Q.D C τ) h.U)
    (hK : ∀ G, Admissible G → Control G (Q.D C τ) → Control G (cells (Q.D C τ) h.U))
    (hI : OmegaInv C Q) : OmegaInv C (Q.step h) := by
  obtain ⟨hF, hQ, hG⟩ := hI
  have claim : ∀ u u', u ≠ u' → ∃ E ∈ Q.D C τ, ∀ v v', Q.phi h u v = Q.phi h u' v' →
      v ∈ range E := by
    intro u u' hu
    obtain ⟨E, hE, H⟩ := hL u u' hu
    refine ⟨E, hE, fun v v' e => ?_⟩
    obtain ⟨hv, hv', e'⟩ := Q.phi_eq h hu e
    exact H v hv v' hv' e'
  refine ⟨?_, ?_, ?_⟩
  · rintro s hs ⟨u', i⟩
    obtain ⟨u, s₀, hs₀, rfl⟩ := (Q.cells_step h).1 hs
    by_cases hu : u' = u
    · subst hu
      obtain ⟨c, hc, H⟩ := hF s₀ hs₀ i
      exact ⟨c, hc, fun z hz ⟨j, hj⟩ => H z hz ⟨j, Q.phi_inj h u' hj⟩⟩
    · obtain ⟨E, hE, H⟩ := claim u' u hu
      obtain ⟨c, hc, H'⟩ := hF E hE.1 i
      exact ⟨c, hc, fun z hz ⟨j, hj⟩ => H' z hz (H _ (s₀ j) hj.symm)⟩
  · rintro ⟨u, i⟩ ⟨u', i'⟩ hne
    by_cases hu : u = u'
    · subst hu
      obtain ⟨c, hc, H⟩ := hQ i i' (fun e => hne (by rw [e]))
      exact ⟨c, hc, fun z hz z' hz' e => H z hz z' hz' (Q.phi_inj h u e)⟩
    · obtain ⟨E, hE, H⟩ := claim u u' hu
      obtain ⟨c, hc, H'⟩ := hF E hE.1 i
      exact ⟨c, hc, fun z hz z' _ e => H' z hz (H _ _ e)⟩
  · intro G hA hC t ht t' ht' hne
    have hq := hG G hA hC
    obtain ⟨u, s, hs, rfl⟩ := (Q.cells_step h).1 ht
    obtain ⟨u', s', hs', rfl⟩ := (Q.cells_step h).1 ht'
    by_cases hu : u = u'
    · subst hu
      exact hA.down _ (hq s hs s' hs' fun e => hne (by rw [e])) _
        (fun j j' e => Q.phi_inj h u e)
    obtain ⟨E, hE, H⟩ := claim u u' hu
    obtain ⟨E', hE', H'⟩ := claim u' u (Ne.symm hu)
    have hD := hK G hA (fun a ha b hb => hq a ha.1 b hb.1)
    have hP := Q.D_partite (C := C) hτ
    have h1 : s ≠ E → rel s E ∈ G := hq s hs E hE.1
    have h2 : h.U u ∘ E ≠ h.U u' ∘ E' → rel (h.U u ∘ E) (h.U u' ∘ E') ∈ G :=
      hD _ (mem_cells h.U hE u) _ (mem_cells h.U hE' u')
    have h3 : E' ≠ s' → rel E' s' ∈ G := hq E' hE'.1 s' hs'
    refine omega_comp3 hA (a := rel s E) (b := rel (h.U u ∘ E) (h.U u' ∘ E'))
      (c := rel E' s') ?_ ?_ ?_ ?_ ?_
    · by_cases e : s = E
      · subst e; exact Or.inr (hP s hE s hE)
      · exact Or.inl (h1 e)
    · by_cases e : h.U u ∘ E = h.U u' ∘ E'
      · refine Or.inr fun j k e' => ?_
        rw [← h.pos_U u E hE j, ← h.pos_U u' E' hE' k]
        exact congrArg h.pos e'
      · exact Or.inl (h2 e)
    · by_cases e : E' = s'
      · subst e; exact Or.inr (hP E' hE' E' hE')
      · exact Or.inl (h3 e)
    · by_contra hn
      have e1 : s = E := by_contra fun e => hn (Or.inl (h1 e))
      have e2 := by_contra fun e => hn (Or.inr (Or.inl (h2 e)))
      have e3 : E' = s' := by_contra fun e => hn (Or.inr (Or.inr (h3 e)))
      subst e1; subst e3
      refine hne ?_
      rw [Q.phi_D h hE, Q.phi_D h hE', e2]
    · intro j j' e
      obtain ⟨k, hk⟩ := H _ _ e
      obtain ⟨k', hk'⟩ := H' _ _ e.symm
      refine ⟨k, k', hk.symm, ?_, hk'⟩
      have e' := (Q.phi_eq h hu e).2.2
      rw [← hk, ← hk'] at e'
      exact e'

end Omega

section Vertical

variable {J Z : Type}

theorem omega_up [Finite Z] [LinearOrder Z] {N : ℕ} (H : Finset (Fin N))
    (hH : H.card = Nat.card Z) : ∃ g : Z → Fin N, StrictMono g ∧ ∀ z, g z ∈ H := by
  have := Fintype.ofFinite Z
  have e : Fintype.card Z = Nat.card Z := Nat.card_eq_fintype_card.symm
  let g : Z ↪o Fin N :=
    (Fintype.orderIsoFinOfCardEq Z e).symm.toOrderEmbedding.trans (H.orderEmbOfFin hH)
  exact ⟨g, g.strictMono, fun z => H.orderEmbOfFin_mem hH _⟩

theorem omega_ramsey [Finite J] [Finite Z] [LinearOrder J] [LinearOrder Z] {C : Set (J → Z)}
    (hC : ∀ c ∈ C, StrictMono c) {r N : ℕ} (hr : 0 < r)
    (hN : Ramsey (Nat.card J) (Nat.card Z) r N) :
    Arrow r C (fun g : {g : Z → Fin N // StrictMono g} => g.1) := by
  classical
  have := Fintype.ofFinite J
  intro χ
  obtain ⟨H, hH, k, hk⟩ := hN (fun T =>
    if h : ∃ s : J → Fin N, StrictMono s ∧ Finset.univ.image s = T then χ h.choose else ⟨0, hr⟩)
  obtain ⟨g, hg, hgH⟩ := omega_up H hH
  refine ⟨⟨g, hg⟩, k, fun c hc => ?_⟩
  have hs : StrictMono (g ∘ c) := hg.comp (hC c hc)
  have hT : ∃ s : J → Fin N, StrictMono s ∧
      Finset.univ.image s = Finset.univ.image (g ∘ c) := ⟨_, hs, rfl⟩
  have h1 := hk (Finset.univ.image (g ∘ c))
    (by intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact hgH _)
    (by rw [Finset.card_image_of_injective _ hs.injective, Finset.card_univ,
      Nat.card_eq_fintype_card])
  simp only [dite_eq_left hT] at h1
  have e : hT.choose = g ∘ c := by
    refine (StrictMono.range_inj_of_wellFoundedLT hT.choose_spec.1 hs).1 ?_
    have := congrArg (fun T : Finset (Fin N) => (T : Set (Fin N))) hT.choose_spec.2
    simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using this
  rw [← h1, e]

theorem lemma_omega (hCPL : LemmaCPL) : LemmaOmega := by
  intro J Z _ _ _ _ C hne hmono r hr N hN
  rcases isEmpty_or_nonempty J with hJ | hJ
  · obtain ⟨H, hH, -⟩ := hN (fun _ => ⟨0, hr⟩)
    obtain ⟨g, hg, -⟩ := omega_up H hH
    obtain ⟨c, hc⟩ := hne
    refine ⟨Fin N, Unit, fun _ => g, id, inferInstance, inferInstance, inferInstance,
      fun _ => hg, ?_, ?_, ?_, ?_⟩
    · exact fun χ => ⟨(), χ (g ∘ c), fun c' _ => congrArg χ (Subsingleton.elim _ _)⟩
    · exact fun _ _ _ => ⟨c, hc, fun z ⟨_, _, j, _⟩ => isEmptyElim j⟩
    · exact fun i i' h => absurd (Subsingleton.elim i i') h
    · exact fun G _ _ s _ s' _ h => absurd (Subsingleton.elim s s') h
  · let m : {g : Z → Fin N // StrictMono g} → Z → Fin N := fun g => g.1
    have hs : ∀ (Q : Picture m) (T : Set (J → Fin N)), T ⊆ cells C m → OmegaInv C Q → ∀ τ ∈ T,
        ∃ h : Horizontal (Q.D C τ), Arrow r (Q.D C τ) h.U ∧ OmegaInv C (Q.step h) := by
      intro Q T hT hI τ hτ
      have hi : Injective τ := by
        obtain ⟨a, c, hc, rfl⟩ := hT hτ
        exact (a.2.comp (hmono c hc)).injective
      have := Q.finV
      obtain ⟨h, h1, -, h3, h4⟩ :=
        hCPL J Q.V (Q.D C τ) (Q.D_nonempty (hT hτ)) (Q.D_partite hi) r hr
      exact ⟨h, h1, omega_step Q h hi h3 h4 hI⟩
    obtain ⟨Q, ⟨hF, hL, hG⟩, hA⟩ := partite_construction (m := m) C r hr
      (omega_ramsey hmono hr hN) (fun Q _ => OmegaInv C Q) (omega_zero hne) hs
    obtain ⟨i, -⟩ := hA (fun _ => ⟨0, hr⟩)
    refine ⟨Q.V, Q.I, Q.f, Q.lam, Q.finV, Q.finI, ⟨i⟩, fun i => ?_, hA, hF, hL, hG⟩
    have e : Q.lam ∘ Q.f i = m (Q.p i) := funext (Q.hp i)
    rw [e]
    exact (Q.p i).2

end Vertical

section XiTemplate

theorem xi_pigeonhole (T R : Type) [Finite T] [Finite R] :
    ∃ k, ∀ g : Fin k → R, ∃ (e : T ↪ Fin k) (c : R), ∀ a, g (e a) = c := by
  classical
  have := Fintype.ofFinite T
  have := Fintype.ofFinite R
  refine ⟨Fintype.card R * Fintype.card T + 1, fun g => ?_⟩
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g (n := Fintype.card T) (by simp)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := {x // g x = c})
    (by rw [Fintype.card_subtype]; exact hc.le)
  exact ⟨e.trans (Embedding.subtype _), c, fun a => (e a).2⟩

theorem xi_fin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

abbrev XiJ (A B : Type) : Type := (A × B) ⊕ B

abbrev XiQ (V A B : Type) : Type := (V ↪ A) × (V ↪ B)

abbrev XiZ (V A B : Type) : Type := XiQ V A B × (V ⊕ V ⊕ V × XiJ A B)

variable {V A B : Type} {D : Set (Fin 3 → V)}

open Classical in
noncomputable def xiC (D : Set (Fin 3 → V)) (q : XiQ V A B) (y : V) : XiJ A B → XiZ V A B
  | Sum.inl p => (q, if h : ∃ d ∈ D, d 2 = y ∧ q.1 (d 0) = p.1 ∧ q.2 (d 1) = p.2 then
      Sum.inl (h.choose 0) else Sum.inr (Sum.inr (y, Sum.inl p)))
  | Sum.inr b => (q, if h : ∃ d ∈ D, d 2 = y ∧ q.2 (d 1) = b then
      Sum.inr (Sum.inl (h.choose 1)) else Sum.inr (Sum.inr (y, Sum.inr b)))

def xiCells (A B : Type) (D : Set (Fin 3 → V)) : Set (XiJ A B → XiZ V A B) :=
  {c | ∃ q y, c = xiC D q y}

theorem xiC_cases (D : Set (Fin 3 → V)) (q : XiQ V A B) (y : V) (j : XiJ A B) :
    (∃ d ∈ D, d 2 = y ∧ j = Sum.inl (q.1 (d 0), q.2 (d 1)) ∧ xiC D q y j = (q, Sum.inl (d 0))) ∨
    (∃ d ∈ D, d 2 = y ∧ j = Sum.inr (q.2 (d 1)) ∧
      xiC D q y j = (q, Sum.inr (Sum.inl (d 1)))) ∨
    xiC D q y j = (q, Sum.inr (Sum.inr (y, j))) := by
  classical
  rcases j with p | b
  · by_cases h : ∃ d ∈ D, d 2 = y ∧ q.1 (d 0) = p.1 ∧ q.2 (d 1) = p.2
    · refine Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, ?_, ?_⟩
      · rw [h.choose_spec.2.2.1, h.choose_spec.2.2.2]
      · exact congrArg (Prod.mk q) (dite_eq_left h)
    · exact Or.inr (Or.inr (congrArg (Prod.mk q) (dite_eq_right h)))
  · by_cases h : ∃ d ∈ D, d 2 = y ∧ q.2 (d 1) = b
    · refine Or.inr (Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, ?_, ?_⟩)
      · rw [h.choose_spec.2.2]
      · exact congrArg (Prod.mk q) (dite_eq_left h)
    · exact Or.inr (Or.inr (congrArg (Prod.mk q) (dite_eq_right h)))

theorem xiC_x {d : Fin 3 → V} (hd : d ∈ D) (q : XiQ V A B) :
    xiC D q (d 2) (Sum.inl (q.1 (d 0), q.2 (d 1))) = (q, Sum.inl (d 0)) := by
  have h : ∃ e ∈ D, e 2 = d 2 ∧ q.1 (e 0) = q.1 (d 0) ∧ q.2 (e 1) = q.2 (d 1) :=
    ⟨d, hd, rfl, rfl, rfl⟩
  have e : xiC D q (d 2) (Sum.inl (q.1 (d 0), q.2 (d 1))) = (q, Sum.inl (h.choose 0)) :=
    congrArg (Prod.mk q) (dite_eq_left h)
  rw [e, q.1.injective h.choose_spec.2.2.1]

theorem xiC_n {d : Fin 3 → V} (hd : d ∈ D) (q : XiQ V A B) :
    xiC D q (d 2) (Sum.inr (q.2 (d 1))) = (q, Sum.inr (Sum.inl (d 1))) := by
  have h : ∃ e ∈ D, e 2 = d 2 ∧ q.2 (e 1) = q.2 (d 1) := ⟨d, hd, rfl, rfl⟩
  have e : xiC D q (d 2) (Sum.inr (q.2 (d 1))) = (q, Sum.inr (Sum.inl (h.choose 1))) :=
    congrArg (Prod.mk q) (dite_eq_left h)
  rw [e, q.2.injective h.choose_spec.2.2]

theorem xiC_fst (D : Set (Fin 3 → V)) (q : XiQ V A B) (y : V) (j : XiJ A B) :
    (xiC D q y j).1 = q := by cases j <;> rfl

theorem xi_inv0 {q q' : XiQ V A B} {y x : V} {j : XiJ A B}
    (h : xiC D q y j = (q', Sum.inl x)) :
    ∃ d ∈ D, d 2 = y ∧ d 0 = x ∧ j = Sum.inl (q.1 (d 0), q.2 (d 1)) := by
  rcases xiC_cases D q y j with ⟨d, hd, h2, hj, e⟩ | ⟨d, hd, h2, hj, e⟩ | e
  · exact ⟨d, hd, h2, Sum.inl.inj (congrArg Prod.snd (e.symm.trans h)), hj⟩
  · cases congrArg Prod.snd (e.symm.trans h)
  · cases congrArg Prod.snd (e.symm.trans h)

theorem xi_inv1 {q q' : XiQ V A B} {y x : V} {j : XiJ A B}
    (h : xiC D q y j = (q', Sum.inr (Sum.inl x))) :
    ∃ d ∈ D, d 2 = y ∧ d 1 = x ∧ j = Sum.inr (q.2 (d 1)) := by
  rcases xiC_cases D q y j with ⟨d, hd, h2, hj, e⟩ | ⟨d, hd, h2, hj, e⟩ | e
  · cases congrArg Prod.snd (e.symm.trans h)
  · exact ⟨d, hd, h2, Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd (e.symm.trans h))), hj⟩
  · cases Sum.inr.inj (congrArg Prod.snd (e.symm.trans h))

theorem xi_common {q q' : XiQ V A B} {y y' : V} {j j' : XiJ A B}
    (h : xiC D q y j = xiC D q' y' j') : q = q' ∧
      ((∃ d ∈ D, ∃ d' ∈ D, d 2 = y ∧ d' 2 = y' ∧ d 0 = d' 0 ∧
        j = Sum.inl (q.1 (d 0), q.2 (d 1)) ∧ j' = Sum.inl (q'.1 (d' 0), q'.2 (d' 1))) ∨
      (∃ d ∈ D, ∃ d' ∈ D, d 2 = y ∧ d' 2 = y' ∧ d 1 = d' 1 ∧
        j = Sum.inr (q.2 (d 1)) ∧ j' = Sum.inr (q'.2 (d' 1))) ∨ (y = y' ∧ j = j')) := by
  have hq : q = q' := by rw [← xiC_fst D q y j, h, xiC_fst]
  refine ⟨hq, ?_⟩
  rcases xiC_cases D q y j with ⟨d, hd, h2, hj, e⟩ | ⟨d, hd, h2, hj, e⟩ | e
  · obtain ⟨d', hd', h2', h0, hj'⟩ := xi_inv0 (h.symm.trans e)
    exact Or.inl ⟨d, hd, d', hd', h2, h2', h0.symm, hj, hj'⟩
  · obtain ⟨d', hd', h2', h0, hj'⟩ := xi_inv1 (h.symm.trans e)
    exact Or.inr (Or.inl ⟨d, hd, d', hd', h2, h2', h0.symm, hj, hj'⟩)
  · rcases xiC_cases D q' y' j' with ⟨d, hd, h2, hj, e'⟩ | ⟨d, hd, h2, hj, e'⟩ | e'
    · cases congrArg Prod.snd (e.symm.trans (h.trans e'))
    · cases Sum.inr.inj (congrArg Prod.snd (e.symm.trans (h.trans e')))
    · have := Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd (e.symm.trans (h.trans e'))))
      exact Or.inr (Or.inr ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)

theorem xi_unique (hD : Good D) {d d' : Fin 3 → V} (hd : d ∈ D) (hd' : d' ∈ D) (h2 : d 2 = d' 2)
    (h0 : d 0 = d' 0) : d 1 = d' 1 := hD.1 d' hd' d hd d' hd' h0.symm h2 rfl

theorem xiC_inj (hD : Good D) (q : XiQ V A B) (y : V) : Injective (xiC D q y) := by
  intro j j' h
  rcases (xi_common h).2 with ⟨d, hd, d', hd', h2, h2', h0, hj, hj'⟩ |
    ⟨d, hd, d', hd', h2, h2', h1, hj, hj'⟩ | ⟨_, h⟩
  · rw [hj, hj', h0, xi_unique hD hd hd' (h2.trans h2'.symm) h0]
  · rw [hj, hj', h1]
  · exact h

theorem xi_cont (hP : Partite D) (hD : Good D) {e : Fin 3 → V} (he : e ∈ D) {q : XiQ V A B}
    {y y₁ : V} (h : ∀ j, xiC D q y j ∈ range (xiC D q y₁)) : y = y₁ := by
  by_contra hne
  obtain ⟨j₁, e₁⟩ := h (Sum.inl (q.1 (e 0), q.2 (e 0)))
  obtain ⟨j₂, e₂⟩ := h (Sum.inl (q.1 (e 0), q.2 (e 1)))
  rcases (xi_common e₁.symm).2 with ⟨d, hd, _, _, h2, _, _, hj, _⟩ |
    ⟨d, _, _, _, _, _, _, hj, _⟩ | ⟨h, _⟩
  · rcases (xi_common e₂.symm).2 with ⟨d', hd', _, _, h2', _, _, hj', _⟩ |
      ⟨d, _, _, _, _, _, _, hj', _⟩ | ⟨h, _⟩
    · have p := Sum.inl.inj hj
      have p' := Sum.inl.inj hj'
      have h0 : d 0 = d' 0 :=
        q.1.injective ((congrArg Prod.fst p).symm.trans (congrArg Prod.fst p'))
      have h1 := xi_unique hD hd hd' (h2.trans h2'.symm) h0
      have h3 : q.2 (e 0) = q.2 (e 1) :=
        (congrArg Prod.snd p).trans ((congrArg q.2 h1).trans (congrArg Prod.snd p').symm)
      exact absurd (hP e he e he 0 1 (q.2.injective h3)) (by decide)
    · cases hj'
    · exact hne h
  · cases hj
  · exact hne h

def XiG (A B : Type) : Set (XiJ A B → XiJ A B → Prop) :=
  {ρ | (∀ p b, ¬ ρ (Sum.inl p) (Sum.inr b) ∧ ¬ ρ (Sum.inr b) (Sum.inl p)) ∧
    (∀ p p' t t', ρ (Sum.inl p) (Sum.inl t) → ρ (Sum.inl p') (Sum.inl t') → p = p' ∧ t = t') ∧
    ∀ p t b, ρ (Sum.inl p) (Sum.inl t) → ρ (Sum.inr p.2) (Sum.inr b) → b = t.2}

theorem xiG_adm (A B : Type) : Admissible (XiG A B) where
  empty_mem := ⟨fun _ _ => ⟨id, id⟩, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  down ρ hρ σ h := ⟨fun p b => ⟨fun k => (hρ.1 p b).1 (h _ _ k), fun k => (hρ.1 p b).2 (h _ _ k)⟩,
    fun p p' t t' k k' => hρ.2.1 p p' t t' (h _ _ k) (h _ _ k'),
    fun p t b k k' => hρ.2.2 p t b (h _ _ k) (h _ _ k')⟩
  comp ρ hρ σ hσ := by
    refine ⟨fun p b => ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨m | m, h, h'⟩
      · exact (hσ.1 _ _).1 h'
      · exact (hρ.1 _ _).1 h
    · rintro ⟨m | m, h, h'⟩
      · exact (hρ.1 _ _).2 h
      · exact (hσ.1 _ _).2 h'
    · rintro p p' t t' ⟨m | m, h, h'⟩ ⟨n | n, k, k'⟩
      · obtain ⟨h1, rfl⟩ := hρ.2.1 _ _ _ _ h k
        exact ⟨h1, (hσ.2.1 _ _ _ _ h' k').2⟩
      · exact absurd k (hρ.1 _ _).1
      · exact absurd h (hρ.1 _ _).1
      · exact absurd h (hρ.1 _ _).1
    · rintro p t b ⟨m | m, h, h'⟩ ⟨n | n, k, k'⟩
      · exact absurd k (hρ.1 _ _).2
      · obtain rfl := hρ.2.2 _ _ _ h k
        exact hσ.2.2 _ _ _ h' k'
      · exact absurd h (hρ.1 _ _).1
      · exact absurd h (hρ.1 _ _).1

theorem xi_control (hD : Good D) : Control (XiG A B) (xiCells A B D) := by
  rintro _ ⟨q, y, rfl⟩ _ ⟨q', y', rfl⟩ hne
  have hy : q = q' → y ≠ y' := by rintro rfl rfl; exact hne rfl
  refine ⟨fun p b => ⟨fun h => ?_, fun h => ?_⟩, fun p p' t t' h h' => ?_, fun p t b h h' => ?_⟩
  · rcases (xi_common h).2 with ⟨_, _, _, _, _, _, _, _, hj⟩ | ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨_, hj⟩ <;>
      cases hj
  · rcases (xi_common h).2 with ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, _, _, _, _, hj⟩ | ⟨_, hj⟩ <;>
      cases hj
  · obtain ⟨hq, h⟩ := xi_common h
    have hyy := hy hq
    subst hq
    rcases h with ⟨d, hd, d', hd', h2, h2', h0, hj, hj'⟩ | ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨h, _⟩
    · rcases (xi_common h').2 with ⟨e, he, e', he', k2, k2', k0, hk, hk'⟩ |
        ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨h, _⟩
      · rcases hD.2 d hd d' hd' e he e' he' h0 k0 (h2.trans k2.symm) (h2'.trans k2'.symm) with a | a
        · have a' : d' 0 = e' 0 := h0.symm.trans (a.trans k0)
          rw [Sum.inl.inj hj, Sum.inl.inj hj', Sum.inl.inj hk, Sum.inl.inj hk', a, a',
            xi_unique hD hd he (h2.trans k2.symm) a, xi_unique hD hd' he' (h2'.trans k2'.symm) a']
          exact ⟨rfl, rfl⟩
        · exact absurd (h2.symm.trans (a.trans h2')) hyy
      · cases hj
      · exact absurd h hyy
    · cases hj
    · exact absurd h hyy
  · obtain ⟨hq, h⟩ := xi_common h
    have hyy := hy hq
    subst hq
    rcases h with ⟨d, hd, d', hd', h2, h2', h0, hj, hj'⟩ | ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨h, _⟩
    · rcases (xi_common h').2 with ⟨_, _, _, _, _, _, _, hk, _⟩ |
        ⟨e, he, e', he', k2, k2', k1, hk, hk'⟩ | ⟨h, _⟩
      · cases hk
      · have a : d 1 = e 1 := q.2.injective
          ((congrArg Prod.snd (Sum.inl.inj hj)).symm.trans (Sum.inr.inj hk))
        have b := hD.1 d hd d' hd' e' he' h0 (h2'.trans k2'.symm) (a.trans k1)
        rw [Sum.inr.inj hk', Sum.inl.inj hj', b, a, k1]
      · exact absurd h hyy
    · cases hj
    · exact absurd h hyy

end XiTemplate

section XiOrder

variable {V : Type} {D : Set (Fin 3 → V)} {k₁ k₂ : ℕ}

def xiKJ (k₁ k₂ : ℕ) : XiJ (Fin k₁) (Fin k₂) → ℕ ×ₗ ℕ
  | Sum.inl p => toLex (p.1.1, p.2.1)
  | Sum.inr b => toLex (k₁ + b.1, 0)

open Classical in
noncomputable def xiKZ (D : Set (Fin 3 → V)) : XiZ V (Fin k₁) (Fin k₂) → ℕ ×ₗ ℕ
  | (q, Sum.inl x) => toLex ((q.1 x).1, k₂)
  | (q, Sum.inr (Sum.inl v)) => toLex (k₁ + (q.2 v).1, 0)
  | (q, Sum.inr (Sum.inr (y, Sum.inl p))) => toLex (p.1.1,
      if ∃ d ∈ D, d 2 = y ∧ q.1 (d 0) = p.1 ∧ p.2 < q.2 (d 1) then p.2.1 else k₂ + 1 + p.2.1)
  | (_, Sum.inr (Sum.inr (_, Sum.inr b))) => toLex (k₁ + b.1, 0)

theorem xiKJ_inj (k₁ k₂ : ℕ) : Injective (xiKJ k₁ k₂) := by
  rintro (p | b) (p' | b') h
  · have h1 : p.1.1 = p'.1.1 := congrArg (fun t => (ofLex t).1) h
    have h2 : p.2.1 = p'.2.1 := congrArg (fun t => (ofLex t).2) h
    exact congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
  · have h1 : p.1.1 = k₁ + b'.1 := congrArg (fun t => (ofLex t).1) h
    have := p.1.2
    omega
  · have h1 : k₁ + b.1 = p'.1.1 := congrArg (fun t => (ofLex t).1) h
    have := p'.1.2
    omega
  · have h1 : k₁ + b.1 = k₁ + b'.1 := congrArg (fun t => (ofLex t).1) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem xiKZ_r (q : XiQ V (Fin k₁) (Fin k₂)) (y : V) (b : Fin k₂) :
    xiKZ D (xiC D q y (Sum.inr b)) = toLex (k₁ + b.1, 0) := by
  rcases xiC_cases D q y (Sum.inr b) with ⟨d, _, _, h, _⟩ | ⟨d, _, _, h, e⟩ | e
  · cases h
  · have := Sum.inr.inj h
    subst this
    exact congrArg (xiKZ D) e
  · exact congrArg (xiKZ D) e

theorem xiKZ_l1 (q : XiQ V (Fin k₁) (Fin k₂)) (y : V) (p : Fin k₁ × Fin k₂) :
    (ofLex (xiKZ D (xiC D q y (Sum.inl p)))).1 = p.1.1 := by
  rcases xiC_cases D q y (Sum.inl p) with ⟨d, _, _, h, e⟩ | ⟨d, _, _, h, _⟩ | e
  · have := Sum.inl.inj h
    subst this
    exact congrArg (fun z => (ofLex (xiKZ D z)).1) e
  · cases h
  · exact congrArg (fun z => (ofLex (xiKZ D z)).1) e

theorem xiKZ_l2 (q : XiQ V (Fin k₁) (Fin k₂)) (y : V) (p : Fin k₁ × Fin k₂) :
    ((∃ d ∈ D, d 2 = y ∧ p = (q.1 (d 0), q.2 (d 1))) ∧
      (ofLex (xiKZ D (xiC D q y (Sum.inl p)))).2 = k₂) ∨
    ((∃ d ∈ D, d 2 = y ∧ q.1 (d 0) = p.1 ∧ p.2 < q.2 (d 1)) ∧
      (ofLex (xiKZ D (xiC D q y (Sum.inl p)))).2 = p.2.1) ∨
    ((¬ ∃ d ∈ D, d 2 = y ∧ q.1 (d 0) = p.1 ∧ p.2 < q.2 (d 1)) ∧
      (ofLex (xiKZ D (xiC D q y (Sum.inl p)))).2 = k₂ + 1 + p.2.1) := by
  classical
  rcases xiC_cases D q y (Sum.inl p) with ⟨d, hd, h2, h, e⟩ | ⟨d, _, _, h, _⟩ | e
  · exact Or.inl ⟨⟨d, hd, h2, Sum.inl.inj h⟩, congrArg (fun z => (ofLex (xiKZ D z)).2) e⟩
  · cases h
  · by_cases h : ∃ d ∈ D, d 2 = y ∧ q.1 (d 0) = p.1 ∧ p.2 < q.2 (d 1)
    · exact Or.inr (Or.inl ⟨h, (congrArg (fun z => (ofLex (xiKZ D z)).2) e).trans (ite_eq_left h)⟩)
    · exact Or.inr (Or.inr ⟨h, (congrArg (fun z => (ofLex (xiKZ D z)).2) e).trans (ite_eq_right h)⟩)

theorem xiKZ_row (hD : Good D) (q : XiQ V (Fin k₁) (Fin k₂)) (y : V) {p p' : Fin k₁ × Fin k₂}
    (h1 : p.1 = p'.1) (h2 : p.2 < p'.2) : (ofLex (xiKZ D (xiC D q y (Sum.inl p)))).2 <
      (ofLex (xiKZ D (xiC D q y (Sum.inl p')))).2 := by
  have l := p.2.2
  have l' : p.2.1 < p'.2.1 := h2
  rcases xiKZ_l2 (D := D) q y p with ⟨⟨d, hd, d2, rfl⟩, e⟩ | ⟨⟨d, hd, d2, d0, d1⟩, e⟩ | ⟨n, e⟩ <;>
  rcases xiKZ_l2 (D := D) q y p' with ⟨⟨d', hd', d2', rfl⟩, e'⟩ | ⟨⟨d', hd', d2', d0', d1'⟩, e'⟩ |
    ⟨n', e'⟩
  · have := xi_unique hD hd hd' (d2.trans d2'.symm) (q.1.injective h1)
    exact absurd h2 (by simp only [this]; exact lt_irrefl _)
  · have := xi_unique hD hd hd' (d2.trans d2'.symm) (q.1.injective (h1.trans d0'.symm))
    rw [← this] at d1'
    exact absurd (h2.trans d1') (lt_irrefl _)
  · omega
  · omega
  · omega
  · omega
  · exact absurd ⟨d', hd', d2', h1.symm, h2⟩ n
  · exact absurd ⟨d', hd', d2', d0'.trans h1.symm, h2.trans d1'⟩ n
  · omega

theorem xi_mono (hD : Good D) (q : XiQ V (Fin k₁) (Fin k₂)) (y : V)
    {j j' : XiJ (Fin k₁) (Fin k₂)} (h : xiKJ k₁ k₂ j < xiKJ k₁ k₂ j') :
    xiKZ D (xiC D q y j) < xiKZ D (xiC D q y j') := by
  rw [Prod.Lex.lt_iff]
  rcases j with p | b <;> rcases j' with p' | b'
  · rw [xiKZ_l1, xiKZ_l1]
    rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, xiKZ_row hD q y (Fin.ext h) h'⟩
  · rw [xiKZ_l1, xiKZ_r]
    exact Or.inl (lt_of_lt_of_le p.1.2 (Nat.le_add_right _ _))
  · have h' : k₁ + b.1 ≤ p'.1.1 := by
      rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have := p'.1.2
    omega
  · rw [xiKZ_r, xiKZ_r]
    exact Prod.Lex.toLex_lt_toLex.1 h

end XiOrder

section XiHorizontal

variable {V A B W I : Type} {D : Set (Fin 3 → V)} {f : I → XiZ V A B → W}

structure XiSystem (D : Set (Fin 3 → V)) (f : I → XiZ V A B → W) : Prop where
  inj : ∀ i, Injective (f i)
  strong : Strong (xiCells A B D) f
  clean : Clean (xiCells A B D) f
  ctrl : Control (XiG A B) (cells (xiCells A B D) f)

abbrev XiCell (D : Set (Fin 3 → V)) (f : I → XiZ V A B → W) : Type :=
  {e : XiJ A B → W // e ∈ cells (xiCells A B D) f}

abbrev XiH (D : Set (Fin 3 → V)) (f : I → XiZ V A B → W) : Type := W ⊕ W ⊕ XiCell D f

noncomputable def xiCopy (D : Set (Fin 3 → V)) (f : I → XiZ V A B → W) (u : I × XiQ V A B) (y : V) : XiCell D f :=
  ⟨f u.1 ∘ xiC D u.2 y, u.1, _, ⟨u.2, y, rfl⟩, rfl⟩

open Classical in
noncomputable def xiU (D : Set (Fin 3 → V)) (f : I → XiZ V A B → W) (u : I × XiQ V A B) (v : V) :
    XiH D f :=
  if ∃ d ∈ D, d 0 = v then Sum.inl (f u.1 (u.2, Sum.inl v))
  else if ∃ d ∈ D, d 1 = v then Sum.inr (Sum.inl (f u.1 (u.2, Sum.inr (Sum.inl v))))
  else Sum.inr (Sum.inr (xiCopy D f u v))

def xiPos : XiH D f → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

def xiTriple (e : XiCell D f) (p : A × B) : Fin 3 → XiH D f :=
  ![Sum.inl (e.1 (Sum.inl p)), Sum.inr (Sum.inl (e.1 (Sum.inr p.2))), Sum.inr (Sum.inr e)]

def xiE (D : Set (Fin 3 → V)) (f : I → XiZ V A B → W) : Set (Fin 3 → XiH D f) :=
  {s | ∃ e p, s = xiTriple e p}

theorem xiU_0 {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) :
    xiU D f u (d 0) = Sum.inl (f u.1 (u.2, Sum.inl (d 0))) := ite_eq_left ⟨d, hd, rfl⟩

theorem xiU_1 (hP : Partite D) {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) :
    xiU D f u (d 1) = Sum.inr (Sum.inl (f u.1 (u.2, Sum.inr (Sum.inl (d 1))))) :=
  (ite_eq_right (fun ⟨_, h, e⟩ => absurd (hP _ h _ hd _ _ e) (by decide))).trans
    (ite_eq_left ⟨d, hd, rfl⟩)

theorem xiU_2 (hP : Partite D) {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) :
    xiU D f u (d 2) = Sum.inr (Sum.inr (xiCopy D f u (d 2))) :=
  (ite_eq_right (fun ⟨_, h, e⟩ => absurd (hP _ h _ hd _ _ e) (by decide))).trans
    (ite_eq_right (fun ⟨_, h, e⟩ => absurd (hP _ h _ hd _ _ e) (by decide)))

theorem xiPos_U (hP : Partite D) {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) (j : Fin 3) :
    xiPos (xiU D f u (d j)) = j := by
  rcases xi_fin3 j with rfl | rfl | rfl
  · rw [xiU_0 hd]; rfl
  · rw [xiU_1 hP hd]; rfl
  · rw [xiU_2 hP hd]; rfl

theorem xiPos_triple (e : XiCell D f) (p : A × B) (j : Fin 3) : xiPos (xiTriple e p j) = j := by
  rcases xi_fin3 j with rfl | rfl | rfl <;> rfl

theorem xi_type (hP : Partite D) {u : I × XiQ V A B} {v : V} (hv : v ∈ supp D) {j : Fin 3}
    (h : xiPos (xiU D f u v) = j) : ∃ d ∈ D, d j = v := by
  obtain ⟨d, hd, k, rfl⟩ := hv
  rw [xiPos_U hP hd] at h
  exact ⟨d, hd, by rw [h]⟩

theorem xiCopy_x {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) :
    (xiCopy D f u (d 2)).1 (Sum.inl (u.2.1 (d 0), u.2.2 (d 1))) = f u.1 (u.2, Sum.inl (d 0)) :=
  congrArg (f u.1) (xiC_x hd u.2)

theorem xiCopy_n {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) :
    (xiCopy D f u (d 2)).1 (Sum.inr (u.2.2 (d 1))) = f u.1 (u.2, Sum.inr (Sum.inl (d 1))) :=
  congrArg (f u.1) (xiC_n hd u.2)

theorem xiU_comp (hP : Partite D) {d : Fin 3 → V} (hd : d ∈ D) (u : I × XiQ V A B) :
    xiU D f u ∘ d = xiTriple (xiCopy D f u (d 2)) (u.2.1 (d 0), u.2.2 (d 1)) := by
  funext j
  rcases xi_fin3 j with rfl | rfl | rfl
  · exact (xiU_0 hd u).trans (congrArg Sum.inl (xiCopy_x hd u).symm)
  · exact (xiU_1 hP hd u).trans (congrArg (Sum.inr ∘ Sum.inl) (xiCopy_n hd u).symm)
  · exact xiU_2 hP hd u

theorem xi_supp0 {d : Fin 3 → V} (hd : d ∈ D) (q : XiQ V A B) :
    (q, Sum.inl (d 0)) ∈ supp (xiCells A B D) := ⟨_, ⟨q, d 2, rfl⟩, _, xiC_x hd q⟩

theorem xi_supp1 {d : Fin 3 → V} (hd : d ∈ D) (q : XiQ V A B) :
    (q, Sum.inr (Sum.inl (d 1))) ∈ supp (xiCells A B D) := ⟨_, ⟨q, d 2, rfl⟩, _, xiC_n hd q⟩

theorem xi_suppc (q : XiQ V A B) (y : V) (j : XiJ A B) : xiC D q y j ∈ supp (xiCells A B D) :=
  ⟨_, ⟨q, y, rfl⟩, _, rfl⟩

theorem xiCopy_inj (hS : XiSystem D f) (hP : Partite D) (hD : Good D) {d : Fin 3 → V} (hd : d ∈ D)
    {u : I × XiQ V A B} {y y' : V} (h : xiCopy D f u y = xiCopy D f u y') : y = y' :=
  xi_cont hP hD hd (q := u.2) (fun j => ⟨j, (hS.inj _ (congrFun (congrArg Subtype.val h) j)).symm⟩)

theorem xi_clean (hS : XiSystem D f) {u u' : I × XiQ V A B} (hu : u ≠ u') {z z' : XiZ V A B}
    (hz : z ∈ supp (xiCells A B D)) (hz' : z' ∈ supp (xiCells A B D)) (h1 : z.1 = u.2) (h2 : z'.1 = u'.2)
    (h : f u.1 z = f u'.1 z') : ∃ y, ∀ z ∈ supp (xiCells A B D), ∀ z' ∈ supp (xiCells A B D),
      f u.1 z = f u'.1 z' → z ∈ range (xiC D u.2 y) := by
  have hi : u.1 ≠ u'.1 := by
    intro e
    rw [← e] at h
    exact hu (Prod.ext e (by rw [← h1, ← h2, hS.inj _ h]))
  obtain ⟨_, ⟨q, y, rfl⟩, H⟩ := hS.clean _ _ hi
  obtain ⟨j, hj⟩ := H z hz z' hz' h
  have : q = u.2 := by rw [← h1, ← hj, xiC_fst]
  subst this
  exact ⟨y, H⟩

theorem xi_strong (hS : XiSystem D f) (e : XiCell D f) (u : I × XiQ V A B) {z : XiZ V A B}
    (hz : z ∈ supp (xiCells A B D)) (h1 : z.1 = u.2) (h : f u.1 z ∈ range e.1) :
    ∃ y, ∀ z ∈ supp (xiCells A B D), f u.1 z ∈ range e.1 → z ∈ range (xiC D u.2 y) := by
  obtain ⟨_, ⟨q, y, rfl⟩, H⟩ := hS.strong e.1 e.2 u.1
  obtain ⟨j, hj⟩ := H z hz h
  have : q = u.2 := by rw [← h1, ← hj, xiC_fst]
  subst this
  exact ⟨y, H⟩

theorem xi_range0 {q : XiQ V A B} {y x : V} (h : (q, Sum.inl x) ∈ range (xiC D q y)) :
    ∃ d ∈ D, d 2 = y ∧ d 0 = x := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨d, hd, h2, h0, _⟩ := xi_inv0 hj
  exact ⟨d, hd, h2, h0⟩

theorem xi_range1 {q : XiQ V A B} {y x : V} (h : (q, Sum.inr (Sum.inl x)) ∈ range (xiC D q y)) :
    ∃ d ∈ D, d 2 = y ∧ d 1 = x := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨d, hd, h2, h0, _⟩ := xi_inv1 hj
  exact ⟨d, hd, h2, h0⟩

theorem xi_ctrl (hS : XiSystem D f) {e e' : XiCell D f} (h : e ≠ e') : rel e.1 e'.1 ∈ XiG A B :=
  hS.ctrl _ e.2 _ e'.2 (fun k => h (Subtype.ext k))

theorem xi_cellInj (hS : XiSystem D f) (hD : Good D) (e : XiCell D f) : Injective e.1 := by
  obtain ⟨_, i, _, ⟨q, y, rfl⟩, rfl⟩ := e
  exact (hS.inj i).comp (xiC_inj hD q y)

theorem xi_good (hS : XiSystem D f) (hD : Good D) : Good (xiE D f) := by
  constructor
  · rintro _ ⟨e, p, rfl⟩ _ ⟨e', p', rfl⟩ _ ⟨e'', p'', rfl⟩ h0 h2 h1
    have h0 : e.1 (Sum.inl p) = e'.1 (Sum.inl p') := Sum.inl.inj h0
    have h2 : e' = e'' := Sum.inr.inj (Sum.inr.inj h2)
    subst h2
    have h1 : e.1 (Sum.inr p.2) = e'.1 (Sum.inr p''.2) := Sum.inl.inj (Sum.inr.inj h1)
    refine congrArg (Sum.inr ∘ Sum.inl) (?_ : e'.1 (Sum.inr p'.2) = e.1 (Sum.inr p.2))
    by_cases h : e = e'
    · subst h
      rw [Sum.inl.inj (xi_cellInj hS hD e h0)]
    · rw [h1, (xi_ctrl hS h).2.2 p p' p''.2 h0 h1]
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, t, rfl⟩ _ ⟨c, p', rfl⟩ _ ⟨d, t', rfl⟩ h0 h0' h2 h2'
    have h0 : a.1 (Sum.inl p) = b.1 (Sum.inl t) := Sum.inl.inj h0
    have h0' : c.1 (Sum.inl p') = d.1 (Sum.inl t') := Sum.inl.inj h0'
    have h2 : a = c := Sum.inr.inj (Sum.inr.inj h2)
    have h2' : b = d := Sum.inr.inj (Sum.inr.inj h2')
    subst h2 h2'
    by_cases h : a = b
    · exact Or.inr (congrArg (Sum.inr ∘ Sum.inr) h)
    · have := ((xi_ctrl hS h).2.1 p p' t t' h0 h0').1
      subst this
      exact Or.inl rfl

theorem xi_x1_aux (hS : XiSystem D f) (hP : Partite D) (hD : Good D) (hne : D.Nonempty)
    (e : XiCell D f) (p : A × B) (u : I × XiQ V A B) : ∃ d ∈ D,
      (∀ d' ∈ D, f u.1 (u.2, Sum.inl (d' 0)) = e.1 (Sum.inl p) → d' 0 = d 0) ∧
      (∀ d' ∈ D, f u.1 (u.2, Sum.inr (Sum.inl (d' 1))) = e.1 (Sum.inr p.2) → d' 1 = d 1) ∧
      (∀ d' ∈ D, xiCopy D f u (d' 2) = e → d' 2 = d 2) := by
  have i0 : ∀ {x x' : V}, f u.1 (u.2, Sum.inl x) = f u.1 (u.2, Sum.inl x') → x = x' :=
    fun h => Sum.inl.inj (congrArg Prod.snd (hS.inj _ h))
  have i1 : ∀ {x x' : V}, f u.1 (u.2, Sum.inr (Sum.inl x)) = f u.1 (u.2, Sum.inr (Sum.inl x')) →
    x = x' := fun h => Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd (hS.inj _ h)))
  by_cases hy : ∃ d₂ ∈ D, xiCopy D f u (d₂ 2) = e
  · obtain ⟨d₂, hd₂, rfl⟩ := hy
    by_cases hx : ∃ d₀ ∈ D, f u.1 (u.2, Sum.inl (d₀ 0)) = (xiCopy D f u (d₂ 2)).1 (Sum.inl p)
    · obtain ⟨d₀, hd₀, h0⟩ := hx
      obtain ⟨d, hd, k2, k0, hp⟩ := xi_inv0 (hS.inj _ h0).symm
      refine ⟨d, hd, fun d' _ h => ?_, fun d' _ h => ?_, fun d' _ h => ?_⟩
      · rw [k0]; exact i0 (h.trans h0.symm)
      · obtain ⟨d'', _, _, l1, hp'⟩ := xi_inv1 (hS.inj _ h).symm
        rw [← l1]
        exact u.2.2.injective ((Sum.inr.inj hp').symm.trans (congrArg Prod.snd (Sum.inl.inj hp)))
      · rw [k2]; exact xiCopy_inj hS hP hD hd h
    · by_cases hn : ∃ d₁ ∈ D,
        f u.1 (u.2, Sum.inr (Sum.inl (d₁ 1))) = (xiCopy D f u (d₂ 2)).1 (Sum.inr p.2)
      · obtain ⟨d₁, hd₁, h1⟩ := hn
        obtain ⟨d, hd, k2, k1, _⟩ := xi_inv1 (hS.inj _ h1).symm
        refine ⟨d, hd, fun d' hd' h => absurd ⟨d', hd', h⟩ hx, fun d' _ h => ?_, fun d' _ h => ?_⟩
        · rw [k1]; exact i1 (h.trans h1.symm)
        · rw [k2]; exact xiCopy_inj hS hP hD hd h
      · exact ⟨d₂, hd₂, fun d' hd' h => absurd ⟨d', hd', h⟩ hx,
          fun d' hd' h => absurd ⟨d', hd', h⟩ hn, fun d' _ h => xiCopy_inj hS hP hD hd₂ h⟩
  · by_cases hx : ∃ d₀ ∈ D, f u.1 (u.2, Sum.inl (d₀ 0)) = e.1 (Sum.inl p)
    · obtain ⟨d₀, hd₀, h0⟩ := hx
      by_cases hn : ∃ d₁ ∈ D, f u.1 (u.2, Sum.inr (Sum.inl (d₁ 1))) = e.1 (Sum.inr p.2)
      · obtain ⟨d₁, hd₁, h1⟩ := hn
        obtain ⟨y, H⟩ := xi_strong hS e u (xi_supp0 hd₀ u.2) rfl ⟨_, h0.symm⟩
        obtain ⟨d, hd, rfl, k0⟩ := xi_range0 (H _ (xi_supp0 hd₀ u.2) ⟨_, h0.symm⟩)
        obtain ⟨d', hd', l2, l1⟩ := xi_range1 (H _ (xi_supp1 hd₁ u.2) ⟨_, h1.symm⟩)
        have hc := (xi_ctrl hS (e := e) (e' := xiCopy D f u (d 2))
          (fun k => hy ⟨d, hd, k.symm⟩)).2.2 p (u.2.1 (d 0), u.2.2 (d 1)) (u.2.2 (d' 1))
          (by rw [rel, xiCopy_x hd, k0, h0]) (by rw [rel, ← l2, xiCopy_n hd', l1, h1])
        have hc : d' 1 = d 1 := u.2.2.injective hc
        refine ⟨d, hd, fun d' _ h => ?_, fun d' _ h => ?_, fun d' hd' h => absurd ⟨d', hd', h⟩ hy⟩
        · rw [k0]; exact i0 (h.trans h0.symm)
        · rw [← hc, l1]; exact i1 (h.trans h1.symm)
      · exact ⟨d₀, hd₀, fun d' _ h => i0 (h.trans h0.symm),
          fun d' hd' h => absurd ⟨d', hd', h⟩ hn, fun d' hd' h => absurd ⟨d', hd', h⟩ hy⟩
    · by_cases hn : ∃ d₁ ∈ D, f u.1 (u.2, Sum.inr (Sum.inl (d₁ 1))) = e.1 (Sum.inr p.2)
      · obtain ⟨d₁, hd₁, h1⟩ := hn
        exact ⟨d₁, hd₁, fun d' hd' h => absurd ⟨d', hd', h⟩ hx,
          fun d' _ h => i1 (h.trans h1.symm), fun d' hd' h => absurd ⟨d', hd', h⟩ hy⟩
      · obtain ⟨d, hd⟩ := hne
        exact ⟨d, hd, fun d' hd' h => absurd ⟨d', hd', h⟩ hx,
          fun d' hd' h => absurd ⟨d', hd', h⟩ hn, fun d' hd' h => absurd ⟨d', hd', h⟩ hy⟩

theorem xi_x1 (hS : XiSystem D f) (hP : Partite D) (hD : Good D) (hne : D.Nonempty) :
    ∀ s ∈ xiE D f, ∀ u, ∃ d ∈ D, ∀ v ∈ supp D, xiU D f u v ∈ range s → v ∈ range d := by
  rintro _ ⟨e, p, rfl⟩ u
  obtain ⟨d, hd, H0, H1, H2⟩ := xi_x1_aux hS hP hD hne e p u
  refine ⟨d, hd, ?_⟩
  rintro _ ⟨d', hd', j, rfl⟩ ⟨k, hk⟩
  have hjk : k = j := by rw [← xiPos_triple e p k, hk, xiPos_U hP hd']
  subst hjk
  refine ⟨k, ?_⟩
  rcases xi_fin3 k with rfl | rfl | rfl
  · rw [xiU_0 hd'] at hk
    exact (H0 d' hd' (Sum.inl.inj hk).symm).symm
  · rw [xiU_1 hP hd'] at hk
    exact (H1 d' hd' (Sum.inl.inj (Sum.inr.inj hk)).symm).symm
  · rw [xiU_2 hP hd'] at hk
    exact (H2 d' hd' (Sum.inr.inj (Sum.inr.inj hk)).symm).symm

theorem xi_im0 (hP : Partite D) {e : XiCell D f} {p : A × B} {u : I × XiQ V A B}
    (h : xiTriple e p 0 ∈ xiU D f u '' supp D) :
    ∃ d ∈ D, f u.1 (u.2, Sum.inl (d 0)) = e.1 (Sum.inl p) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨d, hd, rfl⟩ := xi_type hP hv (j := 0) (by rw [h, xiPos_triple])
  rw [xiU_0 hd] at h
  exact ⟨d, hd, Sum.inl.inj h⟩

theorem xi_im2 (hP : Partite D) {e : XiCell D f} {p : A × B} {u : I × XiQ V A B}
    (h : xiTriple e p 2 ∈ xiU D f u '' supp D) : ∃ d ∈ D, xiCopy D f u (d 2) = e := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨d, hd, rfl⟩ := xi_type hP hv (j := 2) (by rw [h, xiPos_triple])
  rw [xiU_2 hP hd] at h
  exact ⟨d, hd, Sum.inr.inj (Sum.inr.inj h)⟩

theorem xi_x2 (hS : XiSystem D f) (hP : Partite D) : Neighbors D (xiU D f) (xiE D f) := by
  constructor
  · rintro u _ ⟨e, p, rfl⟩ _ ⟨e', p', rfl⟩ h2 h0 hs hs'
    have h2 : e = e' := Sum.inr.inj (Sum.inr.inj h2)
    subst h2
    obtain ⟨d, hd, k⟩ := xi_im0 hP hs
    obtain ⟨d', hd', k'⟩ := xi_im0 hP hs'
    obtain ⟨y, H⟩ := xi_strong hS e u (xi_supp0 hd u.2) rfl ⟨_, k.symm⟩
    obtain ⟨a, ha, rfl, a0⟩ := xi_range0 (H _ (xi_supp0 hd u.2) ⟨_, k.symm⟩)
    obtain ⟨b, hb, b2, b0⟩ := xi_range0 (H _ (xi_supp0 hd' u.2) ⟨_, k'.symm⟩)
    have hp : p ≠ p' := by rintro rfl; exact h0 rfl
    have r1 : e.1 (Sum.inl p) = (xiCopy D f u (a 2)).1 (Sum.inl (u.2.1 (a 0), u.2.2 (a 1))) := by
      rw [xiCopy_x ha, a0, k]
    have r2 : e.1 (Sum.inl p') = (xiCopy D f u (a 2)).1 (Sum.inl (u.2.1 (b 0), u.2.2 (b 1))) := by
      rw [← b2, xiCopy_x hb, b0, k']
    have he : e = xiCopy D f u (a 2) := by
      by_contra he
      exact hp ((xi_ctrl hS he).2.1 _ _ _ _ r1 r2).1
    subst he
    obtain ⟨c, hc, c2, c0, hj⟩ := xi_inv0 (hS.inj _ k).symm
    refine ⟨c, hc, ?_⟩
    rw [xiU_comp hP hc, c2, Sum.inl.inj hj]
  · rintro u _ ⟨e, p, rfl⟩ _ ⟨e', p', rfl⟩ h0 h2 hs hs'
    have h0 : e.1 (Sum.inl p) = e'.1 (Sum.inl p') := Sum.inl.inj h0
    obtain ⟨d, hd, rfl⟩ := xi_im2 hP hs
    obtain ⟨d', hd', rfl⟩ := xi_im2 hP hs'
    rcases (xi_common (hS.inj _ h0)).2 with ⟨c, hc, _, _, c2, _, _, hj, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨h, _⟩
    · refine ⟨c, hc, ?_⟩
      rw [xiU_comp hP hc, c2, Sum.inl.inj hj]
    · cases hj
    · exact absurd (by rw [h]; rfl) h2

theorem xi_x3 (hS : XiSystem D f) (hP : Partite D) (hD : Good D) {u u' : I × XiQ V A B} (hu : u ≠ u')
    {a a' b b' : Fin 3 → V} (ha : a ∈ D) (hb : b ∈ D) (hb' : b' ∈ D)
    (h1 : xiCopy D f u (a 2) = xiCopy D f u' (a' 2))
    (h2 : f u.1 (u.2, Sum.inr (Sum.inl (b 1))) = f u'.1 (u'.2, Sum.inr (Sum.inl (b' 1)))) :
    ∃ d ∈ D, d 2 = a 2 ∧ d 1 = b 1 := by
  obtain ⟨y, H⟩ := xi_clean hS hu (xi_supp1 hb u.2) (xi_supp1 hb' u'.2) rfl rfl h2
  have hy : a 2 = y := xi_cont hP hD ha (fun j => H _ (xi_suppc _ _ j) _ (xi_suppc u'.2 (a' 2) j)
    (congrFun (congrArg Subtype.val h1) j))
  subst hy
  exact xi_range1 (H _ (xi_supp1 hb u.2) _ (xi_supp1 hb' u'.2) h2)

theorem xi_x6 (hS : XiSystem D f) (hP : Partite D) (hD : Good D) {u u' : I × XiQ V A B} (hu : u ≠ u')
    {a a' b b' : Fin 3 → V} (ha : a ∈ D)
    (h1 : xiCopy D f u (a 2) = xiCopy D f u' (a' 2)) (h2 : xiCopy D f u (b 2) = xiCopy D f u' (b' 2)) :
    a 2 = b 2 := by
  have k1 := fun j => congrFun (congrArg Subtype.val h1) j
  have k2 := fun j => congrFun (congrArg Subtype.val h2) j
  obtain ⟨y, H⟩ := xi_clean hS hu (xi_suppc u.2 (a 2) (Sum.inr (u.2.2 (a 1))))
    (xi_suppc u'.2 (a' 2) _) (xiC_fst _ _ _ _) (xiC_fst _ _ _ _) (k1 _)
  exact (xi_cont hP hD ha (fun j => H _ (xi_suppc _ _ j) _ (xi_suppc u'.2 (a' 2) j) (k1 j))).trans
    (xi_cont hP hD ha (fun j => H _ (xi_suppc _ _ j) _ (xi_suppc u'.2 (b' 2) j) (k2 j))).symm

theorem xi_x5 (hS : XiSystem D f) (hP : Partite D) {u u' : I × XiQ V A B} (hu : u ≠ u')
    {a a' b b' : Fin 3 → V} (ha : a ∈ D) (ha' : a' ∈ D) (hb : b ∈ D) (hb' : b' ∈ D)
    (h1 : f u.1 (u.2, Sum.inl (a 0)) = f u'.1 (u'.2, Sum.inl (a' 0)))
    (h2 : f u.1 (u.2, Sum.inl (b 0)) = f u'.1 (u'.2, Sum.inl (b' 0))) (hne : a 0 ≠ b 0) :
    ∃ d ∈ D, ∃ e ∈ D, ∃ d' ∈ D, ∃ e' ∈ D, d 0 = a 0 ∧ e 0 = b 0 ∧ d 2 = e 2 ∧
      d' 0 = a' 0 ∧ e' 0 = b' 0 ∧ d' 2 = e' 2 ∧ xiU D f u (d 2) = xiU D f u' (d' 2) := by
  obtain ⟨y, H⟩ := xi_clean hS hu (xi_supp0 ha u.2) (xi_supp0 ha' u'.2) rfl rfl h1
  obtain ⟨y', H'⟩ := xi_clean hS hu.symm (xi_supp0 ha' u'.2) (xi_supp0 ha u.2) rfl rfl h1.symm
  obtain ⟨d, hd, rfl, d0⟩ := xi_range0 (H _ (xi_supp0 ha u.2) _ (xi_supp0 ha' u'.2) h1)
  obtain ⟨e, he, e2, e0⟩ := xi_range0 (H _ (xi_supp0 hb u.2) _ (xi_supp0 hb' u'.2) h2)
  obtain ⟨d', hd', rfl, d0'⟩ := xi_range0 (H' _ (xi_supp0 ha' u'.2) _ (xi_supp0 ha u.2) h1.symm)
  obtain ⟨e', he', e2', e0'⟩ := xi_range0 (H' _ (xi_supp0 hb' u'.2) _ (xi_supp0 hb u.2) h2.symm)
  refine ⟨d, hd, e, he, d', hd', e', he', d0, e0, e2.symm, d0', e0', e2'.symm, ?_⟩
  rw [xiU_2 hP hd, xiU_2 hP hd']
  refine congrArg (Sum.inr ∘ Sum.inr) ?_
  by_contra hc
  have r1 : (xiCopy D f u (d 2)).1 (Sum.inl (u.2.1 (d 0), u.2.2 (d 1))) =
      (xiCopy D f u' (d' 2)).1 (Sum.inl (u'.2.1 (d' 0), u'.2.2 (d' 1))) := by
    rw [xiCopy_x hd, xiCopy_x hd', d0, d0', h1]
  have r2 : (xiCopy D f u (d 2)).1 (Sum.inl (u.2.1 (e 0), u.2.2 (e 1))) =
      (xiCopy D f u' (d' 2)).1 (Sum.inl (u'.2.1 (e' 0), u'.2.2 (e' 1))) := by
    rw [← e2, ← e2', xiCopy_x he, xiCopy_x he', e0, e0', h2]
  have := u.2.1.injective (congrArg Prod.fst ((xi_ctrl hS hc).2.1 _ _ _ _ r1 r2).1)
  exact hne (d0.symm.trans (this.trans e0))

noncomputable def xiHorizontal [Finite V] [Finite A] [Finite B] [Finite W] [Finite I] [Nonempty I]
    [Nonempty (XiQ V A B)] (hS : XiSystem D f) (hP : Partite D) (hD : Good D) : Horizontal D where
  H := XiH D f
  N := I × XiQ V A B
  pos := xiPos
  U := xiU D f
  finH := inferInstance
  finN := inferInstance
  nonN := inferInstance
  pos_U u _ hd j := xiPos_U hP hd u j
  inj u := by
    rintro _ ⟨d, hd, j, rfl⟩ _ ⟨d', hd', j', rfl⟩ h
    have hj : j = j' := by rw [← xiPos_U (f := f) hP hd u j, h, xiPos_U hP hd']
    subst hj
    rcases xi_fin3 j with rfl | rfl | rfl
    · rw [xiU_0 hd, xiU_0 hd'] at h
      exact Sum.inl.inj (congrArg Prod.snd (hS.inj _ (Sum.inl.inj h)))
    · rw [xiU_1 hP hd, xiU_1 hP hd'] at h
      exact Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd
        (hS.inj _ (Sum.inl.inj (Sum.inr.inj h)))))
    · rw [xiU_2 hP hd, xiU_2 hP hd'] at h
      exact xiCopy_inj hS hP hD hd (Sum.inr.inj (Sum.inr.inj h))

theorem xi_prop [Finite V] [Finite A] [Finite B] [Finite W] [Finite I] [Nonempty I]
    [Nonempty (XiQ V A B)] (hS : XiSystem D f) (hP : Partite D) (hD : Good D) (hne : D.Nonempty) :
    XiProperties (xiHorizontal hS hP hD) (xiE D f) where
  cells_sub := by
    rintro _ ⟨u, d, hd, rfl⟩
    exact ⟨_, _, xiU_comp hP hd u⟩
  pos_E := by
    rintro _ ⟨e, p, rfl⟩ j
    exact xiPos_triple e p j
  good := xi_good hS hD
  x1 := xi_x1 hS hP hD hne
  x2 := xi_x2 hS hP
  x3 u u' hu y hy y' hy' w hw w' hw' h1 h2 t1 t2 := by
    obtain ⟨a, ha, rfl⟩ := xi_type hP hy t1
    obtain ⟨a', ha', rfl⟩ := xi_type hP hy' ((congrArg xiPos h1).symm.trans t1)
    obtain ⟨b, hb, rfl⟩ := xi_type hP hw t2
    obtain ⟨b', hb', rfl⟩ := xi_type hP hw' ((congrArg xiPos h2).symm.trans t2)
    have h1 := (xiU_2 hP ha u).symm.trans (h1.trans (xiU_2 hP ha' u'))
    have h2 := (xiU_1 hP hb u).symm.trans (h2.trans (xiU_1 hP hb' u'))
    exact xi_x3 hS hP hD hu ha hb hb' (Sum.inr.inj (Sum.inr.inj h1))
      (Sum.inl.inj (Sum.inr.inj h2))
  x4 u u' hu y hy y' hy' w hw w' hw' h1 h2 t1 t2 := by
    obtain ⟨a, ha, rfl⟩ := xi_type hP hy t1
    obtain ⟨a', ha', rfl⟩ := xi_type hP hy' ((congrArg xiPos h1).symm.trans t1)
    obtain ⟨b, hb, rfl⟩ := xi_type hP hw t2
    obtain ⟨b', hb', rfl⟩ := xi_type hP hw' ((congrArg xiPos h2).symm.trans t2)
    have h1 := Sum.inl.inj ((xiU_0 ha u).symm.trans (h1.trans (xiU_0 ha' u')))
    have h2 := Sum.inl.inj (Sum.inr.inj
      ((xiU_1 hP hb u).symm.trans (h2.trans (xiU_1 hP hb' u'))))
    obtain ⟨y, H⟩ := xi_clean hS hu (xi_supp0 ha u.2) (xi_supp0 ha' u'.2) rfl rfl h1
    obtain ⟨d, hd, d2, d0⟩ := xi_range0 (H _ (xi_supp0 ha u.2) _ (xi_supp0 ha' u'.2) h1)
    obtain ⟨e, he, e2, e1⟩ := xi_range1 (H _ (xi_supp1 hb u.2) _ (xi_supp1 hb' u'.2) h2)
    exact ⟨d, hd, e, he, d0, e1, d2.trans e2.symm⟩
  x5 u u' hu y hy y' hy' w hw w' hw' h1 h2 t1 t2 hyw := by
    obtain ⟨a, ha, rfl⟩ := xi_type hP hy t1
    obtain ⟨a', ha', rfl⟩ := xi_type hP hy' ((congrArg xiPos h1).symm.trans t1)
    obtain ⟨b, hb, rfl⟩ := xi_type hP hw t2
    obtain ⟨b', hb', rfl⟩ := xi_type hP hw' ((congrArg xiPos h2).symm.trans t2)
    exact xi_x5 hS hP hu ha ha' hb hb'
      (Sum.inl.inj ((xiU_0 ha u).symm.trans (h1.trans (xiU_0 ha' u'))))
      (Sum.inl.inj ((xiU_0 hb u).symm.trans (h2.trans (xiU_0 hb' u')))) hyw
  x6 u u' hu y hy y' hy' w hw w' hw' h1 h2 t1 t2 := by
    obtain ⟨a, ha, rfl⟩ := xi_type hP hy t1
    obtain ⟨a', ha', rfl⟩ := xi_type hP hy' ((congrArg xiPos h1).symm.trans t1)
    obtain ⟨b, hb, rfl⟩ := xi_type hP hw t2
    obtain ⟨b', hb', rfl⟩ := xi_type hP hw' ((congrArg xiPos h2).symm.trans t2)
    exact xi_x6 hS hP hD hu ha
      (Sum.inr.inj (Sum.inr.inj ((xiU_2 hP ha u).symm.trans (h1.trans (xiU_2 hP ha' u')))))
      (Sum.inr.inj (Sum.inr.inj ((xiU_2 hP hb u).symm.trans (h2.trans (xiU_2 hP hb' u')))))

theorem xi_arrow (hP : Partite D) {r r' : ℕ} (hr : 0 < r) (φ : (A × B → Fin r) ≃ Fin r')
    (hF : Arrow r' (xiCells A B D) f)
    (hpal : ∀ π : A × B → Fin r, ∃ q : XiQ V A B, ∃ c, ∀ x v, π (q.1 x, q.2 v) = c) :
    Arrow r D (xiU D f) := by
  classical
  intro χ
  obtain ⟨i, k, hk⟩ := hF (fun e => φ (fun p =>
    if he : e ∈ cells (xiCells A B D) f then χ (xiTriple ⟨e, he⟩ p) else ⟨0, hr⟩))
  obtain ⟨q, c, hc⟩ := hpal (φ.symm k)
  refine ⟨(i, q), c, fun d hd => ?_⟩
  have h := congrFun (φ.eq_symm_apply.2 (hk (xiC D q (d 2)) ⟨q, d 2, rfl⟩)) (q.1 (d 0), q.2 (d 1))
  rw [← hc (d 0) (d 1), ← h, xiU_comp hP hd]
  exact (dite_eq_left (t := fun he : f i ∘ xiC D q (d 2) ∈ cells (xiCells A B D) f =>
    χ (xiTriple ⟨_, he⟩ (q.1 (d 0), q.2 (d 1)))) (xiCopy D f (i, q) (d 2)).2).symm

end XiHorizontal

theorem xi_system (hO : LemmaOmega) (hR : LemmaRamsey) {V : Type} [Finite V] {D : Set (Fin 3 → V)}
    (hD : Good D) (k₁ k₂ r : ℕ) (hr : 0 < r) (q : XiQ V (Fin k₁) (Fin k₂)) (y : V) :
    ∃ (W I : Type) (f : I → XiZ V (Fin k₁) (Fin k₂) → W), Finite W ∧ Finite I ∧ Nonempty I ∧
      Arrow r (xiCells _ _ D) f ∧ XiSystem D f := by
  let κ : XiZ V (Fin k₁) (Fin k₂) → (ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiZ V (Fin k₁) (Fin k₂))) :=
    fun z => toLex (xiKZ D z, Finite.equivFin _ z)
  have hκ : Injective κ := fun z z' h =>
    (Finite.equivFin _).injective (congrArg (fun t => (ofLex t).2) h)
  let oJ : LinearOrder (XiJ (Fin k₁) (Fin k₂)) := LinearOrder.lift' (xiKJ k₁ k₂) (xiKJ_inj k₁ k₂)
  let oZ : LinearOrder (XiZ V (Fin k₁) (Fin k₂)) := LinearOrder.lift' κ hκ
  obtain ⟨N, hN⟩ := hR (Nat.card (XiJ (Fin k₁) (Fin k₂))) (Nat.card (XiZ V (Fin k₁) (Fin k₂))) r hr
  obtain ⟨W, I, f, tag, hW, hI, hI', het, hF, hFu, hL, hG⟩ :=
    @hO _ _ _ _ oJ oZ (xiCells _ _ D) ⟨_, q, y, rfl⟩ (by
      rintro _ ⟨q, y, rfl⟩ j j' h
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (xi_mono hD q y h))) r hr N hN
  exact ⟨W, I, f, hW, hI, hI', hF, fun i z z' h => (het i).injective (congrArg tag h), hFu, hL,
    hG _ (xiG_adm _ _) (xi_control hD)⟩

theorem lemma_xi (hO : LemmaOmega) (hR : LemmaRamsey) : LemmaXi := by
  intro V _ D hne hP hD r hr
  obtain ⟨k₂, h₂⟩ := xi_pigeonhole V (Fin r)
  obtain ⟨k₁, h₁⟩ := xi_pigeonhole V (Fin k₂ → Fin r)
  have hpal : ∀ π : Fin k₁ × Fin k₂ → Fin r, ∃ q : XiQ V (Fin k₁) (Fin k₂), ∃ c,
      ∀ x v, π (q.1 x, q.2 v) = c := by
    intro π
    obtain ⟨α, ρ, hρ⟩ := h₁ (fun a b => π (a, b))
    obtain ⟨β, c, hc⟩ := h₂ ρ
    exact ⟨(α, β), c, fun x v => (congrFun (hρ x) (β v)).trans (hc v)⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨q, _⟩ := hpal (fun _ => ⟨0, hr⟩)
  have : Nonempty (XiQ V (Fin k₁) (Fin k₂)) := ⟨q⟩
  obtain ⟨d, hd⟩ := id hne
  obtain ⟨W, I, f, hW, hI, hI', hF, hS⟩ := xi_system hO hR hD k₁ k₂
    (Nat.card (Fin k₁ × Fin k₂ → Fin r)) Nat.card_pos q (d 0)
  exact ⟨xiHorizontal hS hP hD, xi_arrow hP hr (Finite.equivFin _) hF hpal, xiE D f,
    xi_prop hS hP hD hne⟩

section Cleaning

theorem cleaning_ext {α : Type} {s t : Fin 3 → α} (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h2 : s 2 = t 2) :
    s = t := by
  funext j
  fin_cases j
  exacts [h0, h1, h2]

theorem cleaning_pairs : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
  decide

variable {V : Type} {D : Set (Fin 3 → V)} {v : Horizontal D}

structure CleaningInv (v : Horizontal D) (Q : Picture v.U) (T : Set (Fin 3 → v.H)) : Prop where
  r1 : ∀ s ∈ cells D Q.f, ∀ s' ∈ cells D Q.f, s 0 = s' 0 → s 2 = s' 2 → s = s'
  r2 : ∀ a ∈ cells D Q.f, ∀ b ∈ cells D Q.f, ∀ c ∈ cells D Q.f, ∀ d ∈ cells D Q.f,
    a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 → a 0 = c 0 ∨ a 2 = b 2
  r3 : Clean D Q.f
  r4 : ∀ t ∈ T, ∀ a ∈ cells D Q.f, ∀ b ∈ cells D Q.f, ∀ c ∈ cells D Q.f,
    a 0 = c 0 → a 1 = b 1 → b 2 = c 2 → Q.lam (a 0) = t 0 → Q.lam (a 1) = t 1 →
      Q.lam (b 2) = t 2 → ∃ s ∈ cells D Q.f, s 0 = a 0 ∧ s 1 = a 1 ∧ s 2 = b 2
  r5 : ∀ v₁ v₂ v₃, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → v.pos (Q.lam v₁) = v.pos (Q.lam v₂) →
    v.pos (Q.lam v₂) = v.pos (Q.lam v₃) → ∀ i₁ i₂ i₃, v₂ ∈ Q.f i₁ '' supp D →
      v₃ ∈ Q.f i₁ '' supp D → v₁ ∈ Q.f i₂ '' supp D → v₃ ∈ Q.f i₂ '' supp D →
        v₁ ∈ Q.f i₃ '' supp D → v₂ ∈ Q.f i₃ '' supp D → i₁ = i₂ ∧ i₂ = i₃

theorem cleaning_zero [Finite V] [Finite v.N] (hb : Good D) (hne : D.Nonempty) :
    CleaningInv v (Picture.pictureZero v.U) (cells D v.U) where
  r1 := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ e0 e2
    obtain rfl : i = i' := congrArg Prod.fst e0
    have h0 : a 0 = b 0 := congrArg Prod.snd e0
    have h2 : a 2 = b 2 := congrArg Prod.snd e2
    rw [cleaning_ext h0 (hb.1 a ha b hb' a ha h0 h2.symm rfl).symm h2]
  r2 := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ _ ⟨j, c, hc, rfl⟩ _ ⟨j', d, hd, rfl⟩ e0 e0' e2 e2'
    obtain rfl : i = i' := congrArg Prod.fst e0
    obtain rfl : i = j := congrArg Prod.fst e2
    obtain rfl : i = j' := congrArg Prod.fst e0'
    exact (hb.2 a ha b hb' c hc d hd (congrArg Prod.snd e0) (congrArg Prod.snd e0')
      (congrArg Prod.snd e2) (congrArg Prod.snd e2')).imp
      (congrArg (Prod.mk i)) (congrArg (Prod.mk i))
  r3 := Picture.clean_zero hne
  r4 := by
    rintro t - _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ _ ⟨j, c, hc, rfl⟩ e0 e1 e2 - - -
    obtain rfl : i = i' := congrArg Prod.fst e1
    obtain rfl : i = j := congrArg Prod.fst e0
    have h1 : c 1 = a 1 := hb.1 a ha c hc b hb' (congrArg Prod.snd e0) (congrArg Prod.snd e2).symm
      (congrArg Prod.snd e1)
    exact ⟨_, ⟨i, c, hc, rfl⟩, e0.symm, congrArg (Prod.mk i) h1, e2.symm⟩
  r5 := by
    rintro v₁ v₂ v₃ - - - - - i₁ i₂ i₃ ⟨_, -, a⟩ - ⟨_, -, b⟩ - ⟨_, -, c⟩ ⟨_, -, d⟩
    have h1 : i₁ = i₃ := congrArg Prod.fst (a.trans d.symm)
    have h2 : i₂ = i₃ := congrArg Prod.fst (b.trans c.symm)
    exact ⟨h1.trans h2.symm, h2⟩

def cleaningHorizontal (Q : Picture v.U) : Horizontal D where
  H := Q.V
  N := Q.I
  pos := v.pos ∘ Q.lam
  U := Q.f
  finH := Q.finV
  finN := Q.finI
  nonN := by
    obtain ⟨a⟩ := v.nonN
    obtain ⟨i, _⟩ := Q.surj a
    exact ⟨i⟩
  pos_U i s hs j := (congrArg v.pos (Q.hp i (s j))).trans (v.pos_U _ s hs j)
  inj i := Q.f_injOn v.inj i

variable {E : Set (Fin 3 → v.H)} {Q : Picture v.U} {T : Set (Fin 3 → v.H)} {τ : Fin 3 → v.H}

theorem cleaning_up (hv : XiProperties v E) {i : Q.I} {s s' : Fin 3 → Q.V} (j k : Fin 3)
    (hx : Neighbors D v.U E → s k = s' k → Q.lam (s j) ≠ Q.lam (s' j) →
      Q.lam (s j) ∈ v.U (Q.p i) '' supp D → Q.lam (s' j) ∈ v.U (Q.p i) '' supp D →
        ∃ d ∈ D, v.U (Q.p i) ∘ d = Q.lam ∘ s)
    (e : s k = s' k) (hne : s j ≠ s' j) (h0 : s j ∈ Q.f i '' supp D) (h0' : s' j ∈ Q.f i '' supp D) :
    ∃ d ∈ D, v.U (Q.p i) ∘ d = Q.lam ∘ s ∧ Q.f i (d j) = s j := by
  obtain ⟨z, hz, ez⟩ := h0
  obtain ⟨z', hz', ez'⟩ := h0'
  have l : Q.lam (s j) = v.U (Q.p i) z := by rw [← ez, Q.hp]
  have l' : Q.lam (s' j) = v.U (Q.p i) z' := by rw [← ez', Q.hp]
  obtain ⟨d, hd, ed⟩ := hx hv.x2 e
    (fun h => hne (by rw [← ez, ← ez', v.inj _ hz hz' (l.symm.trans (h.trans l'))]))
    ⟨z, hz, l.symm⟩ ⟨z', hz', l'.symm⟩
  exact ⟨d, hd, ed, by rw [v.inj _ (mem_supp hd j) hz ((congrFun ed j).trans l), ez]⟩

theorem cleaning_neighbors (hv : XiProperties v E) (hI : CleaningInv v Q T) : Neighbors D Q.f (cells D Q.f) := by
  constructor
  · intro i s hs s' hs' e hne h0 h0'
    have H := fun a ha b hb (hx : Neighbors D v.U E) (e : a 2 = b 2) =>
      hx.1 (Q.p i) _ (hv.cells_sub (Q.lam_cells (s := a) ha)) _ (hv.cells_sub (Q.lam_cells (s := b) hb))
        (congrArg Q.lam e)
    obtain ⟨d, hd, ed, d0⟩ := cleaning_up hv 0 2 (H s hs s' hs') e hne h0 h0'
    obtain ⟨d', hd', ed', d0'⟩ := cleaning_up hv 0 2 (H s' hs' s hs) e.symm hne.symm h0' h0
    have d2 : d 2 = d' 2 := v.inj (Q.p i) (mem_supp hd 2) (mem_supp hd' 2)
      ((congrFun ed 2).trans ((congrArg Q.lam e).trans (congrFun ed' 2).symm))
    have := (hI.r2 _ (mem_cells Q.f hd i) s hs _ (mem_cells Q.f hd' i) s' hs' d0 d0'
      (congrArg (Q.f i) d2) e).resolve_left (fun h => hne (d0.symm.trans (h.trans d0')))
    exact ⟨d, hd, hI.r1 _ (mem_cells Q.f hd i) s hs d0 this⟩
  · intro i s hs s' hs' e hne h0 h0'
    have H := fun a ha b hb (hx : Neighbors D v.U E) (e : a 0 = b 0) =>
      hx.2 (Q.p i) _ (hv.cells_sub (Q.lam_cells (s := a) ha)) _ (hv.cells_sub (Q.lam_cells (s := b) hb))
        (congrArg Q.lam e)
    obtain ⟨d, hd, ed, d0⟩ := cleaning_up hv 2 0 (H s hs s' hs') e hne h0 h0'
    obtain ⟨d', hd', ed', d0'⟩ := cleaning_up hv 2 0 (H s' hs' s hs) e.symm hne.symm h0' h0
    have d2 : d 0 = d' 0 := v.inj (Q.p i) (mem_supp hd 0) (mem_supp hd' 0)
      ((congrFun ed 0).trans ((congrArg Q.lam e).trans (congrFun ed' 0).symm))
    have := (hI.r2 _ (mem_cells Q.f hd i) _ (mem_cells Q.f hd' i) s hs s' hs'
      (congrArg (Q.f i) d2) e d0 d0').resolve_right (fun h => hne (d0.symm.trans (h.trans d0')))
    exact ⟨d, hd, hI.r1 _ (mem_cells Q.f hd i) s hs this d0⟩

theorem cleaning_final (hv : XiProperties v E) (hI : CleaningInv v Q T) : CleaningProperties (cleaningHorizontal Q) :=
  ⟨hI.r1, hI.r2, cleaning_neighbors hv hI, hI.r3, hI.r5⟩

theorem cleaning_good (hI : CleaningInv v Q T) (hT : τ ∈ T) : Good (Q.D D τ) := by
  refine ⟨fun a ha b hb c hc e0 e2 e1 => ?_,
    fun a ha b hb c hc d hd => hI.r2 a ha.1 b hb.1 c hc.1 d hd.1⟩
  obtain ⟨s, hs, s0, s1, s2⟩ := hI.r4 τ hT a ha.1 c hc.1 b hb.1 e0 e1 e2.symm (congrFun ha.2 0)
    (congrFun ha.2 1) (congrFun hc.2 2)
  rw [← s1, hI.r1 s hs b hb.1 (s0.trans e0) (s2.trans e2.symm)]

section Level

variable (hv : XiProperties v E) (hτ : τ ∈ cells D v.U)

include hv hτ

theorem cleaning_tau_pos (j : Fin 3) : v.pos (τ j) = j := hv.pos_E _ (hv.cells_sub hτ) j

theorem cleaning_tau_inj : Injective τ := fun i j e =>
  (cleaning_tau_pos hv hτ i).symm.trans ((congrArg v.pos e).trans (cleaning_tau_pos hv hτ j))

theorem cleaning_mem_D {s : Fin 3 → Q.V} (hs : s ∈ cells D Q.f) (h0 : Q.lam (s 0) = τ 0)
    (h2 : Q.lam (s 2) = τ 2) : s ∈ Q.D D τ := by
  have ht := hv.cells_sub (Q.lam_cells hs)
  exact ⟨hs, cleaning_ext h0 (hv.good.1 _ ht _ (hv.cells_sub hτ) _ ht h0 h2.symm rfl).symm h2⟩

variable {h : Horizontal (Q.D D τ)}

theorem cleaning_level {u u' : h.N} (hu : u ≠ u') {s : Fin 3 → Q.V} (hs : s ∈ cells D Q.f) {j : Fin 3}
    {q : Q.V} (e : Q.phi h u (s j) = Q.phi h u' q) :
    s j ∈ supp (Q.D D τ) ∧ q ∈ supp (Q.D D τ) ∧ Q.lam (s j) = τ j ∧ h.U u (s j) = h.U u' q ∧
      h.pos (h.U u (s j)) = j := by
  obtain ⟨h1, h2, h3⟩ := Q.phi_eq h hu e
  have h1' := h1
  obtain ⟨d, hd, k, hk⟩ := h1'
  have h4 : Q.lam (s j) = τ k := by rw [← hk]; exact congrFun hd.2 k
  obtain rfl : k = j := (cleaning_tau_pos hv hτ k).symm.trans
    ((congrArg v.pos h4).symm.trans (hv.pos_E _ (hv.cells_sub (Q.lam_cells hs)) j))
  exact ⟨h1, h2, h4, h3, by rw [← hk]; exact h.pos_U u d hd k⟩

theorem cleaning_boundary {a : Fin 3 → Q.V} (ha : a ∈ cells D Q.f) {u u₁ u₂ : h.N} (h1 : u ≠ u₁)
    (h2 : u ≠ u₂) {p q : Q.V} (e0 : Q.phi h u (a 0) = Q.phi h u₁ p)
    (e2 : Q.phi h u (a 2) = Q.phi h u₂ q) :
    a ∈ Q.D D τ ∧ h.U u (a 0) = h.U u₁ p ∧ h.U u (a 2) = h.U u₂ q ∧ p ∈ supp (Q.D D τ) ∧
      q ∈ supp (Q.D D τ) := by
  obtain ⟨-, p1, p2, p3, -⟩ := cleaning_level hv hτ h1 ha e0
  obtain ⟨-, q1, q2, q3, -⟩ := cleaning_level hv hτ h2 ha e2
  exact ⟨cleaning_mem_D hv hτ ha p2 q2, p3, q3, p1, q1⟩

end Level

variable {h : Horizontal (Q.D D τ)} {E' : Set (Fin 3 → h.H)}

theorem cleaning_x1 (hh : XiProperties h E') {a : Fin 3 → Q.V} (ha : a ∈ Q.D D τ) {u u' : h.N} {p q : Q.V}
    (hp : p ∈ supp (Q.D D τ)) (hq : q ∈ supp (Q.D D τ)) {i j : Fin 3}
    (ep : h.U u p = h.U u' (a i)) (eq : h.U u q = h.U u' (a j)) :
    ∃ d ∈ Q.D D τ, d i = p ∧ d j = q := by
  obtain ⟨d, hd, H⟩ := hh.x1 _ (hh.cells_sub (mem_cells h.U ha u')) u
  have aux : ∀ w ∈ supp (Q.D D τ), ∀ k, h.U u w = h.U u' (a k) → d k = w := by
    intro w hw k e
    obtain ⟨l, hl⟩ := H w hw ⟨k, e.symm⟩
    have : l = k := by rw [← h.pos_U u d hd l, hl, e, h.pos_U u' a ha k]
    rw [← this, hl]
  exact ⟨d, hd, aux p hp i ep, aux q hq j eq⟩

section Step

variable (hv : XiProperties v E) (hτ : τ ∈ cells D v.U) (hh : XiProperties h E') (hI : CleaningInv v Q T) (hT : τ ∈ T)

include hv hτ hh hI hT

theorem cleaning_down_ne {u u' : h.N} (hu : u ≠ u') {a : Fin 3 → Q.V} (ha : a ∈ cells D Q.f)
    {i j : Fin 3} (hij : i < j) {p q : Q.V} (ep : Q.phi h u p = Q.phi h u' (a i))
    (eq : Q.phi h u q = Q.phi h u' (a j)) : ∃ b ∈ cells D Q.f, b i = p ∧ b j = q := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := cleaning_level hv hτ hu.symm ha ep.symm
  obtain ⟨q1, q2, q3, q4, q5⟩ := cleaning_level hv hτ hu.symm ha eq.symm
  have key : ∀ b ∈ Q.D D τ, b i = a i → b j = a j → ∃ c ∈ cells D Q.f, c i = p ∧ c j = q := by
    intro b hb e1 e2
    obtain ⟨d, hd, h1⟩ := cleaning_x1 hh hb p2 q2 (u := u) (u' := u') (i := i) (j := j)
      (by rw [e1, p4]) (by rw [e2, q4])
    exact ⟨d, hd.1, h1⟩
  rcases cleaning_pairs i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨d, hd, e, he, d0, e1, de⟩ := hh.x4 u' u hu.symm _ p1 _ p2 _ q1 _ q2 p4 q4 p5 q5
    obtain ⟨s, hs, s0, s1, s2⟩ := hI.r4 τ hT a ha e he.1 d hd.1 d0.symm e1.symm de.symm p3 q3
      (congrFun he.2 2)
    exact key s (cleaning_mem_D hv hτ hs (by rw [s0]; exact p3)
      (by rw [s2]; exact congrFun he.2 2)) s0 s1
  · exact key a (cleaning_mem_D hv hτ ha p3 q3) rfl rfl
  · obtain ⟨d, hd, h2, h1⟩ := hh.x3 u u' hu _ q2 _ q1 _ p2 _ p1 q4.symm p4.symm
      (by rw [← q4]; exact q5) (by rw [← p4]; exact p5)
    exact ⟨d, hd.1, h1, h2⟩

theorem cleaning_down {s : Fin 3 → (Q.step h).V} (hs : s ∈ cells D (Q.step h).f) {u : h.N} {i j : Fin 3}
    (hij : i < j) {p q : Q.V} (ep : Q.phi h u p = s i) (eq : Q.phi h u q = s j) :
    ∃ b ∈ cells D Q.f, b i = p ∧ b j = q := by
  obtain ⟨u', a, ha, rfl⟩ := (Q.cells_step h).1 hs
  by_cases hu : u = u'
  · subst hu
    exact ⟨a, ha, (Q.phi_inj h u ep).symm, (Q.phi_inj h u eq).symm⟩
  · exact cleaning_down_ne hv hτ hh hI hT hu ha hij ep eq

omit hT in
theorem cleaning_r1 : ∀ s ∈ cells D (Q.step h).f, ∀ s' ∈ cells D (Q.step h).f, s 0 = s' 0 → s 2 = s' 2 →
    s = s' := by
  intro s hs s' hs' e0 e2
  obtain ⟨u, a, ha, rfl⟩ := (Q.cells_step h).1 hs
  obtain ⟨u', b, hb, rfl⟩ := (Q.cells_step h).1 hs'
  change Q.phi h u (a 0) = Q.phi h u' (b 0) at e0
  change Q.phi h u (a 2) = Q.phi h u' (b 2) at e2
  by_cases hu : u = u'
  · subst hu
    rw [hI.r1 a ha b hb (Q.phi_inj h u e0) (Q.phi_inj h u e2)]
  · obtain ⟨hA, f0, f2, -, -⟩ := cleaning_boundary hv hτ ha hu hu e0 e2
    obtain ⟨hB, -, -, -, -⟩ := cleaning_boundary hv hτ hb (Ne.symm hu) (Ne.symm hu) e0.symm e2.symm
    have mA := hh.cells_sub (mem_cells h.U hA u)
    have f1 := hh.good.1 _ mA _ (hh.cells_sub (mem_cells h.U hB u')) _ mA f0 f2.symm rfl
    rw [Q.phi_D h hA, Q.phi_D h hB, cleaning_ext (s := h.U u ∘ a) (t := h.U u' ∘ b) f0 f1.symm f2]

theorem cleaning_inside {a b c d : Fin 3 → (Q.step h).V} (ha : a ∈ cells D (Q.step h).f)
    (hb : b ∈ cells D (Q.step h).f) (hc : c ∈ cells D (Q.step h).f) (hd : d ∈ cells D (Q.step h).f)
    (e0 : a 0 = b 0) (e0' : c 0 = d 0) (e2 : a 2 = c 2) (e2' : b 2 = d 2) (u : h.N)
    {x x' y y' : Q.V} (hx : Q.phi h u x = a 0) (hx' : Q.phi h u x' = c 0) (hy : Q.phi h u y = a 2)
    (hy' : Q.phi h u y' = b 2) : a 0 = c 0 ∨ a 2 = b 2 := by
  have l : (0 : Fin 3) < 2 := by decide
  obtain ⟨a', ha', a0, a2⟩ := cleaning_down hv hτ hh hI hT ha l hx hy
  obtain ⟨b', hb', b0, b2⟩ := cleaning_down hv hτ hh hI hT hb l (hx.trans e0) hy'
  obtain ⟨c', hc', c0, c2⟩ := cleaning_down hv hτ hh hI hT hc l hx' (hy.trans e2)
  obtain ⟨d', hd', d0, d2⟩ := cleaning_down hv hτ hh hI hT hd l (hx'.trans e0') (hy'.trans e2')
  rcases hI.r2 a' ha' b' hb' c' hc' d' hd' (a0.trans b0.symm) (c0.trans d0.symm)
    (a2.trans c2.symm) (b2.trans d2.symm) with e | e
  · left; rw [← hx, ← hx', ← a0, ← c0, e]
  · right; rw [← hy, ← hy', ← a2, ← b2, e]

omit hI hT in
theorem cleaning_three0 {b d : Fin 3 → Q.V} (hb : b ∈ cells D Q.f) (hd : d ∈ cells D Q.f) {w w' u : h.N}
    (h1 : w ≠ u) (h2 : w' ≠ u) (h3 : w ≠ w') {p p' : Q.V}
    (e : Q.phi h w (b 2) = Q.phi h w' (d 2)) (ep : Q.phi h w (b 0) = Q.phi h u p)
    (ep' : Q.phi h w' (d 0) = Q.phi h u p') :
    Q.phi h w (b 0) = Q.phi h w' (d 0) ∨ ∃ q, Q.phi h u q = Q.phi h w (b 2) := by
  obtain ⟨hB, f0, f2, hp, -⟩ := cleaning_boundary hv hτ hb h1 h3 ep e
  obtain ⟨hD, g0, -, hp', -⟩ := cleaning_boundary hv hτ hd h2 h3.symm ep' e.symm
  by_cases hne : h.U w (b 0) = h.U w' (d 0)
  · left; rw [Q.phi_inside h (mem_supp hB 0), Q.phi_inside h (mem_supp hD 0), hne]
  · right
    obtain ⟨c, hc, ec⟩ := hh.x2.1 u _ (hh.cells_sub (mem_cells h.U hB w)) _
      (hh.cells_sub (mem_cells h.U hD w')) f2 hne ⟨p, hp, f0.symm⟩ ⟨p', hp', g0.symm⟩
    refine ⟨c 2, ?_⟩
    rw [Q.phi_inside h (mem_supp hc 2), Q.phi_inside h (mem_supp hB 2)]
    exact congrArg Sum.inl (congrFun ec 2)

omit hI hT in
theorem cleaning_three2 {b d : Fin 3 → Q.V} (hb : b ∈ cells D Q.f) (hd : d ∈ cells D Q.f) {w w' u : h.N}
    (h1 : w ≠ u) (h2 : w' ≠ u) (h3 : w ≠ w') {p p' : Q.V}
    (e : Q.phi h w (b 0) = Q.phi h w' (d 0)) (ep : Q.phi h w (b 2) = Q.phi h u p)
    (ep' : Q.phi h w' (d 2) = Q.phi h u p') :
    Q.phi h w (b 2) = Q.phi h w' (d 2) ∨ ∃ q, Q.phi h u q = Q.phi h w (b 0) := by
  obtain ⟨hB, f0, f2, -, hp⟩ := cleaning_boundary hv hτ hb h3 h1 e ep
  obtain ⟨hD, -, g0, -, hp'⟩ := cleaning_boundary hv hτ hd h3.symm h2 e.symm ep'
  by_cases hne : h.U w (b 2) = h.U w' (d 2)
  · left; rw [Q.phi_inside h (mem_supp hB 2), Q.phi_inside h (mem_supp hD 2), hne]
  · right
    obtain ⟨c, hc, ec⟩ := hh.x2.2 u _ (hh.cells_sub (mem_cells h.U hB w)) _
      (hh.cells_sub (mem_cells h.U hD w')) f0 hne ⟨p, hp, f2.symm⟩ ⟨p', hp', g0.symm⟩
    refine ⟨c 0, ?_⟩
    rw [Q.phi_inside h (mem_supp hc 0), Q.phi_inside h (mem_supp hB 0)]
    exact congrArg Sum.inl (congrFun ec 0)

omit hT in
theorem cleaning_five {a b c d : Fin 3 → Q.V} (ha : a ∈ cells D Q.f) (hb : b ∈ cells D Q.f)
    (hc : c ∈ cells D Q.f) (hd : d ∈ cells D Q.f) {u u' : h.N} (hu : u ≠ u')
    (e0 : Q.phi h u (a 0) = Q.phi h u' (b 0)) (e0' : Q.phi h u (c 0) = Q.phi h u' (d 0))
    (e2 : a 2 = c 2) (e2' : b 2 = d 2) : a 0 = c 0 ∨ Q.phi h u (a 2) = Q.phi h u' (b 2) := by
  obtain ⟨a1, b1, -, a4, a5⟩ := cleaning_level hv hτ hu ha e0
  obtain ⟨c1, d1, -, c4, c5⟩ := cleaning_level hv hτ hu hc e0'
  by_cases hac : a 0 = c 0
  · exact Or.inl hac
  right
  obtain ⟨p, hp, q, hq, p', hp', q', hq', p0, q0, pq, p0', q0', pq', e⟩ :=
    hh.x5 u u' hu _ a1 _ b1 _ c1 _ d1 a4 c4 a5 c5 hac
  have hbd : b 0 ≠ d 0 := fun e => hac (Q.phi_inj h u (by rw [e0, e0', e]))
  have h1 := (hI.r2 a ha p hp.1 c hc q hq.1 p0.symm q0.symm e2 pq).resolve_left hac
  have h2 := (hI.r2 b hb p' hp'.1 d hd q' hq'.1 p0'.symm q0'.symm e2' pq').resolve_left hbd
  rw [h1, h2, Q.phi_inside h (mem_supp hp 2), Q.phi_inside h (mem_supp hp' 2), e]

omit hI hT in
theorem cleaning_four {a b c d : Fin 3 → Q.V} (ha : a ∈ cells D Q.f) (hb : b ∈ cells D Q.f)
    (hc : c ∈ cells D Q.f) (hd : d ∈ cells D Q.f) {ua ub uc ud : h.N} (hab : ua ≠ ub) (hac : ua ≠ uc)
    (hbd : ub ≠ ud) (hcd : uc ≠ ud) (e0 : Q.phi h ua (a 0) = Q.phi h ub (b 0))
    (e0' : Q.phi h uc (c 0) = Q.phi h ud (d 0)) (e2 : Q.phi h ua (a 2) = Q.phi h uc (c 2))
    (e2' : Q.phi h ub (b 2) = Q.phi h ud (d 2)) :
    Q.phi h ua (a 0) = Q.phi h uc (c 0) ∨ Q.phi h ua (a 2) = Q.phi h ub (b 2) := by
  obtain ⟨hA, a0, a2, -, -⟩ := cleaning_boundary hv hτ ha hab hac e0 e2
  obtain ⟨hB, -, b2, -, -⟩ := cleaning_boundary hv hτ hb hab.symm hbd e0.symm e2'
  obtain ⟨hC, c0, -, -, -⟩ := cleaning_boundary hv hτ hc hcd hac.symm e0' e2.symm
  obtain ⟨hD, -, -, -, -⟩ := cleaning_boundary hv hτ hd hcd.symm hbd.symm e0'.symm e2'.symm
  rw [Q.phi_inside h (mem_supp hA 0), Q.phi_inside h (mem_supp hC 0), Q.phi_inside h (mem_supp hA 2),
    Q.phi_inside h (mem_supp hB 2)]
  exact (hh.good.2 _ (hh.cells_sub (mem_cells h.U hA ua)) _ (hh.cells_sub (mem_cells h.U hB ub)) _
    (hh.cells_sub (mem_cells h.U hC uc)) _ (hh.cells_sub (mem_cells h.U hD ud)) a0 c0 a2 b2).imp
    (congrArg Sum.inl) (congrArg Sum.inl)

theorem cleaning_r2 : ∀ a ∈ cells D (Q.step h).f, ∀ b ∈ cells D (Q.step h).f, ∀ c ∈ cells D (Q.step h).f,
    ∀ d ∈ cells D (Q.step h).f, a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 →
      a 0 = c 0 ∨ a 2 = b 2 := by
  intro a ha b hb c hc d hd e0 e0' e2 e2'
  have inside := cleaning_inside hv hτ hh hI hT ha hb hc hd e0 e0' e2 e2'
  obtain ⟨ua, a, ma, rfl⟩ := (Q.cells_step h).1 ha
  obtain ⟨ub, b, mb, rfl⟩ := (Q.cells_step h).1 hb
  obtain ⟨uc, c, mc, rfl⟩ := (Q.cells_step h).1 hc
  obtain ⟨ud, d, md, rfl⟩ := (Q.cells_step h).1 hd
  change Q.phi h ua (a 0) = Q.phi h ub (b 0) at e0
  change Q.phi h uc (c 0) = Q.phi h ud (d 0) at e0'
  change Q.phi h ua (a 2) = Q.phi h uc (c 2) at e2
  change Q.phi h ub (b 2) = Q.phi h ud (d 2) at e2'
  by_cases had : ua = ud
  · subst had
    exact inside ua (x := a 0) (x' := d 0) (y := a 2) (y' := d 2) rfl e0'.symm rfl e2'.symm
  by_cases hbc : ub = uc
  · subst hbc
    exact inside ub (x := b 0) (x' := c 0) (y := c 2) (y' := b 2) e0.symm rfl e2.symm rfl
  by_cases hac : ua = uc
  · subst hac
    by_cases hbd : ub = ud
    · subst hbd
      exact (cleaning_five hv hτ hh hI ma mb mc md had e0 e0' (Q.phi_inj h ua e2)
        (Q.phi_inj h ub e2')).imp_left (congrArg (Q.phi h ua))
    · rcases cleaning_three0 hv hτ hh mb md hbc (Ne.symm had) hbd e2' e0.symm e0'.symm with
        e | ⟨q, hq⟩
      · exact Or.inl (e0.trans (e.trans e0'.symm))
      · exact inside ua (x := a 0) (x' := c 0) (y := a 2) (y' := q) rfl rfl rfl hq
  by_cases hbd : ub = ud
  · subst hbd
    rcases cleaning_three0 hv hτ hh ma mc had (Ne.symm hbc) hac e2 e0 e0' with e | ⟨q, hq⟩
    · exact Or.inl e
    · exact inside ub (x := b 0) (x' := d 0) (y := q) (y' := b 2) e0.symm e0'.symm hq rfl
  by_cases hab : ua = ub
  · subst hab
    by_cases hcd : uc = ud
    · subst hcd
      obtain ⟨a1, c1, -, a4, a5⟩ := cleaning_level hv hτ hac ma e2
      obtain ⟨b1, d1, -, b4, b5⟩ := cleaning_level hv hτ hac mb e2'
      exact Or.inr (congrArg (Q.phi h ua)
        (hh.x6 ua uc hac _ a1 _ c1 _ b1 _ d1 a4 b4 a5 b5))
    · rcases cleaning_three2 hv hτ hh mc md (Ne.symm hac) (Ne.symm had) hcd e0' e2.symm e2'.symm
        with e | ⟨p, hp⟩
      · exact Or.inr (e2.trans (e.trans e2'.symm))
      · exact inside ua (x := a 0) (x' := p) (y := a 2) (y' := b 2) rfl hp rfl rfl
  by_cases hcd : uc = ud
  · subst hcd
    rcases cleaning_three2 hv hτ hh ma mb hac hbc hab e0 e2 e2' with e | ⟨p, hp⟩
    · exact Or.inr e
    · exact inside uc (x := p) (x' := c 0) (y := c 2) (y' := d 2) hp rfl e2.symm e2'.symm
  · exact cleaning_four hv hτ hh ma mb mc md hab hac hbd hcd e0 e0' e2 e2'

theorem cleaning_r4 : ∀ t ∈ T \ {τ}, ∀ a ∈ cells D (Q.step h).f, ∀ b ∈ cells D (Q.step h).f,
    ∀ c ∈ cells D (Q.step h).f, a 0 = c 0 → a 1 = b 1 → b 2 = c 2 → (Q.step h).lam (a 0) = t 0 →
      (Q.step h).lam (a 1) = t 1 → (Q.step h).lam (b 2) = t 2 →
        ∃ s ∈ cells D (Q.step h).f, s 0 = a 0 ∧ s 1 = a 1 ∧ s 2 = b 2 := by
  rintro t ⟨ht, hne⟩ a ha b hb c hc e0 e1 e2 l0 l1 l2
  have key : ∀ (u : h.N) (x w y : Q.V), Q.phi h u x = a 0 → Q.phi h u w = a 1 → Q.phi h u y = b 2 →
      ∃ s ∈ cells D (Q.step h).f, s 0 = a 0 ∧ s 1 = a 1 ∧ s 2 = b 2 := by
    intro u x w y hx hw hy
    obtain ⟨a', ha', a0, a1⟩ :=
      cleaning_down hv hτ hh hI hT ha (by decide : (0 : Fin 3) < 1) hx hw
    obtain ⟨b', hb', b1, b2⟩ :=
      cleaning_down hv hτ hh hI hT hb (by decide : (1 : Fin 3) < 2) (hw.trans e1) hy
    obtain ⟨c', hc', c0, c2⟩ :=
      cleaning_down hv hτ hh hI hT hc (by decide : (0 : Fin 3) < 2) (hx.trans e0) (hy.trans e2)
    have lev : ∀ (p : Q.V) (z : (Q.step h).V), Q.phi h u p = z → Q.lam p = (Q.step h).lam z :=
      fun p z e => by rw [← e]; exact (Q.lam_phi h u p).symm
    obtain ⟨s, hs, s0, s1, s2⟩ := hI.r4 t ht a' ha' b' hb' c' hc' (a0.trans c0.symm)
      (a1.trans b1.symm) (b2.trans c2.symm) (by rw [a0]; exact (lev _ _ hx).trans l0)
      (by rw [a1]; exact (lev _ _ hw).trans l1) (by rw [b2]; exact (lev _ _ hy).trans l2)
    exact ⟨Q.phi h u ∘ s, (Q.cells_step h).2 ⟨u, s, hs, rfl⟩,
      (congrArg (Q.phi h u) (s0.trans a0)).trans hx, (congrArg (Q.phi h u) (s1.trans a1)).trans hw,
      (congrArg (Q.phi h u) (s2.trans b2)).trans hy⟩
  obtain ⟨ua, a, ma, rfl⟩ := (Q.cells_step h).1 ha
  obtain ⟨ub, b, mb, rfl⟩ := (Q.cells_step h).1 hb
  obtain ⟨uc, c, mc, rfl⟩ := (Q.cells_step h).1 hc
  change Q.phi h ua (a 0) = Q.phi h uc (c 0) at e0
  change Q.phi h ua (a 1) = Q.phi h ub (b 1) at e1
  change Q.phi h ub (b 2) = Q.phi h uc (c 2) at e2
  by_cases hab : ua = ub
  · subst hab; exact key ua (a 0) (a 1) (b 2) rfl rfl rfl
  by_cases hac : ua = uc
  · subst hac; exact key ua (a 0) (a 1) (c 2) rfl rfl e2.symm
  by_cases hbc : ub = uc
  · subst hbc; exact key ub (c 0) (b 1) (b 2) e0.symm e1.symm rfl
  · exact absurd (cleaning_ext
      (l0.symm.trans ((Q.lam_phi h ua (a 0)).trans (cleaning_level hv hτ hac ma e0).2.2.1))
      (l1.symm.trans ((Q.lam_phi h ua (a 1)).trans (cleaning_level hv hτ hab ma e1).2.2.1))
      (l2.symm.trans ((Q.lam_phi h ub (b 2)).trans (cleaning_level hv hτ hbc mb e2).2.2.1))) hne

omit hh hI hT in
theorem cleaning_r5_aux {v₁ v₂ v₃ : (Q.step h).V} (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (t13 : v.pos ((Q.step h).lam v₁) = v.pos ((Q.step h).lam v₃))
    (t23 : v.pos ((Q.step h).lam v₂) = v.pos ((Q.step h).lam v₃)) {u₁ u₂ u₃ : h.N} {i₁ i₂ i₃ : Q.I}
    (a2 : v₂ ∈ (Q.step h).f (u₁, i₁) '' supp D) (a3 : v₃ ∈ (Q.step h).f (u₁, i₁) '' supp D)
    (b1 : v₁ ∈ (Q.step h).f (u₂, i₂) '' supp D) (b3 : v₃ ∈ (Q.step h).f (u₂, i₂) '' supp D)
    (c1 : v₁ ∈ (Q.step h).f (u₃, i₃) '' supp D) (c2 : v₂ ∈ (Q.step h).f (u₃, i₃) '' supp D) :
    u₁ = u₂ := by
  by_contra hu
  have levelOf : ∀ (w : (Q.step h).V) (u u' : h.N) (i i' : Q.I), u ≠ u' →
      w ∈ (Q.step h).f (u, i) '' supp D → w ∈ (Q.step h).f (u', i') '' supp D →
        (Q.step h).lam w = τ (v.pos ((Q.step h).lam w)) := by
    rintro _ u u' i i' hne ⟨_, ⟨c, hc, j, rfl⟩, rfl⟩ ⟨z', _, e⟩
    have h1 : (Q.step h).lam ((Q.step h).f (u, i) (c j)) = τ j := (Q.lam_phi h u _).trans
      (cleaning_level hv hτ hne (mem_cells Q.f hc i) (j := j) e.symm).2.2.1
    rw [h1, cleaning_tau_pos hv hτ j]
  have injOf : ∀ (w w' : (Q.step h).V) (k : (Q.step h).I), w ∈ (Q.step h).f k '' supp D →
      w' ∈ (Q.step h).f k '' supp D → (Q.step h).lam w = (Q.step h).lam w' → w = w' := by
    rintro _ _ k ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ e
    rw [(Q.step h).lam_injOn v.inj k hz hz' e]
  have l3 := levelOf v₃ u₁ u₂ i₁ i₂ hu a3 b3
  have h2 : u₂ = u₃ := by
    by_contra hne
    exact h13 (injOf _ _ _ b1 b3 ((levelOf v₁ u₂ u₃ i₂ i₃ hne b1 c1).trans
      ((congrArg τ t13).trans l3.symm)))
  have h1 : u₁ = u₃ := by
    by_contra hne
    exact h23 (injOf _ _ _ a2 a3 ((levelOf v₂ u₁ u₃ i₁ i₃ hne a2 c2).trans
      ((congrArg τ t23).trans l3.symm)))
  exact hu (h1.trans h2.symm)

omit hh hT in
theorem cleaning_r5 : ∀ v₁ v₂ v₃, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
    v.pos ((Q.step h).lam v₁) = v.pos ((Q.step h).lam v₂) →
    v.pos ((Q.step h).lam v₂) = v.pos ((Q.step h).lam v₃) → ∀ i₁ i₂ i₃,
      v₂ ∈ (Q.step h).f i₁ '' supp D → v₃ ∈ (Q.step h).f i₁ '' supp D →
      v₁ ∈ (Q.step h).f i₂ '' supp D → v₃ ∈ (Q.step h).f i₂ '' supp D →
      v₁ ∈ (Q.step h).f i₃ '' supp D → v₂ ∈ (Q.step h).f i₃ '' supp D → i₁ = i₂ ∧ i₂ = i₃ := by
  rintro v₁ v₂ v₃ h12 h13 h23 t12 t23 ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ ⟨u₃, i₃⟩ a2 a3 b1 b3 c1 c2
  obtain rfl : u₁ = u₂ := cleaning_r5_aux hv hτ h13 h23 (t12.trans t23) t23 a2 a3 b1 b3 c1 c2
  obtain rfl : u₁ = u₃ := cleaning_r5_aux hv hτ h12.symm h13.symm t12.symm (t12.trans t23).symm
    b3 b1 c2 c1 a2 a3
  obtain ⟨z₂, hz₂, rfl⟩ := a2
  obtain ⟨z₃, hz₃, rfl⟩ := a3
  obtain ⟨z₁, hz₁, rfl⟩ := b1
  obtain ⟨y₃, hy₃, b3⟩ := b3
  obtain ⟨y₁, hy₁, c1⟩ := c1
  obtain ⟨y₂, hy₂, c2⟩ := c2
  have lev : ∀ i z, v.pos ((Q.step h).lam ((Q.step h).f (u₁, i) z)) = v.pos (Q.lam (Q.f i z)) :=
    fun i z => congrArg v.pos (Q.lam_phi h u₁ _)
  have := hI.r5 (Q.f i₂ z₁) (Q.f i₁ z₂) (Q.f i₁ z₃) (fun e => h12 (congrArg (Q.phi h u₁) e))
    (fun e => h13 (congrArg (Q.phi h u₁) e)) (fun e => h23 (congrArg (Q.phi h u₁) e))
    ((lev i₂ z₁).symm.trans (t12.trans (lev i₁ z₂)))
    ((lev i₁ z₂).symm.trans (t23.trans (lev i₁ z₃))) i₁ i₂ i₃ ⟨z₂, hz₂, rfl⟩ ⟨z₃, hz₃, rfl⟩
    ⟨z₁, hz₁, rfl⟩ ⟨y₃, hy₃, Q.phi_inj h u₁ b3⟩ ⟨y₁, hy₁, Q.phi_inj h u₁ c1⟩
    ⟨y₂, hy₂, Q.phi_inj h u₁ c2⟩
  exact ⟨congrArg (Prod.mk u₁) this.1, congrArg (Prod.mk u₁) this.2⟩

theorem cleaning_step : CleaningInv v (Q.step h) (T \ {τ}) where
  r1 := cleaning_r1 hv hτ hh hI
  r2 := cleaning_r2 hv hτ hh hI hT
  r3 := Q.clean_step h (fun s hs => hv.x1 s (hv.cells_sub hs)) hτ hI.r3
  r4 := cleaning_r4 hv hτ hh hI hT
  r5 := cleaning_r5 hv hτ hI

end Step

theorem lemma_cleaning (hX : LemmaXi) : LemmaCleaning := by
  intro V _ D hne hp hb r hr
  obtain ⟨v, hF, E, hv⟩ := hX V D hne hp hb r hr
  have := v.finH
  have := v.finN
  obtain ⟨Q, hI, hQ⟩ := partite_construction D r hr hF (CleaningInv v) (cleaning_zero hb hne) (by
    intro Q T hT hI τ hτ
    have := Q.finV
    obtain ⟨h, hF', E', hh⟩ := hX Q.V (Q.D D τ) (Q.D_nonempty (hT hτ))
      (Q.D_partite (cleaning_tau_inj hv (hT hτ))) (cleaning_good hI hτ) r hr
    exact ⟨h, hF', cleaning_step hv (hT hτ) hh hI hτ⟩)
  exact ⟨cleaningHorizontal Q, hQ, cleaning_final hv hI⟩

end Cleaning

section Abstract

structure FinalCtx {V N : Type} (G J : V → V → Prop) (P : N → Set V) (H : V → Prop)
    (τ : V → Fin 3) : Prop where
  gs : ∀ {v w}, G v w → G w v
  js : ∀ {v w}, J v w → J w v
  gj : ∀ {v w}, G v w → J v w
  jp : ∀ {v w}, J v w → ∃ u, v ∈ P u ∧ w ∈ P u
  two : ∀ {u u' v}, u ≠ u' → v ∈ P u → v ∈ P u' → H v
  k1 : ∀ {u u' v w}, u ≠ u' → v ≠ w → v ∈ P u → w ∈ P u → v ∈ P u' → w ∈ P u' → J v w
  jh : ∀ {v w}, J v w → H v → H w → τ v ≠ τ w
  k3 : ∀ {v w}, G v w → H v → H w → (τ v = 0 ∧ τ w = 2) ∨ (τ v = 2 ∧ τ w = 0)
  k0 : ∀ {v w}, J v w → H v → H w → τ v = 0 → τ w = 2 → G v w
  h2 : ∀ {a a' b b'}, H a → H a' → H b → H b' → a ≠ a' → b ≠ b' →
    G a b → G a' b → G a b' → G a' b' → False
  h3 : ∀ {u a a' b}, H a → H a' → H b → a ≠ a' → G a b → G a' b → a ∈ P u → a' ∈ P u → b ∈ P u
  h5 : ∀ {u₁ u₂ u₃ v₁ v₂ v₃}, H v₁ → H v₂ → H v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
    τ v₁ = τ v₂ → τ v₂ = τ v₃ → v₂ ∈ P u₁ → v₃ ∈ P u₁ → v₁ ∈ P u₂ → v₃ ∈ P u₂ →
    v₁ ∈ P u₃ → v₂ ∈ P u₃ → u₁ = u₂

variable {V N : Type} {G J : V → V → Prop} {P : N → Set V} {H : V → Prop} {τ : V → Fin 3}

theorem final_three (K : FinalCtx G J P H τ) {x y z : V} (h1 : J x y) (h2 : J y z) (h3 : J x z) :
    (∃ u, x ∈ P u ∧ y ∈ P u ∧ z ∈ P u) ∨ (H x ∧ H y ∧ H z) := by
  obtain ⟨u1, x1, y1⟩ := K.jp h1
  obtain ⟨u2, y2, z2⟩ := K.jp h2
  obtain ⟨u3, x3, z3⟩ := K.jp h3
  by_cases e12 : u1 = u2
  · subst e12; exact Or.inl ⟨u1, x1, y1, z2⟩
  by_cases e13 : u1 = u3
  · subst e13; exact Or.inl ⟨u1, x1, y1, z3⟩
  by_cases e23 : u2 = u3
  · subst e23; exact Or.inl ⟨u2, x3, y2, z2⟩
  exact Or.inr ⟨K.two e13 x1 x3, K.two e12 y1 y2, K.two e23 z2 z3⟩

theorem final_p3 (K : FinalCtx G J P H τ) {x a z : V} (h : J x z) (g1 : G x a) (g2 : G a z) :
    ∃ u, x ∈ P u ∧ a ∈ P u ∧ z ∈ P u := by
  rcases final_three K (K.gj g1) (K.gj g2) h with h' | ⟨hx, ha, hz⟩
  · exact h'
  · exfalso
    apply K.jh h hx hz
    rcases K.k3 g1 hx ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases K.k3 g2 ha hz with ⟨s, t⟩ | ⟨s, t⟩
    · exact absurd (q.symm.trans s) (by decide)
    · exact p.trans t.symm
    · exact p.trans t.symm
    · exact absurd (q.symm.trans s) (by decide)

theorem final_arc (K : FinalCtx G J P H τ) {u : N} {a a' b : V} (ne : a ≠ a') (g : G a b)
    (g' : G a' b) (ha : a ∈ P u) (ha' : a' ∈ P u) : J a a' ∨ b ∈ P u := by
  obtain ⟨u3, x3, y3⟩ := K.jp (K.gj g')
  obtain ⟨u4, x4, y4⟩ := K.jp (K.gj g)
  by_cases e3 : u = u3
  · subst e3; exact Or.inr y3
  by_cases e4 : u = u4
  · subst e4; exact Or.inr y4
  by_cases e : u3 = u4
  · subst e; exact Or.inl (K.k1 e3 ne ha ha' x4 x3)
  exact Or.inr (K.h3 (K.two e4 ha x4) (K.two e3 ha' x3) (K.two e y3 y4) ne g g' ha ha')

theorem final_p5 (K : FinalCtx G J P H τ) {a a' b b' : V} (ne : a ≠ a') (ne' : b ≠ b') (g1 : G a b)
    (g2 : G b a') (g3 : G a' b') (g4 : G b' a) :
    J a a' ∨ J b b' ∨ ∃ u, a ∈ P u ∧ a' ∈ P u ∧ b ∈ P u ∧ b' ∈ P u := by
  obtain ⟨u1, a1, b1⟩ := K.jp (K.gj g1)
  obtain ⟨u2, b2, a2⟩ := K.jp (K.gj g2)
  obtain ⟨u3, a3, b3⟩ := K.jp (K.gj g3)
  obtain ⟨u4, b4, a4⟩ := K.jp (K.gj g4)
  by_cases e12 : u1 = u2
  · subst e12
    rcases final_arc K ne (K.gs g4) g3 a1 a2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨u1, a1, a2, b1, h⟩)
  by_cases e23 : u2 = u3
  · subst e23
    rcases final_arc K ne' (K.gs g1) g4 b2 b3 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u2, h, a2, b2, b3⟩)
  by_cases e34 : u3 = u4
  · subst e34
    rcases final_arc K ne g1 (K.gs g2) a4 a3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨u3, a4, a3, h, b3⟩)
  by_cases e41 : u4 = u1
  · subst e41
    rcases final_arc K ne' g2 (K.gs g3) b1 b4 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u4, a1, h, b1, b4⟩)
  exact (K.h2 (K.two e41 a4 a1) (K.two e23 a2 a3) (K.two e12 b1 b2) (K.two e34 b3 b4) ne ne'
    g1 (K.gs g2) (K.gs g4) g3).elim

theorem final_private (K : FinalCtx G J P H τ) {u : N} {v w : V} (hv : ¬ H v) (hP : v ∈ P u)
    (hJ : J v w) : w ∈ P u := by
  obtain ⟨u', x, y⟩ := K.jp hJ
  by_cases e : u = u'
  · subst e; exact y
  · exact absurd (K.two e hP x) hv

theorem final_g (K : FinalCtx G J P H τ) {v w : V} (hJ : J v w) (hv : H v) (hw : H w)
    (ev : τ v ≠ 1) (ew : τ w ≠ 1) : G v w := by
  have hne := K.jh hJ hv hw
  have key : ∀ x y : Fin 3, x ≠ y → x ≠ 1 → y ≠ 1 → (x = 0 ∧ y = 2) ∨ (y = 0 ∧ x = 2) := by
    decide
  rcases key _ _ hne ev ew with ⟨p, q⟩ | ⟨p, q⟩
  · exact K.k0 hJ hv hw p q
  · exact K.gs (K.k0 (K.js hJ) hw hv p q)

theorem final_k4 (K : FinalCtx G J P H τ) {v w : V} (g : G v w) (hw : H w) (e : τ w = 1) : ¬ H v := by
  intro hv
  rcases K.k3 g hv hw with ⟨-, q⟩ | ⟨-, q⟩ <;> exact absurd (e.symm.trans q) (by decide)

theorem final_one {b b' : V} (h : (τ b = 1 ∧ τ b' ≠ 1) ∨ (τ b' = 1 ∧ τ b ≠ 1)) (e : τ b' = 1) :
    τ b ≠ 1 := by
  rcases h with h | h
  · exact absurd e h.2
  · exact h.2

theorem final_7_2 (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {u : N} {a a' b b' : V} (ne : a ≠ a') (ne' : b ≠ b') (g1 : G a b) (g2 : G a' b)
    (g3 : G a b') (g4 : G a' b') (ha : ¬ H a) (hP : a ∈ P u) (ha' : a' ∉ P u) :
    H b ∧ H b' ∧ ¬ H a' ∧ ((τ b = 1 ∧ τ b' ≠ 1) ∨ (τ b' = 1 ∧ τ b ≠ 1)) := by
  have hb := final_private K ha hP (K.gj g1)
  have hb' := final_private K ha hP (K.gj g3)
  have hj : J b b' := (p5 ne ne' g1 (K.gs g2) g4 (K.gs g3)).resolve_left
    (fun j => ha' (final_private K ha hP j))
  obtain ⟨u', x, y, z⟩ := final_p3 K hj (K.gs g2) g4
  have hne : u ≠ u' := fun e => ha' (e ▸ y)
  have Hb := K.two hne hb x
  have Hb' := K.two hne hb' z
  have tn := K.jh hj Hb Hb'
  have key : τ b = 1 ∨ τ b' = 1 := by
    by_contra hc
    rw [not_or] at hc
    exact nt (final_g K hj Hb Hb' hc.1 hc.2) (K.gs g4) (K.gs g2)
  rcases key with e | e
  · exact ⟨Hb, Hb', final_k4 K g2 Hb e, Or.inl ⟨e, fun e' => tn (e.trans e'.symm)⟩⟩
  · exact ⟨Hb, Hb', final_k4 K g4 Hb' e, Or.inr ⟨e, fun e' => tn (e'.trans e.symm)⟩⟩

theorem final_7_3 (K : FinalCtx G J P H τ) (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {u u' : N} (hu : u ≠ u') {v x y z : V} (gx : G v x) (gy : G v y) (gz : G v z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (x1 : x ∈ P u) (y1 : y ∈ P u) (z1 : z ∈ P u)
    (x2 : x ∈ P u') (y2 : y ∈ P u') (z2 : z ∈ P u') : False := by
  have Hx := K.two hu x1 x2
  have Hy := K.two hu y1 y2
  have Hz := K.two hu z1 z2
  have jxy := K.k1 hu xy x1 y1 x2 y2
  have jxz := K.k1 hu xz x1 z1 x2 z2
  have jyz := K.k1 hu yz y1 z1 y2 z2
  by_cases ex : τ x = 1
  · exact nt gy (final_g K jyz Hy Hz (fun e => K.jh jxy Hx Hy (ex.trans e.symm))
      (fun e => K.jh jxz Hx Hz (ex.trans e.symm))) gz
  by_cases ey : τ y = 1
  · exact nt gx (final_g K jxz Hx Hz ex (fun e => K.jh jyz Hy Hz (ey.trans e.symm))) gz
  exact nt gx (final_g K jxy Hx Hy ex ey) gy

theorem final_caseI (K : FinalCtx G J P H τ) (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {a b : Fin 4 → V} (ha : Injective a) (hG : ∀ i j, i ≠ j → G (a i) (b j)) {u : N}
    (hP : ∀ k, a k ∈ P u) (j : Fin 4) : b j ∈ P u := by
  have key : ∀ j : Fin 4, ∃ x y z, x ≠ j ∧ y ≠ j ∧ z ≠ j ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide
  obtain ⟨x, y, z, xj, yj, zj, xy, xz, yz⟩ := key j
  by_cases Hx : H (a x)
  swap
  · exact final_private K Hx (hP x) (K.gj (hG x j xj))
  by_cases Hy : H (a y)
  swap
  · exact final_private K Hy (hP y) (K.gj (hG y j yj))
  by_cases Hb : H (b j)
  · exact K.h3 Hx Hy Hb (ha.ne xy) (hG x j xj) (hG y j yj) (hP x) (hP y)
  obtain ⟨u', -, hb⟩ := K.jp (K.gj (hG x j xj))
  by_cases e : u = u'
  · subst e; exact hb
  have B : ∀ s, s ≠ j → a s ∈ P u' := fun s hs => final_private K Hb hb (K.js (K.gj (hG s j hs)))
  exact (final_7_3 K nt e (K.gs (hG x j xj)) (K.gs (hG y j yj)) (K.gs (hG z j zj)) (ha.ne xy)
    (ha.ne xz) (ha.ne yz) (hP x) (hP y) (hP z) (B x xj) (B y yj) (B z zj)).elim

theorem final_caseII (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {a b : Fin 4 → V} (ha : Injective a) (hb : Injective b)
    (hG : ∀ i j, i ≠ j → G (a i) (b j)) {u : N} {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (hi : ¬ H (a i)) (hP : a i ∈ P u)
    (hj : a j ∉ P u) (hl : τ (b l) = 1) : False := by
  obtain ⟨Hbk, Hbl, Haj, hc⟩ := final_7_2 K p5 nt (ha.ne ij) (hb.ne kl) (hG i k ik) (hG j k jk)
    (hG i l il) (hG j l jl) hi hP hj
  have tk := final_one hc hl
  obtain ⟨u2, xj, -⟩ := K.jp (K.gj (hG j k jk))
  have n12 : u ≠ u2 := fun e => hj (e ▸ xj)
  have Hak : ¬ H (a k) := final_k4 K (hG k l kl) Hbl hl
  obtain ⟨u3, xk, -⟩ := K.jp (K.gj (hG k l kl))
  have B1 : ∀ s, i ≠ s → b s ∈ P u := fun s hs => final_private K hi hP (K.gj (hG i s hs))
  have B2 : ∀ s, j ≠ s → b s ∈ P u2 := fun s hs => final_private K Haj xj (K.gj (hG j s hs))
  have B3 : ∀ s, k ≠ s → b s ∈ P u3 := fun s hs => final_private K Hak xk (K.gj (hG k s hs))
  by_cases e13 : u = u3
  · subst e13
    exact final_7_3 K nt n12 (hG j i ij.symm) (hG j k jk) (hG j l jl) (hb.ne ik) (hb.ne il)
      (hb.ne kl) (B3 i ik.symm) (B1 k ik) (B1 l il) (B2 i ij.symm) (B2 k jk) (B2 l jl)
  by_cases e23 : u2 = u3
  · subst e23
    exact final_7_3 K nt n12 (hG i j ij) (hG i k ik) (hG i l il) (hb.ne jk) (hb.ne jl)
      (hb.ne kl) (B1 j ij) (B1 k ik) (B1 l il) (B3 j jk.symm) (B2 k jk) (B2 l jl)
  obtain ⟨Hbj, -, -, cj⟩ := final_7_2 K p5 nt (ha.ne ik) (hb.ne jl) (hG i j ij) (hG k j jk.symm)
    (hG i l il) (hG k l kl) hi hP (fun h => Hak (K.two e13 h xk))
  obtain ⟨Hbi, -, -, ci⟩ := final_7_2 K p5 nt (ha.ne jk) (hb.ne il) (hG j i ij.symm)
    (hG k i ik.symm) (hG j l jl) (hG k l kl) Haj xj (fun h => Hak (K.two e23 h xk))
  have tj := final_one cj hl
  have ti := final_one ci hl
  by_cases Hl : H (a l)
  · have aux : ∀ s s', l ≠ s → l ≠ s' → H (b s) → H (b s') → τ (b s) = τ (b s') := by
      intro s s' hs hs' h h'
      rcases K.k3 (hG l s hs) Hl h with ⟨p, q⟩ | ⟨p, q⟩ <;>
        rcases K.k3 (hG l s' hs') Hl h' with ⟨p', q'⟩ | ⟨p', q'⟩
      · exact q.trans q'.symm
      · exact absurd (p.symm.trans p') (by decide)
      · exact absurd (p.symm.trans p') (by decide)
      · exact q.trans q'.symm
    exact n12 (K.h5 Hbi Hbj Hbk (hb.ne ij) (hb.ne ik) (hb.ne jk)
      (aux i j il.symm jl.symm Hbi Hbj) (aux j k jl.symm kl.symm Hbj Hbk)
      (B1 j ij) (B1 k ik) (B2 i ij.symm) (B2 k jk) (B3 i ik.symm) (B3 j jk.symm))
  · obtain ⟨u4, xl, -⟩ := K.jp (K.gj (hG l i il.symm))
    have e1 : u = u4 := by
      by_contra e
      have := (final_7_2 K p5 nt (ha.ne il) (hb.ne jk) (hG i j ij) (hG l j jl.symm) (hG i k ik)
        (hG l k kl.symm) hi hP (fun h => Hl (K.two e h xl))).2.2.2
      rcases this with h | h
      · exact tj h.1
      · exact tk h.1
    have e2 : u2 = u4 := by
      by_contra e
      have := (final_7_2 K p5 nt (ha.ne jl) (hb.ne ik) (hG j i ij.symm) (hG l i il.symm)
        (hG j k jk) (hG l k kl.symm) Haj xj (fun h => Hl (K.two e h xl))).2.2.2
      rcases this with h | h
      · exact ti h.1
      · exact tk h.1
    exact n12 (e1.trans e2.symm)

theorem final_cube0 (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {a b : Fin 4 → V} (ha : Injective a) (hb : Injective b)
    (hG : ∀ i j, i ≠ j → G (a i) (b j)) {i : Fin 4} (hi : ¬ H (a i)) :
    ∃ u, (∀ k, a k ∈ P u) ∧ ∀ k, b k ∈ P u := by
  have key : ∀ i : Fin 4, ∃ j, i ≠ j := by decide
  have key2 : ∀ i j : Fin 4, i ≠ j → ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide
  obtain ⟨s, hs⟩ := key i
  obtain ⟨u, hP, -⟩ := K.jp (K.gj (hG i s hs))
  have hA : ∀ k, a k ∈ P u := by
    intro j
    by_contra hj
    have ij : i ≠ j := fun e => hj (e ▸ hP)
    obtain ⟨k, l, ik, il, jk, jl, kl⟩ := key2 i j ij
    rcases (final_7_2 K p5 nt (ha.ne ij) (hb.ne kl) (hG i k ik) (hG j k jk)
      (hG i l il) (hG j l jl) hi hP hj).2.2.2 with h | h
    · exact final_caseII K p5 nt ha hb hG ij il ik jl jk kl.symm hi hP hj h.1
    · exact final_caseII K p5 nt ha hb hG ij ik il jk jl kl hi hP hj h.1
  exact ⟨u, hA, final_caseI K nt ha hG hA⟩

theorem final_cube (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {a b : Fin 4 → V} (ha : Injective a) (hb : Injective b)
    (hG : ∀ i j, i ≠ j → G (a i) (b j)) :
    ∃ u, (∀ k, a k ∈ P u) ∧ ∀ k, b k ∈ P u := by
  by_cases h1 : ∃ i, ¬ H (a i)
  · obtain ⟨i, hi⟩ := h1
    exact final_cube0 K p5 nt ha hb hG hi
  by_cases h2 : ∃ i, ¬ H (b i)
  · obtain ⟨i, hi⟩ := h2
    obtain ⟨u, h, h'⟩ := final_cube0 K p5 nt hb ha (fun i j hij => K.gs (hG j i hij.symm)) hi
    exact ⟨u, h', h⟩
  have h1' : ∀ i, H (a i) := fun i => by_contra fun h => h1 ⟨i, h⟩
  have h2' : ∀ i, H (b i) := fun i => by_contra fun h => h2 ⟨i, h⟩
  exact (K.h2 (h1' 0) (h1' 1) (h2' 2) (h2' 3) (ha.ne (by decide)) (hb.ne (by decide))
    (hG 0 2 (by decide)) (hG 1 2 (by decide)) (hG 0 3 (by decide)) (hG 1 3 (by decide))).elim

end Abstract

section Template

variable {n : ℕ}

theorem final_cell_adj {c : Fin 3 → Fin n ⊕ Fin n} (hc : c ∈ Triples n) :
    (Crown n).Adj (c 0) (c 2) := by
  obtain ⟨l, k, hlk, rfl | rfl⟩ := hc
  · exact Or.inl ⟨l, k, hlk.ne, rfl, rfl⟩
  · exact Or.inl ⟨k, l, hlk.ne', rfl, rfl⟩

theorem final_cell_inj {c : Fin 3 → Fin n ⊕ Fin n} (hc : c ∈ Triples n) : Injective c := by
  obtain ⟨l, k, hlk, rfl | rfl⟩ := hc <;> intro x y e <;> fin_cases x <;> fin_cases y <;>
    first
    | rfl
    | (exfalso; simp at e; try omega)

theorem final_edge (i j : Fin n) (hij : i ≠ j) :
    ∃ c ∈ Triples n, c 0 = Sum.inl i ∧ c 2 = Sum.inr j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨_, ⟨i, j, h, Or.inl rfl⟩, rfl, rfl⟩
  · exact ⟨_, ⟨j, i, h, Or.inr rfl⟩, rfl, rfl⟩

theorem final_adj_cell {p q : Fin n ⊕ Fin n} (h : (Crown n).Adj p q) :
    ∃ c ∈ Triples n, (c 0 = p ∧ c 2 = q) ∨ (c 0 = q ∧ c 2 = p) := by
  rcases h with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · obtain ⟨c, hc, h0, h2⟩ := final_edge i j hij
    exact ⟨c, hc, Or.inl ⟨h0, h2⟩⟩
  · obtain ⟨c, hc, h0, h2⟩ := final_edge j i hij.symm
    exact ⟨c, hc, Or.inr ⟨h0, h2⟩⟩

theorem final_supp (hn : 2 ≤ n) (z : Fin n ⊕ Fin n) : z ∈ supp (Triples n) := by
  have key : ∀ i : Fin n, ∃ j, i ≠ j := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [e])⟩
  rcases z with i | i
  · obtain ⟨j, hj⟩ := key i
    obtain ⟨c, hc, h0, -⟩ := final_edge i j hj
    exact ⟨c, hc, 0, h0⟩
  · obtain ⟨j, hj⟩ := key i
    obtain ⟨c, hc, -, h2⟩ := final_edge j i hj.symm
    exact ⟨c, hc, 2, h2⟩

theorem final_no_triangle {p q s : Fin n ⊕ Fin n} (h1 : (Crown n).Adj p q) (h2 : (Crown n).Adj q s)
    (h3 : (Crown n).Adj p s) : False := by
  rcases h1 with ⟨_, _, -, rfl, rfl⟩ | ⟨_, _, -, rfl, rfl⟩ <;>
  rcases h2 with ⟨_, _, -, e, rfl⟩ | ⟨_, _, -, e, rfl⟩ <;>
  rcases h3 with ⟨_, _, -, e', e''⟩ | ⟨_, _, -, e', e''⟩ <;>
  first | cases e; done | cases e'; done | cases e''

end Template

section Concrete

variable {n r : ℕ} {Λ M : Type} {m : M → Fin n ⊕ Fin n → Λ}

def Together (Q : Picture m) (v w : Q.V) : Prop :=
  v ≠ w ∧ ∃ i, v ∈ range (Q.f i) ∧ w ∈ range (Q.f i)

structure FinalInv (Q : Picture m) (T : Set (Fin 3 → Λ)) : Prop where
  p1 : ∀ s ∈ cells (Triples n) Q.f, ∀ s' ∈ cells (Triples n) Q.f, s 0 = s' 0 → s 2 = s' 2 → s = s'
  p2 : Clean (Triples n) Q.f
  p3 : ∀ x a z, Together Q x z → GraphOf n Q.f x a → GraphOf n Q.f a z →
    ∃ i, x ∈ range (Q.f i) ∧ a ∈ range (Q.f i) ∧ z ∈ range (Q.f i)
  p5 : ∀ a a' b b', a ≠ a' → b ≠ b' → GraphOf n Q.f a b → GraphOf n Q.f b a' →
    GraphOf n Q.f a' b' → GraphOf n Q.f b' a → Together Q a a' ∨ Together Q b b'
  p6 : ∀ t ∈ T, ∀ x y z, Q.lam x = t 0 → Q.lam y = t 1 → Q.lam z = t 2 → Together Q x y →
    Together Q y z → Together Q x z →
    ∃ i, x ∈ range (Q.f i) ∧ y ∈ range (Q.f i) ∧ z ∈ range (Q.f i)
  p7 : ∀ a b : Fin 4 → Q.V, Injective a → Injective b → (∀ i j, a i ≠ b j) →
    (∀ i j, i ≠ j → GraphOf n Q.f (a i) (b j)) →
    ∃ i, (∀ k, a k ∈ range (Q.f i)) ∧ ∀ k, b k ∈ range (Q.f i)

theorem final_v4 (hV : Vertical n r Λ M m) (hn : 2 ≤ n) {t : Fin 3 → Λ}
    (ht : t ∈ cells (Triples n) m) (a : M) {p q : Fin n ⊕ Fin n} (hp : m a p = t 0)
    (hq : m a q = t 2) : ∃ c ∈ Triples n, m a ∘ c = t ∧ c 0 = p ∧ c 2 = q := by
  obtain ⟨c, hc, H⟩ := hV.strong t ht a
  obtain ⟨j, hj⟩ := H p (final_supp hn p) ⟨0, hp.symm⟩
  obtain ⟨k, hk⟩ := H q (final_supp hn q) ⟨2, hq.symm⟩
  have e : t = m a ∘ c := hV.ends t ht _ ⟨a, c, hc, rfl⟩
    ⟨j, by rw [comp_apply, hj, hp]⟩ ⟨k, by rw [comp_apply, hk, hq]⟩
  exact ⟨c, hc, e.symm, hV.inj a (by rw [hp, e]; rfl), hV.inj a (by rw [hq, e]; rfl)⟩

theorem final_inj (hV : Vertical n r Λ M m) (Q : Picture m) (i : Q.I) : Injective (Q.f i) := by
  intro x y e
  exact hV.inj (Q.p i) (by rw [← Q.hp, ← Q.hp, e])

theorem final_graph_symm {Q : Picture m} {v w : Q.V} (g : GraphOf n Q.f v w) : GraphOf n Q.f w v := by
  obtain ⟨i, p, q, h, e1, e2⟩ := g
  exact ⟨i, q, p, h.symm, e2, e1⟩

theorem final_together_symm {Q : Picture m} {v w : Q.V} (g : Together Q v w) : Together Q w v :=
  ⟨g.1.symm, g.2.imp fun _ h => h.symm⟩

theorem final_lam_ne (hV : Vertical n r Λ M m) {Q : Picture m} {v w : Q.V} (h : Together Q v w) :
    Q.lam v ≠ Q.lam w := by
  obtain ⟨hne, i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
  intro e
  rw [Q.hp, Q.hp] at e
  exact hne (by rw [hV.inj _ e])

theorem final_graph_iff (hV : Vertical n r Λ M m) (hn : 2 ≤ n) (Q : Picture m) (v w : Q.V) :
    GraphOf n Q.f v w ↔ Together Q v w ∧ ∃ t ∈ cells (Triples n) m,
      (t 0 = Q.lam v ∧ t 2 = Q.lam w) ∨ (t 0 = Q.lam w ∧ t 2 = Q.lam v) := by
  constructor
  · rintro ⟨i, p, q, h, rfl, rfl⟩
    refine ⟨⟨fun e => h.ne (final_inj hV Q i e), i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩, ?_⟩
    obtain ⟨c, hc, h'⟩ := final_adj_cell h
    refine ⟨m (Q.p i) ∘ c, ⟨_, c, hc, rfl⟩, ?_⟩
    rw [Q.hp, Q.hp, comp_apply, comp_apply]
    rcases h' with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · left; rw [e0, e2]; exact ⟨rfl, rfl⟩
    · right; rw [e0, e2]; exact ⟨rfl, rfl⟩
  · rintro ⟨⟨-, i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩, t, ht, h⟩
    rw [Q.hp, Q.hp] at h
    rcases h with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hV hn ht (Q.p i) e0.symm e2.symm
      exact ⟨i, _, _, final_cell_adj hc, rfl, rfl⟩
    · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hV hn ht (Q.p i) e0.symm e2.symm
      exact ⟨i, _, _, (final_cell_adj hc).symm, rfl, rfl⟩

theorem final_together (hV : Vertical n r Λ M m) (hn : 2 ≤ n) (Q : Picture m) {i : Q.I}
    {p q : Fin n ⊕ Fin n} (h : GraphOf n Q.f (Q.f i p) (Q.f i q)) : (Crown n).Adj p q := by
  obtain ⟨-, t, ht, h⟩ := (final_graph_iff hV hn Q _ _).1 h
  rw [Q.hp, Q.hp] at h
  rcases h with ⟨e0, e2⟩ | ⟨e0, e2⟩
  · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hV hn ht (Q.p i) e0.symm e2.symm
    exact final_cell_adj hc
  · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hV hn ht (Q.p i) e0.symm e2.symm
    exact (final_cell_adj hc).symm

theorem final_triangle (hV : Vertical n r Λ M m) (hn : 2 ≤ n) {Q : Picture m}
    (p3 : ∀ x a z, Together Q x z → GraphOf n Q.f x a → GraphOf n Q.f a z →
      ∃ i, x ∈ range (Q.f i) ∧ a ∈ range (Q.f i) ∧ z ∈ range (Q.f i))
    {x y z : Q.V} (h1 : GraphOf n Q.f x y) (h2 : GraphOf n Q.f y z) (h3 : GraphOf n Q.f x z) :
    False := by
  obtain ⟨i, ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩ := p3 x y z ((final_graph_iff hV hn Q _ _).1 h3).1 h1 h2
  exact final_no_triangle (final_together hV hn Q h1) (final_together hV hn Q h2) (final_together hV hn Q h3)

theorem final_cell_graph {Q : Picture m} {s : Fin 3 → Q.V} (hs : s ∈ cells (Triples n) Q.f) :
    GraphOf n Q.f (s 0) (s 2) := by
  obtain ⟨i, c, hc, rfl⟩ := hs
  exact ⟨i, _, _, final_cell_adj hc, rfl, rfl⟩

theorem final_cell_together (hV : Vertical n r Λ M m) {Q : Picture m} {s : Fin 3 → Q.V}
    (hs : s ∈ cells (Triples n) Q.f) {j k : Fin 3} (hjk : j ≠ k) : Together Q (s j) (s k) := by
  obtain ⟨i, c, hc, rfl⟩ := hs
  exact ⟨fun e => hjk (final_cell_inj hc (final_inj hV Q i e)), i, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem final_good (hV : Vertical n r Λ M m) (hn : 2 ≤ n) {Q : Picture m} {T : Set (Fin 3 → Λ)}
    (hI : FinalInv Q T) {t : Fin 3 → Λ} (hT : t ∈ T) (ht : t ∈ cells (Triples n) m) :
    Good (Q.D (Triples n) t) := by
  constructor
  · intro a ha b hb c hc e0 e2 e1
    have la := fun j => congrFun ha.2 j
    have lb := fun j => congrFun hb.2 j
    have j1 : Together Q (b 0) (a 1) := e0 ▸ final_cell_together hV ha.1 (by decide : (0 : Fin 3) ≠ 1)
    have j2 : Together Q (a 1) (b 2) := by
      rw [e1, e2]; exact final_cell_together hV hc.1 (by decide)
    have j3 : Together Q (b 0) (b 2) := final_cell_together hV hb.1 (by decide)
    obtain ⟨i, ⟨p, hp⟩, ⟨q, hq⟩, ⟨s, hs⟩⟩ := hI.p6 t hT _ _ _ (lb 0) (la 1) (lb 2) j1 j2 j3
    obtain ⟨d, hd, ed, d0, d2⟩ := final_v4 hV hn ht (Q.p i) (p := p) (q := s)
      (by rw [← Q.hp, hp]; exact lb 0) (by rw [← Q.hp, hs]; exact lb 2)
    have e := hI.p1 (Q.f i ∘ d) ⟨i, d, hd, rfl⟩ b hb.1 (by rw [comp_apply, d0, hp])
      (by rw [comp_apply, d2, hs])
    have d1 : d 1 = q := by
      apply hV.inj (Q.p i)
      rw [← Q.hp i q, hq]
      exact (congrFun ed 1).trans (la 1).symm
    rw [← e, comp_apply, d1, hq]
  · intro a ha b hb c hc d hd e1 e2 e3 e4
    by_contra hne
    rw [not_or] at hne
    have ga := final_cell_graph ha.1
    have gb := final_cell_graph hb.1
    have gc := final_cell_graph hc.1
    have gd := final_cell_graph hd.1
    rw [← e1] at gb
    rw [← e3] at gc
    rw [← e2, ← e4] at gd
    rcases hI.p5 (a 0) (c 0) (a 2) (b 2) hne.1 hne.2 ga (final_graph_symm gc) gd (final_graph_symm gb) with h | h
    · exact final_lam_ne hV h ((congrFun ha.2 0).trans (congrFun hc.2 0).symm)
    · exact final_lam_ne hV h ((congrFun ha.2 2).trans (congrFun hb.2 2).symm)

theorem final_zero [Finite M] (hV : Vertical n r Λ M m) (hn : 2 ≤ n) (T : Set (Fin 3 → Λ)) :
    FinalInv (Picture.pictureZero m) T := by
  have mem : ∀ (i : M) (x : M × (Fin n ⊕ Fin n)), x.1 = i → x ∈ range ((Picture.pictureZero m).f i) :=
    fun i x hx => ⟨x.2, by rw [← hx]; rfl⟩
  have mem' : ∀ (i : M) (x : M × (Fin n ⊕ Fin n)), x ∈ range ((Picture.pictureZero m).f i) → x.1 = i := by
    rintro i _ ⟨p, rfl⟩; rfl
  have sameCopy : ∀ x y : M × (Fin n ⊕ Fin n), Together (Picture.pictureZero m) x y → x.1 = y.1 := by
    rintro x y ⟨-, i, h1, h2⟩
    exact (mem' i x h1).trans (mem' i y h2).symm
  have sameCopyOfAdj : ∀ x y : M × (Fin n ⊕ Fin n), GraphOf n (Picture.pictureZero m).f x y → x.1 = y.1 :=
    fun x y h => sameCopy x y ((final_graph_iff hV hn _ _ _).1 h).1
  obtain ⟨c0, hc0, -⟩ := final_supp hn (Sum.inl ⟨0, by omega⟩)
  refine ⟨?_, Picture.clean_zero ⟨c0, hc0⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, c, hc, rfl⟩ _ ⟨i', c', hc', rfl⟩ e0 e2
    have e : i = i' := congrArg Prod.fst e0
    subst e
    have e0' : c 0 = c' 0 := congrArg Prod.snd e0
    have e2' : c 2 = c' 2 := congrArg Prod.snd e2
    have := hV.ends (m i ∘ c) ⟨i, c, hc, rfl⟩ (m i ∘ c') ⟨i, c', hc', rfl⟩
      ⟨0, by rw [comp_apply, comp_apply, e0']⟩ ⟨2, by rw [comp_apply, comp_apply, e2']⟩
    rw [(hV.inj i).comp_left this]
  · intro x a z h1 h2 h3
    exact ⟨x.1, mem _ _ rfl, mem _ _ (sameCopyOfAdj _ _ h2).symm, mem _ _ (sameCopy _ _ h1).symm⟩
  · intro a a' b b' ne _ g1 g2 _ _
    exact Or.inl ⟨ne, a.1, mem _ _ rfl, mem _ _ ((sameCopyOfAdj _ _ g1).trans (sameCopyOfAdj _ _ g2)).symm⟩
  · intro t _ x y z _ _ _ h1 _ h3
    exact ⟨x.1, mem _ _ rfl, mem _ _ (sameCopy _ _ h1).symm, mem _ _ (sameCopy _ _ h3).symm⟩
  · intro a b _ _ _ hG
    have key : ∀ k : Fin 4, ∃ j, 0 ≠ j ∧ k ≠ j := by decide
    have hA : ∀ k, (a k).1 = (a 0).1 := by
      intro k
      obtain ⟨j, h0, hk⟩ := key k
      exact (sameCopyOfAdj _ _ (hG k j hk)).trans (sameCopyOfAdj _ _ (hG 0 j h0)).symm
    refine ⟨(a 0).1, fun k => mem _ _ (hA k), fun k => mem _ _ ?_⟩
    obtain ⟨j, -, hk⟩ := key k
    exact (sameCopyOfAdj _ _ (hG j k hk.symm)).symm.trans (hA j)

variable {Q : Picture m} {t : Fin 3 → Λ} {h : Horizontal (Q.D (Triples n) t)}

theorem final_k1 (hL : Clean (Q.D (Triples n) t) h.U) {u u' : h.N} (hu : u ≠ u') :
    ∃ i, ∀ x : Q.V, Q.phi h u x ∈ range (Q.phi h u') → x ∈ range (Q.f i) := by
  obtain ⟨d, ⟨⟨i, c, hc, rfl⟩, -⟩, H⟩ := hL u u' hu
  refine ⟨i, ?_⟩
  rintro x ⟨y, hy⟩
  obtain ⟨hx, hy', e⟩ := Q.phi_eq h hu hy.symm
  obtain ⟨j, hj⟩ := H x hx y hy' e
  exact ⟨c j, hj⟩

theorem final_together_up {u : h.N} {x y : Q.V} (hJ : Together Q x y) :
    Together (Q.step h) (Q.phi h u x) (Q.phi h u y) := by
  obtain ⟨hne, i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hJ
  exact ⟨fun e => hne (Q.phi_inj h u e), (u, i), ⟨p, rfl⟩, ⟨q, rfl⟩⟩

theorem final_together_down (hL : Clean (Q.D (Triples n) t) h.U) {u : h.N} {x y : Q.V}
    (hJ : Together (Q.step h) (Q.phi h u x) (Q.phi h u y)) : Together Q x y := by
  obtain ⟨hne, ⟨u', i⟩, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hJ
  refine ⟨fun e => hne (by rw [e]), ?_⟩
  by_cases hu : u = u'
  · subst hu
    exact ⟨i, ⟨p, Q.phi_inj h u hp⟩, ⟨q, Q.phi_inj h u hq⟩⟩
  · obtain ⟨k, hk⟩ := final_k1 hL hu
    exact ⟨k, hk x ⟨_, hp⟩, hk y ⟨_, hq⟩⟩

theorem final_graph_down (hV : Vertical n r Λ M m) (hn : 2 ≤ n)
    (hL : Clean (Q.D (Triples n) t) h.U) {u : h.N} {x y : Q.V}
    (hG : GraphOf n (Q.step h).f (Q.phi h u x) (Q.phi h u y)) : GraphOf n Q.f x y := by
  obtain ⟨hJ, s, hs, e⟩ := (final_graph_iff hV hn (Q.step h) _ _).1 hG
  refine (final_graph_iff hV hn Q _ _).2 ⟨final_together_down hL hJ, s, hs, ?_⟩
  have ex : (Q.step h).lam (Q.phi h u x) = Q.lam x := Q.lam_phi h u x
  have ey : (Q.step h).lam (Q.phi h u y) = Q.lam y := Q.lam_phi h u y
  rw [ex, ey] at e
  exact e

theorem final_mem_D (hV : Vertical n r Λ M m) (ht : t ∈ cells (Triples n) m) {s : Fin 3 → Q.V}
    (hs : s ∈ cells (Triples n) Q.f) (h0 : s 0 ∈ supp (Q.D (Triples n) t))
    (h2 : s 2 ∈ supp (Q.D (Triples n) t)) : s ∈ Q.D (Triples n) t := by
  have aux : ∀ v ∈ supp (Q.D (Triples n) t), Q.lam v ∈ range t := by
    rintro _ ⟨d, hd, j, rfl⟩
    exact ⟨j, (congrFun hd.2 j).symm⟩
  exact ⟨hs, hV.ends _ (Q.lam_cells hs) _ ht (aux _ h0) (aux _ h2)⟩

theorem final_pos {s : Fin 3 → h.H} (hs : s ∈ cells (Q.D (Triples n) t) h.U) (j : Fin 3) :
    h.pos (s j) = j := by
  obtain ⟨u, d, hd, rfl⟩ := hs
  exact h.pos_U u d hd j

theorem final_k3 (hV : Vertical n r Λ M m) (ht : t ∈ cells (Triples n) m) {x y : h.H}
    (g : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y)) :
    ∃ s ∈ cells (Q.D (Triples n) t) h.U, (s 0 = x ∧ s 2 = y) ∨ (s 0 = y ∧ s 2 = x) := by
  obtain ⟨⟨u, i⟩, p, q, hadj, e1, e2⟩ := g
  obtain ⟨hp, ex⟩ := Q.phi_inl h (v := Q.f i p) e1
  obtain ⟨hq, ey⟩ := Q.phi_inl h (v := Q.f i q) e2
  obtain ⟨c, hc, ⟨c0, c2⟩ | ⟨c0, c2⟩⟩ := final_adj_cell hadj
  · have := final_mem_D hV ht ⟨i, c, hc, rfl⟩ (by rw [comp_apply, c0]; exact hp)
      (by rw [comp_apply, c2]; exact hq)
    exact ⟨_, ⟨u, _, this, rfl⟩, Or.inl ⟨by rw [comp_apply, comp_apply, c0, ex],
      by rw [comp_apply, comp_apply, c2, ey]⟩⟩
  · have := final_mem_D hV ht ⟨i, c, hc, rfl⟩ (by rw [comp_apply, c0]; exact hq)
      (by rw [comp_apply, c2]; exact hp)
    exact ⟨_, ⟨u, _, this, rfl⟩, Or.inr ⟨by rw [comp_apply, comp_apply, c0, ey],
      by rw [comp_apply, comp_apply, c2, ex]⟩⟩

theorem final_k3_pos (hV : Vertical n r Λ M m) (ht : t ∈ cells (Triples n) m) {x y : h.H}
    (g : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y)) :
    (h.pos x = 0 ∧ h.pos y = 2) ∨ (h.pos x = 2 ∧ h.pos y = 0) := by
  obtain ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := final_k3 hV ht g
  · exact Or.inl ⟨final_pos hs 0, final_pos hs 2⟩
  · exact Or.inr ⟨final_pos hs 2, final_pos hs 0⟩

theorem final_k3_cell (hV : Vertical n r Λ M m) (ht : t ∈ cells (Triples n) m) {x y : h.H}
    (g : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y)) (hx : h.pos x = 0) :
    ∃ s ∈ cells (Q.D (Triples n) t) h.U, s 0 = x ∧ s 2 = y := by
  obtain ⟨s, hs, h' | ⟨-, e⟩⟩ := final_k3 hV ht g
  · exact ⟨s, hs, h'⟩
  · have := final_pos hs 2
    rw [e, hx] at this
    exact absurd this (by decide)

theorem final_mem_P {u : h.N} {x : h.H} (hx : (Sum.inl x : h.H ⊕ (h.N × Q.V)) ∈ range (Q.phi h u)) :
    x ∈ h.U u '' supp (Q.D (Triples n) t) := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨h1, h2⟩ := Q.phi_inl h hv
  exact ⟨v, h1, h2⟩

theorem final_of_cell {u : h.N} {d : Fin 3 → Q.V} (hd : d ∈ Q.D (Triples n) t) {s : Fin 3 → h.H}
    (e : h.U u ∘ d = s) (j : Fin 3) :
    (Sum.inl (s j) : h.H ⊕ (h.N × Q.V)) ∈ range (Q.phi h u) :=
  ⟨d j, by rw [Q.phi_inside h (mem_supp hd j), ← e]; rfl⟩

theorem final_h2 (hV : Vertical n r Λ M m) (ht : t ∈ cells (Triples n) m) (hP : CleaningProperties h)
    {x x' y y' : h.H} (hx : h.pos x = 0) (hx' : h.pos x' = 0)
    (g1 : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y))
    (g2 : GraphOf n (Q.step h).f (Sum.inl x') (Sum.inl y))
    (g3 : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y'))
    (g4 : GraphOf n (Q.step h).f (Sum.inl x') (Sum.inl y')) : x = x' ∨ y = y' := by
  obtain ⟨a, ha, a0, a2⟩ := final_k3_cell hV ht g1 hx
  obtain ⟨b, hb, b0, b2⟩ := final_k3_cell hV ht g3 hx
  obtain ⟨c, hc, c0, c2⟩ := final_k3_cell hV ht g2 hx'
  obtain ⟨d, hd, d0, d2⟩ := final_k3_cell hV ht g4 hx'
  have := hP.h2 a ha b hb c hc d hd (a0.trans b0.symm) (c0.trans d0.symm) (a2.trans c2.symm)
    (b2.trans d2.symm)
  rwa [a0, c0, a2, b2] at this

theorem final_ctx (hV : Vertical n r Λ M m) (hn : 2 ≤ n) (ht : t ∈ cells (Triples n) m)
    (hP : CleaningProperties h) :
    FinalCtx (V := (Q.step h).V) (GraphOf n (Q.step h).f) (Together (Q.step h))
      (fun u => range (Q.phi h u)) (fun v => ∃ x, v = Sum.inl x)
      (Sum.elim h.pos (fun _ => 0)) where
  gs := final_graph_symm
  js := final_together_symm
  gj g := ((final_graph_iff hV hn _ _ _).1 g).1
  jp := by
    rintro _ _ ⟨-, ⟨u, i⟩, ⟨p, rfl⟩, ⟨q, rfl⟩⟩
    exact ⟨u, ⟨Q.f i p, rfl⟩, ⟨Q.f i q, rfl⟩⟩
  two := by
    rintro u u' _ hu ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨hx, -, -⟩ := Q.phi_eq h hu hy.symm
    exact ⟨h.U u x, Q.phi_inside h hx⟩
  k1 := by
    rintro u u' _ _ hu hne ⟨x, rfl⟩ ⟨y, rfl⟩ hx hy
    obtain ⟨i, hi⟩ := final_k1 hP.h4 hu
    obtain ⟨p, rfl⟩ := hi x hx
    obtain ⟨q, rfl⟩ := hi y hy
    exact ⟨hne, (u, i), ⟨p, rfl⟩, ⟨q, rfl⟩⟩
  jh := by
    rintro _ _ hJ ⟨x, rfl⟩ ⟨y, rfl⟩ e
    exact final_lam_ne hV hJ (congrArg t e)
  k3 := by
    rintro _ _ g ⟨x, rfl⟩ ⟨y, rfl⟩
    exact final_k3_pos hV ht g
  k0 := by
    rintro _ _ hJ ⟨x, rfl⟩ ⟨y, rfl⟩ hx hy
    exact (final_graph_iff hV hn _ _ _).2
      ⟨hJ, t, ht, Or.inl ⟨(congrArg t hx).symm, (congrArg t hy).symm⟩⟩
  h2 := by
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ ⟨b, rfl⟩ ⟨b', rfl⟩ ne ne' g1 g2 g3 g4
    rcases final_k3_pos hV ht g1 with ⟨pa, pb⟩ | ⟨pa, pb⟩
    · have pa' : h.pos a' = 0 := by
        rcases final_k3_pos hV ht g2 with e | e
        · exact e.1
        · exact absurd (pb.symm.trans e.2) (by decide)
      rcases final_h2 hV ht hP pa pa' g1 g2 g3 g4 with e | e
      · exact ne (congrArg Sum.inl e)
      · exact ne' (congrArg Sum.inl e)
    · have pb' : h.pos b' = 0 := by
        rcases final_k3_pos hV ht g3 with e | e
        · exact absurd (pa.symm.trans e.1) (by decide)
        · exact e.2
      rcases final_h2 hV ht hP pb pb' (final_graph_symm g1) (final_graph_symm g3) (final_graph_symm g2) (final_graph_symm g4) with e | e
      · exact ne' (congrArg Sum.inl e)
      · exact ne (congrArg Sum.inl e)
  h3 := by
    rintro u _ _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ ⟨b, rfl⟩ ne g1 g2 h1 h2
    rcases final_k3_pos hV ht g1 with ⟨pa, pb⟩ | ⟨pa, pb⟩
    · have pa' : h.pos a' = 0 := by
        rcases final_k3_pos hV ht g2 with e | e
        · exact e.1
        · exact absurd (pb.symm.trans e.2) (by decide)
      obtain ⟨s, hs, s0, s2⟩ := final_k3_cell hV ht g1 pa
      obtain ⟨s', hs', s0', s2'⟩ := final_k3_cell hV ht g2 pa'
      obtain ⟨d, hd, e⟩ := hP.h3.1 u s hs s' hs' (s2.trans s2'.symm)
        (fun e => ne (congrArg Sum.inl (s0.symm.trans (e.trans s0'))))
        (s0 ▸ final_mem_P h1) (s0' ▸ final_mem_P h2)
      exact s2 ▸ final_of_cell hd e 2
    · obtain ⟨s, hs, s0, s2⟩ := final_k3_cell hV ht (final_graph_symm g1) pb
      obtain ⟨s', hs', s0', s2'⟩ := final_k3_cell hV ht (final_graph_symm g2) pb
      obtain ⟨d, hd, e⟩ := hP.h3.2 u s hs s' hs' (s0.trans s0'.symm)
        (fun e => ne (congrArg Sum.inl (s2.symm.trans (e.trans s2'))))
        (s2 ▸ final_mem_P h1) (s2' ▸ final_mem_P h2)
      exact s0 ▸ final_of_cell hd e 0
  h5 := by
    rintro u₁ u₂ u₃ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ n1 n2 n3 e1 e2 h1 h2 h3 h4 h5 h6
    exact (hP.h5 a b c (fun e => n1 (congrArg Sum.inl e)) (fun e => n2 (congrArg Sum.inl e))
      (fun e => n3 (congrArg Sum.inl e)) e1 e2 u₁ u₂ u₃ (final_mem_P h1) (final_mem_P h2) (final_mem_P h3)
      (final_mem_P h4) (final_mem_P h5) (final_mem_P h6)).1

theorem final_p1_step (hV : Vertical n r Λ M m) (ht : t ∈ cells (Triples n) m)
    (hP : CleaningProperties h)
    (p1 : ∀ s ∈ cells (Triples n) Q.f, ∀ s' ∈ cells (Triples n) Q.f, s 0 = s' 0 → s 2 = s' 2 → s = s') :
    ∀ s ∈ cells (Triples n) (Q.step h).f, ∀ s' ∈ cells (Triples n) (Q.step h).f,
      s 0 = s' 0 → s 2 = s' 2 → s = s' := by
  intro s hs s' hs' e0 e2
  obtain ⟨u, d, hd, rfl⟩ := (Q.cells_step h).1 hs
  obtain ⟨u', d', hd', rfl⟩ := (Q.cells_step h).1 hs'
  by_cases hu : u = u'
  · subst hu
    rw [p1 d hd d' hd' (Q.phi_inj h u e0) (Q.phi_inj h u e2)]
  · obtain ⟨x0, y0, z0⟩ := Q.phi_eq h hu e0
    obtain ⟨x2, y2, z2⟩ := Q.phi_eq h hu e2
    have hD := final_mem_D hV ht hd x0 x2
    have hD' := final_mem_D hV ht hd' y0 y2
    rw [Q.phi_D h hD, Q.phi_D h hD',
      hP.h1 (h.U u ∘ d) ⟨u, d, hD, rfl⟩ (h.U u' ∘ d') ⟨u', d', hD', rfl⟩ z0 z2]

theorem final_step (hV : Vertical n r Λ M m) (hn : 2 ≤ n) (ht : t ∈ cells (Triples n) m)
    (hP : CleaningProperties h) {T : Set (Fin 3 → Λ)} (hT : T ⊆ cells (Triples n) m) (hI : FinalInv Q T) :
    FinalInv (Q.step h) (T \ {t}) := by
  have K := final_ctx (Q := Q) hV hn ht hP
  have p3 : ∀ x a z, Together (Q.step h) x z → GraphOf n (Q.step h).f x a →
      GraphOf n (Q.step h).f a z → ∃ i, x ∈ range ((Q.step h).f i) ∧
        a ∈ range ((Q.step h).f i) ∧ z ∈ range ((Q.step h).f i) := by
    intro x a z hJ g1 g2
    obtain ⟨u, ⟨x, rfl⟩, ⟨a, rfl⟩, ⟨z, rfl⟩⟩ := final_p3 K hJ g1 g2
    obtain ⟨i, ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩ := hI.p3 x a z (final_together_down hP.h4 hJ)
      (final_graph_down hV hn hP.h4 g1) (final_graph_down hV hn hP.h4 g2)
    exact ⟨(u, i), ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩
  have p5 : ∀ a a' b b', a ≠ a' → b ≠ b' → GraphOf n (Q.step h).f a b →
      GraphOf n (Q.step h).f b a' → GraphOf n (Q.step h).f a' b' →
      GraphOf n (Q.step h).f b' a → Together (Q.step h) a a' ∨ Together (Q.step h) b b' := by
    intro a a' b b' ne ne' g1 g2 g3 g4
    rcases final_p5 K ne ne' g1 g2 g3 g4 with e | e | ⟨u, ⟨a, rfl⟩, ⟨a', rfl⟩, ⟨b, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inl e
    · exact Or.inr e
    · rcases hI.p5 a a' b b' (fun e => ne (by rw [e])) (fun e => ne' (by rw [e]))
        (final_graph_down hV hn hP.h4 g1) (final_graph_down hV hn hP.h4 g2) (final_graph_down hV hn hP.h4 g3)
        (final_graph_down hV hn hP.h4 g4) with e | e
      · exact Or.inl (final_together_up e)
      · exact Or.inr (final_together_up e)
  refine ⟨final_p1_step hV ht hP hI.p1, Q.clean_step h hV.strong ht hI.p2, p3, p5, ?_, ?_⟩
  · intro t' ht' x y z ex ey ez h1 h2 h3
    rcases final_three K h1 h2 h3 with ⟨u, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ | ⟨⟨x, rfl⟩, -, ⟨z, rfl⟩⟩
    · obtain ⟨i, ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩ := hI.p6 t' ht'.1 x y z
        ((Q.lam_phi h u x).symm.trans ex) ((Q.lam_phi h u y).symm.trans ey)
        ((Q.lam_phi h u z).symm.trans ez) (final_together_down hP.h4 h1) (final_together_down hP.h4 h2)
        (final_together_down hP.h4 h3)
      exact ⟨(u, i), ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩
    · exact absurd (hV.ends t' (hT ht'.1) t ht ⟨h.pos x, ex⟩ ⟨h.pos z, ez⟩) ht'.2
  · intro a b ha hb hab hG
    obtain ⟨u, hA, hB⟩ := final_cube K (fun {a a' b b'} => p5 a a' b b')
      (fun {x y z} => final_triangle hV hn p3) ha hb hG
    choose a0 ha0 using hA
    choose b0 hb0 using hB
    obtain ⟨i, hA', hB'⟩ := hI.p7 a0 b0
      (fun x y e => ha (by rw [← ha0, ← ha0, e]))
      (fun x y e => hb (by rw [← hb0, ← hb0, e]))
      (fun x y e => hab x y (by rw [← ha0, ← hb0, e]))
      (fun x y hxy => final_graph_down (u := u) hV hn hP.h4 (by rw [ha0, hb0]; exact hG x y hxy))
    refine ⟨(u, i), fun k => ?_, fun k => ?_⟩
    · obtain ⟨p, hp⟩ := hA' k
      exact ⟨p, by rw [← ha0, ← hp]; rfl⟩
    · obtain ⟨p, hp⟩ := hB' k
      exact ⟨p, by rw [← hb0, ← hp]; rfl⟩

end Concrete

theorem lemma_final (hL : LemmaCleaning) : LemmaFinal := by
  intro n r hr hn Λ M _ _ m hV
  have cinj : ∀ t ∈ cells (Triples n) m, Injective t := by
    rintro _ ⟨a, c, hc, rfl⟩
    exact (hV.inj a).comp (final_cell_inj hc)
  obtain ⟨Q, hQ, hF⟩ := partite_construction (m := m) (Triples n) r hr hV.arrow FinalInv
    (final_zero hV hn _) (fun Q T hT hI t ht => by
      have := Q.finV
      obtain ⟨h, hF, hP⟩ := hL Q.V (Q.D (Triples n) t) (Q.D_nonempty (hT ht))
        (Q.D_partite (cinj t (hT ht))) (final_good hV hn hI ht (hT ht)) r hr
      exact ⟨h, hF, final_step hV hn (hT ht) hP hT hI⟩)
  refine ⟨Q, final_inj hV Q, hF, fun i p q => final_together hV hn Q, ?_, hQ.p2, hQ.p7⟩
  rintro s hs s' hs' (⟨e0, e2⟩ | ⟨e0, e2⟩)
  · exact hQ.p1 s hs s' hs' e0 e2
  · exfalso
    have e := hV.ends _ (Q.lam_cells hs) _ (Q.lam_cells hs') ⟨2, by rw [comp_apply, comp_apply, e0]⟩
      ⟨0, by rw [comp_apply, comp_apply, e2]⟩
    have := (congrFun e 0).trans (congrArg Q.lam e2.symm)
    exact absurd (cinj _ (Q.lam_cells hs) this) (by decide)

section CountableStep

open Cardinal

universe u

def CtblCond {W : Type u} (H : SimpleGraph W) (m : ℕ) : Prop :=
  ∀ A : Finset W, A.card = m → {x | ∀ a ∈ A, H.Adj a x}.Countable

def CtblClosed {W : Type u} (H : SimpleGraph W) (m : ℕ) (T : Set W) : Prop :=
  ∀ A : Finset W, A.card = m → (∀ a ∈ A, a ∈ T) → ∀ x, (∀ a ∈ A, H.Adj a x) → x ∈ T

def CtblOrder {W : Type u} (H : SimpleGraph W) (S : Set W) (r : W → W → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → r x y ∨ r y x) ∧
  ∀ y ∈ S, {x | x ∈ S ∧ H.Adj x y ∧ r x y}.Finite

theorem ctbl_closure {W : Type u} {H : SimpleGraph W} {m : ℕ} (hH : CtblCond H m) (S : Set W)
    {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hS : #S ≤ l) :
    ∃ T, S ⊆ T ∧ CtblClosed H m T ∧ #T ≤ l := by
  classical
  let F : Set W → Set W := fun T =>
    T ∪ ⋃ A : Finset ↥T, {x | A.card = m ∧ ∀ a ∈ A, H.Adj a.1 x}
  have hF : ∀ T : Set W, #T ≤ l → #(F T) ≤ l := by
    intro T hT
    refine (mk_union_le _ _).trans (add_le_of_le hl hT ?_)
    refine (mk_iUnion_le _).trans (mul_le_of_le hl ?_ (ciSup_le' fun A => le_trans ?_ hl))
    · exact (mk_le_of_surjective List.toFinset_surjective).trans
        ((mk_list_le_max _).trans (max_le hl hT))
    · rw [le_aleph0_iff_set_countable]
      by_cases hA : A.card = m
      · refine (hH (A.map (Embedding.subtype _)) (by rw [Finset.card_map, hA])).mono ?_
        rintro x ⟨-, hx⟩ a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
        exact hx b hb
      · exact countable_empty.mono (fun x hx => hA hx.1)
  let K : ℕ → Set W := fun n =>
    Nat.rec (motive := fun _ => Set W) S (fun _ T => F T) n
  have hK : Monotone K := monotone_nat_of_le_succ fun n => subset_union_left
  have hKl : ∀ n, #(K n) ≤ l := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih => exact hF _ ih
  refine ⟨⋃ n, K n, subset_iUnion K 0, ?_, ?_⟩
  · intro A hA hAT x hx
    obtain ⟨n, hn⟩ := hK.directed_le.exists_mem_subset_of_finset_subset_biUnion
      (s := A) (fun a ha => hAT a ha)
    refine mem_iUnion.2 ⟨n + 1, Or.inr (mem_iUnion.2 ⟨A.subtype (· ∈ K n), ?_, ?_⟩)⟩
    · rw [Finset.card_subtype, Finset.filter_true_of_mem (fun a ha => hn ha), hA]
    · intro a ha
      exact hx _ (Finset.mem_subtype.1 ha)
  · have h1 := mk_iUnion_le_lift K
    rw [lift_id'.{0, u}] at h1
    refine h1.trans (mul_le_of_le hl (by simpa using hl) (ciSup_le' fun n => ?_))
    rw [lift_id'.{0, u}]
    exact hKl n

theorem ctbl_order {W : Type u} {H : SimpleGraph W} {m : ℕ} (hm : 0 < m) (hH : CtblCond H m)
    (k : Cardinal.{u}) : ∀ S : Set W, #S = k → ∃ r, CtblOrder H S r := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  intro S hS
  rcases le_or_gt k ℵ₀ with hk | hk
  · obtain ⟨f, hf⟩ := countable_iff_exists_injOn.1 (le_aleph0_iff_set_countable.1 (hS.trans_le hk))
    refine ⟨fun x y => f x < f y, fun x => lt_irrefl _, fun x y z => lt_trans,
      fun x hx y hy hxy => lt_or_gt_of_ne (fun e => hxy.ne (hf hx hy e)), fun y _ => ?_⟩
    refine Set.Finite.of_finite_image (f := f) ((finite_Iio (f y)).subset ?_)
      (hf.mono (fun x hx => hx.1))
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2
  obtain ⟨_, _, hα⟩ := exists_ord_eq_type_lt ↥S
  have hinf : ℵ₀ ≤ #S := hk.le.trans hS.ge
  let V : ↥S → Set W := fun a => ⋂₀ {T | Subtype.val '' Iic a ⊆ T ∧ CtblClosed H m T}
  have hVc : ∀ a, CtblClosed H m (V a) := fun a A hA hAT x hx T hT =>
    hT.2 A hA (fun b hb => hAT b hb T hT) x hx
  have hVm : ∀ a b, a ≤ b → V a ⊆ V b := fun a b hab x hx T hT =>
    hx T ⟨(image_mono (Iic_subset_Iic.2 hab)).trans hT.1, hT.2⟩
  have hVx : ∀ a : ↥S, a.1 ∈ V a := fun a T hT => hT.1 ⟨a, le_refl a, rfl⟩
  have hVk : ∀ a, #(V a) < k := by
    intro a
    obtain ⟨T, h1, h2, h3⟩ := ctbl_closure hH (Subtype.val '' Iic a)
      (le_max_left ℵ₀ #(Iic a)) (mk_image_le.trans (le_max_right _ _))
    have h4 : V a ⊆ T := fun x hx => hx T ⟨h1, h2⟩
    refine (mk_le_mk_of_subset h4).trans_lt (h3.trans_lt ?_)
    exact max_lt hk ((mk_Iic_lt a hα hinf).trans_eq hS)
  have hne : Nonempty ↥S := mk_ne_zero_iff.1 (aleph0_pos.trans_le hinf).ne'
  have H1 : ∀ x, ∃ a : ↥S, x ∈ S → x ∈ V a ∧ ∀ b < a, x ∉ V b := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, ha, hmin⟩ := (wellFounded_lt (α := ↥S)).has_min {a | x ∈ V a}
        ⟨⟨x, hx⟩, hVx ⟨x, hx⟩⟩
      exact ⟨a, fun _ => ⟨ha, fun b hb hb' => hmin b hb' hb⟩⟩
    · exact ⟨hne.some, fun h => absurd h hx⟩
  choose ρ hρ using H1
  have H2 : ∀ a : ↥S, ∃ r, CtblOrder H {x | x ∈ S ∧ ρ x = a} r := by
    intro a
    refine ih _ ((mk_le_mk_of_subset ?_).trans_lt (hVk a)) _ rfl
    rintro x ⟨hx, rfl⟩
    exact (hρ x hx).1
  choose R hR using H2
  refine ⟨fun x y => ρ x < ρ y ∨ (ρ x = ρ y ∧ R (ρ y) x y), ?_, ?_, ?_, ?_⟩
  · rintro x (h | ⟨-, h⟩)
    · exact lt_irrefl _ h
    · exact (hR _).1 x h
  · rintro x y z (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h1.trans_eq e2)
    · exact Or.inl (e1.trans_lt h2)
    · rw [e2] at h1
      exact Or.inr ⟨e1.trans e2, (hR _).2.1 x y z h1 h2⟩
  · intro x hx y hy hxy
    rcases lt_trichotomy (ρ x) (ρ y) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases (hR (ρ y)).2.2.1 x ⟨hx, h⟩ y ⟨hy, rfl⟩ hxy with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · rw [← h] at h'
        exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  · intro y hy
    have h1 : {x | x ∈ S ∧ H.Adj x y ∧ ρ x < ρ y}.Finite := by
      by_contra hcon
      obtain ⟨A, hA, hAm⟩ := Set.Infinite.exists_subset_card_eq hcon m
      obtain ⟨z, hz, hmax⟩ := A.exists_max_image ρ (Finset.card_pos.1 (hAm ▸ hm))
      exact (hρ y hy).2 _ (hA hz).2.2 (hVc _ A hAm
        (fun x hx => hVm _ _ (hmax x hx) (hρ x (hA hx).1).1) y (fun a ha => (hA ha).2.1))
    refine (h1.union ((hR (ρ y)).2.2.2 y ⟨hy, rfl⟩)).subset ?_
    rintro x ⟨hx, hxy, h | ⟨e, h⟩⟩
    · exact Or.inl ⟨hx, hxy, h⟩
    · exact Or.inr ⟨⟨hx, e⟩, hxy, h⟩

theorem ctbl_max {B W : Type*} {r : W → W → Prop} (h1 : ∀ x, ¬ r x x)
    (h2 : ∀ x y z, r x y → r y z → r x z) (φ : B → W) (s : Finset B) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ r (φ x) (φ y) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact h1 _
  | cons a s ha hs ih =>
    obtain ⟨x, hx, hm⟩ := ih
    by_cases h : r (φ x) (φ a)
    · refine ⟨a, Finset.mem_cons_self a s, fun y hy h' => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact h1 _ h'
      · exact hm y hy (h2 _ _ _ h h')
    · refine ⟨x, Finset.mem_cons.2 (Or.inr hx), fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact h
      · exact hm y hy

theorem ctbl_cycles {V₂ : Type*} {W : Type u} (G₂ : SimpleGraph V₂) (H : SimpleGraph W)
    {r : W → W → Prop} (hr : CtblOrder H Set.univ r) :
    ∃ χ : H.edgeSet → ℕ, HasMonoCopy G₂ H χ → G₂.IsAcyclic := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have H1 : ∀ y, ∃ f : W → ℕ, InjOn f {x | x ∈ Set.univ ∧ H.Adj x y ∧ r x y} := fun y =>
    countable_iff_exists_injOn.1 (h4 y trivial).countable
  choose f hf using H1
  have H2 : ∀ e : H.edgeSet, ∃ a b, (e : Sym2 W) = s(a, b) ∧ r a b := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases h3 a trivial b trivial he with h | h
      · exact ⟨a, b, rfl, h⟩
      · exact ⟨b, a, Sym2.eq_swap, h⟩
  choose p q hpq hrpq using H2
  refine ⟨fun e => f (q e) (p e), ?_⟩
  rintro ⟨φ, k, hk⟩ v c hc
  have key : ∀ a b, G₂.Adj a b → r (φ a) (φ b) → f (φ b) (φ a) = k := by
    intro a b h hab
    have e1 := hk a b h
    have e2 := hpq ⟨s(φ a, φ b), φ.toHom.map_adj h⟩
    have e3 := hrpq ⟨s(φ a, φ b), φ.toHom.map_adj h⟩
    rcases Sym2.eq_iff.1 e2 with ⟨e4, e5⟩ | ⟨e4, e5⟩
    · exact (congrArg₂ f e5 e4).trans e1
    · rw [← e4, ← e5] at e3
      exact absurd (h2 _ _ _ hab e3) (h1 _)
  obtain ⟨x, hx, hmax⟩ := ctbl_max h1 h2 φ c.support.toFinset
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hx
  have hc' := hc.rotate hx
  have hv : ∀ y, y ∈ (c.rotate x hx).support → G₂.Adj y x →
      H.Adj (φ y) (φ x) ∧ r (φ y) (φ x) := by
    intro y hy hyx
    have h5 := φ.toHom.map_adj hyx
    refine ⟨h5, (h3 _ trivial _ trivial h5).resolve_right ?_⟩
    exact hmax y (List.mem_toFinset.2 ((SimpleGraph.Walk.mem_support_rotate_iff c x hx).1 hy))
  have a1 := ((c.rotate x hx).adj_snd hc'.not_nil).symm
  have a2 := (c.rotate x hx).adj_penultimate hc'.not_nil
  have b1 := hv _ ((c.rotate x hx).getVert_mem_support _) a1
  have b2 := hv _ ((c.rotate x hx).getVert_mem_support _) a2
  exact hc'.snd_ne_penultimate (φ.injective' (hf (φ x) ⟨trivial, b1⟩ ⟨trivial, b2⟩
    ((key _ _ a1 b1.2).trans (key _ _ a2 b2.2).symm)))

theorem ctbl_cond {V₁ : Type*} {W : Type u} [Finite V₁] {G₁ : SimpleGraph V₁} {H : SimpleGraph W}
    (hb : G₁.IsBipartite) (hf : G₁.Free H) : CtblCond H (Nat.card V₁ + 1) := by
  classical
  have := Fintype.ofFinite V₁
  intro A hA
  by_contra hcon
  obtain ⟨B, hB, hBm⟩ := Set.Infinite.exists_subset_card_eq
    (fun h => hcon h.countable) (Nat.card V₁ + 1)
  obtain ⟨eA⟩ : Nonempty (V₁ ↪ ↥A) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, hA, Nat.card_eq_fintype_card]; omega)
  obtain ⟨eB⟩ : Nonempty (V₁ ↪ ↥B) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, hBm, Nat.card_eq_fintype_card]; omega)
  have hAB : ∀ v w, H.Adj (eA v).1 (eB w).1 := fun v w => hB (eB w).2 _ (eA v).2
  obtain ⟨C⟩ := hb
  have h01 : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
  refine hf ⟨⟨⟨fun v => if C v = 0 then (eA v).1 else (eB v).1, ?_⟩, ?_⟩⟩
  · intro v w h
    have hvw := C.valid h
    by_cases hv : C v = 0 <;> by_cases hw : C w = 0
    · exact absurd (hv.trans hw.symm) hvw
    · simp only [hv, hw, ite_true, ite_false]; exact hAB v w
    · simp only [hv, hw, ite_true, ite_false]; exact (hAB w v).symm
    · exact absurd ((h01 _ hv).trans (h01 _ hw).symm) hvw
  · intro v w h
    replace h : (if C v = 0 then (eA v).1 else (eB v).1) =
      if C w = 0 then (eA w).1 else (eB w).1 := h
    by_cases hv : C v = 0 <;> by_cases hw : C w = 0
    · simp only [hv, hw, ite_true] at h; exact eA.injective (Subtype.ext h)
    · simp only [hv, hw, ite_true, ite_false] at h; exact absurd h (hAB v w).ne
    · simp only [hv, hw, ite_true, ite_false] at h; exact absurd h.symm (hAB w v).ne
    · simp only [hv, hw, ite_false] at h; exact eB.injective (Subtype.ext h)

theorem countable_half.{w, v₁, v₂} : CountableHalf.{w, v₁, v₂} := by
  intro V₁ V₂ _ G₁ G₂ hb hc W H hf
  obtain ⟨r, hr⟩ := ctbl_order (Nat.succ_pos _) (ctbl_cond hb hf) #(Set.univ : Set W) Set.univ rfl
  obtain ⟨χ, hχ⟩ := ctbl_cycles G₂ H hr
  exact ⟨χ, fun h => hc (hχ h)⟩

end CountableStep

section Vertical

def ClosingRel : Set (Fin 3 → Fin 3 → Prop) :=
  {ρ | ¬ ((∃ j, ρ 0 j) ∧ ∃ j, ρ 2 j) ∧ ¬ ((∃ j, ρ j 0) ∧ ∃ j, ρ j 2)}

theorem closing_admissible : Admissible ClosingRel where
  empty_mem := ⟨fun ⟨⟨_, h⟩, _⟩ => h, fun ⟨⟨_, h⟩, _⟩ => h⟩
  down _ hρ _ h :=⟨fun ⟨⟨a, ha⟩, b, hb⟩ => hρ.1 ⟨⟨a, h _ _ ha⟩, b, h _ _ hb⟩,
    fun ⟨⟨a, ha⟩, b, hb⟩ => hρ.2 ⟨⟨a, h _ _ ha⟩, b, h _ _ hb⟩⟩
  comp _ hρ _ hσ :=⟨fun ⟨⟨_, a, ha, _⟩, _, b, hb, _⟩ => hρ.1 ⟨⟨a, ha⟩, b, hb⟩,
    fun ⟨⟨_, a, _, ha⟩, _, b, _, hb⟩ => hσ.2 ⟨⟨a, ha⟩, b, hb⟩⟩

theorem closing_T3 {n : ℕ} {c c' : Fin 3 → Fin n ⊕ Fin n} (hc : c ∈ Triples n)
    (hc' : c' ∈ Triples n) (h0 : c 0 ∈ range c') (h2 : c 2 ∈ range c') : c = c' := by
  obtain ⟨l, m, h, rfl | rfl⟩ := hc <;> obtain ⟨l', m', h', rfl | rfl⟩ := hc' <;>
  simp at h0 h2 <;>
  first
  | (exfalso; omega)
  | (obtain rfl : l = l' := by omega
     obtain rfl : m = m' := by omega
     rfl)

theorem closing_control {n : ℕ} : Control ClosingRel (Triples n) := by
  intro c hc c' hc' hne
  exact ⟨fun ⟨⟨j, hj⟩, j', hj'⟩ => hne (closing_T3 hc hc' ⟨j, hj.symm⟩ ⟨j', hj'.symm⟩),
    fun ⟨⟨j, hj⟩, j', hj'⟩ => hne (closing_T3 hc' hc ⟨j, hj⟩ ⟨j', hj'⟩).symm⟩

def closingKey (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => i.val) fun j => 2 * n - 1 - j.val

theorem closing_key_inj (n : ℕ) : Injective (closingKey n) := by
  rintro (i | i) (j | j) h <;> simp only [closingKey, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem closing_key_mono {n : ℕ} {c : Fin 3 → Fin n ⊕ Fin n} (hc : c ∈ Triples n) :
    StrictMono (closingKey n ∘ c) := by
  rw [Fin.strictMono_iff_lt_succ]
  obtain ⟨l, m, h, rfl | rfl⟩ := hc <;> intro i <;> fin_cases i <;>
  simp [closingKey] <;> omega

theorem closing_triple_inj {n : ℕ} {c : Fin 3 → Fin n ⊕ Fin n} (hc : c ∈ Triples n) : Injective c :=
  (closing_key_mono hc).injective.of_comp

theorem closing_order (hO : LemmaOmega) {J Z : Type} [Finite J] [Finite Z] [LinearOrder J]
    (k : Z → ℕ) (hk : Injective k) {C : Set (J → Z)} (hC : C.Nonempty)
    (hm : ∀ c ∈ C, StrictMono (k ∘ c)) {r N : ℕ} (hr : 0 < r)
    (hN : Ramsey (Nat.card J) (Nat.card Z) r N) :
    ∃ (V I : Type) (f : I → Z → V) (tag : V → Fin N), Finite V ∧ Finite I ∧
      (∀ i, Injective (tag ∘ f i)) ∧ Arrow r C f ∧ Strong C f ∧
      ∀ G, Admissible G → Control G C → Control G (cells C f) := by
  let _ : LinearOrder Z := LinearOrder.lift' k hk
  obtain ⟨V, I, f, tag, h1, h2, -, h4, h5, h6, -, h8⟩ :=
    hO J Z C hC (fun c hc i j hij => hm c hc hij) r hr N hN
  exact ⟨V, I, f, tag, h1, h2, fun i => (h4 i).injective, h5, h6, h8⟩

theorem closing_vertical (hO : LemmaOmega) {n r N : ℕ} (hn : 2 ≤ n) (hr : 0 < r)
    (hN : Ramsey 3 (2 * n) r N) :
    ∃ (Λ M : Type) (m : M → Fin n ⊕ Fin n → Λ) (tag : Λ → Fin N), Finite Λ ∧ Finite M ∧
      Vertical n r Λ M m ∧ ∀ a, Injective (tag ∘ m a) := by
  have h3 : Nat.card (Fin 3) = 3 := by simp
  have hz : Nat.card (Fin n ⊕ Fin n) = 2 * n := by rw [Nat.card_sum, Nat.card_fin]; omega
  obtain ⟨V, I, f, tag, h1, h2, h4, h5, h6, h8⟩ := closing_order hO (J := Fin 3) (closingKey n)
    (closing_key_inj n) (C := Triples n)
    ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.2 one_pos, Or.inl rfl⟩
    (fun c hc => closing_key_mono hc) hr (by rw [h3, hz]; exact hN)
  refine ⟨V, I, f, tag, h1, h2, ⟨fun a => (h4 a).of_comp, h5, h6, ?_⟩, h4⟩
  rintro t ht t' ht' ⟨j, hj⟩ ⟨j', hj'⟩
  by_contra hne
  exact (h8 _ closing_admissible closing_control t ht t' ht' hne).1 ⟨⟨j, hj.symm⟩, j', hj'.symm⟩

end Vertical

section GraphSection

variable {n r : ℕ} {I V : Type} {f : I → Fin n ⊕ Fin n → V}

def closingGraph (f : I → Fin n ⊕ Fin n → V) (hf : ∀ i, Injective (f i)) : SimpleGraph V where
  Adj := GraphOf n f
  symm := ⟨fun _ _ ⟨i, p, q, h, a, b⟩ => ⟨i, q, p, h.symm, b, a⟩⟩
  loopless := ⟨fun _ ⟨i, _, _, h, a, b⟩ => h.ne (hf i (a.trans b.symm))⟩

theorem closing_cell {p q : Fin n ⊕ Fin n} (h : (Crown n).Adj p q) :
    ∃ c ∈ Triples n, (c 0 = p ∧ c 2 = q) ∨ (c 0 = q ∧ c 2 = p) := by
  rcases h with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ <;>
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨_, ⟨i, j, h, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, ⟨j, i, h, Or.inr rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, ⟨i, j, h, Or.inr rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨_, ⟨j, i, h, Or.inl rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem closing_supp (hn : 2 ≤ n) (z : Fin n ⊕ Fin n) : z ∈ supp (Triples n) := by
  have h : ∀ i : Fin n, ∃ j, i ≠ j := fun i => by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [e] at h; exact one_ne_zero h⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [e])⟩
  have h' : ∃ q, (Crown n).Adj z q := by
    rcases z with i | i <;> obtain ⟨j, hj⟩ := h i
    · exact ⟨_, Or.inl ⟨i, j, hj, rfl, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨i, j, hj, rfl, rfl⟩⟩
  obtain ⟨q, hq⟩ := h'
  obtain ⟨c, hc, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ := closing_cell hq
  · exact mem_supp hc 0
  · exact mem_supp hc 2

theorem closing_mono (hr : 0 < r) (P : FinalProperties n r f)
    (χ : (closingGraph f P.inj).edgeSet → Fin r) : HasMonoCopy (Crown n) (closingGraph f P.inj) χ := by
  classical
  obtain ⟨i, k, hk⟩ := P.arrow (fun t =>
    if h : (closingGraph f P.inj).Adj (t 0) (t 2) then χ ⟨s(t 0, t 2), h⟩ else ⟨0, hr⟩)
  have hom : ∀ {a b}, (Crown n).Adj a b → (closingGraph f P.inj).Adj (f i a) (f i b) :=
    fun h => ⟨i, _, _, h, rfl, rfl⟩
  refine ⟨⟨⟨f i, hom⟩, P.inj i⟩, k, fun a b h => ?_⟩
  obtain ⟨c, hc, e⟩ := closing_cell h
  have ha : (closingGraph f P.inj).Adj ((f i ∘ c) 0) ((f i ∘ c) 2) := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hom h
    · exact hom h.symm
  have hk' := hk c hc
  simp only [dite_eq_left ha] at hk'
  rw [← hk']
  refine congrArg χ (Subtype.ext ?_)
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

theorem closing_cube (P : FinalProperties n r f)
    (φ : SimpleGraph.Copy (Crown n) (closingGraph f P.inj)) (m : Fin n) (hm : 3 ≤ m.val) :
    ∃ i, ∀ t : Fin n, (t.val < 3 ∨ t = m) →
      φ (Sum.inl t) ∈ range (f i) ∧ φ (Sum.inr t) ∈ range (f i) := by
  have hn := m.2
  let e : Fin 4 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, m]
  have he : Injective e := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [e, Fin.ext_iff] at h ⊢ <;> omega
  obtain ⟨i, h1, h2⟩ := P.cube (fun k => φ (Sum.inl (e k))) (fun k => φ (Sum.inr (e k)))
    (fun a b h => he (Sum.inl_injective (φ.injective h)))
    (fun a b h => he (Sum.inr_injective (φ.injective h)))
    (fun a b h => Sum.inl_ne_inr (φ.injective h))
    (fun a b h => φ.toHom.map_adj (Or.inl ⟨_, _, he.ne h, rfl, rfl⟩))
  refine ⟨i, fun t ht => ?_⟩
  have h : ∃ k, e k = t := by
    rcases ht with ht | rfl
    · have h : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
      rcases h with h | h | h
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩
      · exact ⟨2, Fin.ext h.symm⟩
    · exact ⟨3, rfl⟩
  obtain ⟨k, rfl⟩ := h
  exact ⟨h1 k, h2 k⟩

theorem closing_four (P : FinalProperties n r f) (hn : 2 ≤ n) {i i' : I} (a : Fin 4 → V)
    (ha : Injective a) (h : ∀ k, a k ∈ range (f i)) (h' : ∀ k, a k ∈ range (f i')) : i = i' := by
  by_contra hne
  obtain ⟨c, hc, H⟩ := P.clean i i' hne
  have hw : ∀ k, ∃ j, f i (c j) = a k := by
    intro k
    obtain ⟨z, hz⟩ := h k
    obtain ⟨z', hz'⟩ := h' k
    obtain ⟨j, hj⟩ := H z (closing_supp hn z) z' (closing_supp hn z') (hz.trans hz'.symm)
    exact ⟨j, by rw [hj, hz]⟩
  choose w hw using hw
  have hc := Fintype.card_le_of_injective w fun a b e => ha (by rw [← hw, ← hw, e])
  simp at hc

theorem closing_copy (P : FinalProperties n r f) (hn : 4 ≤ n)
    (φ : SimpleGraph.Copy (Crown n) (closingGraph f P.inj)) :
    ∃ i, ∃ g : Fin n ⊕ Fin n → Fin n ⊕ Fin n, Surjective g ∧ (∀ x, f i (g x) = φ x) ∧
      ∀ x y, (Crown n).Adj (g x) (g y) ↔ (Crown n).Adj x y := by
  obtain ⟨i, hi⟩ := closing_cube P φ ⟨3, hn⟩ le_rfl
  have hφ : ∀ x, φ x ∈ range (f i) := by
    have h : ∀ t : Fin n, φ (Sum.inl t) ∈ range (f i) ∧ φ (Sum.inr t) ∈ range (f i) := by
      intro t
      by_cases ht : t.val < 3
      · exact hi t (Or.inl ht)
      · obtain ⟨i', hi'⟩ := closing_cube P φ t (by omega)
        let w : Fin 4 → Fin n ⊕ Fin n := ![Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩,
          Sum.inl ⟨2, by omega⟩, Sum.inr ⟨0, by omega⟩]
        have hw : Injective w := by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp [w] at h ⊢
        have aux : ∀ i₀, (∀ s : Fin n, s.val < 3 →
            φ (Sum.inl s) ∈ range (f i₀) ∧ φ (Sum.inr s) ∈ range (f i₀)) →
            ∀ k, φ (w k) ∈ range (f i₀) := by
          intro i₀ h k
          fin_cases k
          · exact (h ⟨0, by omega⟩ (by simp)).1
          · exact (h ⟨1, by omega⟩ (by simp)).1
          · exact (h ⟨2, by omega⟩ (by simp)).1
          · exact (h ⟨0, by omega⟩ (by simp)).2
        have e : i' = i := closing_four P (by omega) (fun k => φ (w k))
          (fun a b h => hw (φ.injective h)) (aux i' fun s hs => hi' s (Or.inl hs))
          (aux i fun s hs => hi s (Or.inl hs))
        exact e ▸ hi' t (Or.inr rfl)
    rintro (t | t)
    · exact (h t).1
    · exact (h t).2
  choose g hg using hφ
  have gi : Injective g := fun a b e => φ.injective (by
    show φ a = φ b
    rw [← hg a, ← hg b, e])
  have forward : ∀ x y, (Crown n).Adj x y → (Crown n).Adj (g x) (g y) := fun x y h =>
    P.together i _ _ (by rw [hg, hg]; exact φ.toHom.map_adj h)
  refine ⟨i, g, Finite.surjective_of_injective gi, hg, fun x y => ⟨fun h => ?_, forward x y⟩⟩
  let F : {p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) // (Crown n).Adj p.1 p.2} →
      {p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) // (Crown n).Adj p.1 p.2} :=
    fun p => ⟨(g p.1.1, g p.1.2), forward _ _ p.2⟩
  have hF : Injective F := fun p q e => by
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (gi (congrArg Prod.fst e')) (gi (congrArg Prod.snd e')))
  obtain ⟨⟨⟨a, b⟩, hab⟩, e⟩ := Finite.surjective_of_injective hF ⟨(g x, g y), h⟩
  have e' := congrArg Subtype.val e
  obtain rfl : a = x := gi (congrArg Prod.fst e')
  obtain rfl : b = y := gi (congrArg Prod.snd e')
  exact hab

theorem closing_sub (P : FinalProperties n r f) (hn : 4 ≤ n)
    (φ : SimpleGraph.Copy (Crown n) (closingGraph f P.inj)) :
    ∃ i, φ.toSubgraph.verts = range (f i) ∧ ∀ v w, φ.toSubgraph.Adj v w ↔
      ∃ p q, (Crown n).Adj p q ∧ f i p = v ∧ f i q = w := by
  obtain ⟨i, g, hs, hg, ha⟩ := closing_copy P hn φ
  refine ⟨i, ?_, fun v w => ⟨?_, ?_⟩⟩
  · ext v
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨g x, hg x⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, trivial, (hg x).symm⟩
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact ⟨g x, g y, (ha x y).2 h, hg x, hg y⟩
  · rintro ⟨p, q, h, rfl, rfl⟩
    obtain ⟨x, rfl⟩ := hs p
    obtain ⟨y, rfl⟩ := hs q
    exact ⟨x, y, (ha x y).1 h, (hg x).symm, (hg y).symm⟩

theorem closing_card {g : Fin 3 → V} (hg : Injective g) : (range g).ncard = 3 := by
  rw [← image_univ, ncard_image_of_injective _ hg, ncard_univ, Nat.card_fin]

theorem closing_three (P : FinalProperties n r f) (hn : 4 ≤ n)
    (φ₁ φ₂ : SimpleGraph.Copy (Crown n) (closingGraph f P.inj))
    (hne : φ₁.toSubgraph ≠ φ₂.toSubgraph)
    (h : ∃ a b, φ₁.toSubgraph.Adj a b ∧ φ₂.toSubgraph.Adj a b) :
    (φ₁.toSubgraph.verts ∩ φ₂.toSubgraph.verts).ncard = 3 := by
  obtain ⟨i₁, v₁, a₁⟩ := closing_sub P hn φ₁
  obtain ⟨i₂, v₂, a₂⟩ := closing_sub P hn φ₂
  have hi : i₁ ≠ i₂ := by
    rintro rfl
    refine hne (SimpleGraph.Subgraph.ext (v₁.trans v₂.symm) ?_)
    funext v w
    exact propext ((a₁ v w).trans (a₂ v w).symm)
  obtain ⟨a, b, hab, hab'⟩ := h
  obtain ⟨p, q, hpq, rfl, rfl⟩ := (a₁ _ _).1 hab
  obtain ⟨p', q', hpq', ep, eq⟩ := (a₂ _ _).1 hab'
  obtain ⟨c, hc, e⟩ := closing_cell hpq
  obtain ⟨c', hc', e'⟩ := closing_cell hpq'
  have hs : f i₁ ∘ c = f i₂ ∘ c' := by
    refine P.ends _ (mem_cells f hc i₁) _ (mem_cells f hc' i₂) ?_
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ep.symm, eq.symm⟩
    · exact Or.inr ⟨ep.symm, eq.symm⟩
    · exact Or.inr ⟨eq.symm, ep.symm⟩
    · exact Or.inl ⟨eq.symm, ep.symm⟩
  obtain ⟨d, hd, H⟩ := P.clean i₁ i₂ hi
  have h1 : range (f i₁ ∘ c) ⊆ φ₁.toSubgraph.verts ∩ φ₂.toSubgraph.verts := by
    rw [v₁, v₂]
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨c j, rfl⟩, c' j, (congrFun hs j).symm⟩
  have h2 : φ₁.toSubgraph.verts ∩ φ₂.toSubgraph.verts ⊆ range (f i₁ ∘ d) := by
    rw [v₁, v₂]
    rintro _ ⟨⟨z, rfl⟩, z', hz'⟩
    obtain ⟨j, hj⟩ := H z (closing_supp (by omega) z) z' (closing_supp (by omega) z') hz'.symm
    exact ⟨j, congrArg (f i₁) hj⟩
  have k1 := ncard_le_ncard h1 ((finite_range _).subset h2)
  have k2 := ncard_le_ncard h2 (finite_range _)
  rw [closing_card ((P.inj i₁).comp (closing_triple_inj hc))] at k1
  rw [closing_card ((P.inj i₁).comp (closing_triple_inj hd))] at k2
  exact le_antisymm k2 k1

def closingCopy0 (n : ℕ) : SimpleGraph.Copy (Crown n) (TwoCrowns n) :=
  ⟨⟨fun x => ⟨(false, x), Or.inl rfl⟩, fun h => ⟨h, Or.inl rfl⟩⟩,
    fun _ _ e => congrArg (fun y => y.1.2) e⟩

open Classical in
noncomputable def closingCopy1 (n : ℕ) : SimpleGraph.Copy (Crown n) (TwoCrowns n) :=
  ⟨⟨fun x => ⟨(decide (¬ Root x), x), by by_cases h : Root x <;> simp [h]⟩, fun {x y} h => ⟨h, by
    by_cases hx : Root x
    · exact Or.inr (Or.inl hx)
    · by_cases hy : Root y
      · exact Or.inr (Or.inr hy)
      · exact Or.inl (by simp [hx, hy])⟩⟩,
    fun _ _ e => congrArg (fun y => y.1.2) e⟩

open Classical in
theorem closing_root {x y : Fin n ⊕ Fin n} (e : closingCopy0 n x = closingCopy1 n y) :
    x = y ∧ Root y := by
  have h1 : false = decide (¬ Root y) := congrArg (fun y => y.1.1) e
  exact ⟨congrArg (fun y => y.1.2) e, by simpa using h1.symm⟩

open Classical in
theorem closing_root' {x : Fin n ⊕ Fin n} (h : Root x) : closingCopy0 n x = closingCopy1 n x :=
  Subtype.ext (Prod.ext (show false = decide (¬ Root x) by simp [h]) rfl)

theorem closing_free (P : FinalProperties n r f) (hn : 4 ≤ n) :
    (TwoCrowns n).Free (closingGraph f P.inj) := by
  rintro ⟨φ⟩
  let u : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  let v : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
  let w : Fin n ⊕ Fin n := Sum.inl ⟨1, by omega⟩
  have hu : Root u := rfl
  have hv : Root v := rfl
  have hw : ¬ Root w := fun h => one_ne_zero h
  have huv : (Crown n).Adj u v :=
    Or.inl ⟨_, _, fun h => zero_ne_one (congrArg Fin.val h), rfl, rfl⟩
  have key := closing_three P hn (φ.comp (closingCopy0 n)) (φ.comp (closingCopy1 n)) ?_
    ⟨φ (closingCopy0 n u), φ (closingCopy0 n v), ⟨u, v, huv, rfl, rfl⟩,
      ⟨u, v, huv, congrArg φ (closing_root' hu).symm, congrArg φ (closing_root' hv).symm⟩⟩
  · have hs : (φ.comp (closingCopy0 n)).toSubgraph.verts ∩
        (φ.comp (closingCopy1 n)).toSubgraph.verts ⊆
        {φ (closingCopy0 n u), φ (closingCopy0 n v)} := by
      rintro _ ⟨⟨x, -, rfl⟩, y, -, e⟩
      obtain ⟨rfl, h⟩ := closing_root (φ.injective e).symm
      rcases x with i | i
      · exact Or.inl (congrArg (fun z => φ (closingCopy0 n z)) (congrArg Sum.inl (Fin.ext h)))
      · exact Or.inr (congrArg (fun z => φ (closingCopy0 n z)) (congrArg Sum.inr (Fin.ext h)))
    have h1 := ncard_le_ncard hs (toFinite _)
    have h2 := ncard_insert_le (φ (closingCopy0 n u)) {φ (closingCopy0 n v)}
    rw [ncard_singleton] at h2
    omega
  · intro e
    have h : φ (closingCopy1 n w) ∈ (φ.comp (closingCopy0 n)).toSubgraph.verts := by
      rw [e]
      exact ⟨w, trivial, rfl⟩
    obtain ⟨x, -, hx⟩ := h
    exact hw (closing_root (φ.injective hx)).2

end GraphSection

theorem theorem1_labels (hO : LemmaOmega) (hF : LemmaFinal) : Theorem1WithLabels := by
  intro n R N hn hR hN
  obtain ⟨Λ, M, m, tag, _, _, hV, het⟩ := closing_vertical hO (by omega) hR hN
  obtain ⟨Q, P⟩ := hF n R hR (by omega) Λ M m hV
  refine ⟨Q.V, Q.finV, closingGraph Q.f P.inj, ⟨closing_mono hR P, ?_, ?_, closing_free P hn⟩, ?_⟩
  · intro φ a b h
    obtain ⟨i, g, -, hg, ha⟩ := closing_copy P hn φ
    exact (ha a b).1 (P.together i _ _ (by rw [hg, hg]; exact h))
  · rintro H₁ H₂ ⟨e₁⟩ ⟨e₂⟩ hne h
    obtain ⟨φ₁, rfl⟩ := (Set.ext_iff.1 SimpleGraph.Copy.range_toSubgraph H₁).2 ⟨e₁⟩
    obtain ⟨φ₂, rfl⟩ := (Set.ext_iff.1 SimpleGraph.Copy.range_toSubgraph H₂).2 ⟨e₂⟩
    exact closing_three P hn φ₁ φ₂ hne h
  · refine ⟨SimpleGraph.Coloring.mk (fun v => tag (Q.lam v)) ?_⟩
    rintro _ _ ⟨i, p, q, h, rfl, rfl⟩ e
    rw [Q.hp, Q.hp] at e
    exact h.ne (het (Q.p i) e)

theorem theorem1_of (hO : LemmaOmega) (hF : LemmaFinal) (hR : LemmaRamsey) : Theorem1 := by
  intro n R hn h
  obtain ⟨N, hN⟩ := hR 3 (2 * n) R h
  obtain ⟨V, hV, G, hG, -⟩ := theorem1_labels hO hF n R N hn h hN
  exact ⟨V, hV, G, hG⟩

theorem closing_cycle {n : ℕ} (hn : 4 ≤ n) : ¬ (Crown n).IsAcyclic := by
  intro h
  have e : ∀ i j : Fin n, i ≠ j → (Crown n).Adj (Sum.inl i) (Sum.inr j) :=
    fun i j hij => Or.inl ⟨i, j, hij, rfl, rfl⟩
  let p : (j : Fin n) → 1 < j.val →
      (Crown n).Path (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) := fun j hj =>
    ⟨.cons (e _ j (Fin.ne_of_val_ne (by simp; omega)))
      (.cons (e _ j (Fin.ne_of_val_ne (by simp; omega))).symm .nil), by simp⟩
  have h1 := congrArg (fun q => q.1.support) ((h.subsingleton_path _ _).elim
    (p ⟨2, by omega⟩ (by simp)) (p ⟨3, by omega⟩ (by simp)))
  simp [p] at h1

theorem corollary2_of.{u, v} (hT : Theorem1) (hN : CountableHalf.{u, v, 0}) :
    Corollary2.{u, v} := by
  intro n hn V₁ _ G₁ hb hc
  refine ⟨fun R hR => ?_, hN V₁ (Fin n ⊕ Fin n) G₁ (Crown n) hb (closing_cycle hn)⟩
  obtain ⟨V, hV, G, h⟩ := hT n R hn hR
  exact ⟨V, hV, G, fun h' => h.2.2.2 (hc.trans h'), h.1⟩

theorem crown_three_hexagon : Nonempty (Crown 3 ≃g SimpleGraph.cycleGraph 6) :=
  let _ : DecidableRel (Crown 3).Adj := fun x y => by unfold Crown; infer_instance
  ⟨{ toFun := Sum.elim ![0, 4, 2] ![3, 1, 5]
     invFun := ![Sum.inl 0, Sum.inr 1, Sum.inl 2, Sum.inr 0, Sum.inl 1, Sum.inr 2]
     left_inv := by intro x; revert x; decide
     right_inv := by intro x; revert x; decide
     map_rel_iff' := by intro a b; revert a b; decide }⟩

section MainTheorems

theorem omega_holds : LemmaOmega := lemma_omega lemma_cpl

theorem final_holds : LemmaFinal := lemma_final (lemma_cleaning (lemma_xi omega_holds lemma_ramsey))

theorem theorem_1 (n R : ℕ) (hn : 4 ≤ n) (hR : 1 ≤ R) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      (∀ χ : G.edgeSet → Fin R, HasMonoCopy (Crown n) G χ) ∧
      (∀ φ : SimpleGraph.Copy (Crown n) G, ∀ a b, G.Adj (φ a) (φ b) → (Crown n).Adj a b) ∧
      (∀ H₁ H₂ : G.Subgraph, Nonempty (Crown n ≃g H₁.coe) → Nonempty (Crown n ≃g H₂.coe) →
        H₁ ≠ H₂ → (∃ a b, H₁.Adj a b ∧ H₂.Adj a b) → (H₁.verts ∩ H₂.verts).ncard = 3) ∧
      (TwoCrowns n).Free G :=
  theorem1_of omega_holds final_holds lemma_ramsey n R hn hR

theorem corollary_2.{u, v} (n : ℕ) (hn : 4 ≤ n) (V₁ : Type v) [Finite V₁] (G₁ : SimpleGraph V₁)
    (hb : G₁.IsBipartite) (hX : (TwoCrowns n).IsContained G₁) :
    FinitelyUnavoidable G₁ (Crown n) ∧ CountablyAvoidable.{u} G₁ (Crown n) :=
  corollary2_of.{u, v} (theorem1_of omega_holds final_holds lemma_ramsey) countable_half n hn V₁ G₁ hb hX

universe u v

theorem main_theorem :
    (∀ n R : ℕ, 4 ≤ n → 1 ≤ R → (∃ N, Ramsey 3 (2 * n) R N) ∧ ∀ N, Ramsey 3 (2 * n) R N →
      ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
        (∀ χ : G.edgeSet → Fin R, HasMonoCopy (Crown n) G χ) ∧
        (∀ φ : SimpleGraph.Copy (Crown n) G, ∀ a b, G.Adj (φ a) (φ b) → (Crown n).Adj a b) ∧
        (∀ H₁ H₂ : G.Subgraph, Nonempty (Crown n ≃g H₁.coe) → Nonempty (Crown n ≃g H₂.coe) →
          H₁ ≠ H₂ → (∃ a b, H₁.Adj a b ∧ H₂.Adj a b) → (H₁.verts ∩ H₂.verts).ncard = 3) ∧
        (TwoCrowns n).Free G ∧
        ∃ label : V → Fin N, ∀ v w, G.Adj v w → label v ≠ label w) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ (V₁ : Type v) [Finite V₁] (G₁ : SimpleGraph V₁), G₁.IsBipartite →
      (TwoCrowns n).IsContained G₁ → FinitelyUnavoidable G₁ (Crown n) ∧ CountablyAvoidable.{u} G₁ (Crown n)) := by
  refine ⟨fun n R hn hR => ⟨lemma_ramsey 3 (2 * n) R hR, fun N hN => ?_⟩,
    fun n hn V₁ _ G₁ hb hX => corollary_2 n hn V₁ G₁ hb hX⟩
  obtain ⟨V, hV, G, ⟨h1, h2, h3, h4⟩, ⟨c⟩⟩ := theorem1_labels omega_holds final_holds n R N hn hR hN
  exact ⟨V, hV, G, h1, h2, h3, h4, c, fun v w h => c.valid h⟩

theorem crown_four : Nat.card (Fin 4 ⊕ Fin 4) = 8 ∧ Nat.card (Crown 4).edgeSet = 12 := by
  let _ : DecidableRel (Crown 4).Adj := fun x y => by unfold Crown; infer_instance
  refine ⟨by simp, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide +kernel

theorem two_crowns_four :
    Nat.card {x : Bool × (Fin 4 ⊕ Fin 4) // x.1 = false ∨ ¬ Root x.2} = 14 ∧
      Nat.card (TwoCrowns 4).edgeSet = 23 := by
  let _ : DecidablePred (Root (n := 4)) := fun x => by
    cases x <;> (unfold Root; infer_instance)
  let _ : DecidableRel (TwoCrowns 4).Adj := fun x y => by
    unfold TwoCrowns Crown; infer_instance
  constructor
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

end MainTheorems

end Erdos596
