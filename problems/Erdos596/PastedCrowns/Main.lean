import Mathlib

set_option autoImplicit false

namespace Erdos596.PastedCrowns

open SimpleGraph

universe u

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

abbrev Vertex (n s : ℕ) (S : Finset (Fin s × Fin s)) : Type :=
  (Fin s ⊕ Fin s) ⊕ (S × {x : Fin n ⊕ Fin n // ¬ Root x})

def place {n s : ℕ} {S : Finset (Fin s × Fin s)} (e : S) : Fin n ⊕ Fin n → Vertex n s S
  | Sum.inl i => if h : i.val = 0 then Sum.inl (Sum.inl e.1.1) else Sum.inr (e, ⟨Sum.inl i, h⟩)
  | Sum.inr j => if h : j.val = 1 then Sum.inl (Sum.inr e.1.2) else Sum.inr (e, ⟨Sum.inr j, h⟩)

def Pasted (n : ℕ) {s : ℕ} (S : Finset (Fin s × Fin s)) : SimpleGraph (Vertex n s S) :=
  SimpleGraph.fromRel fun v w =>
    (∃ i j, v = Sum.inl (Sum.inl i) ∧ w = Sum.inl (Sum.inr j)) ∨
    ∃ e : S, ∃ x y, (Crown n).Adj x y ∧ v = place e x ∧ w = place e y

def EdgeGraph {s : ℕ} (S : Finset (Fin s × Fin s)) : SimpleGraph (Fin s ⊕ Fin s) :=
  SimpleGraph.fromRel fun v w => ∃ i j, (i, j) ∈ S ∧ v = Sum.inl i ∧ w = Sum.inr j

def Forced {s : ℕ} (S : Finset (Fin s × Fin s)) : Prop :=
  (EdgeGraph S).IsAcyclic ∧
    (S.card ≤ (S.image Prod.fst).card + 2 ∨ S.card ≤ (S.image Prod.snd).card + 2)

def HasMonoCopy {V W K : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (χ : G.edgeSet → K) : Prop :=
  ∃ φ : SimpleGraph.Copy F G, ∃ k, ∀ a b, ∀ h : F.Adj a b,
    χ ⟨s(φ a, φ b), φ.toHom.map_adj h⟩ = k

def Arrows {V W : Type*} (H : SimpleGraph W) (F : SimpleGraph V) (R : ℕ) : Prop :=
  ∀ χ : H.edgeSet → Fin R, HasMonoCopy F H χ

def FiniteHalf {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), G₁.Free H ∧ Arrows H G₂ R

def CountableHalf {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∀ (W : Type u) (H : SimpleGraph W), G₁.Free H → ∃ χ : H.edgeSet → ℕ, ¬ HasMonoCopy G₂ H χ

end Erdos596.PastedCrowns

namespace Erdos596.PastedCrowns.Positive

open Function Set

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

def Ramsey (k q r N : ℕ) : Prop := ∀ χ : Finset (Fin N) → Fin r, ∃ H : Finset (Fin N),
  H.card = q ∧ ∃ c, ∀ T ⊆ H, T.card = k → χ T = c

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
      (∀ G : Set (J → J → Prop), Admissible G → Control G D → Control G (cells D h.U)) ∧
      (∀ idx : V → ℕ, ∃ ord : h.H → ℕ, ∀ u v v', h.pos (h.U u v) = h.pos (h.U u v') →
        idx v < idx v' → ord (h.U u v) < ord (h.U u v')) ∧
      ∀ A : J → Prop, (∀ s ∈ D, ∀ s' ∈ D, (∀ j, A j → s j = s' j) → s = s') →
        ∀ s ∈ cells D h.U, ∀ s' ∈ cells D h.U, (∀ j, A j → s j = s' j) → s = s' := by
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
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro idx
    refine ⟨fun x => ∑ e, idx (x.2 e), fun L v v' hp hi => ?_⟩
    have hp : pos v = pos v' := hp
    obtain ⟨e₀, he⟩ := L.2
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e₀, Finset.mem_univ _, ?_⟩
    · show idx ((L.1 e).elim v (fun s => s.1 (pos v))) ≤ idx ((L.1 e).elim v' (fun s => s.1 (pos v')))
      rw [hp]
      cases L.1 e with
      | none => exact hi.le
      | some a => exact le_rfl
    · show idx ((U L v).2 e₀) < idx ((U L v').2 e₀)
      rw [hno L v e₀ he, hno L v' e₀ he]
      exact hi
  · rintro A hA _ ⟨L, d, hd, rfl⟩ _ ⟨L', d', hd', rfl⟩ e
    have h1 := hU L ⟨d, hd⟩
    have h2 := hU L' ⟨d', hd'⟩
    have h3 : w L ⟨d, hd⟩ = w L' ⟨d', hd'⟩ := funext fun i => Subtype.ext
      (hA _ (w L ⟨d, hd⟩ i).2 _ (w L' ⟨d', hd'⟩ i).2 fun j hj =>
        congrFun (congrArg Prod.snd (((congrFun h1 j).symm.trans (e j hj)).trans (congrFun h2 j))) i)
    rw [h3] at h1
    exact h1.trans h2.symm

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
  obtain ⟨hj, hA, hF, hG, -⟩ := cpl_hj D hD r hr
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
    obtain ⟨h, h1, -, h3, -⟩ := cpl_hj (Q.D D τ) (Q.D_partite (hτ τ (hT ht))) r hr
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

section StatementsFour

structure Good {V : Type} (D : Set (Fin 4 → V)) : Prop where
  g1 : ∀ s ∈ D, ∀ s' ∈ D, s 0 = s' 0 → s 2 = s' 2 → s = s'
  g2 : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 →
    a 0 = c 0 ∨ a 2 = b 2
  g3 : ∀ s ∈ D, ∀ s' ∈ D, s 1 = s' 1 → s 2 = s' 2 → s 3 = s' 3 → s = s'
  g4 : ∀ i j, i ≠ 2 → j ≠ 2 → i ≠ j → ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a i = b i → a j = c j →
    b 2 = c 2 → ∃ s ∈ D, s i = a i ∧ s j = a j ∧ s 2 = b 2

def Neighbors {V H N : Type} (D : Set (Fin 4 → V)) (U : N → V → H) (E : Set (Fin 4 → H)) : Prop :=
  (∀ u, ∀ s ∈ E, ∀ s' ∈ E, s 2 = s' 2 → s 0 ≠ s' 0 → s 0 ∈ U u '' supp D → s' 0 ∈ U u '' supp D →
    ∃ d ∈ D, U u ∘ d = s) ∧
  (∀ u, ∀ s ∈ E, ∀ s' ∈ E, s 0 = s' 0 → s 2 ≠ s' 2 → s 2 ∈ U u '' supp D → s' 2 ∈ U u '' supp D →
    ∃ d ∈ D, U u ∘ d = s)

structure XiProperties {V : Type} {D : Set (Fin 4 → V)} (h : Horizontal D) (E : Set (Fin 4 → h.H)) :
    Prop where
  cells_sub : cells D h.U ⊆ E
  pos_E : ∀ s ∈ E, ∀ j, h.pos (s j) = j
  good : Good E
  x1 : ∀ s ∈ E, ∀ u, ∃ d ∈ D, ∀ v ∈ supp D, h.U u v ∈ range s → v ∈ range d
  x2 : Neighbors D h.U E
  x3 : ∀ u u', u ≠ u' → ∃ y, ∀ v ∈ supp D, ∀ v' ∈ supp D, h.U u v = h.U u' v' →
    ∃ d ∈ D, d 2 = y ∧ v ∈ range d
  x5 : ∀ u u', u ≠ u' → ∀ x ∈ supp D, ∀ x' ∈ supp D, ∀ w ∈ supp D, ∀ w' ∈ supp D,
    h.U u x = h.U u' x' → h.U u w = h.U u' w' → h.pos (h.U u x) = 0 → h.pos (h.U u w) = 0 →
    x ≠ w → ∃ d ∈ D, ∃ e ∈ D, ∃ d' ∈ D, ∃ e' ∈ D, d 0 = x ∧ e 0 = w ∧ d 2 = e 2 ∧
      d' 0 = x' ∧ e' 0 = w' ∧ d' 2 = e' 2 ∧ h.U u (d 2) = h.U u' (d' 2)

def LemmaXi : Prop := ∀ (V : Type) [Finite V] (D : Set (Fin 4 → V)), D.Nonempty → Partite D →
  Good D → ∀ r, 0 < r → ∃ h : Horizontal D, Arrow r D h.U ∧ ∃ E, XiProperties h E

end StatementsFour

section XiTemplate

variable {V : Type} {D : Set (Fin 4 → V)}

def low (d : Fin 4 → V) : Fin 4 → V × V := fun j => (d j, d 2)

def Low (D : Set (Fin 4 → V)) : Set (Fin 4 → V × V) := low '' D

theorem low_partite (hP : Partite D) : Partite (Low D) := by
  rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩ j j' e
  exact hP d hd d' hd' j j' (congrArg Prod.fst e)

abbrev XiK (g : Horizontal (Low D)) : Type := (Fin 4 → g.H) ⊕ g.H

abbrev XiZ (g : Horizontal (Low D)) : Type := g.N × (V ⊕ V × XiK g)

def kk {G : Type} (p : Fin 4 → G) (j : Fin 4) : (Fin 4 → G) ⊕ G :=
  if j = 0 then Sum.inl p else Sum.inr (p j)

theorem kk_zero {G : Type} (p : Fin 4 → G) : kk p 0 = Sum.inl p := rfl

theorem kk_ne {G : Type} (p : Fin 4 → G) {j : Fin 4} (hj : j ≠ 0) : kk p j = Sum.inr (p j) :=
  ite_eq_right hj

theorem kk_inl {G : Type} {p x : Fin 4 → G} {j : Fin 4} (h : Sum.inl x = kk p j) : j = 0 ∧ x = p := by
  by_cases hj : j = 0
  · subst hj; exact ⟨rfl, Sum.inl.inj h⟩
  · rw [kk_ne p hj] at h; cases h

theorem kk_inr {G : Type} {p : Fin 4 → G} {x : G} {j : Fin 4} (h : Sum.inr x = kk p j) :
    j ≠ 0 ∧ x = p j := by
  by_cases hj : j = 0
  · subst hj; cases h
  · rw [kk_ne p hj] at h; exact ⟨hj, Sum.inr.inj h⟩

variable {g : Horizontal (Low D)}

def Shared (g : Horizontal (Low D)) (q : g.N) (y : V) (k : XiK g) (v : V) : Prop :=
  ∃ d ∈ D, ∃ j, j ≠ 2 ∧ d 2 = y ∧ d j = v ∧ k = kk (g.U q ∘ low d) j

theorem low_inj {q : g.N} {d d' : Fin 4 → V} (hd : d ∈ D) (hd' : d' ∈ D) {j j' : Fin 4}
    (h : g.U q (low d j) = g.U q (low d' j')) : d j = d' j' ∧ d 2 = d' 2 := by
  have := g.inj q (mem_supp (C := Low D) ⟨d, hd, rfl⟩ j) (mem_supp (C := Low D) ⟨d', hd', rfl⟩ j') h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem kk_low (hP : Partite D) {q : g.N} {d d' : Fin 4 → V} (hd : d ∈ D) (hd' : d' ∈ D)
    {j j' : Fin 4} (h : kk (g.U q ∘ low d) j = kk (g.U q ∘ low d') j') :
    j = j' ∧ d j = d' j ∧ d 2 = d' 2 := by
  by_cases hj : j = 0
  · subst hj
    obtain ⟨rfl, e⟩ := kk_inl h
    have := low_inj hd hd' (congrFun e 0)
    exact ⟨rfl, this⟩
  · rw [kk_ne _ hj] at h
    obtain ⟨hj', e⟩ := kk_inr h
    have := low_inj hd hd' e
    obtain rfl := hP d hd d' hd' _ _ this.1
    exact ⟨rfl, this⟩

theorem kk_congr (hD : Good D) (q : g.N) {d d' : Fin 4 → V} (hd : d ∈ D) (hd' : d' ∈ D) {j : Fin 4}
    (h : d j = d' j) (h2 : d 2 = d' 2) : kk (g.U q ∘ low d) j = kk (g.U q ∘ low d') j := by
  by_cases hj : j = 0
  · subst hj; rw [hD.g1 d hd d' hd' h h2]
  · rw [kk_ne _ hj, kk_ne _ hj]
    exact congrArg Sum.inr (congrArg (g.U q) (Prod.ext h h2))

theorem low_strong (hP : Partite D) (hS : Strong (Low D) g.U) {p : Fin 4 → g.H}
    (hp : p ∈ cells (Low D) g.U) {q : g.N} {d e : Fin 4 → V} (hd : d ∈ D) (he : e ∈ D)
    (h1 : p 1 = g.U q (low d 1)) (h3 : p 3 = g.U q (low e 3)) :
    ∃ c ∈ D, c 1 = d 1 ∧ c 3 = e 3 ∧ c 2 = d 2 := by
  obtain ⟨_, ⟨c, hc, rfl⟩, H⟩ := hS p hp q
  obtain ⟨j, hj⟩ := H _ (mem_supp (C := Low D) ⟨d, hd, rfl⟩ 1) ⟨1, h1⟩
  obtain ⟨k, hk⟩ := H _ (mem_supp (C := Low D) ⟨e, he, rfl⟩ 3) ⟨3, h3⟩
  have j1 : c j = d 1 := congrArg Prod.fst hj
  have k3 : c k = e 3 := congrArg Prod.fst hk
  obtain rfl := hP c hc d hd _ _ j1
  obtain rfl := hP c hc e he _ _ k3
  exact ⟨c, hc, j1, k3, congrArg Prod.snd hj⟩

theorem low_pos {p : Fin 4 → g.H} (hp : p ∈ cells (Low D) g.U) (j : Fin 4) : g.pos (p j) = j := by
  obtain ⟨q, c, hc, rfl⟩ := hp
  exact g.pos_U q c hc j

theorem low_cell (q : g.N) {d : Fin 4 → V} (hd : d ∈ D) : g.U q ∘ low d ∈ cells (Low D) g.U :=
  mem_cells (C := Low D) g.U ⟨d, hd, rfl⟩ q

open Classical in
noncomputable def xiC (g : Horizontal (Low D)) (q : g.N) (y : V) (k : XiK g) : XiZ g :=
  (q, if h : ∃ v, Shared g q y k v then Sum.inl h.choose else Sum.inr (y, k))

def xiCells (g : Horizontal (Low D)) : Set (XiK g → XiZ g) := {c | ∃ q y, c = xiC g q y}

theorem xiC_cases (q : g.N) (y : V) (k : XiK g) :
    (∃ v, Shared g q y k v ∧ xiC g q y k = (q, Sum.inl v)) ∨
      ((¬ ∃ v, Shared g q y k v) ∧ xiC g q y k = (q, Sum.inr (y, k))) := by
  classical
  by_cases h : ∃ v, Shared g q y k v
  · exact Or.inl ⟨h.choose, h.choose_spec, congrArg (Prod.mk q) (dite_eq_left h)⟩
  · exact Or.inr ⟨h, congrArg (Prod.mk q) (dite_eq_right h)⟩

theorem xiC_fst (q : g.N) (y : V) (k : XiK g) : (xiC g q y k).1 = q := rfl

theorem shared_unique (hP : Partite D) {q : g.N} {y v v' : V} {k : XiK g} (h : Shared g q y k v)
    (h' : Shared g q y k v') : v = v' := by
  obtain ⟨d, hd, j, _, _, rfl, e⟩ := h
  obtain ⟨d', hd', j', _, _, rfl, e'⟩ := h'
  obtain ⟨rfl, h, -⟩ := kk_low hP hd hd' (e.symm.trans e')
  exact h

theorem xiC_sh (hP : Partite D) (q : g.N) {d : Fin 4 → V} (hd : d ∈ D) {j : Fin 4} (hj : j ≠ 2) :
    xiC g q (d 2) (kk (g.U q ∘ low d) j) = (q, Sum.inl (d j)) := by
  have h : Shared g q (d 2) (kk (g.U q ∘ low d) j) (d j) := ⟨d, hd, j, hj, rfl, rfl, rfl⟩
  rcases xiC_cases (g := g) q (d 2) (kk (g.U q ∘ low d) j) with ⟨v, hv, e⟩ | ⟨hn, _⟩
  · rw [e, shared_unique hP hv h]
  · exact absurd ⟨_, h⟩ hn

theorem xi_inv {q q' : g.N} {y v : V} {k : XiK g} (h : xiC g q y k = (q', Sum.inl v)) :
    Shared g q y k v := by
  rcases xiC_cases (g := g) q y k with ⟨v', hv, e⟩ | ⟨_, e⟩
  · rw [← Sum.inl.inj (congrArg Prod.snd (e.symm.trans h))]; exact hv
  · cases congrArg Prod.snd (e.symm.trans h)

theorem xi_common (hP : Partite D) {q q' : g.N} {y y' : V} {k k' : XiK g}
    (h : xiC g q y k = xiC g q' y' k') : q = q' ∧
      ((∃ d ∈ D, ∃ d' ∈ D, ∃ j, j ≠ 2 ∧ d 2 = y ∧ d' 2 = y' ∧ d j = d' j ∧
        k = kk (g.U q ∘ low d) j ∧ k' = kk (g.U q' ∘ low d') j) ∨ (y = y' ∧ k = k')) := by
  refine ⟨congrArg Prod.fst h, ?_⟩
  rcases xiC_cases (g := g) q y k with ⟨v, hv, e⟩ | ⟨_, e⟩
  · obtain ⟨d, hd, j, hj, h2, h0, hk⟩ := hv
    obtain ⟨d', hd', j', _, h2', h0', hk'⟩ := xi_inv (h.symm.trans e)
    obtain rfl := hP d hd d' hd' _ _ (h0.trans h0'.symm)
    exact Or.inl ⟨d, hd, d', hd', j, hj, h2, h2', h0.trans h0'.symm, hk, hk'⟩
  · rcases xiC_cases (g := g) q' y' k' with ⟨v, _, e'⟩ | ⟨_, e'⟩
    · cases congrArg Prod.snd (e.symm.trans (h.trans e'))
    · have := Sum.inr.inj (congrArg Prod.snd (e.symm.trans (h.trans e')))
      exact Or.inr ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem xiC_inj (hP : Partite D) (hD : Good D) (q : g.N) (y : V) : Injective (xiC g q y) := by
  intro k k' h
  rcases (xi_common hP h).2 with ⟨d, hd, d', hd', j, _, h2, h2', h0, hk, hk'⟩ | ⟨_, h⟩
  · rw [hk, hk']; exact kk_congr hD q hd hd' h0 (h2.trans h2'.symm)
  · exact h

theorem xi_cont (hP : Partite D) {e : Fin 4 → V} {q : g.N} {y : V}
    (h : ∀ k, xiC g q (e 2) k ∈ range (xiC g q y)) : e 2 = y := by
  obtain ⟨k₁, e₁⟩ := h (kk (g.U q ∘ low e) 1)
  rcases (xi_common hP e₁).2 with ⟨d, hd, _, _, _, _, h2, _, _, _, _⟩ | ⟨h, _⟩
  · obtain ⟨k₂, e₂⟩ := h (kk (g.U q ∘ low d) 1)
    rcases (xi_common hP e₂).2 with ⟨_, _, a, ha, _, _, _, a2, _, _, hk⟩ | ⟨h, _⟩
    · exact a2.symm.trans ((kk_low hP hd ha hk).2.2.symm.trans h2)
    · exact h.symm
  · exact h.symm

def XiG {G : Type} (B : Set (Fin 4 → G)) :
    Set (((Fin 4 → G) ⊕ G) → ((Fin 4 → G) ⊕ G) → Prop) :=
  {ρ | (∀ p b, ¬ ρ (Sum.inl p) (Sum.inr b) ∧ ¬ ρ (Sum.inr b) (Sum.inl p)) ∧
    (∀ p p' t t', ρ (Sum.inl p) (Sum.inl t) → ρ (Sum.inl p') (Sum.inl t') → p = p' ∧ t = t') ∧
    (∀ p t j b, j ≠ 0 → j ≠ 2 → ρ (Sum.inl p) (Sum.inl t) → ρ (Sum.inr (p j)) (Sum.inr b) →
      b = t j) ∧
    ∀ a a' b b', ρ (Sum.inr a) (Sum.inr a') → ρ (Sum.inr b) (Sum.inr b') →
      ((∃ p ∈ B, p 1 = a ∧ p 3 = b) ↔ ∃ p ∈ B, p 1 = a' ∧ p 3 = b')}

theorem xiG_adm {G : Type} (B : Set (Fin 4 → G)) : Admissible (XiG B) where
  empty_mem := ⟨fun _ _ => ⟨id, id⟩, fun _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ h => h.elim⟩
  down ρ hρ σ h := ⟨fun p b => ⟨fun k => (hρ.1 p b).1 (h _ _ k), fun k => (hρ.1 p b).2 (h _ _ k)⟩,
    fun p p' t t' k k' => hρ.2.1 p p' t t' (h _ _ k) (h _ _ k'),
    fun p t j b h0 h2 k k' => hρ.2.2.1 p t j b h0 h2 (h _ _ k) (h _ _ k'),
    fun a a' b b' k k' => hρ.2.2.2 a a' b b' (h _ _ k) (h _ _ k')⟩
  comp ρ hρ σ hσ := by
    refine ⟨fun p b => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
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
    · rintro p t j b h0 h2 ⟨m | m, h, h'⟩ ⟨n | n, k, k'⟩
      · exact absurd k (hρ.1 _ _).2
      · obtain rfl := hρ.2.2.1 _ _ _ _ h0 h2 h k
        exact hσ.2.2.1 _ _ _ _ h0 h2 h' k'
      · exact absurd h (hρ.1 _ _).1
      · exact absurd h (hρ.1 _ _).1
    · rintro a a' b b' ⟨m | m, h, h'⟩ ⟨n | n, k, k'⟩
      · exact absurd k (hρ.1 _ _).2
      · exact absurd h (hρ.1 _ _).2
      · exact absurd k (hρ.1 _ _).2
      · exact (hρ.2.2.2 _ _ _ _ h k).trans (hσ.2.2.2 _ _ _ _ h' k')

theorem xi_transfer (hP : Partite D) (hD : Good D) (hS : Strong (Low D) g.U) {q : g.N}
    {d d' e e' : Fin 4 → V} (hd : d ∈ D) (hd' : d' ∈ D) (he : e ∈ D) (he' : e' ∈ D) {i j : Fin 4}
    (h2' : d' 2 = e' 2) (hi : d i = d' i) (hj : e j = e' j) {a a' b b' : g.H}
    (ha : a = g.U q (low d i)) (ha' : a' = g.U q (low d' i)) (hb : b = g.U q (low e j))
    (hb' : b' = g.U q (low e' j)) (h : ∃ p ∈ cells (Low D) g.U, p 1 = a ∧ p 3 = b) :
    ∃ p ∈ cells (Low D) g.U, p 1 = a' ∧ p 3 = b' := by
  obtain ⟨p, hp, p1, p3⟩ := h
  have pi : i = 1 := by
    rw [← low_pos hp 1, p1, ha]
    exact (low_pos (low_cell q hd) i).symm
  have pj : j = 3 := by
    rw [← low_pos hp 3, p3, hb]
    exact (low_pos (low_cell q he) j).symm
  subst pi pj
  obtain ⟨c, hc, c1, c3, c2⟩ := low_strong hP hS hp hd he (p1.trans ha) (p3.trans hb)
  obtain ⟨s, hs, s1, s3, s2⟩ := hD.g4 1 3 (by decide) (by decide) (by decide) c hc d' hd' e' he'
    (c1.trans hi) (c3.trans hj) h2'
  refine ⟨_, low_cell q hs, ?_, ?_⟩
  · rw [ha']; exact congrArg (g.U q) (Prod.ext (s1.trans (c1.trans hi)) s2)
  · rw [hb']; exact congrArg (g.U q) (Prod.ext (s3.trans (c3.trans hj)) (s2.trans h2'))

theorem xi_control (hP : Partite D) (hD : Good D) (hS : Strong (Low D) g.U) :
    Control (XiG (cells (Low D) g.U)) (xiCells g) := by
  rintro _ ⟨q, y, rfl⟩ _ ⟨q', y', rfl⟩ hne
  have key : ∀ k k', rel (xiC g q y) (xiC g q' y') k k' → q = q' ∧ y ≠ y' ∧
      ∃ d ∈ D, ∃ d' ∈ D, ∃ j, j ≠ 2 ∧ d 2 = y ∧ d' 2 = y' ∧ d j = d' j ∧
        k = kk (g.U q ∘ low d) j ∧ k' = kk (g.U q' ∘ low d') j := by
    intro k k' h
    obtain ⟨hq, h⟩ := xi_common hP h
    have hy : y ≠ y' := by rintro rfl; subst hq; exact hne rfl
    rcases h with h | ⟨h, _⟩
    · exact ⟨hq, hy, h⟩
    · exact absurd h hy
  refine ⟨fun p b => ⟨fun h => ?_, fun h => ?_⟩, fun p p' t t' h h' => ?_,
    fun p t j b h0 h2 h h' => ?_, fun a a' b b' h h' => ?_⟩
  · obtain ⟨_, _, _, _, _, _, j, _, _, _, _, hk, hk'⟩ := key _ _ h
    exact (kk_inr hk').1 (kk_inl hk).1
  · obtain ⟨_, _, _, _, _, _, j, _, _, _, _, hk, hk'⟩ := key _ _ h
    exact (kk_inr hk).1 (kk_inl hk').1
  · obtain ⟨rfl, hy, d, hd, d', hd', j, _, d2, d2', d0, hk, hk'⟩ := key _ _ h
    obtain ⟨_, _, e, he, e', he', j', _, e2, e2', e0, hl, hl'⟩ := key _ _ h'
    obtain ⟨rfl, rfl⟩ := kk_inl hk
    obtain ⟨_, rfl⟩ := kk_inl hk'
    obtain ⟨rfl, rfl⟩ := kk_inl hl
    obtain ⟨_, rfl⟩ := kk_inl hl'
    rcases hD.g2 d hd d' hd' e he e' he' d0 e0 (d2.trans e2.symm) (d2'.trans e2'.symm) with a | a
    · rw [hD.g1 d hd e he a (d2.trans e2.symm),
        hD.g1 d' hd' e' he' (d0.symm.trans (a.trans e0)) (d2'.trans e2'.symm)]
      exact ⟨rfl, rfl⟩
    · exact absurd (d2.symm.trans (a.trans d2')) hy
  · obtain ⟨rfl, hy, d, hd, d', hd', i, _, d2, d2', d0, hk, hk'⟩ := key _ _ h
    obtain ⟨_, _, e, he, e', he', i', hi', e2, e2', e0, hl, hl'⟩ := key _ _ h'
    obtain ⟨rfl, rfl⟩ := kk_inl hk
    obtain ⟨_, rfl⟩ := kk_inl hk'
    obtain ⟨n, hl⟩ := kk_inr hl
    obtain ⟨_, rfl⟩ := kk_inr hl'
    have w := low_inj hd he hl
    obtain rfl := hP d hd e he _ _ w.1
    obtain ⟨s, hs, s0, sj, s2⟩ := hD.g4 0 j (by decide) h2 h0.symm d hd d' hd' e' he' d0
      (w.1.trans e0) (d2'.trans e2'.symm)
    have hs' := hD.g1 s hs d' hd' (s0.trans d0) s2
    refine congrArg (g.U q) (Prod.ext ?_ (e2'.trans d2'.symm))
    show e' j = d' j
    rw [← hs', sj, w.1, e0]
  · obtain ⟨rfl, hy, d, hd, d', hd', i, _, d2, d2', d0, hk, hk'⟩ := key _ _ h
    obtain ⟨_, _, e, he, e', he', i', _, e2, e2', e0, hl, hl'⟩ := key _ _ h'
    have ha := (kk_inr hk).2
    have ha' := (kk_inr hk').2
    have hb := (kk_inr hl).2
    have hb' := (kk_inr hl').2
    have t := d2.trans e2.symm
    have t' := d2'.trans e2'.symm
    exact ⟨xi_transfer hP hD hS hd hd' he he' t' d0 e0 ha ha' hb hb',
      xi_transfer hP hD hS hd' hd he' he t d0.symm e0.symm ha' ha hb' hb⟩

end XiTemplate

section XiOrder

variable {V : Type} {D : Set (Fin 4 → V)} {g : Horizontal (Low D)}

def block (j : Fin 4) : ℕ := if j = 0 then 0 else 1 + j.val

theorem block_inj : ∀ i j : Fin 4, block i = block j → i = j := by decide

noncomputable def keyK [Finite g.H] (ord : g.H → ℕ) (k : XiK g) :
    (ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiK g)) :=
  toLex (toLex (Sum.elim (fun p => (0, ord (p 0))) (fun x => (block (g.pos x), ord x)) k),
    Finite.equivFin _ k)

theorem keyK_inj [Finite g.H] (ord : g.H → ℕ) : Injective (keyK (g := g) ord) := fun _ _ h =>
  (Finite.equivFin _).injective (congrArg (fun t => (ofLex t).2) h)

noncomputable def keyV [Finite V] (typ : V → Fin 4) (v : V) : ℕ ×ₗ ℕ :=
  toLex (block (typ v), (Finite.equivFin V v).val)

theorem keyK_kk [Finite g.H] (ord : g.H → ℕ) (q : g.N) {d : Fin 4 → V} (hd : d ∈ D) (j : Fin 4) :
    (ofLex (keyK (g := g) ord (kk (g.U q ∘ low d) j))).1 = toLex (block j, ord (g.U q (low d j))) := by
  by_cases hj : j = 0
  · subst hj; rfl
  · rw [kk_ne _ hj]
    show toLex (block (g.pos (g.U q (low d j))), ord (g.U q (low d j))) = _
    rw [show g.pos (g.U q (low d j)) = j from low_pos (low_cell q hd) j]

theorem keyV_lt [Finite V] [Finite g.H] {typ : V → Fin 4} (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)
    {ord : g.H → ℕ} (ho : ∀ u v v', g.pos (g.U u v) = g.pos (g.U u v') →
      (Finite.equivFin V v.1).val < (Finite.equivFin V v'.1).val → ord (g.U u v) < ord (g.U u v'))
    (q : g.N) {d d' : Fin 4 → V} (hd : d ∈ D) (hd' : d' ∈ D) {j j' : Fin 4}
    (h : keyV typ (d j) < keyV typ (d' j')) :
    keyK (g := g) ord (kk (g.U q ∘ low d) j) < keyK (g := g) ord (kk (g.U q ∘ low d') j') := by
  rw [Prod.Lex.lt_iff]
  left
  rw [keyK_kk ord q hd, keyK_kk ord q hd', Prod.Lex.toLex_lt_toLex]
  have h := Prod.Lex.toLex_lt_toLex.1 h
  simp only [ht d hd, ht d' hd'] at h
  refine h.imp id fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
  obtain rfl := block_inj _ _ h1
  exact ho q (low d j) (low d' j)
    ((low_pos (low_cell q hd) j).trans (low_pos (low_cell q hd') j).symm) h2

open Classical in
noncomputable def keyZ [Finite V] [Finite g.H] (typ : V → Fin 4) (ord : g.H → ℕ) :
    XiZ g → WithBot (ℕ ×ₗ ℕ) ×ₗ WithBot ((ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiK g)))
  | (_, Sum.inl v) => toLex (keyV typ v, ⊥)
  | (q, Sum.inr (y, k)) => toLex (((Set.toFinite {v : V | ∃ k', Shared g q y k' v ∧
      keyK (g := g) ord k' < keyK (g := g) ord k}).toFinset).sup
        (fun v => (keyV typ v : WithBot (ℕ ×ₗ ℕ))), (keyK (g := g) ord k))

theorem xi_mono [Finite V] [Finite g.H] {typ : V → Fin 4} (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)
    {ord : g.H → ℕ} (ho : ∀ u v v', g.pos (g.U u v) = g.pos (g.U u v') →
      (Finite.equivFin V v.1).val < (Finite.equivFin V v'.1).val → ord (g.U u v) < ord (g.U u v'))
    (hP : Partite D) (hD : Good D) (q : g.N) (y : V) {k k' : XiK g}
    (h : keyK (g := g) ord k < keyK (g := g) ord k') :
    keyZ typ ord (xiC g q y k) < keyZ typ ord (xiC g q y k') := by
  have key : ∀ {k k' : XiK g} {v v' : V}, Shared g q y k v → Shared g q y k' v' →
      keyK (g := g) ord k < keyK (g := g) ord k' → keyV typ v < keyV typ v' := by
    rintro k k' v v' ⟨d, hd, j, _, d2, rfl, rfl⟩ ⟨d', hd', j', _, d2', rfl, rfl⟩ h
    rcases lt_trichotomy (keyV typ (d j)) (keyV typ (d' j')) with h' | h' | h'
    · exact h'
    · have e : d j = d' j' := (Finite.equivFin V).injective
        (Fin.ext (congrArg (fun t => (ofLex t).2) h'))
      obtain rfl := hP d hd d' hd' _ _ e
      rw [kk_congr hD q hd hd' e (d2.trans d2'.symm)] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (keyV_lt ht ho q hd' hd h')) (lt_irrefl _)
  rcases xiC_cases (g := g) q y k with ⟨v, hv, e⟩ | ⟨_, e⟩ <;>
  rcases xiC_cases (g := g) q y k' with ⟨v', hv', e'⟩ | ⟨_, e'⟩ <;> rw [e, e']
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (WithBot.coe_lt_coe.2 (key hv hv' h)))
  · refine Prod.Lex.toLex_lt_toLex.2 ?_
    have hle : (keyV typ v : WithBot (ℕ ×ₗ ℕ)) ≤ ((Set.toFinite {v : V | ∃ k₁, Shared g q y k₁ v ∧
        keyK (g := g) ord k₁ < keyK (g := g) ord k'}).toFinset).sup
          (fun v => (keyV typ v : WithBot (ℕ ×ₗ ℕ))) :=
      Finset.le_sup (f := fun v => (keyV typ v : WithBot (ℕ ×ₗ ℕ)))
        ((Set.Finite.mem_toFinset _).2 ⟨k, hv, h⟩)
    exact hle.lt_or_eq.imp id fun a => ⟨a, WithBot.bot_lt_coe _⟩
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_))
    intro w hw
    obtain ⟨k₁, h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hw
    exact WithBot.coe_lt_coe.2 (key h1 hv' (h2.trans h))
  · refine Prod.Lex.toLex_lt_toLex.2 ?_
    have hle : ((Set.toFinite {v : V | ∃ k₁, Shared g q y k₁ v ∧
        keyK (g := g) ord k₁ < keyK (g := g) ord k}).toFinset).sup
          (fun v => (keyV typ v : WithBot (ℕ ×ₗ ℕ))) ≤
        ((Set.toFinite {v : V | ∃ k₁, Shared g q y k₁ v ∧
        keyK (g := g) ord k₁ < keyK (g := g) ord k'}).toFinset).sup
          (fun v => (keyV typ v : WithBot (ℕ ×ₗ ℕ))) := by
      refine Finset.sup_mono fun w hw => ?_
      obtain ⟨k₁, h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hw
      exact (Set.Finite.mem_toFinset _).2 ⟨k₁, h1, h2.trans h⟩
    exact hle.lt_or_eq.imp id fun a => ⟨a, WithBot.coe_lt_coe.2 h⟩

end XiOrder

section XiHorizontal

variable {V W I : Type} {D : Set (Fin 4 → V)} {g : Horizontal (Low D)} {typ : V → Fin 4}
  {f : I → XiZ g → W}

structure XiSystem (f : I → XiZ g → W) : Prop where
  inj : ∀ i, Injective (f i)
  strong : Strong (xiCells g) f
  clean : Clean (xiCells g) f
  ctrl : Control (XiG (cells (Low D) g.U)) (cells (xiCells g) f)

abbrev XiCell (f : I → XiZ g → W) : Type := {e : XiK g → W // e ∈ cells (xiCells g) f}

abbrev XiH (f : I → XiZ g → W) : Type := (W × Fin 4) ⊕ XiCell f

noncomputable def xiCopy (f : I → XiZ g → W) (u : I × g.N) (y : V) : XiCell f :=
  ⟨f u.1 ∘ xiC g u.2 y, u.1, _, ⟨u.2, y, rfl⟩, rfl⟩

noncomputable def xiU (typ : V → Fin 4) (f : I → XiZ g → W) (u : I × g.N) (v : V) : XiH f :=
  if typ v = 2 then Sum.inr (xiCopy f u v) else Sum.inl (f u.1 (u.2, Sum.inl v), typ v)

def xiPos : XiH f → Fin 4
  | Sum.inl x => x.2
  | Sum.inr _ => 2

def xiQuad (e : XiCell f) (p : Fin 4 → g.H) (j : Fin 4) : XiH f :=
  if j = 2 then Sum.inr e else Sum.inl (e.1 (kk p j), j)

def xiE (f : I → XiZ g → W) : Set (Fin 4 → XiH f) :=
  {s | ∃ e, ∃ p ∈ cells (Low D) g.U, s = xiQuad e p}

theorem xiQuad_ne (e : XiCell f) (p : Fin 4 → g.H) {j : Fin 4} (hj : j ≠ 2) :
    xiQuad e p j = Sum.inl (e.1 (kk p j), j) := ite_eq_right hj

theorem xiPos_quad (e : XiCell f) (p : Fin 4 → g.H) (j : Fin 4) : xiPos (xiQuad e p j) = j := by
  by_cases hj : j = 2
  · subst hj; rfl
  · rw [xiQuad_ne e p hj]; rfl

section Typed

variable (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)

include ht

theorem xiU_ne {d : Fin 4 → V} (hd : d ∈ D) {j : Fin 4} (hj : j ≠ 2) (u : I × g.N) :
    xiU typ f u (d j) = Sum.inl (f u.1 (u.2, Sum.inl (d j)), j) := by
  have h := ht d hd j
  unfold xiU
  rw [h]
  exact ite_eq_right hj

theorem xiU_two {d : Fin 4 → V} (hd : d ∈ D) (u : I × g.N) :
    xiU typ f u (d 2) = Sum.inr (xiCopy f u (d 2)) := ite_eq_left (ht d hd 2)

theorem xiPos_U {d : Fin 4 → V} (hd : d ∈ D) (u : I × g.N) (j : Fin 4) :
    xiPos (xiU typ f u (d j)) = j := by
  by_cases hj : j = 2
  · subst hj; rw [xiU_two ht hd]; rfl
  · rw [xiU_ne ht hd hj]; rfl

theorem xi_type {u : I × g.N} {v : V} (hv : v ∈ supp D) {j : Fin 4}
    (h : xiPos (xiU typ f u v) = j) : ∃ d ∈ D, d j = v := by
  obtain ⟨d, hd, k, rfl⟩ := hv
  rw [xiPos_U ht hd] at h
  exact ⟨d, hd, by rw [h]⟩

end Typed

theorem xiCopy_sh (hP : Partite D) {d : Fin 4 → V} (hd : d ∈ D) {j : Fin 4} (hj : j ≠ 2)
    (u : I × g.N) :
    (xiCopy f u (d 2)).1 (kk (g.U u.2 ∘ low d) j) = f u.1 (u.2, Sum.inl (d j)) :=
  congrArg (f u.1) (xiC_sh hP u.2 hd hj)

theorem xiU_comp (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hP : Partite D) {d : Fin 4 → V} (hd : d ∈ D)
    (u : I × g.N) : xiU typ f u ∘ d = xiQuad (xiCopy f u (d 2)) (g.U u.2 ∘ low d) := by
  funext j
  by_cases hj : j = 2
  · subst hj; exact xiU_two ht hd u
  · rw [xiQuad_ne _ _ hj, xiCopy_sh hP hd hj]; exact xiU_ne ht hd hj u

theorem xi_supps (hP : Partite D) {d : Fin 4 → V} (hd : d ∈ D) {j : Fin 4} (hj : j ≠ 2) (q : g.N) :
    (q, Sum.inl (d j)) ∈ supp (xiCells g) := ⟨_, ⟨q, d 2, rfl⟩, _, xiC_sh hP q hd hj⟩

theorem xi_suppc (q : g.N) (y : V) (k : XiK g) : xiC g q y k ∈ supp (xiCells g) :=
  ⟨_, ⟨q, y, rfl⟩, _, rfl⟩

theorem xiCopy_inj (hS : XiSystem f) (hP : Partite D) {d : Fin 4 → V} {u : I × g.N}
    {y : V} (h : xiCopy f u (d 2) = xiCopy f u y) : d 2 = y :=
  xi_cont hP (q := u.2) (fun j => ⟨j, (hS.inj _ (congrFun (congrArg Subtype.val h) j)).symm⟩)

theorem xi_clean (hS : XiSystem f) {u u' : I × g.N} (hu : u ≠ u') {z z' : XiZ g}
    (hz : z ∈ supp (xiCells g)) (hz' : z' ∈ supp (xiCells g)) (h1 : z.1 = u.2) (h2 : z'.1 = u'.2)
    (h : f u.1 z = f u'.1 z') : ∃ y, ∀ z ∈ supp (xiCells g), ∀ z' ∈ supp (xiCells g),
      f u.1 z = f u'.1 z' → z ∈ range (xiC g u.2 y) := by
  have hi : u.1 ≠ u'.1 := by
    intro e
    rw [← e] at h
    exact hu (Prod.ext e (by rw [← h1, ← h2, hS.inj _ h]))
  obtain ⟨_, ⟨q, y, rfl⟩, H⟩ := hS.clean _ _ hi
  obtain ⟨j, hj⟩ := H z hz z' hz' h
  have : q = u.2 := by rw [← h1, ← hj, xiC_fst]
  subst this
  exact ⟨y, H⟩

theorem xi_strong (hS : XiSystem f) (e : XiCell f) (u : I × g.N) {z : XiZ g}
    (hz : z ∈ supp (xiCells g)) (h1 : z.1 = u.2) (h : f u.1 z ∈ range e.1) :
    ∃ y, ∀ z ∈ supp (xiCells g), f u.1 z ∈ range e.1 → z ∈ range (xiC g u.2 y) := by
  obtain ⟨_, ⟨q, y, rfl⟩, H⟩ := hS.strong e.1 e.2 u.1
  obtain ⟨j, hj⟩ := H z hz h
  have : q = u.2 := by rw [← h1, ← hj, xiC_fst]
  subst this
  exact ⟨y, H⟩

theorem xi_range (hP : Partite D) {q : g.N} {y : V} {e : Fin 4 → V} (he : e ∈ D) {j : Fin 4}
    (h : (q, Sum.inl (e j)) ∈ range (xiC g q y)) : ∃ d ∈ D, d 2 = y ∧ d j = e j := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨d, hd, j', _, h2, h0, _⟩ := xi_inv hk
  obtain rfl := hP d hd e he _ _ h0
  exact ⟨d, hd, h2, h0⟩

theorem xi_ctrl (hS : XiSystem f) {e e' : XiCell f} (h : e ≠ e') :
    rel e.1 e'.1 ∈ XiG (cells (Low D) g.U) :=
  hS.ctrl _ e.2 _ e'.2 (fun k => h (Subtype.ext k))

theorem xi_cellInj (hS : XiSystem f) (hP : Partite D) (hD : Good D) (e : XiCell f) :
    Injective e.1 := by
  obtain ⟨_, i, _, ⟨q, y, rfl⟩, rfl⟩ := e
  exact (hS.inj i).comp (xiC_inj hP hD q y)

theorem quad_eq {e e' : XiCell f} {p p' : Fin 4 → g.H} {j : Fin 4} (hj : j ≠ 2)
    (h : xiQuad e p j = xiQuad e' p' j) : e.1 (kk p j) = e'.1 (kk p' j) := by
  rw [xiQuad_ne _ _ hj, xiQuad_ne _ _ hj] at h
  exact congrArg Prod.fst (Sum.inl.inj h)

theorem quad_congr {e e' : XiCell f} {p p' : Fin 4 → g.H} {j : Fin 4} (hj : j ≠ 2)
    (h : e.1 (kk p j) = e'.1 (kk p' j)) : xiQuad e p j = xiQuad e' p' j := by
  rw [xiQuad_ne _ _ hj, xiQuad_ne _ _ hj, h]

theorem kk_same {G : Type} {p p' : Fin 4 → G} {j : Fin 4} (hj : j ≠ 0) (h : kk p j = kk p' j) :
    p j = p' j := by
  rw [kk_ne p hj, kk_ne p' hj] at h
  exact Sum.inr.inj h

theorem kk_mk {G : Type} {p p' : Fin 4 → G} {j : Fin 4} (hj : j ≠ 0) (h : p j = p' j) :
    kk p j = kk p' j := by
  rw [kk_ne p hj, kk_ne p' hj, h]

theorem xi_good4 (hS : XiSystem f) {i j : Fin 4} (hi : i ≠ 2)
    (hj : j ≠ 2) (hij : i ≠ j) {a b c : Fin 4 → XiH f} (ha : a ∈ xiE f) (hb : b ∈ xiE f)
    (hc : c ∈ xiE f) (e1 : a i = b i) (e2 : a j = c j) (e3 : b 2 = c 2) :
    ∃ s ∈ xiE f, s i = a i ∧ s j = a j ∧ s 2 = b 2 := by
  obtain ⟨e', pa, hpa, rfl⟩ := ha
  obtain ⟨e, pb, hpb, rfl⟩ := hb
  obtain ⟨e'', pc, hpc, rfl⟩ := hc
  obtain rfl : e = e'' := Sum.inr.inj e3
  by_cases he : e' = e
  · subst he
    exact ⟨_, ⟨e', pa, hpa, rfl⟩, rfl, rfl, rfl⟩
  have K := xi_ctrl hS he
  have q1 := quad_eq hi e1
  have q2 := quad_eq hj e2
  by_cases i0 : i = 0
  · subst i0
    have hj0 := hij.symm
    have r2 := q2
    rw [kk_ne _ hj0, kk_ne _ hj0] at r2
    refine ⟨_, ⟨e, pb, hpb, rfl⟩, e1.symm, ?_, rfl⟩
    rw [e2]
    exact quad_congr hj (congrArg e.1 (kk_mk hj0 (K.2.2.1 pa pb j (pc j) hj0 hj q1 r2).symm))
  by_cases j0 : j = 0
  · subst j0
    have r1 := q1
    rw [kk_ne _ i0, kk_ne _ i0] at r1
    refine ⟨_, ⟨e, pc, hpc, rfl⟩, ?_, e2.symm, rfl⟩
    rw [e1]
    exact quad_congr hi (congrArg e.1 (kk_mk i0 (K.2.2.1 pa pc i (pb i) i0 hi q2 r1).symm))
  rw [kk_ne _ i0, kk_ne _ i0] at q1
  rw [kk_ne _ j0, kk_ne _ j0] at q2
  have cases4 : ∀ i j : Fin 4, i ≠ 2 → j ≠ 2 → i ≠ j → i ≠ 0 → j ≠ 0 →
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by decide
  have fin : ∀ p ∈ cells (Low D) g.U, p i = pb i → p j = pc j →
      ∃ s ∈ xiE f, s i = xiQuad e' pa i ∧ s j = xiQuad e' pa j ∧ s 2 = xiQuad e pb 2 := by
    intro p hp h1 h2
    refine ⟨_, ⟨e, p, hp, rfl⟩, ?_, ?_, rfl⟩
    · rw [e1]; exact quad_congr hi (congrArg e.1 (kk_mk i0 h1))
    · rw [e2]; exact quad_congr hj (congrArg e.1 (kk_mk j0 h2))
  rcases cases4 i j hi hj hij i0 j0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨p, hp, p1, p3⟩ := (K.2.2.2 _ _ _ _ q1 q2).1 ⟨pa, hpa, rfl, rfl⟩
    exact fin p hp p1 p3
  · obtain ⟨p, hp, p1, p3⟩ := (K.2.2.2 _ _ _ _ q2 q1).1 ⟨pa, hpa, rfl, rfl⟩
    exact fin p hp p3 p1

theorem xi_good (hS : XiSystem f) (hP : Partite D) (hD : Good D)
    (hE : ∀ s ∈ cells (Low D) g.U, ∀ s' ∈ cells (Low D) g.U, s 1 = s' 1 → s 3 = s' 3 → s = s') :
    Good (xiE f) where
  g1 := by
    rintro _ ⟨e, p, hp, rfl⟩ _ ⟨e', p', hp', rfl⟩ h0 h2
    obtain rfl : e = e' := Sum.inr.inj h2
    have := xi_cellInj hS hP hD e (quad_eq (by decide : (0 : Fin 4) ≠ 2) h0)
    rw [Sum.inl.inj this]
  g2 := by
    rintro _ ⟨a, p, _, rfl⟩ _ ⟨b, t, _, rfl⟩ _ ⟨c, p', _, rfl⟩ _ ⟨d, t', _, rfl⟩ h0 h0' h2 h2'
    obtain rfl : a = c := Sum.inr.inj h2
    obtain rfl : b = d := Sum.inr.inj h2'
    have h0 := quad_eq (by decide : (0 : Fin 4) ≠ 2) h0
    have h0' := quad_eq (by decide : (0 : Fin 4) ≠ 2) h0'
    by_cases h : a = b
    · exact Or.inr (congrArg Sum.inr h)
    · obtain ⟨rfl, -⟩ := (xi_ctrl hS h).2.1 p p' t t' h0 h0'
      exact Or.inl rfl
  g3 := by
    rintro _ ⟨e, p, hp, rfl⟩ _ ⟨e', p', hp', rfl⟩ h1 h2 h3
    obtain rfl : e = e' := Sum.inr.inj h2
    have k1 := xi_cellInj hS hP hD e (quad_eq (by decide : (1 : Fin 4) ≠ 2) h1)
    have k3 := xi_cellInj hS hP hD e (quad_eq (by decide : (3 : Fin 4) ≠ 2) h3)
    rw [hE p hp p' hp' (kk_same (by decide) k1) (kk_same (by decide) k3)]
  g4 := fun _ _ hi hj hij _ ha _ hb _ hc => xi_good4 hS hi hj hij ha hb hc

theorem x1_pick {n : ℕ} {T : Fin n → V → Prop} {D : Set (Fin n → V)} {a b : Fin n} {o m : Fin n}
    (hall : ∀ j, j = o ∨ j = a ∨ j = m ∨ j = b) (y : V) {d₀ : Fin n → V} (hd₀ : d₀ ∈ D)
    (h₀ : d₀ m = y)
    (hm : ∀ v, T m v → v = y)
    (hu : ∀ j v v', T j v → T j v' → v = v')
    (hex : ∀ j v, j ≠ m → T j v → ∃ d ∈ D, d m = y ∧ d j = v)
    (hoa : ∀ d ∈ D, d m = y → T o (d o) → ∀ j v, j ≠ m → T j v → v = d j)
    (hab : ∀ v w, T a v → T b w → ∃ d ∈ D, d m = y ∧ d a = v ∧ d b = w)
    (hom : o ≠ m) (ham : a ≠ m) (hbm : b ≠ m) :
    ∃ d ∈ D, ∀ j v, T j v → v = d j := by
  by_cases h0 : ∃ v, T o v
  · obtain ⟨v, hv⟩ := h0
    obtain ⟨d, hd, d2, rfl⟩ := hex o v hom hv
    refine ⟨d, hd, fun j w hw => ?_⟩
    by_cases hj : j = m
    · subst hj; rw [d2]; exact hm w hw
    · exact hoa d hd d2 hv j w hj hw
  have fin : ∀ d ∈ D, d m = y → (∀ v, T a v → v = d a) → (∀ v, T b v → v = d b) →
      ∃ d ∈ D, ∀ j v, T j v → v = d j := by
    refine fun d hd d2 ha hb => ⟨d, hd, fun j v hv => ?_⟩
    rcases hall j with rfl | rfl | rfl | rfl
    · exact absurd ⟨v, hv⟩ h0
    · exact ha v hv
    · rw [d2]; exact hm v hv
    · exact hb v hv
  by_cases h1 : ∃ v, T a v <;> by_cases h3 : ∃ v, T b v
  · obtain ⟨v, hv⟩ := h1
    obtain ⟨w, hw⟩ := h3
    obtain ⟨d, hd, d2, rfl, rfl⟩ := hab v w hv hw
    exact fin d hd d2 (fun v' h => hu a _ _ h hv) (fun v' h => hu b _ _ h hw)
  · obtain ⟨v, hv⟩ := h1
    obtain ⟨d, hd, d2, rfl⟩ := hex a v ham hv
    exact fin d hd d2 (fun v' h => hu a _ _ h hv) (fun v' h => absurd ⟨v', h⟩ h3)
  · obtain ⟨w, hw⟩ := h3
    obtain ⟨d, hd, d2, rfl⟩ := hex b w hbm hw
    exact fin d hd d2 (fun v' h => absurd ⟨v', h⟩ h1) (fun v' h => hu b _ _ h hw)
  · exact fin d₀ hd₀ h₀ (fun v' h => absurd ⟨v', h⟩ h1) (fun v' h => absurd ⟨v', h⟩ h3)

theorem xi_x1 (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem f) (hP : Partite D) (hD : Good D)
    (hG : Strong (Low D) g.U) (hne : D.Nonempty) :
    ∀ s ∈ xiE f, ∀ u, ∃ d ∈ D, ∀ v ∈ supp D, xiU typ f u v ∈ range s → v ∈ range d := by
  rintro _ ⟨e, p, hp, rfl⟩ u
  let T : Fin 4 → V → Prop := fun j v => ∃ d ∈ D, d j = v ∧ xiU typ f u (d j) = xiQuad e p j
  have fin : (∃ d ∈ D, ∀ j v, T j v → v = d j) →
      ∃ d ∈ D, ∀ v ∈ supp D, xiU typ f u v ∈ range (xiQuad e p) → v ∈ range d := by
    rintro ⟨d, hd, H⟩
    refine ⟨d, hd, ?_⟩
    rintro _ ⟨d', hd', j, rfl⟩ ⟨k, hk⟩
    have hjk : k = j := by rw [← xiPos_quad e p k, hk, xiPos_U ht hd']
    subst hjk
    exact ⟨k, (H k _ ⟨d', hd', rfl, hk.symm⟩).symm⟩
  apply fin
  have hall : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have sh : ∀ {d : Fin 4 → V}, d ∈ D → ∀ {j : Fin 4}, j ≠ 2 → xiU typ f u (d j) = xiQuad e p j →
      e.1 (kk p j) = f u.1 (u.2, Sum.inl (d j)) := by
    intro d hd j hj h
    rw [xiU_ne ht hd hj, xiQuad_ne _ _ hj] at h
    exact (congrArg Prod.fst (Sum.inl.inj h)).symm
  have hu : ∀ j v v', T j v → T j v' → v = v' := by
    rintro j _ _ ⟨d, hd, rfl, h⟩ ⟨d', hd', rfl, h'⟩
    by_cases hj : j = 2
    · subst hj
      have := (xiU_two ht hd u).symm.trans (h.trans (h'.symm.trans (xiU_two ht hd' u)))
      exact xiCopy_inj hS hP (Sum.inr.inj this)
    · have := (sh hd hj h).symm.trans (sh hd' hj h')
      exact Sum.inl.inj (congrArg Prod.snd (hS.inj _ this))
  by_cases hy : ∃ d₂ ∈ D, xiCopy f u (d₂ 2) = e
  · obtain ⟨d₂, hd₂, rfl⟩ := hy
    have inv : ∀ {d : Fin 4 → V}, d ∈ D → ∀ {j : Fin 4}, j ≠ 2 →
        xiU typ f u (d j) = xiQuad (xiCopy f u (d₂ 2)) p j →
        ∃ c ∈ D, c 2 = d₂ 2 ∧ c j = d j ∧ kk p j = kk (g.U u.2 ∘ low c) j := by
      intro d hd j hj h
      obtain ⟨c, hc, j', _, c2, c0, hk⟩ := xi_inv (hS.inj _ (sh hd hj h))
      obtain rfl := hP c hc d hd _ _ c0
      exact ⟨c, hc, c2, c0, hk⟩
    refine x1_pick (T := T) hall (d₂ 2) hd₂ rfl ?_ hu ?_ ?_ ?_ (by decide) (by decide) (by decide)
    · rintro _ ⟨d, hd, rfl, h⟩
      rw [xiU_two ht hd] at h
      exact xiCopy_inj hS hP (Sum.inr.inj h)
    · rintro j _ hj ⟨d, hd, rfl, h⟩
      obtain ⟨c, hc, c2, c0, -⟩ := inv hd hj h
      exact ⟨c, hc, c2, c0⟩
    · rintro d hd d2 ⟨d', hd', e0, h⟩ j _ hj ⟨a, ha, rfl, h'⟩
      obtain ⟨c, hc, c2, c0, hk⟩ := inv hd' (by decide) h
      obtain rfl := hD.g1 c hc d hd (c0.trans e0) (c2.trans d2.symm)
      obtain rfl := Sum.inl.inj hk
      obtain ⟨b, hb, _, b0, hk'⟩ := inv ha hj h'
      exact (b0.symm.trans (kk_low hP hc hb hk').2.1.symm)
    · rintro _ _ ⟨d, hd, rfl, h⟩ ⟨d', hd', rfl, h'⟩
      obtain ⟨c, hc, c2, c0, hk⟩ := inv hd (by decide) h
      obtain ⟨c', hc', c2', c0', hk'⟩ := inv hd' (by decide) h'
      obtain ⟨b, hb, b1, b3, b2⟩ := low_strong hP hG hp (q := u.2) hc hc'
        (kk_same (by decide) hk) (kk_same (by decide) hk')
      exact ⟨b, hb, b2.trans c2, b1.trans c0, b3.trans c0'⟩
  · by_cases hs : ∃ j, j ≠ 2 ∧ ∃ v, T j v
    · obtain ⟨j₀, hj₀, _, d₀, hd₀, rfl, h₀⟩ := hs
      obtain ⟨y, H⟩ := xi_strong hS e u (xi_supps hP hd₀ hj₀ u.2) rfl ⟨_, sh hd₀ hj₀ h₀⟩
      have inv : ∀ {d : Fin 4 → V}, d ∈ D → ∀ {j : Fin 4}, j ≠ 2 →
          xiU typ f u (d j) = xiQuad e p j → ∃ c ∈ D, c 2 = y ∧ c j = d j ∧
            rel e.1 (xiCopy f u y).1 (kk p j) (kk (g.U u.2 ∘ low c) j) := by
        intro d hd j hj h
        obtain ⟨c, hc, c2, c0⟩ := xi_range hP hd (H _ (xi_supps hP hd hj u.2) ⟨_, sh hd hj h⟩)
        refine ⟨c, hc, c2, c0, ?_⟩
        show e.1 _ = _
        rw [sh hd hj h, ← c2, xiCopy_sh hP hc hj, c0]
      obtain ⟨c₀, hc₀, rfl, -⟩ := inv hd₀ hj₀ h₀
      have K := xi_ctrl hS (e := e) (e' := xiCopy f u (c₀ 2)) (fun k => hy ⟨c₀, hc₀, k.symm⟩)
      refine x1_pick (T := T) hall (c₀ 2) hc₀ rfl ?_ hu ?_ ?_ ?_ (by decide) (by decide) (by decide)
      · rintro _ ⟨d, hd, rfl, h⟩
        rw [xiU_two ht hd] at h
        exact absurd ⟨d, hd, Sum.inr.inj h⟩ hy
      · rintro j _ hj ⟨d, hd, rfl, h⟩
        obtain ⟨c, hc, c2, c0, -⟩ := inv hd hj h
        exact ⟨c, hc, c2, c0⟩
      · rintro d hd d2 ⟨d', hd', e0, h⟩ j _ hj ⟨a, ha, rfl, h'⟩
        obtain ⟨c, hc, c2, c0, hk⟩ := inv hd' (by decide) h
        obtain rfl := hD.g1 c hc d hd (c0.trans e0) (c2.trans d2.symm)
        by_cases j0 : j = 0
        · subst j0
          exact hu 0 _ _ ⟨a, ha, rfl, h'⟩ ⟨d', hd', e0, h⟩
        obtain ⟨b, hb, _, b0, hk'⟩ := inv ha hj h'
        rw [kk_ne _ j0, kk_ne _ j0] at hk'
        have := K.2.2.1 _ _ j _ j0 hj hk hk'
        exact b0.symm.trans (low_inj hb hc this).1
      · rintro _ _ ⟨d, hd, rfl, h⟩ ⟨d', hd', rfl, h'⟩
        obtain ⟨c, hc, c2, c0, hk⟩ := inv hd (by decide) h
        obtain ⟨c', hc', c2', c0', hk'⟩ := inv hd' (by decide) h'
        obtain ⟨p', hp', p1, p3⟩ := (K.2.2.2 _ _ _ _ hk hk').1 ⟨p, hp, rfl, rfl⟩
        obtain ⟨b, hb, b1, b3, b2⟩ := low_strong hP hG hp' (q := u.2) hc hc' p1 p3
        exact ⟨b, hb, b2.trans c2, b1.trans c0, b3.trans c0'⟩
    · obtain ⟨d₀, hd₀⟩ := hne
      refine ⟨d₀, hd₀, fun j v hv => ?_⟩
      by_cases hj : j = 2
      · subst hj
        obtain ⟨d, hd, rfl, h⟩ := hv
        rw [xiU_two ht hd] at h
        exact absurd ⟨d, hd, Sum.inr.inj h⟩ hy
      · exact absurd ⟨j, hj, v, hv⟩ hs

theorem xi_im (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) {e : XiCell f} {p : Fin 4 → g.H} {u : I × g.N}
    {j : Fin 4} (h : xiQuad e p j ∈ xiU typ f u '' supp D) :
    ∃ d ∈ D, xiU typ f u (d j) = xiQuad e p j := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨d, hd, rfl⟩ := xi_type ht hv (j := j) (by rw [h, xiPos_quad])
  exact ⟨d, hd, h⟩

theorem xi_x2 (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem f) (hP : Partite D) :
    Neighbors D (xiU typ f) (xiE f) := by
  have z2 : (0 : Fin 4) ≠ 2 := by decide
  constructor
  · rintro u _ ⟨e, p, _, rfl⟩ _ ⟨e', p', _, rfl⟩ h2 h0 hs hs'
    obtain rfl : e = e' := Sum.inr.inj h2
    obtain ⟨d, hd, k⟩ := xi_im ht hs
    obtain ⟨d', hd', k'⟩ := xi_im ht hs'
    have k : f u.1 (u.2, Sum.inl (d 0)) = e.1 (Sum.inl p) := by
      rw [xiU_ne ht hd z2, xiQuad_ne _ _ z2] at k
      exact congrArg Prod.fst (Sum.inl.inj k)
    have k' : f u.1 (u.2, Sum.inl (d' 0)) = e.1 (Sum.inl p') := by
      rw [xiU_ne ht hd' z2, xiQuad_ne _ _ z2] at k'
      exact congrArg Prod.fst (Sum.inl.inj k')
    obtain ⟨y, H⟩ := xi_strong hS e u (xi_supps hP hd z2 u.2) rfl ⟨_, k.symm⟩
    obtain ⟨a, ha, rfl, a0⟩ := xi_range hP hd (H _ (xi_supps hP hd z2 u.2) ⟨_, k.symm⟩)
    obtain ⟨b, hb, b2, b0⟩ := xi_range hP hd' (H _ (xi_supps hP hd' z2 u.2) ⟨_, k'.symm⟩)
    have hp : p ≠ p' := by rintro rfl; exact h0 rfl
    have r1 : e.1 (Sum.inl p) = (xiCopy f u (a 2)).1 (Sum.inl (g.U u.2 ∘ low a)) := by
      rw [← kk_zero, ← kk_zero, xiCopy_sh hP ha z2, a0, kk_zero, k]
    have r2 : e.1 (Sum.inl p') = (xiCopy f u (a 2)).1 (Sum.inl (g.U u.2 ∘ low b)) := by
      rw [← b2, ← kk_zero, ← kk_zero, xiCopy_sh hP hb z2, b0, kk_zero, k']
    have he : e = xiCopy f u (a 2) := by
      by_contra he
      exact hp ((xi_ctrl hS he).2.1 _ _ _ _ r1 r2).1
    subst he
    obtain ⟨c, hc, j, _, c2, _, hj⟩ := xi_inv (hS.inj _ k).symm
    obtain ⟨_, rfl⟩ := kk_inl hj
    refine ⟨c, hc, ?_⟩
    rw [xiU_comp ht hP hc, c2]
  · rintro u _ ⟨e, p, _, rfl⟩ _ ⟨e', p', _, rfl⟩ h0 h2 hs hs'
    have h0 := quad_eq z2 h0
    obtain ⟨d, hd, k⟩ := xi_im ht hs
    obtain ⟨d', hd', k'⟩ := xi_im ht hs'
    rw [xiU_two ht hd] at k
    rw [xiU_two ht hd'] at k'
    obtain rfl : xiCopy f u (d 2) = e := Sum.inr.inj k
    obtain rfl : xiCopy f u (d' 2) = e' := Sum.inr.inj k'
    rcases (xi_common hP (hS.inj _ h0)).2 with ⟨c, hc, _, _, j, _, c2, _, _, hj, _⟩ | ⟨h, _⟩
    · obtain ⟨_, rfl⟩ := kk_inl hj
      refine ⟨c, hc, ?_⟩
      rw [xiU_comp ht hP hc, c2]
    · exact absurd (by rw [h]; rfl) h2

theorem xi_x3 (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem f) (hP : Partite D)
    (hne : D.Nonempty) {u u' : I × g.N} (hu : u ≠ u') : ∃ y, ∀ v ∈ supp D, ∀ v' ∈ supp D,
      xiU typ f u v = xiU typ f u' v' → ∃ d ∈ D, d 2 = y ∧ v ∈ range d := by
  have key : ∀ v ∈ supp D, ∀ v' ∈ supp D, xiU typ f u v = xiU typ f u' v' →
      ∃ z ∈ supp (xiCells g), ∃ z' ∈ supp (xiCells g), z.1 = u.2 ∧ z'.1 = u'.2 ∧
        f u.1 z = f u'.1 z' := by
    rintro _ ⟨d, hd, j, rfl⟩ v' hv' h
    obtain ⟨d', hd', rfl⟩ := xi_type ht hv' (j := j) (by rw [← h, xiPos_U ht hd])
    by_cases hj : j = 2
    · subst hj
      rw [xiU_two ht hd, xiU_two ht hd'] at h
      exact ⟨_, xi_suppc u.2 (d 2) (kk (g.U u.2 ∘ low d) 0), _, xi_suppc u'.2 (d' 2) _, rfl, rfl,
        congrFun (congrArg Subtype.val (Sum.inr.inj h)) _⟩
    · rw [xiU_ne ht hd hj, xiU_ne ht hd' hj] at h
      exact ⟨_, xi_supps hP hd hj u.2, _, xi_supps hP hd' hj u'.2, rfl, rfl,
        congrArg Prod.fst (Sum.inl.inj h)⟩
  by_cases hv : ∃ v ∈ supp D, ∃ v' ∈ supp D, xiU typ f u v = xiU typ f u' v'
  · obtain ⟨v, hv, v', hv', h⟩ := hv
    obtain ⟨z, hz, z', hz', h1, h2, h3⟩ := key v hv v' hv' h
    obtain ⟨y, H⟩ := xi_clean hS hu hz hz' h1 h2 h3
    refine ⟨y, ?_⟩
    rintro _ ⟨d, hd, j, rfl⟩ v' hv' h
    obtain ⟨d', hd', rfl⟩ := xi_type ht hv' (j := j) (by rw [← h, xiPos_U ht hd])
    by_cases hj : j = 2
    · subst hj
      rw [xiU_two ht hd, xiU_two ht hd'] at h
      exact ⟨d, hd, xi_cont hP (fun k => H _ (xi_suppc _ _ k) _ (xi_suppc u'.2 (d' 2) k)
        (congrFun (congrArg Subtype.val (Sum.inr.inj h)) k)), 2, rfl⟩
    · rw [xiU_ne ht hd hj, xiU_ne ht hd' hj] at h
      obtain ⟨c, hc, c2, cj⟩ := xi_range hP hd (H _ (xi_supps hP hd hj u.2) _
        (xi_supps hP hd' hj u'.2) (congrArg Prod.fst (Sum.inl.inj h)))
      exact ⟨c, hc, c2, j, cj⟩
  · obtain ⟨d, _⟩ := hne
    exact ⟨d 0, fun v h v' h' e => absurd ⟨v, h, v', h', e⟩ hv⟩

theorem xi_x5 (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem f) (hP : Partite D)
    {u u' : I × g.N} (hu : u ≠ u') {a a' b b' : Fin 4 → V} (ha : a ∈ D) (ha' : a' ∈ D) (hb : b ∈ D)
    (hb' : b' ∈ D) (h1 : f u.1 (u.2, Sum.inl (a 0)) = f u'.1 (u'.2, Sum.inl (a' 0)))
    (h2 : f u.1 (u.2, Sum.inl (b 0)) = f u'.1 (u'.2, Sum.inl (b' 0))) (hne : a 0 ≠ b 0) :
    ∃ d ∈ D, ∃ e ∈ D, ∃ d' ∈ D, ∃ e' ∈ D, d 0 = a 0 ∧ e 0 = b 0 ∧ d 2 = e 2 ∧
      d' 0 = a' 0 ∧ e' 0 = b' 0 ∧ d' 2 = e' 2 ∧ xiU typ f u (d 2) = xiU typ f u' (d' 2) := by
  have z2 : (0 : Fin 4) ≠ 2 := by decide
  have sa := xi_supps hP ha z2 u.2
  have sa' := xi_supps hP ha' z2 u'.2
  have sb := xi_supps hP hb z2 u.2
  have sb' := xi_supps hP hb' z2 u'.2
  obtain ⟨y, H⟩ := xi_clean hS hu sa sa' rfl rfl h1
  obtain ⟨y', H'⟩ := xi_clean hS hu.symm sa' sa rfl rfl h1.symm
  obtain ⟨d, hd, rfl, d0⟩ := xi_range hP ha (H _ sa _ sa' h1)
  obtain ⟨e, he, e2, e0⟩ := xi_range hP hb (H _ sb _ sb' h2)
  obtain ⟨d', hd', rfl, d0'⟩ := xi_range hP ha' (H' _ sa' _ sa h1.symm)
  obtain ⟨e', he', e2', e0'⟩ := xi_range hP hb' (H' _ sb' _ sb h2.symm)
  refine ⟨d, hd, e, he, d', hd', e', he', d0, e0, e2.symm, d0', e0', e2'.symm, ?_⟩
  rw [xiU_two ht hd, xiU_two ht hd']
  refine congrArg Sum.inr ?_
  by_contra hc
  have r1 : (xiCopy f u (d 2)).1 (kk (g.U u.2 ∘ low d) 0) =
      (xiCopy f u' (d' 2)).1 (kk (g.U u'.2 ∘ low d') 0) := by
    rw [xiCopy_sh hP hd z2, xiCopy_sh hP hd' z2, d0, d0', h1]
  have r2 : (xiCopy f u (d 2)).1 (kk (g.U u.2 ∘ low e) 0) =
      (xiCopy f u' (d' 2)).1 (kk (g.U u'.2 ∘ low e') 0) := by
    rw [← e2, ← e2', xiCopy_sh hP he z2, xiCopy_sh hP he' z2, e0, e0', h2]
  have := (low_inj hd he (congrFun ((xi_ctrl hS hc).2.1 _ _ _ _ r1 r2).1 0)).1
  exact hne (d0.symm.trans (this.trans e0))

noncomputable def xiHorizontal [Finite W] [Finite I] [Nonempty I]
    (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem f) (hP : Partite D) : Horizontal D where
  H := XiH f
  N := I × g.N
  pos := xiPos
  U := xiU typ f
  finH := by
    have := g.finH
    infer_instance
  finN := by
    have := g.finN
    infer_instance
  nonN := by
    have := g.nonN
    infer_instance
  pos_U u _ hd j := xiPos_U ht hd u j
  inj u := by
    rintro _ ⟨d, hd, j, rfl⟩ _ ⟨d', hd', j', rfl⟩ h
    have hj : j = j' := by rw [← xiPos_U (f := f) ht hd u j, h, xiPos_U ht hd']
    subst hj
    by_cases hj : j = 2
    · subst hj
      rw [xiU_two ht hd, xiU_two ht hd'] at h
      exact xiCopy_inj hS hP (Sum.inr.inj h)
    · rw [xiU_ne ht hd hj, xiU_ne ht hd' hj] at h
      exact Sum.inl.inj (congrArg Prod.snd (hS.inj _ (congrArg Prod.fst (Sum.inl.inj h))))

theorem xi_prop [Finite W] [Finite I] [Nonempty I] (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)
    (hS : XiSystem f) (hP : Partite D) (hD : Good D) (hne : D.Nonempty) (hG : Strong (Low D) g.U)
    (hE : ∀ s ∈ cells (Low D) g.U, ∀ s' ∈ cells (Low D) g.U, s 1 = s' 1 → s 3 = s' 3 → s = s') :
    XiProperties (xiHorizontal ht hS hP) (xiE f) where
  cells_sub := by
    rintro _ ⟨u, d, hd, rfl⟩
    exact ⟨_, _, low_cell u.2 hd, xiU_comp ht hP hd u⟩
  pos_E := by
    rintro _ ⟨e, p, _, rfl⟩ j
    exact xiPos_quad e p j
  good := xi_good hS hP hD hE
  x1 := xi_x1 ht hS hP hD hG hne
  x2 := xi_x2 ht hS hP
  x3 _ _ hu := xi_x3 ht hS hP hne hu
  x5 u u' hu y hy y' hy' w hw w' hw' h1 h2 t1 t2 hyw := by
    have z2 : (0 : Fin 4) ≠ 2 := by decide
    obtain ⟨a, ha, rfl⟩ := xi_type ht hy t1
    obtain ⟨a', ha', rfl⟩ := xi_type ht hy' ((congrArg xiPos h1).symm.trans t1)
    obtain ⟨b, hb, rfl⟩ := xi_type ht hw t2
    obtain ⟨b', hb', rfl⟩ := xi_type ht hw' ((congrArg xiPos h2).symm.trans t2)
    exact xi_x5 ht hS hP hu ha ha' hb hb'
      (congrArg Prod.fst (Sum.inl.inj ((xiU_ne ht ha z2 u).symm.trans (h1.trans (xiU_ne ht ha' z2 u')))))
      (congrArg Prod.fst (Sum.inl.inj ((xiU_ne ht hb z2 u).symm.trans (h2.trans (xiU_ne ht hb' z2 u')))))
      hyw

theorem xi_arrow (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hP : Partite D) {r r' : ℕ} (hr : 0 < r)
    (φ : ((Fin 4 → g.H) → Fin r) ≃ Fin r') (hF : Arrow r' (xiCells g) f)
    (hA : Arrow r (Low D) g.U) : Arrow r D (xiU typ f) := by
  classical
  intro χ
  obtain ⟨i, k, hk⟩ := hF (fun e => φ (fun p =>
    if he : e ∈ cells (xiCells g) f then χ (xiQuad ⟨e, he⟩ p) else ⟨0, hr⟩))
  obtain ⟨q, c, hc⟩ := hA (φ.symm k)
  refine ⟨(i, q), c, fun d hd => ?_⟩
  have h := congrFun (φ.eq_symm_apply.2 (hk (xiC g q (d 2)) ⟨q, d 2, rfl⟩)) (g.U q ∘ low d)
  rw [← hc (low d) ⟨d, hd, rfl⟩, ← h, xiU_comp ht hP hd]
  exact (dite_eq_left (t := fun he : f i ∘ xiC g q (d 2) ∈ cells (xiCells g) f =>
    χ (xiQuad ⟨_, he⟩ (g.U q ∘ low d))) (xiCopy f (i, q) (d 2)).2).symm

end XiHorizontal

theorem lemma_xi (hO : LemmaOmega) (hR : LemmaRamsey) : LemmaXi := by
  intro V _ D hne hP hD r hr
  obtain ⟨typ, ht⟩ := cpl_pos hP
  obtain ⟨g, hA, hG, -, ho, hE⟩ := cpl_hj (Low D) (low_partite hP) r hr
  obtain ⟨ord, ho⟩ := ho (fun v => (Finite.equivFin V v.1).val)
  have hE : ∀ s ∈ cells (Low D) g.U, ∀ s' ∈ cells (Low D) g.U, s 1 = s' 1 → s 3 = s' 3 →
      s = s' := by
    intro s hs s' hs' h1 h3
    refine hE (fun j => j = 1 ∨ j = 3) ?_ s hs s' hs' ?_
    · rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩ h
      have e1 := h 1 (Or.inl rfl)
      have e3 := h 3 (Or.inr rfl)
      rw [hD.g3 d hd d' hd' (congrArg Prod.fst e1) (congrArg Prod.snd e1) (congrArg Prod.fst e3)]
    · rintro j (rfl | rfl)
      · exact h1
      · exact h3
  have := g.finH
  have := g.finN
  let κ : XiZ g → (WithBot (ℕ ×ₗ ℕ) ×ₗ WithBot ((ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiK g)))) ×ₗ
      Fin (Nat.card (XiZ g)) := fun z => toLex (keyZ typ ord z, Finite.equivFin _ z)
  have hκ : Injective κ := fun z z' h =>
    (Finite.equivFin _).injective (congrArg (fun t => (ofLex t).2) h)
  let oJ : LinearOrder (XiK g) := LinearOrder.lift' (keyK (g := g) ord) (keyK_inj ord)
  let oZ : LinearOrder (XiZ g) := LinearOrder.lift' κ hκ
  have hr' : 0 < Nat.card ((Fin 4 → g.H) → Fin r) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact Nat.card_pos
  obtain ⟨N, hN⟩ := hR (Nat.card (XiK g)) (Nat.card (XiZ g)) _ hr'
  obtain ⟨q⟩ := g.nonN
  obtain ⟨d, hd⟩ := id hne
  obtain ⟨W, I, f, tag, hW, hI, hI', het, hF, hFu, hL, hK⟩ :=
    @hO _ _ _ _ oJ oZ (xiCells g) ⟨_, q, d 2, rfl⟩ (by
      rintro _ ⟨q, y, rfl⟩ j j' h
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (xi_mono ht ho hP hD q y h))) _ hr' N hN
  have hS : XiSystem f := ⟨fun i z z' h => (het i).injective (congrArg tag h), hFu, hL,
    hK _ (xiG_adm _) (xi_control hP hD hG)⟩
  exact ⟨xiHorizontal ht hS hP, xi_arrow ht hP hr (Finite.equivFin _) hF hA, xiE f,
    xi_prop ht hS hP hD hne hG hE⟩

section Cleaning

structure CleaningProperties {V : Type} {D : Set (Fin 4 → V)} (h : Horizontal D) : Prop where
  h1 : ∀ s ∈ cells D h.U, ∀ s' ∈ cells D h.U, s 0 = s' 0 → s 2 = s' 2 → s = s'
  h1' : ∀ s ∈ cells D h.U, ∀ s' ∈ cells D h.U, s 1 = s' 1 → s 2 = s' 2 → s 3 = s' 3 → s = s'
  h2 : ∀ a ∈ cells D h.U, ∀ b ∈ cells D h.U, ∀ c ∈ cells D h.U, ∀ d ∈ cells D h.U,
    a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 → a 0 = c 0 ∨ a 2 = b 2
  h3 : Neighbors D h.U (cells D h.U)
  h4 : Clean D h.U
  h5 : ∀ v₁ v₂ v₃, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → h.pos v₁ = h.pos v₂ → h.pos v₂ = h.pos v₃ →
    ∀ u₁ u₂ u₃, v₂ ∈ h.U u₁ '' supp D → v₃ ∈ h.U u₁ '' supp D → v₁ ∈ h.U u₂ '' supp D →
      v₃ ∈ h.U u₂ '' supp D → v₁ ∈ h.U u₃ '' supp D → v₂ ∈ h.U u₃ '' supp D → u₁ = u₂ ∧ u₂ = u₃

def LemmaCleaning : Prop := ∀ (V : Type) [Finite V] (D : Set (Fin 4 → V)), D.Nonempty →
  Partite D → Good D → ∀ r, 0 < r → ∃ h : Horizontal D, Arrow r D h.U ∧ CleaningProperties h

theorem four_cases : ∀ i j : Fin 4, i ≠ 2 → j ≠ 2 → i ≠ j →
    i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by decide

theorem four_det {V : Type} {s t : Fin 4 → V} (h1 : s 0 = t 0 → s 2 = t 2 → s = t)
    (h3 : s 1 = t 1 → s 2 = t 2 → s 3 = t 3 → s = t) {i j : Fin 4} (hi : i ≠ 2) (hj : j ≠ 2)
    (hij : i ≠ j) (ei : s i = t i) (ej : s j = t j) (e2 : s 2 = t 2) : s = t := by
  rcases four_cases i j hi hj hij with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1 ei e2
  · exact h1 ej e2
  · exact h3 ei e2 ej
  · exact h3 ej e2 ei

theorem good_det {V : Type} {E : Set (Fin 4 → V)} (hE : Good E) {s t : Fin 4 → V} (hs : s ∈ E)
    (ht : t ∈ E) {i j : Fin 4} (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j) (ei : s i = t i)
    (ej : s j = t j) (e2 : s 2 = t 2) : s = t :=
  four_det (hE.g1 s hs t ht) (hE.g3 s hs t ht) hi hj hij ei ej e2

variable {V : Type} {D : Set (Fin 4 → V)} {v : Horizontal D}

structure CleaningInv (v : Horizontal D) (Q : Picture v.U) (T : Set (Fin 4 → v.H)) : Prop where
  r1 : ∀ s ∈ cells D Q.f, ∀ s' ∈ cells D Q.f, s 0 = s' 0 → s 2 = s' 2 → s = s'
  r1' : ∀ s ∈ cells D Q.f, ∀ s' ∈ cells D Q.f, s 1 = s' 1 → s 2 = s' 2 → s 3 = s' 3 → s = s'
  r2 : ∀ a ∈ cells D Q.f, ∀ b ∈ cells D Q.f, ∀ c ∈ cells D Q.f, ∀ d ∈ cells D Q.f,
    a 0 = b 0 → c 0 = d 0 → a 2 = c 2 → b 2 = d 2 → a 0 = c 0 ∨ a 2 = b 2
  r3 : Clean D Q.f
  r4 : ∀ t ∈ T, ∀ i j, i ≠ 2 → j ≠ 2 → i ≠ j → ∀ a ∈ cells D Q.f, ∀ b ∈ cells D Q.f,
    ∀ c ∈ cells D Q.f, a i = b i → a j = c j → b 2 = c 2 → Q.lam (a i) = t i →
      Q.lam (a j) = t j → Q.lam (b 2) = t 2 →
        ∃ s ∈ cells D Q.f, s i = a i ∧ s j = a j ∧ s 2 = b 2
  r5 : ∀ v₁ v₂ v₃, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → v.pos (Q.lam v₁) = v.pos (Q.lam v₂) →
    v.pos (Q.lam v₂) = v.pos (Q.lam v₃) → ∀ i₁ i₂ i₃, v₂ ∈ Q.f i₁ '' supp D →
      v₃ ∈ Q.f i₁ '' supp D → v₁ ∈ Q.f i₂ '' supp D → v₃ ∈ Q.f i₂ '' supp D →
        v₁ ∈ Q.f i₃ '' supp D → v₂ ∈ Q.f i₃ '' supp D → i₁ = i₂ ∧ i₂ = i₃

theorem cleaning_zero [Finite V] [Finite v.N] (hb : Good D) (hne : D.Nonempty) :
    CleaningInv v (Picture.pictureZero v.U) (cells D v.U) where
  r1 := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ e0 e2
    obtain rfl : i = i' := congrArg Prod.fst e0
    rw [hb.g1 a ha b hb' (congrArg Prod.snd e0) (congrArg Prod.snd e2)]
  r1' := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ e1 e2 e3
    obtain rfl : i = i' := congrArg Prod.fst e1
    rw [hb.g3 a ha b hb' (congrArg Prod.snd e1) (congrArg Prod.snd e2) (congrArg Prod.snd e3)]
  r2 := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ _ ⟨j, c, hc, rfl⟩ _ ⟨j', d, hd, rfl⟩ e0 e0' e2 e2'
    obtain rfl : i = i' := congrArg Prod.fst e0
    obtain rfl : i = j := congrArg Prod.fst e2
    obtain rfl : i = j' := congrArg Prod.fst e0'
    exact (hb.g2 a ha b hb' c hc d hd (congrArg Prod.snd e0) (congrArg Prod.snd e0')
      (congrArg Prod.snd e2) (congrArg Prod.snd e2')).imp
      (congrArg (Prod.mk i)) (congrArg (Prod.mk i))
  r3 := Picture.clean_zero hne
  r4 := by
    rintro t - k l hk hl hkl _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ _ ⟨j, c, hc, rfl⟩ e0 e1 e2 - - -
    obtain rfl : i = i' := congrArg Prod.fst e0
    obtain rfl : i = j := congrArg Prod.fst e1
    obtain ⟨s, hs, h1, h2, h3⟩ := hb.g4 k l hk hl hkl a ha b hb' c hc (congrArg Prod.snd e0)
      (congrArg Prod.snd e1) (congrArg Prod.snd e2)
    exact ⟨_, ⟨i, s, hs, rfl⟩, congrArg (Prod.mk i) h1, congrArg (Prod.mk i) h2,
      congrArg (Prod.mk i) h3⟩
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

variable {E : Set (Fin 4 → v.H)} {Q : Picture v.U} {T : Set (Fin 4 → v.H)} {τ : Fin 4 → v.H}

theorem cleaning_up (hv : XiProperties v E) {i : Q.I} {s s' : Fin 4 → Q.V} (j k : Fin 4)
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

theorem cleaning_neighbors (hv : XiProperties v E) (hI : CleaningInv v Q T) :
    Neighbors D Q.f (cells D Q.f) := by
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

theorem cleaning_final (hv : XiProperties v E) (hI : CleaningInv v Q T) :
    CleaningProperties (cleaningHorizontal Q) :=
  ⟨hI.r1, hI.r1', hI.r2, cleaning_neighbors hv hI, hI.r3, hI.r5⟩

section Level

variable (hv : XiProperties v E) (hτ : τ ∈ cells D v.U)

include hv hτ

theorem cleaning_tau_pos (j : Fin 4) : v.pos (τ j) = j := hv.pos_E _ (hv.cells_sub hτ) j

theorem cleaning_tau_inj : Injective τ := fun i j e =>
  (cleaning_tau_pos hv hτ i).symm.trans ((congrArg v.pos e).trans (cleaning_tau_pos hv hτ j))

theorem cleaning_mem_D {s : Fin 4 → Q.V} (hs : s ∈ cells D Q.f) (h0 : Q.lam (s 0) = τ 0)
    (h2 : Q.lam (s 2) = τ 2) : s ∈ Q.D D τ :=
  ⟨hs, hv.good.g1 _ (hv.cells_sub (Q.lam_cells hs)) _ (hv.cells_sub hτ) h0 h2⟩

theorem cleaning_mem_det {s : Fin 4 → Q.V} (hs : s ∈ cells D Q.f) {i j : Fin 4} (hi : i ≠ 2)
    (hj : j ≠ 2) (hij : i ≠ j) (h0 : Q.lam (s i) = τ i) (h1 : Q.lam (s j) = τ j)
    (h2 : Q.lam (s 2) = τ 2) : s ∈ Q.D D τ :=
  ⟨hs, good_det hv.good (hv.cells_sub (Q.lam_cells hs)) (hv.cells_sub hτ) hi hj hij h0 h1 h2⟩

theorem cleaning_good (hI : CleaningInv v Q T) (hT : τ ∈ T) : Good (Q.D D τ) where
  g1 a ha b hb := hI.r1 a ha.1 b hb.1
  g2 a ha b hb c hc d hd := hI.r2 a ha.1 b hb.1 c hc.1 d hd.1
  g3 a ha b hb := hI.r1' a ha.1 b hb.1
  g4 i j hi hj hij a ha b hb c hc e0 e1 e2 := by
    have l0 := congrFun ha.2 i
    have l1 := congrFun ha.2 j
    have l2 := congrFun hb.2 2
    obtain ⟨s, hs, s0, s1, s2⟩ := hI.r4 τ hT i j hi hj hij a ha.1 b hb.1 c hc.1 e0 e1 e2 l0 l1 l2
    exact ⟨s, cleaning_mem_det hv hτ hs hi hj hij (by rw [s0]; exact l0) (by rw [s1]; exact l1)
      (by rw [s2]; exact l2), s0, s1, s2⟩

variable {h : Horizontal (Q.D D τ)}

theorem cleaning_level {u u' : h.N} (hu : u ≠ u') {s : Fin 4 → Q.V} (hs : s ∈ cells D Q.f) {j : Fin 4}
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

theorem cleaning_boundary {a : Fin 4 → Q.V} (ha : a ∈ cells D Q.f) {u u₁ u₂ : h.N} (h1 : u ≠ u₁)
    (h2 : u ≠ u₂) {p q : Q.V} (e0 : Q.phi h u (a 0) = Q.phi h u₁ p)
    (e2 : Q.phi h u (a 2) = Q.phi h u₂ q) :
    a ∈ Q.D D τ ∧ h.U u (a 0) = h.U u₁ p ∧ h.U u (a 2) = h.U u₂ q ∧ p ∈ supp (Q.D D τ) ∧
      q ∈ supp (Q.D D τ) := by
  obtain ⟨-, p1, p2, p3, -⟩ := cleaning_level hv hτ h1 ha e0
  obtain ⟨-, q1, q2, q3, -⟩ := cleaning_level hv hτ h2 ha e2
  exact ⟨cleaning_mem_D hv hτ ha p2 q2, p3, q3, p1, q1⟩

end Level

variable {h : Horizontal (Q.D D τ)} {E' : Set (Fin 4 → h.H)}

theorem cleaning_x1 (hh : XiProperties h E') {a : Fin 4 → Q.V} (ha : a ∈ Q.D D τ) {u u' : h.N} {p q : Q.V}
    (hp : p ∈ supp (Q.D D τ)) (hq : q ∈ supp (Q.D D τ)) {i j : Fin 4}
    (ep : h.U u p = h.U u' (a i)) (eq : h.U u q = h.U u' (a j)) :
    ∃ d ∈ Q.D D τ, d i = p ∧ d j = q := by
  obtain ⟨d, hd, H⟩ := hh.x1 _ (hh.cells_sub (mem_cells h.U ha u')) u
  have aux : ∀ w ∈ supp (Q.D D τ), ∀ k, h.U u w = h.U u' (a k) → d k = w := by
    intro w hw k e
    obtain ⟨l, hl⟩ := H w hw ⟨k, e.symm⟩
    have : l = k := by rw [← h.pos_U u d hd l, hl, e, h.pos_U u' a ha k]
    rw [← this, hl]
  exact ⟨d, hd, aux p hp i ep, aux q hq j eq⟩

theorem cleaning_x3 (hh : XiProperties h E') {u u' : h.N} (hu : u ≠ u') : ∃ y, ∀ p ∈ supp (Q.D D τ),
    ∀ q ∈ supp (Q.D D τ), h.U u p = h.U u' q → ∀ j, h.pos (h.U u p) = j →
      ∃ d ∈ Q.D D τ, d 2 = y ∧ d j = p := by
  obtain ⟨y, H⟩ := hh.x3 u u' hu
  refine ⟨y, fun p hp q hq e j hj => ?_⟩
  obtain ⟨d, hd, d2, k, rfl⟩ := H p hp q hq e
  rw [h.pos_U u d hd] at hj
  exact ⟨d, hd, d2, by rw [hj]⟩

section Step

variable (hv : XiProperties v E) (hτ : τ ∈ cells D v.U) (hh : XiProperties h E') (hI : CleaningInv v Q T)
  (hT : τ ∈ T)

include hv hτ hh hI hT

theorem cleaning_down_ne {u u' : h.N} (hu : u ≠ u') {a : Fin 4 → Q.V} (ha : a ∈ cells D Q.f)
    {i j : Fin 4} (hij : i ≠ j) {p q : Q.V} (ep : Q.phi h u p = Q.phi h u' (a i))
    (eq : Q.phi h u q = Q.phi h u' (a j)) : ∃ b ∈ cells D Q.f, b i = p ∧ b j = q := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := cleaning_level hv hτ hu.symm ha ep.symm
  obtain ⟨q1, q2, q3, q4, q5⟩ := cleaning_level hv hτ hu.symm ha eq.symm
  have key : ∀ b ∈ Q.D D τ, b i = a i → b j = a j → ∃ c ∈ cells D Q.f, c i = p ∧ c j = q := by
    intro b hb e1 e2
    obtain ⟨d, hd, h1⟩ := cleaning_x1 hh hb p2 q2 (u := u) (u' := u') (i := i) (j := j)
      (by rw [e1, p4]) (by rw [e2, q4])
    exact ⟨d, hd.1, h1⟩
  obtain ⟨y, H⟩ := cleaning_x3 hh hu.symm
  obtain ⟨d, hd, d2, di⟩ := H _ p1 _ p2 p4 i p5
  obtain ⟨e, he, e2, ej⟩ := H _ q1 _ q2 q4 j q5
  by_cases hi : i = 2
  · subst hi
    exact key e he (e2.trans (d2.symm.trans di)) ej
  by_cases hj : j = 2
  · subst hj
    exact key d hd di (d2.trans (e2.symm.trans ej))
  obtain ⟨s, hs, s0, s1, s2⟩ := hI.r4 τ hT i j hi hj hij a ha d hd.1 e he.1 di.symm ej.symm
    (d2.trans e2.symm) p3 q3 (congrFun hd.2 2)
  exact key s (cleaning_mem_det hv hτ hs hi hj hij (by rw [s0]; exact p3) (by rw [s1]; exact q3)
    (by rw [s2]; exact congrFun hd.2 2)) s0 s1

theorem cleaning_down {s : Fin 4 → (Q.step h).V} (hs : s ∈ cells D (Q.step h).f) {u : h.N} {i j : Fin 4}
    (hij : i ≠ j) {p q : Q.V} (ep : Q.phi h u p = s i) (eq : Q.phi h u q = s j) :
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
    rw [Q.phi_D h hA, Q.phi_D h hB, hh.good.g1 _ (hh.cells_sub (mem_cells h.U hA u)) _
      (hh.cells_sub (mem_cells h.U hB u')) f0 f2]

omit hT in
theorem cleaning_r1' : ∀ s ∈ cells D (Q.step h).f, ∀ s' ∈ cells D (Q.step h).f, s 1 = s' 1 →
    s 2 = s' 2 → s 3 = s' 3 → s = s' := by
  intro s hs s' hs' e1 e2 e3
  obtain ⟨u, a, ha, rfl⟩ := (Q.cells_step h).1 hs
  obtain ⟨u', b, hb, rfl⟩ := (Q.cells_step h).1 hs'
  change Q.phi h u (a 1) = Q.phi h u' (b 1) at e1
  change Q.phi h u (a 2) = Q.phi h u' (b 2) at e2
  change Q.phi h u (a 3) = Q.phi h u' (b 3) at e3
  by_cases hu : u = u'
  · subst hu
    rw [hI.r1' a ha b hb (Q.phi_inj h u e1) (Q.phi_inj h u e2) (Q.phi_inj h u e3)]
  · obtain ⟨-, -, a1, f1, -⟩ := cleaning_level hv hτ hu ha e1
    obtain ⟨-, -, a2, f2, -⟩ := cleaning_level hv hτ hu ha e2
    obtain ⟨-, -, a3, f3, -⟩ := cleaning_level hv hτ hu ha e3
    obtain ⟨-, -, b1, -, -⟩ := cleaning_level hv hτ (Ne.symm hu) hb e1.symm
    obtain ⟨-, -, b2, -, -⟩ := cleaning_level hv hτ (Ne.symm hu) hb e2.symm
    obtain ⟨-, -, b3, -, -⟩ := cleaning_level hv hτ (Ne.symm hu) hb e3.symm
    have n1 : (1 : Fin 4) ≠ 2 := by decide
    have n3 : (3 : Fin 4) ≠ 2 := by decide
    have n13 : (1 : Fin 4) ≠ 3 := by decide
    have hA := cleaning_mem_det hv hτ ha n1 n3 n13 a1 a3 a2
    have hB := cleaning_mem_det hv hτ hb n1 n3 n13 b1 b3 b2
    rw [Q.phi_D h hA, Q.phi_D h hB, hh.good.g3 _ (hh.cells_sub (mem_cells h.U hA u)) _
      (hh.cells_sub (mem_cells h.U hB u')) f1 f2 f3]

theorem cleaning_inside {a b c d : Fin 4 → (Q.step h).V} (ha : a ∈ cells D (Q.step h).f)
    (hb : b ∈ cells D (Q.step h).f) (hc : c ∈ cells D (Q.step h).f) (hd : d ∈ cells D (Q.step h).f)
    (e0 : a 0 = b 0) (e0' : c 0 = d 0) (e2 : a 2 = c 2) (e2' : b 2 = d 2) (u : h.N)
    {x x' y y' : Q.V} (hx : Q.phi h u x = a 0) (hx' : Q.phi h u x' = c 0) (hy : Q.phi h u y = a 2)
    (hy' : Q.phi h u y' = b 2) : a 0 = c 0 ∨ a 2 = b 2 := by
  have l : (0 : Fin 4) ≠ 2 := by decide
  obtain ⟨a', ha', a0, a2⟩ := cleaning_down hv hτ hh hI hT ha l hx hy
  obtain ⟨b', hb', b0, b2⟩ := cleaning_down hv hτ hh hI hT hb l (hx.trans e0) hy'
  obtain ⟨c', hc', c0, c2⟩ := cleaning_down hv hτ hh hI hT hc l hx' (hy.trans e2)
  obtain ⟨d', hd', d0, d2⟩ := cleaning_down hv hτ hh hI hT hd l (hx'.trans e0') (hy'.trans e2')
  rcases hI.r2 a' ha' b' hb' c' hc' d' hd' (a0.trans b0.symm) (c0.trans d0.symm)
    (a2.trans c2.symm) (b2.trans d2.symm) with e | e
  · left; rw [← hx, ← hx', ← a0, ← c0, e]
  · right; rw [← hy, ← hy', ← a2, ← b2, e]

omit hI hT in
theorem cleaning_three0 {b d : Fin 4 → Q.V} (hb : b ∈ cells D Q.f) (hd : d ∈ cells D Q.f) {w w' u : h.N}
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
theorem cleaning_three2 {b d : Fin 4 → Q.V} (hb : b ∈ cells D Q.f) (hd : d ∈ cells D Q.f) {w w' u : h.N}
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
theorem cleaning_five {a b c d : Fin 4 → Q.V} (ha : a ∈ cells D Q.f) (hb : b ∈ cells D Q.f)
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
theorem cleaning_four {a b c d : Fin 4 → Q.V} (ha : a ∈ cells D Q.f) (hb : b ∈ cells D Q.f)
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
  exact (hh.good.g2 _ (hh.cells_sub (mem_cells h.U hA ua)) _ (hh.cells_sub (mem_cells h.U hB ub)) _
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
      obtain ⟨y, H⟩ := cleaning_x3 hh hac
      obtain ⟨p, _, p2, p2'⟩ := H _ a1 _ c1 a4 2 a5
      obtain ⟨q, _, q2, q2'⟩ := H _ b1 _ d1 b4 2 b5
      exact Or.inr (congrArg (Q.phi h ua) (p2'.symm.trans (p2.trans (q2.symm.trans q2'))))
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

theorem cleaning_r4 (hTs : T ⊆ cells D v.U) : ∀ t ∈ T \ {τ}, ∀ i j, i ≠ 2 → j ≠ 2 → i ≠ j →
    ∀ a ∈ cells D (Q.step h).f, ∀ b ∈ cells D (Q.step h).f,
    ∀ c ∈ cells D (Q.step h).f, a i = b i → a j = c j → b 2 = c 2 → (Q.step h).lam (a i) = t i →
      (Q.step h).lam (a j) = t j → (Q.step h).lam (b 2) = t 2 →
        ∃ s ∈ cells D (Q.step h).f, s i = a i ∧ s j = a j ∧ s 2 = b 2 := by
  rintro t ⟨ht, hne⟩ i j hi hj hij a ha b hb c hc e0 e1 e2 l0 l1 l2
  have key : ∀ (u : h.N) (x w y : Q.V), Q.phi h u x = a i → Q.phi h u w = a j → Q.phi h u y = b 2 →
      ∃ s ∈ cells D (Q.step h).f, s i = a i ∧ s j = a j ∧ s 2 = b 2 := by
    intro u x w y hx hw hy
    obtain ⟨a', ha', a0, a1⟩ := cleaning_down hv hτ hh hI hT ha hij hx hw
    obtain ⟨b', hb', b0, b2⟩ := cleaning_down hv hτ hh hI hT hb hi (hx.trans e0) hy
    obtain ⟨c', hc', c1, c2⟩ := cleaning_down hv hτ hh hI hT hc hj (hw.trans e1) (hy.trans e2)
    have lev : ∀ (p : Q.V) (z : (Q.step h).V), Q.phi h u p = z → Q.lam p = (Q.step h).lam z :=
      fun p z e => by rw [← e]; exact (Q.lam_phi h u p).symm
    obtain ⟨s, hs, s0, s1, s2⟩ := hI.r4 t ht i j hi hj hij a' ha' b' hb' c' hc' (a0.trans b0.symm)
      (a1.trans c1.symm) (b2.trans c2.symm) (by rw [a0]; exact (lev _ _ hx).trans l0)
      (by rw [a1]; exact (lev _ _ hw).trans l1) (by rw [b2]; exact (lev _ _ hy).trans l2)
    exact ⟨Q.phi h u ∘ s, (Q.cells_step h).2 ⟨u, s, hs, rfl⟩,
      (congrArg (Q.phi h u) (s0.trans a0)).trans hx, (congrArg (Q.phi h u) (s1.trans a1)).trans hw,
      (congrArg (Q.phi h u) (s2.trans b2)).trans hy⟩
  obtain ⟨ua, a, ma, rfl⟩ := (Q.cells_step h).1 ha
  obtain ⟨ub, b, mb, rfl⟩ := (Q.cells_step h).1 hb
  obtain ⟨uc, c, mc, rfl⟩ := (Q.cells_step h).1 hc
  change Q.phi h ua (a i) = Q.phi h ub (b i) at e0
  change Q.phi h ua (a j) = Q.phi h uc (c j) at e1
  change Q.phi h ub (b 2) = Q.phi h uc (c 2) at e2
  by_cases hab : ua = ub
  · subst hab; exact key ua (a i) (a j) (b 2) rfl rfl rfl
  by_cases hac : ua = uc
  · subst hac; exact key ua (a i) (a j) (c 2) rfl rfl e2.symm
  by_cases hbc : ub = uc
  · subst hbc; exact key ub (b i) (c j) (b 2) e0.symm e1.symm rfl
  · exact absurd (good_det hv.good (hv.cells_sub (hTs ht)) (hv.cells_sub hτ) hi hj hij
      (l0.symm.trans ((Q.lam_phi h ua (a i)).trans (cleaning_level hv hτ hab ma e0).2.2.1))
      (l1.symm.trans ((Q.lam_phi h ua (a j)).trans (cleaning_level hv hτ hac ma e1).2.2.1))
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

theorem cleaning_step (hTs : T ⊆ cells D v.U) : CleaningInv v (Q.step h) (T \ {τ}) where
  r1 := cleaning_r1 hv hτ hh hI
  r1' := cleaning_r1' hv hτ hh hI
  r2 := cleaning_r2 hv hτ hh hI hT
  r3 := Q.clean_step h (fun s hs => hv.x1 s (hv.cells_sub hs)) hτ hI.r3
  r4 := cleaning_r4 hv hτ hh hI hT hTs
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
      (Q.D_partite (cleaning_tau_inj hv (hT hτ))) (cleaning_good hv (hT hτ) hI hτ) r hr
    exact ⟨h, hF', cleaning_step hv (hT hτ) hh hI hτ hT⟩)
  exact ⟨cleaningHorizontal Q, hQ, cleaning_final hv hI⟩

end Cleaning

section FinalStatements

abbrev Pt (n : ℕ) (P : Type) : Type := (Fin n ⊕ Fin n) ⊕ P

def quad {n : ℕ} {P : Type} (ν μ : Fin n → Fin n → Pt n P) (i j : Fin n) : Fin 4 → Pt n P :=
  ![Sum.inl (Sum.inl i), ν i j, Sum.inl (Sum.inr j), μ i j]

def Quads {n : ℕ} {P : Type} (ν μ : Fin n → Fin n → Pt n P) : Set (Fin 4 → Pt n P) :=
  {c | ∃ i j, i ≠ j ∧ c = quad ν μ i j}

structure Template {n : ℕ} {P : Type} (ν μ : Fin n → Fin n → Pt n P) : Prop where
  key : ∃ κ : Pt n P → ℕ, Injective κ ∧ ∀ c ∈ Quads ν μ, StrictMono (κ ∘ c)
  t02 : ∀ c ∈ Quads ν μ, ∀ c' ∈ Quads ν μ, c 0 ∈ range c' → c 2 ∈ range c' → c = c'
  t123 : ∀ c ∈ Quads ν μ, ∀ c' ∈ Quads ν μ, c 1 ∈ range c' → c 2 ∈ range c' → c 3 ∈ range c' → c = c'
  full : ∀ z, z ∈ supp (Quads ν μ)
  star : ∀ c ∈ Quads ν μ, ∀ p x y z : Fin n ⊕ Fin n, (Crown n).Adj p x → (Crown n).Adj p y →
    (Crown n).Adj p z → x ≠ y → x ≠ z → y ≠ z → Sum.inl x ∈ range c → Sum.inl y ∈ range c →
    Sum.inl z ∈ range c → False

structure Vertical {n : ℕ} {P : Type} (ν μ : Fin n → Fin n → Pt n P) (r : ℕ) (Λ M : Type)
    (m : M → Pt n P → Λ) : Prop where
  inj : ∀ a, Injective (m a)
  arrow : Arrow r (Quads ν μ) m
  strong : Strong (Quads ν μ) m
  ends : ∀ t ∈ cells (Quads ν μ) m, ∀ t' ∈ cells (Quads ν μ) m,
    t 0 ∈ range t' → t 2 ∈ range t' → t = t'
  ends' : ∀ t ∈ cells (Quads ν μ) m, ∀ t' ∈ cells (Quads ν μ) m,
    t 1 ∈ range t' → t 2 ∈ range t' → t 3 ∈ range t' → t = t'

def GraphOf (n : ℕ) {P I V : Type} (f : I → Pt n P → V) (v w : V) : Prop :=
  ∃ i p q, (Crown n).Adj p q ∧ f i (Sum.inl p) = v ∧ f i (Sum.inl q) = w

structure FinalProperties {n : ℕ} {P : Type} (ν μ : Fin n → Fin n → Pt n P) (r : ℕ) {I V : Type}
    (f : I → Pt n P → V) : Prop where
  inj : ∀ i, Injective (f i)
  arrow : Arrow r (Quads ν μ) f
  together : ∀ i p q, GraphOf n f (f i p) (f i q) →
    ∃ p' q', p = Sum.inl p' ∧ q = Sum.inl q' ∧ (Crown n).Adj p' q'
  ends : ∀ s ∈ cells (Quads ν μ) f, ∀ s' ∈ cells (Quads ν μ) f,
    ((s 0 = s' 0 ∧ s 2 = s' 2) ∨ (s 0 = s' 2 ∧ s 2 = s' 0)) → s = s'
  clean : Clean (Quads ν μ) f
  cube : ∀ a b : Fin 4 → V, Injective a → Injective b → (∀ i j, a i ≠ b j) →
    (∀ i j, i ≠ j → GraphOf n f (a i) (b j)) →
    ∃ i, (∀ k, a k ∈ range (f i)) ∧ ∀ k, b k ∈ range (f i)

end FinalStatements

section Abstract

def Even4 (j : Fin 4) : Prop := j = 0 ∨ j = 2

structure FinalCtx {V N : Type} (G J : V → V → Prop) (P : N → Set V) (H : V → Prop)
    (τ : V → Fin 4) : Prop where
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

variable {V N : Type} {G J : V → V → Prop} {P : N → Set V} {H : V → Prop} {τ : V → Fin 4}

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

theorem final_private (K : FinalCtx G J P H τ) {u : N} {v w : V} (hv : ¬ H v) (hP : v ∈ P u)
    (hJ : J v w) : w ∈ P u := by
  obtain ⟨u', x, y⟩ := K.jp hJ
  by_cases e : u = u'
  · subst e; exact y
  · exact absurd (K.two e hP x) hv

theorem final_level (K : FinalCtx G J P H τ) {v b b' : V} (g : G v b) (g' : G v b') (hv : H v)
    (hb : H b) (hb' : H b') : τ b = τ b' := by
  rcases K.k3 g hv hb with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases K.k3 g' hv hb' with ⟨p', q'⟩ | ⟨p', q'⟩
  · exact q.trans q'.symm
  · exact absurd (p.symm.trans p') (by decide)
  · exact absurd (p.symm.trans p') (by decide)
  · exact q.trans q'.symm

theorem final_p3 (K : FinalCtx G J P H τ) {v : V} {B : Set V} (h2 : ∃ b ∈ B, ∃ b' ∈ B, b ≠ b')
    (hG : ∀ b ∈ B, G v b) (hJ : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → J b b') :
    ∃ u, v ∈ P u ∧ ∀ b ∈ B, b ∈ P u := by
  obtain ⟨b, hb, b', hb', hne⟩ := h2
  by_cases hv : H v
  · by_cases hB : ∃ x ∈ B, ¬ H x
    · obtain ⟨x, hx, hn⟩ := hB
      obtain ⟨u, h1, h2⟩ := K.jp (K.gj (hG x hx))
      refine ⟨u, h1, fun y hy => ?_⟩
      by_cases e : x = y
      · subst e; exact h2
      · exact final_private K hn h2 (hJ x hx y hy e)
    · have hB' : ∀ x ∈ B, H x := fun x hx => by_contra fun h => hB ⟨x, hx, h⟩
      exact absurd (final_level K (hG b hb) (hG b' hb') hv (hB' b hb) (hB' b' hb'))
        (K.jh (hJ b hb b' hb' hne) (hB' b hb) (hB' b' hb'))
  · obtain ⟨u, h1, _⟩ := K.jp (K.gj (hG b hb))
    exact ⟨u, h1, fun y hy => final_private K hv h1 (K.gj (hG y hy))⟩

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

theorem final_g (K : FinalCtx G J P H τ) {v w : V} (hJ : J v w) (hv : H v) (hw : H w)
    (ev : Even4 (τ v)) (ew : Even4 (τ w)) : G v w := by
  have hne := K.jh hJ hv hw
  rcases ev with ev | ev <;> rcases ew with ew | ew
  · exact absurd (ev.trans ew.symm) hne
  · exact K.k0 hJ hv hw ev ew
  · exact K.gs (K.k0 (K.js hJ) hw hv ew ev)
  · exact absurd (ev.trans ew.symm) hne

theorem final_k4 (K : FinalCtx G J P H τ) {v w : V} (g : G v w) (hw : H w) (e : ¬ Even4 (τ w)) :
    ¬ H v := by
  intro hv
  rcases K.k3 g hv hw with ⟨-, q⟩ | ⟨-, q⟩
  · exact e (Or.inr q)
  · exact e (Or.inl q)

theorem final_7_2 (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    {u : N} {a a' b b' : V} (ne : a ≠ a') (ne' : b ≠ b') (g1 : G a b) (g2 : G a' b)
    (g3 : G a b') (g4 : G a' b') (ha : ¬ H a) (hP : a ∈ P u) (ha' : a' ∉ P u) :
    H b ∧ H b' ∧ ¬ H a' ∧ τ b ≠ τ b' ∧ ¬ (Even4 (τ b) ∧ Even4 (τ b')) := by
  have hb := final_private K ha hP (K.gj g1)
  have hb' := final_private K ha hP (K.gj g3)
  have hj : J b b' := (p5 ne ne' g1 (K.gs g2) g4 (K.gs g3)).resolve_left
    (fun j => ha' (final_private K ha hP j))
  obtain ⟨u', y, hB⟩ := final_p3 K (v := a') (B := {b, b'})
    ⟨b, Or.inl rfl, b', Or.inr rfl, ne'⟩
    (by rintro x (rfl | rfl); exacts [g2, g4])
    (by
      rintro x (rfl | rfl) x' (rfl | rfl) hx
      · exact absurd rfl hx
      · exact hj
      · exact K.js hj
      · exact absurd rfl hx)
  have hne : u ≠ u' := fun e => ha' (e ▸ y)
  have Hb := K.two hne hb (hB b (Or.inl rfl))
  have Hb' := K.two hne hb' (hB b' (Or.inr rfl))
  have hn : ¬ (Even4 (τ b) ∧ Even4 (τ b')) := fun h =>
    nt (final_g K hj Hb Hb' h.1 h.2) (K.gs g4) (K.gs g2)
  refine ⟨Hb, Hb', ?_, K.jh hj Hb Hb', hn⟩
  by_cases e : Even4 (τ b)
  · exact final_k4 K g4 Hb' (fun e' => hn ⟨e, e'⟩)
  · exact final_k4 K g2 Hb e

theorem final_7_3 (K : FinalCtx G J P H τ)
    (st : ∀ {v x y z : V}, H x → H y → H z → J x y → J x z → J y z → G v x → G v y → G v z → False)
    {u u' : N} (hu : u ≠ u') {v x y z : V} (gx : G v x) (gy : G v y) (gz : G v z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (x1 : x ∈ P u) (y1 : y ∈ P u) (z1 : z ∈ P u)
    (x2 : x ∈ P u') (y2 : y ∈ P u') (z2 : z ∈ P u') : False :=
  st (K.two hu x1 x2) (K.two hu y1 y2) (K.two hu z1 z2) (K.k1 hu xy x1 y1 x2 y2)
    (K.k1 hu xz x1 z1 x2 z2) (K.k1 hu yz y1 z1 y2 z2) gx gy gz

theorem final_caseI (K : FinalCtx G J P H τ)
    (st : ∀ {v x y z : V}, H x → H y → H z → J x y → J x z → J y z → G v x → G v y → G v z → False)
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
  exact (final_7_3 K st e (K.gs (hG x j xj)) (K.gs (hG y j yj)) (K.gs (hG z j zj)) (ha.ne xy)
    (ha.ne xz) (ha.ne yz) (hP x) (hP y) (hP z) (B x xj) (B y yj) (B z zj)).elim

theorem final_levels : ∀ x y z w : Fin 4, ¬ (w = 0 ∨ w = 2) → x ≠ w → y ≠ w → z ≠ w → x ≠ y →
    x ≠ z → y ≠ z → ¬ ((x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2)) → ¬ ((x = 0 ∨ x = 2) ∧ (z = 0 ∨ z = 2)) →
    ¬ ((y = 0 ∨ y = 2) ∧ (z = 0 ∨ z = 2)) → False := by decide

theorem final_caseII (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    (st : ∀ {v x y z : V}, H x → H y → H z → J x y → J x z → J y z → G v x → G v y → G v z → False)
    {a b : Fin 4 → V} (ha : Injective a) (hb : Injective b)
    (hG : ∀ i j, i ≠ j → G (a i) (b j)) {u : N} {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (hi : ¬ H (a i)) (hP : a i ∈ P u)
    (hj : a j ∉ P u) (hl : ¬ Even4 (τ (b l))) : False := by
  obtain ⟨Hbk, Hbl, Haj, tk, -⟩ := final_7_2 K p5 nt (ha.ne ij) (hb.ne kl) (hG i k ik) (hG j k jk)
    (hG i l il) (hG j l jl) hi hP hj
  obtain ⟨u2, xj, -⟩ := K.jp (K.gj (hG j k jk))
  have n12 : u ≠ u2 := fun e => hj (e ▸ xj)
  have Hak : ¬ H (a k) := final_k4 K (hG k l kl) Hbl hl
  obtain ⟨u3, xk, -⟩ := K.jp (K.gj (hG k l kl))
  have B1 : ∀ s, i ≠ s → b s ∈ P u := fun s hs => final_private K hi hP (K.gj (hG i s hs))
  have B2 : ∀ s, j ≠ s → b s ∈ P u2 := fun s hs => final_private K Haj xj (K.gj (hG j s hs))
  have B3 : ∀ s, k ≠ s → b s ∈ P u3 := fun s hs => final_private K Hak xk (K.gj (hG k s hs))
  by_cases e13 : u = u3
  · subst e13
    exact final_7_3 K st n12 (hG j i ij.symm) (hG j k jk) (hG j l jl) (hb.ne ik) (hb.ne il)
      (hb.ne kl) (B3 i ik.symm) (B1 k ik) (B1 l il) (B2 i ij.symm) (B2 k jk) (B2 l jl)
  by_cases e23 : u2 = u3
  · subst e23
    exact final_7_3 K st n12 (hG i j ij) (hG i k ik) (hG i l il) (hb.ne jk) (hb.ne jl)
      (hb.ne kl) (B1 j ij) (B1 k ik) (B1 l il) (B3 j jk.symm) (B2 k jk) (B2 l jl)
  obtain ⟨Hbj, -, -, tj, -⟩ := final_7_2 K p5 nt (ha.ne ik) (hb.ne jl) (hG i j ij) (hG k j jk.symm)
    (hG i l il) (hG k l kl) hi hP (fun h => Hak (K.two e13 h xk))
  obtain ⟨Hbi, -, -, ti, -⟩ := final_7_2 K p5 nt (ha.ne jk) (hb.ne il) (hG j i ij.symm)
    (hG k i ik.symm) (hG j l jl) (hG k l kl) Haj xj (fun h => Hak (K.two e23 h xk))
  by_cases Hl : H (a l)
  · exact n12 (K.h5 Hbi Hbj Hbk (hb.ne ij) (hb.ne ik) (hb.ne jk)
      (final_level K (hG l i il.symm) (hG l j jl.symm) Hl Hbi Hbj)
      (final_level K (hG l j jl.symm) (hG l k kl.symm) Hl Hbj Hbk)
      (B1 j ij) (B1 k ik) (B2 i ij.symm) (B2 k jk) (B3 i ik.symm) (B3 j jk.symm))
  obtain ⟨u4, xl, -⟩ := K.jp (K.gj (hG l i il.symm))
  have B4 : ∀ s, l ≠ s → b s ∈ P u4 := fun s hs => final_private K Hl xl (K.gj (hG l s hs))
  by_cases e14 : u = u4
  · subst e14
    exact final_7_3 K st n12 (hG j i ij.symm) (hG j k jk) (hG j l jl) (hb.ne ik) (hb.ne il)
      (hb.ne kl) (B4 i il.symm) (B1 k ik) (B1 l il) (B2 i ij.symm) (B2 k jk) (B2 l jl)
  by_cases e24 : u2 = u4
  · subst e24
    exact final_7_3 K st n12 (hG i j ij) (hG i k ik) (hG i l il) (hb.ne jk) (hb.ne jl)
      (hb.ne kl) (B1 j ij) (B1 k ik) (B1 l il) (B4 j jl.symm) (B2 k jk) (B2 l jl)
  by_cases e34 : u3 = u4
  · subst e34
    exact final_7_3 K st e13 (hG i j ij) (hG i k ik) (hG i l il) (hb.ne jk) (hb.ne jl)
      (hb.ne kl) (B1 j ij) (B1 k ik) (B1 l il) (B3 j jk.symm) (B4 k kl.symm) (B3 l kl)
  obtain ⟨-, -, -, t1, t1'⟩ := final_7_2 K p5 nt (ha.ne il) (hb.ne jk) (hG i j ij) (hG l j jl.symm)
    (hG i k ik) (hG l k kl.symm) hi hP (fun h => Hl (K.two e14 h xl))
  obtain ⟨-, -, -, t2, t2'⟩ := final_7_2 K p5 nt (ha.ne jl) (hb.ne ik) (hG j i ij.symm)
    (hG l i il.symm) (hG j k jk) (hG l k kl.symm) Haj xj (fun h => Hl (K.two e24 h xl))
  obtain ⟨-, -, -, t3, t3'⟩ := final_7_2 K p5 nt (ha.ne kl) (hb.ne ij) (hG k i ik.symm)
    (hG l i il.symm) (hG k j jk.symm) (hG l j jl.symm) Hak xk (fun h => Hl (K.two e34 h xl))
  exact final_levels _ _ _ _ hl ti tj tk t3 t2 t1 t3' t2' t1'

theorem final_cube0 (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    (st : ∀ {v x y z : V}, H x → H y → H z → J x y → J x z → J y z → G v x → G v y → G v z → False)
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
    have h := (final_7_2 K p5 nt (ha.ne ij) (hb.ne kl) (hG i k ik) (hG j k jk)
      (hG i l il) (hG j l jl) hi hP hj).2.2.2.2
    by_cases e : Even4 (τ (b k))
    · exact final_caseII K p5 nt st ha hb hG ij ik il jk jl kl hi hP hj (fun e' => h ⟨e, e'⟩)
    · exact final_caseII K p5 nt st ha hb hG ij il ik jl jk kl.symm hi hP hj e
  exact ⟨u, hA, final_caseI K st ha hG hA⟩

theorem final_cube (K : FinalCtx G J P H τ)
    (p5 : ∀ {a a' b b' : V}, a ≠ a' → b ≠ b' → G a b → G b a' → G a' b' → G b' a →
      J a a' ∨ J b b')
    (nt : ∀ {x y z : V}, G x y → G y z → G x z → False)
    (st : ∀ {v x y z : V}, H x → H y → H z → J x y → J x z → J y z → G v x → G v y → G v z → False)
    {a b : Fin 4 → V} (ha : Injective a) (hb : Injective b)
    (hG : ∀ i j, i ≠ j → G (a i) (b j)) :
    ∃ u, (∀ k, a k ∈ P u) ∧ ∀ k, b k ∈ P u := by
  by_cases h1 : ∃ i, ¬ H (a i)
  · obtain ⟨i, hi⟩ := h1
    exact final_cube0 K p5 nt st ha hb hG hi
  by_cases h2 : ∃ i, ¬ H (b i)
  · obtain ⟨i, hi⟩ := h2
    obtain ⟨u, h, h'⟩ := final_cube0 K p5 nt st hb ha (fun i j hij => K.gs (hG j i hij.symm)) hi
    exact ⟨u, h', h⟩
  have h1' : ∀ i, H (a i) := fun i => by_contra fun h => h1 ⟨i, h⟩
  have h2' : ∀ i, H (b i) := fun i => by_contra fun h => h2 ⟨i, h⟩
  exact (K.h2 (h1' 0) (h1' 1) (h2' 2) (h2' 3) (ha.ne (by decide)) (hb.ne (by decide))
    (hG 0 2 (by decide)) (hG 1 2 (by decide)) (hG 0 3 (by decide)) (hG 1 3 (by decide))).elim

end Abstract

section TemplateFacts

variable {n : ℕ} {P : Type} {ν μ : Fin n → Fin n → Pt n P}

theorem final_cell_adj {c : Fin 4 → Pt n P} (hc : c ∈ Quads ν μ) :
    ∃ p q, (Crown n).Adj p q ∧ c 0 = Sum.inl p ∧ c 2 = Sum.inl q := by
  obtain ⟨i, j, hij, rfl⟩ := hc
  exact ⟨_, _, Or.inl ⟨i, j, hij, rfl, rfl⟩, rfl, rfl⟩

theorem final_cell_inj (hT : Template ν μ) {c : Fin 4 → Pt n P} (hc : c ∈ Quads ν μ) :
    Injective c := by
  obtain ⟨κ, _, h⟩ := hT.key
  exact (h c hc).injective.of_comp

theorem final_adj_cell {p q : Fin n ⊕ Fin n} (h : (Crown n).Adj p q) :
    ∃ c ∈ Quads ν μ, (c 0 = Sum.inl p ∧ c 2 = Sum.inl q) ∨ (c 0 = Sum.inl q ∧ c 2 = Sum.inl p) := by
  rcases h with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · exact ⟨_, ⟨i, j, hij, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, ⟨j, i, hij.symm, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem final_no_triangle {p q s : Fin n ⊕ Fin n} (h1 : (Crown n).Adj p q) (h2 : (Crown n).Adj q s)
    (h3 : (Crown n).Adj p s) : False := by
  rcases h1 with ⟨_, _, -, rfl, rfl⟩ | ⟨_, _, -, rfl, rfl⟩ <;>
  rcases h2 with ⟨_, _, -, e, rfl⟩ | ⟨_, _, -, e, rfl⟩ <;>
  rcases h3 with ⟨_, _, -, e', e''⟩ | ⟨_, _, -, e', e''⟩ <;>
  first | cases e; done | cases e'; done | cases e''

end TemplateFacts

section Concrete

variable {n r : ℕ} {P Λ M : Type} {ν μ : Fin n → Fin n → Pt n P} {m : M → Pt n P → Λ}

def Together (Q : Picture m) (v w : Q.V) : Prop :=
  v ≠ w ∧ ∃ i, v ∈ range (Q.f i) ∧ w ∈ range (Q.f i)

structure FinalInv (ν μ : Fin n → Fin n → Pt n P) (Q : Picture m) (T : Set (Fin 4 → Λ)) : Prop where
  p1 : ∀ s ∈ cells (Quads ν μ) Q.f, ∀ s' ∈ cells (Quads ν μ) Q.f, s 0 = s' 0 → s 2 = s' 2 → s = s'
  p1' : ∀ s ∈ cells (Quads ν μ) Q.f, ∀ s' ∈ cells (Quads ν μ) Q.f, s 1 = s' 1 → s 2 = s' 2 →
    s 3 = s' 3 → s = s'
  p2 : Clean (Quads ν μ) Q.f
  p3 : ∀ v, ∀ B : Set Q.V, (∃ b ∈ B, ∃ b' ∈ B, b ≠ b') → (∀ b ∈ B, GraphOf n Q.f v b) →
    (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Together Q b b') →
    ∃ i, v ∈ range (Q.f i) ∧ ∀ b ∈ B, b ∈ range (Q.f i)
  p5 : ∀ a a' b b', a ≠ a' → b ≠ b' → GraphOf n Q.f a b → GraphOf n Q.f b a' →
    GraphOf n Q.f a' b' → GraphOf n Q.f b' a → Together Q a a' ∨ Together Q b b'
  p6 : ∀ t ∈ T, ∀ i j, i ≠ 2 → j ≠ 2 → i ≠ j → ∀ x y z, Q.lam x = t i → Q.lam y = t j →
    Q.lam z = t 2 → Together Q x y → Together Q y z → Together Q x z →
    ∃ i, x ∈ range (Q.f i) ∧ y ∈ range (Q.f i) ∧ z ∈ range (Q.f i)
  p7 : ∀ a b : Fin 4 → Q.V, Injective a → Injective b → (∀ i j, a i ≠ b j) →
    (∀ i j, i ≠ j → GraphOf n Q.f (a i) (b j)) →
    ∃ i, (∀ k, a k ∈ range (Q.f i)) ∧ ∀ k, b k ∈ range (Q.f i)

theorem final_det (hV : Vertical ν μ r Λ M m) {t t' : Fin 4 → Λ} (ht : t ∈ cells (Quads ν μ) m)
    (ht' : t' ∈ cells (Quads ν μ) m) {i j : Fin 4} (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j)
    (e0 : t i ∈ range t') (e1 : t j ∈ range t') (e2 : t 2 ∈ range t') : t = t' := by
  rcases four_cases i j hi hj hij with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hV.ends t ht t' ht' e0 e2
  · exact hV.ends t ht t' ht' e1 e2
  · exact hV.ends' t ht t' ht' e0 e2 e1
  · exact hV.ends' t ht t' ht' e1 e2 e0

theorem final_v4 (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) {t : Fin 4 → Λ}
    (ht : t ∈ cells (Quads ν μ) m) (a : M) {p q : Pt n P} (hp : m a p = t 0)
    (hq : m a q = t 2) : ∃ c ∈ Quads ν μ, m a ∘ c = t ∧ c 0 = p ∧ c 2 = q := by
  obtain ⟨c, hc, H⟩ := hV.strong t ht a
  obtain ⟨j, hj⟩ := H p (hT.full p) ⟨0, hp.symm⟩
  obtain ⟨k, hk⟩ := H q (hT.full q) ⟨2, hq.symm⟩
  have e : t = m a ∘ c := hV.ends t ht _ ⟨a, c, hc, rfl⟩
    ⟨j, by rw [comp_apply, hj, hp]⟩ ⟨k, by rw [comp_apply, hk, hq]⟩
  exact ⟨c, hc, e.symm, hV.inj a (by rw [hp, e]; rfl), hV.inj a (by rw [hq, e]; rfl)⟩

theorem final_v5 (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) {t : Fin 4 → Λ}
    (ht : t ∈ cells (Quads ν μ) m) (a : M) {i j : Fin 4} (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j)
    {p q s : Pt n P} (hp : m a p = t i) (hq : m a q = t j) (hs : m a s = t 2) :
    ∃ c ∈ Quads ν μ, m a ∘ c = t ∧ c i = p ∧ c j = q ∧ c 2 = s := by
  obtain ⟨c, hc, H⟩ := hV.strong t ht a
  obtain ⟨k, hk⟩ := H p (hT.full p) ⟨i, hp.symm⟩
  obtain ⟨k', hk'⟩ := H q (hT.full q) ⟨j, hq.symm⟩
  obtain ⟨l, hl⟩ := H s (hT.full s) ⟨2, hs.symm⟩
  have e : t = m a ∘ c := final_det hV ht ⟨a, c, hc, rfl⟩ hi hj hij
    ⟨k, by rw [comp_apply, hk, hp]⟩ ⟨k', by rw [comp_apply, hk', hq]⟩ ⟨l, by rw [comp_apply, hl, hs]⟩
  exact ⟨c, hc, e.symm, hV.inj a (by rw [hp, e]; rfl), hV.inj a (by rw [hq, e]; rfl),
    hV.inj a (by rw [hs, e]; rfl)⟩

theorem final_inj (hV : Vertical ν μ r Λ M m) (Q : Picture m) (i : Q.I) : Injective (Q.f i) := by
  intro x y e
  exact hV.inj (Q.p i) (by rw [← Q.hp, ← Q.hp, e])

theorem final_graph_symm {Q : Picture m} {v w : Q.V} (g : GraphOf n Q.f v w) : GraphOf n Q.f w v := by
  obtain ⟨i, p, q, h, e1, e2⟩ := g
  exact ⟨i, q, p, h.symm, e2, e1⟩

theorem final_together_symm {Q : Picture m} {v w : Q.V} (g : Together Q v w) : Together Q w v :=
  ⟨g.1.symm, g.2.imp fun _ h => h.symm⟩

theorem final_lam_ne (hV : Vertical ν μ r Λ M m) {Q : Picture m} {v w : Q.V} (h : Together Q v w) :
    Q.lam v ≠ Q.lam w := by
  obtain ⟨hne, i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
  intro e
  rw [Q.hp, Q.hp] at e
  exact hne (by rw [hV.inj _ e])

theorem final_graph_iff (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) (Q : Picture m) (v w : Q.V) :
    GraphOf n Q.f v w ↔ Together Q v w ∧ ∃ t ∈ cells (Quads ν μ) m,
      (t 0 = Q.lam v ∧ t 2 = Q.lam w) ∨ (t 0 = Q.lam w ∧ t 2 = Q.lam v) := by
  constructor
  · rintro ⟨i, p, q, h, rfl, rfl⟩
    refine ⟨⟨fun e => h.ne (Sum.inl.inj (final_inj hV Q i e)), i, ⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    obtain ⟨c, hc, h'⟩ := final_adj_cell (ν := ν) (μ := μ) h
    refine ⟨m (Q.p i) ∘ c, ⟨_, c, hc, rfl⟩, ?_⟩
    rw [Q.hp, Q.hp, comp_apply, comp_apply]
    rcases h' with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · left; rw [e0, e2]; exact ⟨rfl, rfl⟩
    · right; rw [e0, e2]; exact ⟨rfl, rfl⟩
  · rintro ⟨⟨-, i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩, t, ht, h⟩
    rw [Q.hp, Q.hp] at h
    rcases h with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hT hV ht (Q.p i) e0.symm e2.symm
      obtain ⟨p, q, h, h0, h2⟩ := final_cell_adj hc
      exact ⟨i, p, q, h, by rw [h0], by rw [h2]⟩
    · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hT hV ht (Q.p i) e0.symm e2.symm
      obtain ⟨p, q, h, h0, h2⟩ := final_cell_adj hc
      exact ⟨i, q, p, h.symm, by rw [h2], by rw [h0]⟩

theorem final_together (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) (Q : Picture m) {i : Q.I}
    {p q : Pt n P} (h : GraphOf n Q.f (Q.f i p) (Q.f i q)) :
    ∃ p' q', p = Sum.inl p' ∧ q = Sum.inl q' ∧ (Crown n).Adj p' q' := by
  obtain ⟨-, t, ht, h⟩ := (final_graph_iff hT hV Q _ _).1 h
  rw [Q.hp, Q.hp] at h
  rcases h with ⟨e0, e2⟩ | ⟨e0, e2⟩
  · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hT hV ht (Q.p i) e0.symm e2.symm
    obtain ⟨p, q, h, h0, h2⟩ := final_cell_adj hc
    exact ⟨p, q, h0, h2, h⟩
  · obtain ⟨c, hc, -, rfl, rfl⟩ := final_v4 hT hV ht (Q.p i) e0.symm e2.symm
    obtain ⟨p, q, h, h0, h2⟩ := final_cell_adj hc
    exact ⟨q, p, h2, h0, h.symm⟩

def PropThree (Q : Picture m) : Prop :=
  ∀ v, ∀ B : Set Q.V, (∃ b ∈ B, ∃ b' ∈ B, b ≠ b') → (∀ b ∈ B, GraphOf n Q.f v b) →
    (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Together Q b b') →
    ∃ i, v ∈ range (Q.f i) ∧ ∀ b ∈ B, b ∈ range (Q.f i)

theorem final_triangle (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) {Q : Picture m}
    (p3 : PropThree Q) {x y z : Q.V} (h1 : GraphOf n Q.f x y) (h2 : GraphOf n Q.f y z)
    (h3 : GraphOf n Q.f x z) : False := by
  have hJ := ((final_graph_iff hT hV Q _ _).1 h3).1
  obtain ⟨i, ⟨q, rfl⟩, hB⟩ := p3 y {x, z} ⟨x, Or.inl rfl, z, Or.inr rfl, hJ.1⟩
    (by rintro b (rfl | rfl); exacts [final_graph_symm h1, h2])
    (by
      rintro b (rfl | rfl) b' (rfl | rfl) hb
      · exact absurd rfl hb
      · exact hJ
      · exact final_together_symm hJ
      · exact absurd rfl hb)
  obtain ⟨p, rfl⟩ := hB x (Or.inl rfl)
  obtain ⟨s, rfl⟩ := hB z (Or.inr rfl)
  obtain ⟨p', q', rfl, rfl, a1⟩ := final_together hT hV Q h1
  obtain ⟨_, s', e, rfl, a2⟩ := final_together hT hV Q h2
  obtain ⟨_, _, e1, e2, a3⟩ := final_together hT hV Q h3
  cases e; cases e1; cases e2
  exact final_no_triangle a1 a2 a3

theorem final_star (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) {Q : Picture m}
    (p3 : PropThree Q) {t : Fin 4 → Λ} (ht : t ∈ cells (Quads ν μ) m) {v x y z : Q.V}
    (lx : Q.lam x ∈ range t) (ly : Q.lam y ∈ range t) (lz : Q.lam z ∈ range t)
    (xy : Together Q x y) (xz : Together Q x z) (yz : Together Q y z) (gx : GraphOf n Q.f v x)
    (gy : GraphOf n Q.f v y) (gz : GraphOf n Q.f v z) : False := by
  obtain ⟨i, ⟨p, rfl⟩, hB⟩ := p3 v {x, y, z} ⟨x, Or.inl rfl, y, Or.inr (Or.inl rfl), xy.1⟩
    (by rintro b (rfl | rfl | rfl); exacts [gx, gy, gz])
    (by
      rintro b (rfl | rfl | rfl) b' (rfl | rfl | rfl) hb
      · exact absurd rfl hb
      · exact xy
      · exact xz
      · exact final_together_symm xy
      · exact absurd rfl hb
      · exact yz
      · exact final_together_symm xz
      · exact final_together_symm yz
      · exact absurd rfl hb)
  obtain ⟨x, rfl⟩ := hB x (Or.inl rfl)
  obtain ⟨y, rfl⟩ := hB y (Or.inr (Or.inl rfl))
  obtain ⟨z, rfl⟩ := hB z (Or.inr (Or.inr rfl))
  obtain ⟨p', x', rfl, rfl, a1⟩ := final_together hT hV Q gx
  obtain ⟨_, y', e1, rfl, a2⟩ := final_together hT hV Q gy
  obtain ⟨_, z', e2, rfl, a3⟩ := final_together hT hV Q gz
  cases e1; cases e2
  obtain ⟨c, hc, H⟩ := hV.strong t ht (Q.p i)
  rw [Q.hp] at lx ly lz
  exact hT.star c hc p' x' y' z' a1 a2 a3 (fun e => xy.1 (by rw [e])) (fun e => xz.1 (by rw [e]))
    (fun e => yz.1 (by rw [e])) (H _ (hT.full _) lx) (H _ (hT.full _) ly) (H _ (hT.full _) lz)

theorem final_cell_graph {Q : Picture m} {s : Fin 4 → Q.V} (hs : s ∈ cells (Quads ν μ) Q.f) :
    GraphOf n Q.f (s 0) (s 2) := by
  obtain ⟨i, c, hc, rfl⟩ := hs
  obtain ⟨p, q, h, h0, h2⟩ := final_cell_adj hc
  exact ⟨i, p, q, h, by rw [comp_apply, h0], by rw [comp_apply, h2]⟩

theorem final_cell_together (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) {Q : Picture m}
    {s : Fin 4 → Q.V} (hs : s ∈ cells (Quads ν μ) Q.f) {j k : Fin 4} (hjk : j ≠ k) :
    Together Q (s j) (s k) := by
  obtain ⟨i, c, hc, rfl⟩ := hs
  exact ⟨fun e => hjk (final_cell_inj hT hc (final_inj hV Q i e)), i, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem final_good (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) {Q : Picture m}
    {T : Set (Fin 4 → Λ)} (hI : FinalInv ν μ Q T) {t : Fin 4 → Λ} (htT : t ∈ T)
    (ht : t ∈ cells (Quads ν μ) m) : Good (Q.D (Quads ν μ) t) where
  g1 a ha b hb := hI.p1 a ha.1 b hb.1
  g3 a ha b hb := hI.p1' a ha.1 b hb.1
  g2 := by
    intro a ha b hb c hc d hd e1 e2 e3 e4
    by_contra hne
    rw [not_or] at hne
    have ga := final_cell_graph ha.1
    have gb := final_cell_graph hb.1
    have gc := final_cell_graph hc.1
    have gd := final_cell_graph hd.1
    rw [← e1] at gb
    rw [← e3] at gc
    rw [← e2, ← e4] at gd
    rcases hI.p5 (a 0) (c 0) (a 2) (b 2) hne.1 hne.2 ga (final_graph_symm gc) gd
      (final_graph_symm gb) with h | h
    · exact final_lam_ne hV h ((congrFun ha.2 0).trans (congrFun hc.2 0).symm)
    · exact final_lam_ne hV h ((congrFun ha.2 2).trans (congrFun hb.2 2).symm)
  g4 := by
    intro i j hi hj hij a ha b hb c hc e0 e1 e2
    have l0 : Q.lam (a i) = t i := congrFun ha.2 i
    have l1 : Q.lam (a j) = t j := congrFun ha.2 j
    have l2 : Q.lam (b 2) = t 2 := congrFun hb.2 2
    have j1 : Together Q (a i) (a j) := final_cell_together hT hV ha.1 hij
    have j2 : Together Q (a j) (b 2) := by
      rw [e1, e2]; exact final_cell_together hT hV hc.1 hj
    have j3 : Together Q (a i) (b 2) := by
      rw [e0]; exact final_cell_together hT hV hb.1 hi
    obtain ⟨k, ⟨p, hp⟩, ⟨q, hq⟩, ⟨s, hs⟩⟩ := hI.p6 t htT i j hi hj hij _ _ _ l0 l1 l2 j1 j2 j3
    obtain ⟨d, hd, ed, d0, d1, d2⟩ := final_v5 hT hV ht (Q.p k) hi hj hij (p := p) (q := q) (s := s)
      (by rw [← Q.hp, hp]; exact l0) (by rw [← Q.hp, hq]; exact l1) (by rw [← Q.hp, hs]; exact l2)
    refine ⟨Q.f k ∘ d, ⟨⟨k, d, hd, rfl⟩, ?_⟩, by rw [comp_apply, d0, hp], by rw [comp_apply, d1, hq],
      by rw [comp_apply, d2, hs]⟩
    rw [← ed]; funext l; exact Q.hp k (d l)

theorem final_zero [Finite M] [Finite P] (hT : Template ν μ) (hV : Vertical ν μ r Λ M m)
    (hne : (Quads ν μ).Nonempty) (T : Set (Fin 4 → Λ)) : FinalInv ν μ (Picture.pictureZero m) T := by
  have mem : ∀ (i : M) (x : M × Pt n P), x.1 = i → x ∈ range ((Picture.pictureZero m).f i) :=
    fun i x hx => ⟨x.2, by rw [← hx]; rfl⟩
  have mem' : ∀ (i : M) (x : M × Pt n P), x ∈ range ((Picture.pictureZero m).f i) → x.1 = i := by
    rintro i _ ⟨p, rfl⟩; rfl
  have sameCopy : ∀ x y : M × Pt n P, Together (Picture.pictureZero m) x y → x.1 = y.1 := by
    rintro x y ⟨-, i, h1, h2⟩
    exact (mem' i x h1).trans (mem' i y h2).symm
  have sameAdj : ∀ x y : M × Pt n P, GraphOf n (Picture.pictureZero m).f x y → x.1 = y.1 :=
    fun x y h => sameCopy x y ((final_graph_iff hT hV _ _ _).1 h).1
  refine ⟨?_, ?_, Picture.clean_zero hne, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, c, hc, rfl⟩ _ ⟨i', c', hc', rfl⟩ e0 e2
    obtain rfl : i = i' := congrArg Prod.fst e0
    rw [hT.t02 c hc c' hc' ⟨0, (congrArg Prod.snd e0).symm⟩ ⟨2, (congrArg Prod.snd e2).symm⟩]
  · rintro _ ⟨i, c, hc, rfl⟩ _ ⟨i', c', hc', rfl⟩ e1 e2 e3
    obtain rfl : i = i' := congrArg Prod.fst e1
    rw [hT.t123 c hc c' hc' ⟨1, (congrArg Prod.snd e1).symm⟩ ⟨2, (congrArg Prod.snd e2).symm⟩
      ⟨3, (congrArg Prod.snd e3).symm⟩]
  · intro v B _ hG _
    exact ⟨v.1, mem _ _ rfl, fun b hb => mem _ _ (sameAdj _ _ (hG b hb)).symm⟩
  · intro a a' b b' ne _ g1 g2 _ _
    exact Or.inl ⟨ne, a.1, mem _ _ rfl, mem _ _ ((sameAdj _ _ g1).trans (sameAdj _ _ g2)).symm⟩
  · intro t _ _ _ _ _ _ x y z _ _ _ h1 _ h3
    exact ⟨x.1, mem _ _ rfl, mem _ _ (sameCopy _ _ h1).symm, mem _ _ (sameCopy _ _ h3).symm⟩
  · intro a b _ _ _ hG
    have key : ∀ k : Fin 4, ∃ j, 0 ≠ j ∧ k ≠ j := by decide
    have hA : ∀ k, (a k).1 = (a 0).1 := by
      intro k
      obtain ⟨j, h0, hk⟩ := key k
      exact (sameAdj _ _ (hG k j hk)).trans (sameAdj _ _ (hG 0 j h0)).symm
    refine ⟨(a 0).1, fun k => mem _ _ (hA k), fun k => mem _ _ ?_⟩
    obtain ⟨j, -, hk⟩ := key k
    exact (sameAdj _ _ (hG j k hk.symm)).symm.trans (hA j)

variable {Q : Picture m} {t : Fin 4 → Λ} {h : Horizontal (Q.D (Quads ν μ) t)}

theorem final_k1 (hL : Clean (Q.D (Quads ν μ) t) h.U) {u u' : h.N} (hu : u ≠ u') :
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

theorem final_together_down (hL : Clean (Q.D (Quads ν μ) t) h.U) {u : h.N} {x y : Q.V}
    (hJ : Together (Q.step h) (Q.phi h u x) (Q.phi h u y)) : Together Q x y := by
  obtain ⟨hne, ⟨u', i⟩, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hJ
  refine ⟨fun e => hne (by rw [e]), ?_⟩
  by_cases hu : u = u'
  · subst hu
    exact ⟨i, ⟨p, Q.phi_inj h u hp⟩, ⟨q, Q.phi_inj h u hq⟩⟩
  · obtain ⟨k, hk⟩ := final_k1 hL hu
    exact ⟨k, hk x ⟨_, hp⟩, hk y ⟨_, hq⟩⟩

theorem final_graph_down (hT : Template ν μ) (hV : Vertical ν μ r Λ M m)
    (hL : Clean (Q.D (Quads ν μ) t) h.U) {u : h.N} {x y : Q.V}
    (hG : GraphOf n (Q.step h).f (Q.phi h u x) (Q.phi h u y)) : GraphOf n Q.f x y := by
  obtain ⟨hJ, s, hs, e⟩ := (final_graph_iff hT hV (Q.step h) _ _).1 hG
  refine (final_graph_iff hT hV Q _ _).2 ⟨final_together_down hL hJ, s, hs, ?_⟩
  have ex : (Q.step h).lam (Q.phi h u x) = Q.lam x := Q.lam_phi h u x
  have ey : (Q.step h).lam (Q.phi h u y) = Q.lam y := Q.lam_phi h u y
  rw [ex, ey] at e
  exact e

theorem final_supp_lam {v : Q.V} (hv : v ∈ supp (Q.D (Quads ν μ) t)) : Q.lam v ∈ range t := by
  obtain ⟨d, hd, j, rfl⟩ := hv
  exact ⟨j, (congrFun hd.2 j).symm⟩

theorem final_mem_D (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m) {s : Fin 4 → Q.V}
    (hs : s ∈ cells (Quads ν μ) Q.f) (h0 : s 0 ∈ supp (Q.D (Quads ν μ) t))
    (h2 : s 2 ∈ supp (Q.D (Quads ν μ) t)) : s ∈ Q.D (Quads ν μ) t :=
  ⟨hs, hV.ends _ (Q.lam_cells hs) _ ht (final_supp_lam h0) (final_supp_lam h2)⟩

theorem final_mem_D' (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m) {s : Fin 4 → Q.V}
    (hs : s ∈ cells (Quads ν μ) Q.f) (h1 : s 1 ∈ supp (Q.D (Quads ν μ) t))
    (h2 : s 2 ∈ supp (Q.D (Quads ν μ) t)) (h3 : s 3 ∈ supp (Q.D (Quads ν μ) t)) :
    s ∈ Q.D (Quads ν μ) t :=
  ⟨hs, hV.ends' _ (Q.lam_cells hs) _ ht (final_supp_lam h1) (final_supp_lam h2) (final_supp_lam h3)⟩

theorem final_pos {s : Fin 4 → h.H} (hs : s ∈ cells (Q.D (Quads ν μ) t) h.U) (j : Fin 4) :
    h.pos (s j) = j := by
  obtain ⟨u, d, hd, rfl⟩ := hs
  exact h.pos_U u d hd j

theorem final_k3 (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m) {x y : h.H}
    (g : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y)) :
    ∃ s ∈ cells (Q.D (Quads ν μ) t) h.U, (s 0 = x ∧ s 2 = y) ∨ (s 0 = y ∧ s 2 = x) := by
  obtain ⟨⟨u, i⟩, p, q, hadj, e1, e2⟩ := g
  obtain ⟨hp, ex⟩ := Q.phi_inl h (v := Q.f i (Sum.inl p)) e1
  obtain ⟨hq, ey⟩ := Q.phi_inl h (v := Q.f i (Sum.inl q)) e2
  obtain ⟨c, hc, ⟨c0, c2⟩ | ⟨c0, c2⟩⟩ := final_adj_cell (ν := ν) (μ := μ) hadj
  · have := final_mem_D hV ht ⟨i, c, hc, rfl⟩ (by rw [comp_apply, c0]; exact hp)
      (by rw [comp_apply, c2]; exact hq)
    exact ⟨_, ⟨u, _, this, rfl⟩, Or.inl ⟨by rw [comp_apply, comp_apply, c0, ex],
      by rw [comp_apply, comp_apply, c2, ey]⟩⟩
  · have := final_mem_D hV ht ⟨i, c, hc, rfl⟩ (by rw [comp_apply, c0]; exact hq)
      (by rw [comp_apply, c2]; exact hp)
    exact ⟨_, ⟨u, _, this, rfl⟩, Or.inr ⟨by rw [comp_apply, comp_apply, c0, ey],
      by rw [comp_apply, comp_apply, c2, ex]⟩⟩

theorem final_k3_pos (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m) {x y : h.H}
    (g : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y)) :
    (h.pos x = 0 ∧ h.pos y = 2) ∨ (h.pos x = 2 ∧ h.pos y = 0) := by
  obtain ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := final_k3 hV ht g
  · exact Or.inl ⟨final_pos hs 0, final_pos hs 2⟩
  · exact Or.inr ⟨final_pos hs 2, final_pos hs 0⟩

theorem final_k3_cell (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m) {x y : h.H}
    (g : GraphOf n (Q.step h).f (Sum.inl x) (Sum.inl y)) (hx : h.pos x = 0) :
    ∃ s ∈ cells (Q.D (Quads ν μ) t) h.U, s 0 = x ∧ s 2 = y := by
  obtain ⟨s, hs, h' | ⟨-, e⟩⟩ := final_k3 hV ht g
  · exact ⟨s, hs, h'⟩
  · have := final_pos hs 2
    rw [e, hx] at this
    exact absurd this (by decide)

theorem final_mem_P {u : h.N} {x : h.H} (hx : (Sum.inl x : h.H ⊕ (h.N × Q.V)) ∈ range (Q.phi h u)) :
    x ∈ h.U u '' supp (Q.D (Quads ν μ) t) := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨h1, h2⟩ := Q.phi_inl h hv
  exact ⟨v, h1, h2⟩

theorem final_of_cell {u : h.N} {d : Fin 4 → Q.V} (hd : d ∈ Q.D (Quads ν μ) t) {s : Fin 4 → h.H}
    (e : h.U u ∘ d = s) (j : Fin 4) :
    (Sum.inl (s j) : h.H ⊕ (h.N × Q.V)) ∈ range (Q.phi h u) :=
  ⟨d j, by rw [Q.phi_inside h (mem_supp hd j), ← e]; rfl⟩

theorem final_h2 (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m) (hP : CleaningProperties h)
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

theorem final_ctx (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m)
    (hP : CleaningProperties h) :
    FinalCtx (V := (Q.step h).V) (GraphOf n (Q.step h).f) (Together (Q.step h))
      (fun u => range (Q.phi h u)) (fun v => ∃ x, v = Sum.inl x)
      (Sum.elim h.pos (fun _ => 0)) where
  gs := final_graph_symm
  js := final_together_symm
  gj g := ((final_graph_iff hT hV _ _ _).1 g).1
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
    exact (final_graph_iff hT hV _ _ _).2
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
      rcases final_h2 hV ht hP pb pb' (final_graph_symm g1) (final_graph_symm g3)
        (final_graph_symm g2) (final_graph_symm g4) with e | e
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
      (fun e => n3 (congrArg Sum.inl e)) e1 e2 u₁ u₂ u₃ (final_mem_P h1) (final_mem_P h2)
      (final_mem_P h3) (final_mem_P h4) (final_mem_P h5) (final_mem_P h6)).1

theorem final_p1_step (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m)
    (hP : CleaningProperties h)
    (p1 : ∀ s ∈ cells (Quads ν μ) Q.f, ∀ s' ∈ cells (Quads ν μ) Q.f, s 0 = s' 0 → s 2 = s' 2 → s = s') :
    ∀ s ∈ cells (Quads ν μ) (Q.step h).f, ∀ s' ∈ cells (Quads ν μ) (Q.step h).f,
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

theorem final_p1_step' (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m)
    (hP : CleaningProperties h)
    (p1 : ∀ s ∈ cells (Quads ν μ) Q.f, ∀ s' ∈ cells (Quads ν μ) Q.f, s 1 = s' 1 → s 2 = s' 2 →
      s 3 = s' 3 → s = s') :
    ∀ s ∈ cells (Quads ν μ) (Q.step h).f, ∀ s' ∈ cells (Quads ν μ) (Q.step h).f,
      s 1 = s' 1 → s 2 = s' 2 → s 3 = s' 3 → s = s' := by
  intro s hs s' hs' e1 e2 e3
  obtain ⟨u, d, hd, rfl⟩ := (Q.cells_step h).1 hs
  obtain ⟨u', d', hd', rfl⟩ := (Q.cells_step h).1 hs'
  by_cases hu : u = u'
  · subst hu
    rw [p1 d hd d' hd' (Q.phi_inj h u e1) (Q.phi_inj h u e2) (Q.phi_inj h u e3)]
  · obtain ⟨x1, y1, z1⟩ := Q.phi_eq h hu e1
    obtain ⟨x2, y2, z2⟩ := Q.phi_eq h hu e2
    obtain ⟨x3, y3, z3⟩ := Q.phi_eq h hu e3
    have hD := final_mem_D' hV ht hd x1 x2 x3
    have hD' := final_mem_D' hV ht hd' y1 y2 y3
    rw [Q.phi_D h hD, Q.phi_D h hD',
      hP.h1' (h.U u ∘ d) ⟨u, d, hD, rfl⟩ (h.U u' ∘ d') ⟨u', d', hD', rfl⟩ z1 z2 z3]

theorem final_step (hT : Template ν μ) (hV : Vertical ν μ r Λ M m) (ht : t ∈ cells (Quads ν μ) m)
    (hP : CleaningProperties h) {T : Set (Fin 4 → Λ)} (hTs : T ⊆ cells (Quads ν μ) m)
    (hI : FinalInv ν μ Q T) : FinalInv ν μ (Q.step h) (T \ {t}) := by
  have K := final_ctx (Q := Q) hT hV ht hP
  have p3 : PropThree (Q.step h) := by
    intro v B h2 hG hJ
    obtain ⟨u, ⟨v, rfl⟩, hB⟩ := final_p3 K h2 hG hJ
    have hB' : ∀ b ∈ B, ∃ b₀, Q.phi h u b₀ = b := hB
    obtain ⟨i, ⟨p, rfl⟩, H⟩ := hI.p3 v {b₀ | Q.phi h u b₀ ∈ B}
      (by
        obtain ⟨b, hb, b', hb', hne⟩ := h2
        obtain ⟨c, rfl⟩ := hB' b hb
        obtain ⟨c', rfl⟩ := hB' b' hb'
        exact ⟨c, hb, c', hb', fun e => hne (by rw [e])⟩)
      (fun b hb => final_graph_down hT hV hP.h4 (hG _ hb))
      (fun b hb b' hb' hne => final_together_down hP.h4
        (hJ _ hb _ hb' (fun e => hne (Q.phi_inj h u e))))
    refine ⟨(u, i), ⟨p, rfl⟩, fun b hb => ?_⟩
    obtain ⟨c, rfl⟩ := hB' b hb
    obtain ⟨q, rfl⟩ := H c hb
    exact ⟨q, rfl⟩
  have p5 : ∀ a a' b b', a ≠ a' → b ≠ b' → GraphOf n (Q.step h).f a b →
      GraphOf n (Q.step h).f b a' → GraphOf n (Q.step h).f a' b' →
      GraphOf n (Q.step h).f b' a → Together (Q.step h) a a' ∨ Together (Q.step h) b b' := by
    intro a a' b b' ne ne' g1 g2 g3 g4
    rcases final_p5 K ne ne' g1 g2 g3 g4 with e | e | ⟨u, ⟨a, rfl⟩, ⟨a', rfl⟩, ⟨b, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inl e
    · exact Or.inr e
    · rcases hI.p5 a a' b b' (fun e => ne (by rw [e])) (fun e => ne' (by rw [e]))
        (final_graph_down hT hV hP.h4 g1) (final_graph_down hT hV hP.h4 g2)
        (final_graph_down hT hV hP.h4 g3) (final_graph_down hT hV hP.h4 g4) with e | e
      · exact Or.inl (final_together_up e)
      · exact Or.inr (final_together_up e)
  refine ⟨final_p1_step hV ht hP hI.p1, final_p1_step' hV ht hP hI.p1',
    Q.clean_step h hV.strong ht hI.p2, p3, p5, ?_, ?_⟩
  · intro t' ht' i j hi hj hij x y z ex ey ez h1 h2 h3
    rcases final_three K h1 h2 h3 with
      ⟨u, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ | ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
    · obtain ⟨k, ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩ := hI.p6 t' ht'.1 i j hi hj hij x y z
        ((Q.lam_phi h u x).symm.trans ex) ((Q.lam_phi h u y).symm.trans ey)
        ((Q.lam_phi h u z).symm.trans ez) (final_together_down hP.h4 h1)
        (final_together_down hP.h4 h2) (final_together_down hP.h4 h3)
      exact ⟨(u, k), ⟨p, rfl⟩, ⟨q, rfl⟩, ⟨s, rfl⟩⟩
    · exact absurd (final_det hV (hTs ht'.1) ht hi hj hij ⟨h.pos x, ex⟩ ⟨h.pos y, ey⟩
        ⟨h.pos z, ez⟩) ht'.2
  · intro a b ha hb hab hG
    obtain ⟨u, hA, hB⟩ := final_cube K (fun {a a' b b'} => p5 a a' b b')
      (fun {x y z} => final_triangle hT hV p3)
      (by
        rintro v _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact final_star hT hV p3 ht ⟨h.pos x, rfl⟩ ⟨h.pos y, rfl⟩ ⟨h.pos z, rfl⟩) ha hb hG
    choose a0 ha0 using hA
    choose b0 hb0 using hB
    obtain ⟨i, hA', hB'⟩ := hI.p7 a0 b0
      (fun x y e => ha (by rw [← ha0, ← ha0, e]))
      (fun x y e => hb (by rw [← hb0, ← hb0, e]))
      (fun x y e => hab x y (by rw [← ha0, ← hb0, e]))
      (fun x y hxy => final_graph_down (u := u) hT hV hP.h4 (by rw [ha0, hb0]; exact hG x y hxy))
    refine ⟨(u, i), fun k => ?_, fun k => ?_⟩
    · obtain ⟨p, hp⟩ := hA' k
      exact ⟨p, by rw [← ha0, ← hp]; rfl⟩
    · obtain ⟨p, hp⟩ := hB' k
      exact ⟨p, by rw [← hb0, ← hp]; rfl⟩

end Concrete

theorem lemma_final (hL : LemmaCleaning) {n : ℕ} {P : Type} [Finite P] {ν μ : Fin n → Fin n → Pt n P}
    (hT : Template ν μ) (hne : (Quads ν μ).Nonempty) {r : ℕ} (hr : 0 < r) {Λ M : Type} [Finite Λ]
    [Finite M] {m : M → Pt n P → Λ} (hV : Vertical ν μ r Λ M m) :
    ∃ Q : Picture m, FinalProperties ν μ r Q.f := by
  have cinj : ∀ t ∈ cells (Quads ν μ) m, Injective t := by
    rintro _ ⟨a, c, hc, rfl⟩
    exact (hV.inj a).comp (final_cell_inj hT hc)
  obtain ⟨Q, hQ, hF⟩ := partite_construction (m := m) (Quads ν μ) r hr hV.arrow (FinalInv ν μ)
    (final_zero hT hV hne _) (fun Q T hTs hI t ht => by
      have := Q.finV
      obtain ⟨h, hF, hP⟩ := hL Q.V (Q.D (Quads ν μ) t) (Q.D_nonempty (hTs ht))
        (Q.D_partite (cinj t (hTs ht))) (final_good hT hV hI ht (hTs ht)) r hr
      exact ⟨h, hF, final_step hT hV (hTs ht) hP hTs hI⟩)
  refine ⟨Q, final_inj hV Q, hF, fun i p q => final_together hT hV Q, ?_, hQ.p2, hQ.p7⟩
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

theorem countable_half {V₁ V₂ : Type} [Finite V₁] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hb : G₁.IsBipartite) (hc : ¬ G₂.IsAcyclic) : CountableHalf.{u} G₁ G₂ := by
  intro W H hf
  obtain ⟨r, hr⟩ := ctbl_order (Nat.succ_pos _) (ctbl_cond hb hf) #(Set.univ : Set W) Set.univ rfl
  obtain ⟨χ, hχ⟩ := ctbl_cycles G₂ H hr
  exact ⟨χ, fun h => hc (hχ h)⟩

end CountableStep

section VerticalSystem

variable {n : ℕ} {P : Type} {ν μ : Fin n → Fin n → Pt n P}

def ClosingRel : Set (Fin 4 → Fin 4 → Prop) :=
  {ρ | ¬ ((∃ j, ρ 0 j) ∧ ∃ j, ρ 2 j) ∧ ¬ ((∃ j, ρ 1 j) ∧ (∃ j, ρ 2 j) ∧ ∃ j, ρ 3 j)}

theorem closing_admissible : Admissible ClosingRel where
  empty_mem := ⟨fun ⟨⟨_, h⟩, _⟩ => h, fun ⟨⟨_, h⟩, _⟩ => h⟩
  down _ hρ _ h := ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => hρ.1 ⟨⟨a, h _ _ ha⟩, b, h _ _ hb⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ => hρ.2 ⟨⟨a, h _ _ ha⟩, ⟨b, h _ _ hb⟩, c, h _ _ hc⟩⟩
  comp _ hρ _ _ := ⟨fun ⟨⟨_, a, ha, _⟩, _, b, hb, _⟩ => hρ.1 ⟨⟨a, ha⟩, b, hb⟩,
    fun ⟨⟨_, a, ha, _⟩, ⟨_, b, hb, _⟩, _, c, hc, _⟩ => hρ.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩⟩

theorem closing_control (hT : Template ν μ) : Control ClosingRel (Quads ν μ) := by
  intro c hc c' hc' hne
  exact ⟨fun ⟨⟨j, hj⟩, j', hj'⟩ => hne (hT.t02 c hc c' hc' ⟨j, hj.symm⟩ ⟨j', hj'.symm⟩),
    fun ⟨⟨j, hj⟩, ⟨j', hj'⟩, j'', hj''⟩ =>
      hne (hT.t123 c hc c' hc' ⟨j, hj.symm⟩ ⟨j', hj'.symm⟩ ⟨j'', hj''.symm⟩)⟩

theorem closing_vertical (hO : LemmaOmega) (hR : LemmaRamsey) [Finite P] (hT : Template ν μ)
    (hne : (Quads ν μ).Nonempty) {r : ℕ} (hr : 0 < r) :
    ∃ (Λ M : Type) (m : M → Pt n P → Λ), Finite Λ ∧ Finite M ∧ Vertical ν μ r Λ M m := by
  obtain ⟨κ, hκ, hm⟩ := hT.key
  let _ : LinearOrder (Pt n P) := LinearOrder.lift' κ hκ
  obtain ⟨N, hN⟩ := hR (Nat.card (Fin 4)) (Nat.card (Pt n P)) r hr
  obtain ⟨V, I, f, tag, h1, h2, -, h4, h5, h6, -, h8⟩ :=
    hO (Fin 4) (Pt n P) (Quads ν μ) hne (fun c hc i j hij => hm c hc hij) r hr N hN
  have h9 := h8 _ closing_admissible (closing_control hT)
  refine ⟨V, I, f, h1, h2, fun a => (h4 a).injective.of_comp, h5, h6, ?_, ?_⟩
  · rintro t ht t' ht' ⟨j, hj⟩ ⟨j', hj'⟩
    by_contra hne
    exact (h9 t ht t' ht' hne).1 ⟨⟨j, hj.symm⟩, j', hj'.symm⟩
  · rintro t ht t' ht' ⟨j, hj⟩ ⟨j', hj'⟩ ⟨j'', hj''⟩
    by_contra hne
    exact (h9 t ht t' ht' hne).2 ⟨⟨j, hj.symm⟩, ⟨j', hj'.symm⟩, j'', hj''.symm⟩

theorem system_holds [Finite P] (hT : Template ν μ) (hne : (Quads ν μ).Nonempty) {r : ℕ}
    (hr : 0 < r) : ∃ (V I : Type) (f : I → Pt n P → V), Finite V ∧ FinalProperties ν μ r f := by
  have hO : LemmaOmega := lemma_omega lemma_cpl
  obtain ⟨Λ, M, m, _, _, hV⟩ := closing_vertical hO lemma_ramsey hT hne hr
  obtain ⟨Q, hQ⟩ := lemma_final (lemma_cleaning (lemma_xi hO lemma_ramsey)) hT hne hr hV
  exact ⟨Q.V, Q.I, Q.f, Q.finV, hQ⟩

end VerticalSystem

section TwoTemplates

variable {n : ℕ}

theorem template_star {P : Type} {ν μ : Fin n → Fin n → Pt n P}
    (h0 : ∀ i j x, Sum.inl (Sum.inl x) ∈ range (quad ν μ i j) → x = i ∨ x = j)
    (h1 : ∀ i j x, Sum.inl (Sum.inr x) ∈ range (quad ν μ i j) → x = i ∨ x = j) :
    ∀ c ∈ Quads ν μ, ∀ p x y z : Fin n ⊕ Fin n, (Crown n).Adj p x → (Crown n).Adj p y →
      (Crown n).Adj p z → x ≠ y → x ≠ z → y ≠ z → Sum.inl x ∈ range c → Sum.inl y ∈ range c →
      Sum.inl z ∈ range c → False := by
  have key : ∀ i j x y z : Fin n, (x = i ∨ x = j) → (y = i ∨ y = j) → (z = i ∨ z = j) → x ≠ y →
      x ≠ z → y ≠ z → False := by
    rintro i j x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) a b c <;>
      first | exact a rfl | exact b rfl | exact c rfl
  rintro _ ⟨i, j, -, rfl⟩ p x y z hx hy hz xy xz yz mx my mz
  rcases hx with ⟨a, x, -, rfl, rfl⟩ | ⟨a, x, -, rfl, rfl⟩ <;>
  rcases hy with ⟨a', y, -, e, rfl⟩ | ⟨a', y, -, e, rfl⟩ <;>
  try (cases e; done)
  all_goals
    rcases hz with ⟨a'', z, -, e', rfl⟩ | ⟨a'', z, -, e', rfl⟩ <;>
    try (cases e'; done)
  · exact key i j x y z (h1 i j x mx) (h1 i j y my) (h1 i j z mz) (fun e => xy (by rw [e]))
      (fun e => xz (by rw [e])) (fun e => yz (by rw [e]))
  · exact key i j x y z (h0 i j x mx) (h0 i j y my) (h0 i j z mz) (fun e => xy (by rw [e]))
      (fun e => xz (by rw [e])) (fun e => yz (by rw [e]))

theorem range_quad {P : Type} {ν μ : Fin n → Fin n → Pt n P} {i j : Fin n} {z : Pt n P}
    (h : z ∈ range (quad ν μ i j)) : z = Sum.inl (Sum.inl i) ∨ z = ν i j ∨ z = Sum.inl (Sum.inr j) ∨
      z = μ i j := by
  obtain ⟨k, rfl⟩ := h
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

def sideν (i j : Fin n) : Pt n Bool := if i < j then Sum.inl (Sum.inr i) else Sum.inr false

def sideμ (i j : Fin n) : Pt n Bool := if i < j then Sum.inr true else Sum.inl (Sum.inr i)

def sideKey (n : ℕ) : Pt n Bool → ℕ :=
  Sum.elim (Sum.elim (fun i => i.val) fun j => n + 1 + j.val) fun w => if w then 2 * n + 1 else n

theorem side_cases {i j : Fin n} (h : i ≠ j) :
    (i < j ∧ sideν i j = Sum.inl (Sum.inr i) ∧ sideμ i j = Sum.inr true) ∨
      (j < i ∧ sideν i j = Sum.inr false ∧ sideμ i j = Sum.inl (Sum.inr i)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨h, ite_eq_left h, ite_eq_left h⟩
  · exact Or.inr ⟨h, ite_eq_right h.asymm, ite_eq_right h.asymm⟩

theorem other_index (hn : 2 ≤ n) (i : Fin n) : ∃ j, i ≠ j := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [e] at h; exact one_ne_zero h⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [e])⟩

theorem mono_four {f : Fin 4 → ℕ} (h0 : f 0 < f 1) (h1 : f 1 < f 2) (h2 : f 2 < f 3) :
    StrictMono f := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  exacts [h0, h1, h2]

theorem side_template (hn : 2 ≤ n) : Template (sideν (n := n)) sideμ where
  key := by
    refine ⟨sideKey n, ?_, ?_⟩
    · rintro ((i | i) | (_ | _)) ((j | j) | (_ | _)) h <;> simp [sideKey] at h ⊢ <;> omega
    · rintro _ ⟨i, j, hij, rfl⟩
      rcases side_cases hij with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      · have h' : _ < _ := Fin.lt_def.1 h
        refine mono_four ?_ ?_ ?_ <;> simp [quad, e1, e2, sideKey] <;> omega
  t02 := by
    rintro _ ⟨i, j, hij, rfl⟩ _ ⟨i', j', hij', rfl⟩ h0 h2
    have h0 := range_quad h0
    have h2 := range_quad h2
    rcases side_cases hij' with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2] at h0 h2 <;>
      simp [quad] at h0 h2 <;> subst h0
    · rw [h2.resolve_left (fun e => hij e.symm)]
    · rw [h2.resolve_right (fun e => hij e.symm)]
  t123 := by
    rintro _ ⟨i, j, hij, rfl⟩ _ ⟨i', j', hij', rfl⟩ h1 h2 h3
    have h1 : sideν i j ∈ _ := h1
    have h1 := range_quad h1
    have h2 : Sum.inl (Sum.inr j) ∈ _ := h2
    have h2 := range_quad h2
    have h3 : sideμ i j ∈ _ := h3
    have h3 := range_quad h3
    suffices H : i = i' ∧ j = j' by rw [H.1, H.2]
    rcases side_cases hij with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
    rcases side_cases hij' with ⟨h', e1', e2'⟩ | ⟨h', e1', e2'⟩ <;>
    rw [e1, e1', e2'] at h1 <;> rw [e1', e2'] at h2 <;> rw [e2, e1', e2'] at h3 <;>
      simp at h1 h2 h3 <;> omega
  full := by
    rintro ((i | i) | (_ | _))
    · obtain ⟨j, hj⟩ := other_index hn i
      exact ⟨_, ⟨i, j, hj, rfl⟩, 0, rfl⟩
    · obtain ⟨j, hj⟩ := other_index hn i
      exact ⟨_, ⟨j, i, hj.symm, rfl⟩, 2, rfl⟩
    · have h : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
      rcases side_cases h with ⟨h', -, -⟩ | ⟨-, e, -⟩
      · exact absurd (Fin.lt_def.1 h') (by simp)
      · exact ⟨_, ⟨_, _, h, rfl⟩, 1, e⟩
    · have h : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      rcases side_cases h with ⟨-, -, e⟩ | ⟨h', -, -⟩
      · exact ⟨_, ⟨_, _, h, rfl⟩, 3, e⟩
      · exact absurd (Fin.lt_def.1 h') (by simp)
  star := by
    refine template_star ?_ ?_ <;> intro i j x hx <;> have hx := range_quad hx <;>
      unfold sideν sideμ at hx <;> split_ifs at hx <;> simp at hx <;> tauto

def upν (i j : Fin n) : Pt n (Fin n) :=
  if i < j then Sum.inl (Sum.inl j) else Sum.inl (Sum.inr i)

def upμ (i _ : Fin n) : Pt n (Fin n) := Sum.inr i

def upKey (n : ℕ) : Pt n (Fin n) → ℕ :=
  Sum.elim (Sum.elim (fun i => i.val) fun j => 2 * n - 1 - j.val) fun i => 2 * n + i.val

theorem up_cases {i j : Fin n} (h : i ≠ j) :
    (i < j ∧ upν i j = Sum.inl (Sum.inl j)) ∨ (j < i ∧ upν i j = Sum.inl (Sum.inr i)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨h, ite_eq_right h.asymm⟩

theorem up_template (hn : 2 ≤ n) : Template (upν (n := n)) upμ where
  key := by
    refine ⟨upKey n, ?_, ?_⟩
    · rintro ((i | i) | i) ((j | j) | j) h <;> simp [upKey] at h ⊢ <;> omega
    · rintro _ ⟨i, j, hij, rfl⟩
      rcases up_cases hij with ⟨h, e1⟩ | ⟨h, e1⟩ <;>
      · have h' : _ < _ := Fin.lt_def.1 h
        refine mono_four ?_ ?_ ?_ <;> simp [quad, e1, upμ, upKey] <;> omega
  t02 := by
    rintro _ ⟨i, j, hij, rfl⟩ _ ⟨i', j', hij', rfl⟩ h0 h2
    have h0 : Sum.inl (Sum.inl i) ∈ _ := h0
    have h0 := range_quad h0
    have h2 : Sum.inl (Sum.inr j) ∈ _ := h2
    have h2 := range_quad h2
    suffices H : i = i' ∧ j = j' by rw [H.1, H.2]
    rcases up_cases hij' with ⟨h, e1⟩ | ⟨h, e1⟩ <;> rw [e1] at h0 h2 <;>
      simp [upμ] at h0 h2 <;> omega
  t123 := by
    rintro _ ⟨i, j, hij, rfl⟩ _ ⟨i', j', hij', rfl⟩ - h2 h3
    have h2 : Sum.inl (Sum.inr j) ∈ _ := h2
    have h2 := range_quad h2
    have h3 : Sum.inr i ∈ _ := h3
    have h3 := range_quad h3
    suffices H : i = i' ∧ j = j' by rw [H.1, H.2]
    rcases up_cases hij' with ⟨h, e1⟩ | ⟨h, e1⟩ <;> rw [e1] at h2 h3 <;>
      simp [upμ] at h2 h3 <;> omega
  full := by
    rintro ((i | i) | i) <;> obtain ⟨j, hj⟩ := other_index hn i
    · exact ⟨_, ⟨i, j, hj, rfl⟩, 0, rfl⟩
    · exact ⟨_, ⟨j, i, hj.symm, rfl⟩, 2, rfl⟩
    · exact ⟨_, ⟨i, j, hj, rfl⟩, 3, rfl⟩
  star := by
    refine template_star ?_ ?_ <;> intro i j x hx <;> have hx := range_quad hx <;>
      unfold upν upμ at hx <;> split_ifs at hx <;> simp at hx <;> tauto

end TwoTemplates

section GraphSection

variable {n r : ℕ} {P I V : Type} {ν μ : Fin n → Fin n → Pt n P} {f : I → Pt n P → V}

def closingGraph (f : I → Pt n P → V) (hf : ∀ i, Injective (f i)) : SimpleGraph V where
  Adj := GraphOf n f
  symm := ⟨fun _ _ ⟨i, p, q, h, a, b⟩ => ⟨i, q, p, h.symm, b, a⟩⟩
  loopless := ⟨fun _ ⟨i, _, _, h, a, b⟩ => h.ne (Sum.inl.inj (hf i (a.trans b.symm)))⟩

theorem closing_mono (hr : 0 < r) (F : FinalProperties ν μ r f) :
    Arrows (closingGraph f F.inj) (Crown n) r := by
  classical
  intro χ
  obtain ⟨i, k, hk⟩ := F.arrow (fun t =>
    if h : (closingGraph f F.inj).Adj (t 0) (t 2) then χ ⟨s(t 0, t 2), h⟩ else ⟨0, hr⟩)
  have hom : ∀ {a b}, (Crown n).Adj a b →
      (closingGraph f F.inj).Adj (f i (Sum.inl a)) (f i (Sum.inl b)) :=
    fun h => ⟨i, _, _, h, rfl, rfl⟩
  refine ⟨⟨⟨fun x => f i (Sum.inl x), hom⟩, fun a b h => Sum.inl.inj (F.inj i h)⟩, k,
    fun a b h => ?_⟩
  obtain ⟨c, hc, e⟩ := final_adj_cell (ν := ν) (μ := μ) h
  have ha : (closingGraph f F.inj).Adj ((f i ∘ c) 0) ((f i ∘ c) 2) := by
    rcases e with ⟨e0, e2⟩ | ⟨e0, e2⟩ <;> rw [comp_apply, comp_apply, e0, e2]
    · exact hom h
    · exact hom h.symm
  have hk' := hk c hc
  simp only [dite_eq_left ha] at hk'
  rw [← hk']
  refine congrArg χ (Subtype.ext ?_)
  rcases e with ⟨e0, e2⟩ | ⟨e0, e2⟩
  · show s(f i (Sum.inl a), f i (Sum.inl b)) = s(f i (c 0), f i (c 2))
    rw [e0, e2]
  · show s(f i (Sum.inl a), f i (Sum.inl b)) = s(f i (c 0), f i (c 2))
    rw [e0, e2, Sym2.eq_swap]

theorem closing_cube (F : FinalProperties ν μ r f) {N : ℕ} {φ : Fin N ⊕ Fin N → V} (hφ : Injective φ)
    (ha : ∀ x y, (Crown N).Adj x y → GraphOf n f (φ x) (φ y)) (m : Fin N) (hm : 3 ≤ m.val) :
    ∃ i, ∀ t : Fin N, (t.val < 3 ∨ t = m) →
      φ (Sum.inl t) ∈ range (f i) ∧ φ (Sum.inr t) ∈ range (f i) := by
  have hn := m.2
  let e : Fin 4 → Fin N := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, m]
  have he : Injective e := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [e, Fin.ext_iff] at h ⊢ <;> omega
  obtain ⟨i, h1, h2⟩ := F.cube (fun k => φ (Sum.inl (e k))) (fun k => φ (Sum.inr (e k)))
    (fun a b h => he (Sum.inl_injective (hφ h)))
    (fun a b h => he (Sum.inr_injective (hφ h)))
    (fun a b h => Sum.inl_ne_inr (hφ h))
    (fun a b h => ha _ _ (Or.inl ⟨_, _, he.ne h, rfl, rfl⟩))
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

theorem closing_five (hT : Template ν μ) (F : FinalProperties ν μ r f) {i i' : I} (a : Fin 5 → V)
    (ha : Injective a) (h : ∀ k, a k ∈ range (f i)) (h' : ∀ k, a k ∈ range (f i')) : i = i' := by
  by_contra hne
  obtain ⟨c, hc, H⟩ := F.clean i i' hne
  have hw : ∀ k, ∃ j, f i (c j) = a k := by
    intro k
    obtain ⟨z, hz⟩ := h k
    obtain ⟨z', hz'⟩ := h' k
    obtain ⟨j, hj⟩ := H z (hT.full z) z' (hT.full z') (hz.trans hz'.symm)
    exact ⟨j, by rw [hj, hz]⟩
  choose w hw using hw
  have hc := Fintype.card_le_of_injective w fun a b e => ha (by rw [← hw, ← hw, e])
  simp at hc

theorem closing_copy (hT : Template ν μ) (F : FinalProperties ν μ r f) {N : ℕ} (hN : 4 ≤ N)
    {φ : Fin N ⊕ Fin N → V} (hφ : Injective φ)
    (ha : ∀ x y, (Crown N).Adj x y → GraphOf n f (φ x) (φ y)) :
    ∃ i, ∃ g : Fin N ⊕ Fin N → Fin n ⊕ Fin n, Injective g ∧ (∀ x, f i (Sum.inl (g x)) = φ x) ∧
      ∀ x y, GraphOf n f (φ x) (φ y) → (Crown n).Adj (g x) (g y) := by
  obtain ⟨i, hi⟩ := closing_cube F hφ ha ⟨3, hN⟩ le_rfl
  have h : ∀ t : Fin N, φ (Sum.inl t) ∈ range (f i) ∧ φ (Sum.inr t) ∈ range (f i) := by
    intro t
    by_cases ht : t.val < 3
    · exact hi t (Or.inl ht)
    · obtain ⟨i', hi'⟩ := closing_cube F hφ ha t (by omega)
      let w : Fin 5 → Fin N ⊕ Fin N := ![Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩,
        Sum.inl ⟨2, by omega⟩, Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩]
      have hw : Injective w := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp [w] at h ⊢
      have aux : ∀ i₀, (∀ s : Fin N, s.val < 3 →
          φ (Sum.inl s) ∈ range (f i₀) ∧ φ (Sum.inr s) ∈ range (f i₀)) →
          ∀ k, φ (w k) ∈ range (f i₀) := by
        intro i₀ h k
        fin_cases k
        · exact (h ⟨0, by omega⟩ (by simp)).1
        · exact (h ⟨1, by omega⟩ (by simp)).1
        · exact (h ⟨2, by omega⟩ (by simp)).1
        · exact (h ⟨0, by omega⟩ (by simp)).2
        · exact (h ⟨1, by omega⟩ (by simp)).2
      have e : i' = i := closing_five hT F (fun k => φ (w k))
        (fun a b h => hw (hφ h)) (aux i' fun s hs => hi' s (Or.inl hs))
        (aux i fun s hs => hi s (Or.inl hs))
      exact e ▸ hi' t (Or.inr rfl)
  have hr : ∀ x, φ x ∈ range (f i) := by
    rintro (t | t)
    · exact (h t).1
    · exact (h t).2
  have hg : ∀ x, ∃ p, f i (Sum.inl p) = φ x := by
    intro x
    have hx : ∃ y, (Crown N).Adj x y := by
      rcases x with t | t <;> obtain ⟨u, hu⟩ := other_index (by omega) t
      · exact ⟨_, Or.inl ⟨t, u, hu, rfl, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨t, u, hu, rfl, rfl⟩⟩
    obtain ⟨y, hy⟩ := hx
    obtain ⟨p, hp⟩ := hr x
    obtain ⟨q, hq⟩ := hr y
    obtain ⟨p', q', rfl, -, -⟩ := F.together i p q (by rw [hp, hq]; exact ha x y hy)
    exact ⟨p', hp⟩
  choose g hg using hg
  refine ⟨i, g, fun a b e => hφ (by rw [← hg a, ← hg b, e]), hg, fun x y hxy => ?_⟩
  obtain ⟨p', q', e1, e2, h⟩ := F.together i (Sum.inl (g x)) (Sum.inl (g y)) (by rw [hg, hg]; exact hxy)
  cases e1; cases e2
  exact h

theorem closing_share (F : FinalProperties ν μ r f) {k k' : I} {i j : Fin n} (hij : i ≠ j)
    {p q : Fin n ⊕ Fin n} (hpq : (Crown n).Adj p q)
    (e0 : f k' (Sum.inl p) = f k (Sum.inl (Sum.inl i)))
    (e1 : f k' (Sum.inl q) = f k (Sum.inl (Sum.inr j))) :
    ∃ i' j', i' ≠ j' ∧ f k (ν i j) = f k' (ν i' j') ∧ f k (μ i j) = f k' (μ i' j') := by
  obtain ⟨c, hc, e⟩ := final_adj_cell (ν := ν) (μ := μ) hpq
  have hs : f k ∘ quad ν μ i j = f k' ∘ c := by
    refine F.ends _ (mem_cells (C := Quads ν μ) f ⟨i, j, hij, rfl⟩ k) _ (mem_cells f hc k') ?_
    rcases e with ⟨c0, c2⟩ | ⟨c0, c2⟩
    · exact Or.inl ⟨by rw [comp_apply, comp_apply, c0, e0]; rfl,
        by rw [comp_apply, comp_apply, c2, e1]; rfl⟩
    · exact Or.inr ⟨by rw [comp_apply, comp_apply, c2, e0]; rfl,
        by rw [comp_apply, comp_apply, c0, e1]; rfl⟩
  obtain ⟨i', j', h', rfl⟩ := hc
  exact ⟨i', j', h', congrFun hs 1, congrFun hs 3⟩

end GraphSection

section Placed

variable {n s : ℕ} {S : Finset (Fin s × Fin s)}

theorem place_base {e : S} {x : Fin n ⊕ Fin n} {b : Fin s ⊕ Fin s}
    (h : (place e x : Vertex n s S) = Sum.inl b) :
    (∃ i : Fin n, i.val = 0 ∧ x = Sum.inl i ∧ b = Sum.inl e.1.1) ∨
      ∃ j : Fin n, j.val = 1 ∧ x = Sum.inr j ∧ b = Sum.inr e.1.2 := by
  rcases x with i | j
  · by_cases hi : i.val = 0
    · simp only [place, hi, dite_true] at h
      exact Or.inl ⟨i, hi, rfl, (Sum.inl.inj h).symm⟩
    · simp only [place, hi, dite_false] at h
      cases h
  · by_cases hj : j.val = 1
    · simp only [place, hj, dite_true] at h
      exact Or.inr ⟨j, hj, rfl, (Sum.inl.inj h).symm⟩
    · simp only [place, hj, dite_false] at h
      cases h

theorem place_new {e : S} {x : Fin n ⊕ Fin n} (h : ¬ ∃ b, (place e x : Vertex n s S) = Sum.inl b) :
    ∃ y, y.1 = x ∧ (place e x : Vertex n s S) = Sum.inr (e, y) := by
  rcases x with i | j
  · by_cases hi : i.val = 0
    · exact absurd ⟨Sum.inl e.1.1, by simp only [place, hi, dite_true]⟩ h
    · exact ⟨⟨Sum.inl i, hi⟩, rfl, by simp only [place, hi, dite_false]⟩
  · by_cases hj : j.val = 1
    · exact absurd ⟨Sum.inr e.1.2, by simp only [place, hj, dite_true]⟩ h
    · exact ⟨⟨Sum.inr j, hj⟩, rfl, by simp only [place, hj, dite_false]⟩

theorem place_inj (e : S) : Injective (place e : Fin n ⊕ Fin n → Vertex n s S) := by
  intro x y h
  by_cases hx : ∃ b, (place e x : Vertex n s S) = Sum.inl b
  · obtain ⟨b, hb⟩ := hx
    rcases place_base hb with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;>
    rcases place_base (h.symm.trans hb) with ⟨j, hj, rfl, e⟩ | ⟨j, hj, rfl, e⟩
    · rw [Fin.ext (hi.trans hj.symm)]
    · cases e
    · cases e
    · rw [Fin.ext (hi.trans hj.symm)]
  · obtain ⟨x', rfl, hx'⟩ := place_new hx
    obtain ⟨y', rfl, hy'⟩ := place_new (fun ⟨b, hb⟩ => hx ⟨b, h.trans hb⟩)
    have := Sum.inr.inj (hx'.symm.trans (h.trans hy'))
    exact congrArg (fun q => q.2.1) this

theorem place_two {e e' : S} (hne : e ≠ e') {x y : Fin n ⊕ Fin n}
    (h : (place e x : Vertex n s S) = place e' y) : ∃ b, (place e x : Vertex n s S) = Sum.inl b := by
  by_contra hx
  obtain ⟨x', rfl, hx'⟩ := place_new hx
  obtain ⟨y', rfl, hy'⟩ := place_new (fun ⟨b, hb⟩ => hx ⟨b, h.trans hb⟩)
  exact hne (congrArg Prod.fst (Sum.inr.inj (hx'.symm.trans (h.trans hy'))))

def Ends (e : S) (x y : Fin s ⊕ Fin s) : Prop :=
  (x = Sum.inl e.1.1 ∧ y = Sum.inr e.1.2) ∨ (x = Sum.inr e.1.2 ∧ y = Sum.inl e.1.1)

variable {r : ℕ} {P I V : Type} {ν μ : Fin n → Fin n → Pt n P} {f : I → Pt n P → V}

theorem closing_placed (hT : Template ν μ) (F : FinalProperties ν μ r f) (hs : 4 ≤ s) (hn : 4 ≤ n)
    (φ : SimpleGraph.Copy (Pasted n S) (closingGraph f F.inj)) :
    ∃ k₀, ∃ g : Fin s ⊕ Fin s → Fin n ⊕ Fin n, Injective g ∧
      (∀ b, f k₀ (Sum.inl (g b)) = φ (Sum.inl b)) ∧
      (∀ i j, (Crown n).Adj (g (Sum.inl i)) (g (Sum.inr j))) ∧
      ∀ e : S, ∀ x y, Ends e x y → ∀ i₁ j₁, g x = Sum.inl i₁ → g y = Sum.inr j₁ →
        ∃ k i₂ j₂, i₂ ≠ j₂ ∧ f k₀ (ν i₁ j₁) = f k (ν i₂ j₂) ∧ f k₀ (μ i₁ j₁) = f k (μ i₂ j₂) ∧
          ∀ w, ∃ p, f k (Sum.inl w) = φ (place e p) := by
  have base : ∀ i j, (Pasted n S).Adj (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) := by
    intro i j
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => ?_, Or.inl (Or.inl ⟨i, j, rfl, rfl⟩)⟩
    cases h
  obtain ⟨k₀, g, hg, hg', hga⟩ := closing_copy hT F hs (φ := fun b => φ (Sum.inl b))
    (fun a b h => Sum.inl.inj (φ.injective h)) (by
      rintro x y (⟨i, j, -, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩)
      · exact φ.toHom.map_adj (base i j)
      · exact φ.toHom.map_adj (base j i).symm)
  have hadj : ∀ i j, (Crown n).Adj (g (Sum.inl i)) (g (Sum.inr j)) := fun i j =>
    hga _ _ (φ.toHom.map_adj (base i j))
  refine ⟨k₀, g, hg, hg', hadj, fun e x y hxy i₁ j₁ hx hy => ?_⟩
  obtain ⟨k, ge, hge, hge', -⟩ := closing_copy hT F hn (φ := fun p => φ (place e p))
    (fun a b h => place_inj e (φ.injective h)) (by
      intro x y h
      refine φ.toHom.map_adj ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun h' => h.ne (place_inj e h'), Or.inl (Or.inr ⟨e, x, y, h, rfl, rfl⟩)⟩))
  let ra : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  let rb : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
  have pa : (place e ra : Vertex n s S) = Sum.inl (Sum.inl e.1.1) := by simp [ra, place]
  have pb : (place e rb : Vertex n s S) = Sum.inl (Sum.inr e.1.2) := by simp [rb, place]
  have ea : f k (Sum.inl (ge ra)) = f k₀ (Sum.inl (g (Sum.inl e.1.1))) := by rw [hge', pa, hg']
  have eb : f k (Sum.inl (ge rb)) = f k₀ (Sum.inl (g (Sum.inr e.1.2))) := by rw [hge', pb, hg']
  have hij : i₁ ≠ j₁ := by
    have h : (Crown n).Adj (g x) (g y) := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj _ _
      · exact (hadj _ _).symm
    rw [hx, hy] at h
    rcases h with ⟨i, j, hij, h1, h2⟩ | ⟨i, j, hij, h1, h2⟩
    · cases h1; cases h2; exact hij
    · cases h1
  have hab : (Crown n).Adj (ge ra) (ge rb) := by
    obtain ⟨p', q', e1, e2, h⟩ := F.together k (Sum.inl (ge ra)) (Sum.inl (ge rb))
      (by rw [ea, eb, hg', hg']; exact φ.toHom.map_adj (base _ _))
    cases e1; cases e2
    exact h
  have sur : ∀ w, ∃ p, f k (Sum.inl w) = φ (place e p) := by
    intro w
    obtain ⟨p, rfl⟩ := Finite.surjective_of_injective hge w
    exact ⟨p, hge' p⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨i₂, j₂, h1, h2, h3⟩ := closing_share F hij hab (by rw [ea, hx]) (by rw [eb, hy])
    exact ⟨k, i₂, j₂, h1, h2, h3, sur⟩
  · obtain ⟨i₂, j₂, h1, h2, h3⟩ := closing_share F hij hab.symm (by rw [eb, hx]) (by rw [ea, hy])
    exact ⟨k, i₂, j₂, h1, h2, h3, sur⟩

theorem crown_sides {p q : Fin n ⊕ Fin n} (h : (Crown n).Adj p q) :
    (∃ i j, i ≠ j ∧ p = Sum.inl i ∧ q = Sum.inr j) ∨ ∃ i j, i ≠ j ∧ p = Sum.inr i ∧ q = Sum.inl j := h

theorem closing_sides {g : Fin s ⊕ Fin s → Fin n ⊕ Fin n} (hs : 0 < s)
    (ha : ∀ i j, (Crown n).Adj (g (Sum.inl i)) (g (Sum.inr j))) :
    ((∀ i, ∃ a, g (Sum.inl i) = Sum.inl a) ∧ ∀ j, ∃ b, g (Sum.inr j) = Sum.inr b) ∨
      ((∀ i, ∃ a, g (Sum.inl i) = Sum.inr a) ∧ ∀ j, ∃ b, g (Sum.inr j) = Sum.inl b) := by
  rcases crown_sides (ha ⟨0, hs⟩ ⟨0, hs⟩) with ⟨a, b, -, h1, h2⟩ | ⟨a, b, -, h1, h2⟩
  · left
    constructor
    · intro i
      rcases crown_sides (ha i ⟨0, hs⟩) with ⟨a', b', -, h, h'⟩ | ⟨a', b', -, h, h'⟩
      · exact ⟨a', h⟩
      · rw [h2] at h'; cases h'
    · intro j
      rcases crown_sides (ha ⟨0, hs⟩ j) with ⟨a', b', -, h, h'⟩ | ⟨a', b', -, h, h'⟩
      · exact ⟨b', h'⟩
      · rw [h1] at h; cases h
  · right
    constructor
    · intro i
      rcases crown_sides (ha i ⟨0, hs⟩) with ⟨a', b', -, h, h'⟩ | ⟨a', b', -, h, h'⟩
      · rw [h2] at h'; cases h'
      · exact ⟨a', h⟩
    · intro j
      rcases crown_sides (ha ⟨0, hs⟩ j) with ⟨a', b', -, h, h'⟩ | ⟨a', b', -, h, h'⟩
      · rw [h1] at h; cases h
      · exact ⟨b', h'⟩

theorem closing_partner {g : Fin s ⊕ Fin s → Fin n ⊕ Fin n} (hs : 0 < s)
    (ha : ∀ i j, (Crown n).Adj (g (Sum.inl i)) (g (Sum.inr j))) {x y : Fin s ⊕ Fin s} {i : Fin n}
    (hx : g x = Sum.inl i) (hy : g y = Sum.inr i) : False := by
  have key : (Crown n).Adj (g x) (g y) := by
    rcases closing_sides hs ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases x with x | x <;> rcases y with y | y
    · obtain ⟨a, e⟩ := h1 y; rw [hy] at e; cases e
    · exact ha _ _
    · obtain ⟨a, e⟩ := h2 x; rw [hx] at e; cases e
    · obtain ⟨a, e⟩ := h2 x; rw [hx] at e; cases e
    · obtain ⟨a, e⟩ := h1 x; rw [hx] at e; cases e
    · obtain ⟨a, e⟩ := h1 x; rw [hx] at e; cases e
    · exact (ha _ _).symm
    · obtain ⟨a, e⟩ := h2 y; rw [hy] at e; cases e
  rw [hx, hy] at key
  rcases key with ⟨a, b, hab, h1, h2⟩ | ⟨a, b, hab, h1, h2⟩
  · cases h1; cases h2; exact hab rfl
  · cases h1

theorem closing_count (π : Fin s × Fin s → Fin s) (z : S → V) (hz : Injective z) (F : Fin s → V)
    (w₁ w₂ : V) (h : ∀ e : S, z e = F (π e.1) ∨ z e = w₁ ∨ z e = w₂) :
    S.card ≤ (S.image π).card + 2 := by
  classical
  have h1 : (Finset.univ.image z).card = S.card := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_coe]
  have h2 : Finset.univ.image z ⊆ (S.image π).image F ∪ {w₁, w₂} := by
    intro v hv
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hv
    rcases h e with e' | e' | e'
    · exact Finset.mem_union_left _ (e' ▸ Finset.mem_image_of_mem F (Finset.mem_image_of_mem π e.2))
    · exact Finset.mem_union_right _ (by rw [e']; simp)
    · exact Finset.mem_union_right _ (by rw [e']; simp)
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le ((S.image π).image F) {w₁, w₂}
  have h5 : ((S.image π).image F).card ≤ (S.image π).card := Finset.card_image_le
  have h6 : ({w₁, w₂} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

theorem side_free {f : I → Pt n Bool → V} (F : FinalProperties sideν sideμ r f) (hs : 4 ≤ s)
    (hn : 4 ≤ n) (h1 : (S.image Prod.fst).card + 2 < S.card)
    (h2 : (S.image Prod.snd).card + 2 < S.card) : (Pasted n S).Free (closingGraph f F.inj) := by
  rintro ⟨φ⟩
  obtain ⟨k₀, g, hg, hg', ha, H⟩ := closing_placed (side_template (by omega)) F hs hn φ
  have hs0 : 0 < s := by omega
  have step : ∀ (e : S) (x y : Fin s ⊕ Fin s), Ends e x y → ∀ i₁ j₁, g x = Sum.inl i₁ →
      g y = Sum.inr j₁ → ∃ z, (z = f k₀ (Sum.inl (Sum.inr i₁)) ∨ z = f k₀ (Sum.inr false) ∨
        z = f k₀ (Sum.inr true)) ∧ (∃ p, z = φ (place e p)) ∧ ∀ b, z ≠ φ (Sum.inl b) := by
    intro e x y hxy i₁ j₁ hx hy
    obtain ⟨k, i₂, j₂, h12, e1, e2, sur⟩ := H e x y hxy i₁ j₁ hx hy
    have nb : ∀ b, f k₀ (Sum.inl (Sum.inr i₁)) ≠ φ (Sum.inl b) := by
      intro b hb
      rw [← hg'] at hb
      exact closing_partner hs0 ha hx (Sum.inl.inj (F.inj k₀ hb)).symm
    have nw : ∀ w b, f k₀ (Sum.inr w) ≠ φ (Sum.inl b) := by
      intro w b hb
      rw [← hg'] at hb
      cases F.inj k₀ hb
    have extra : ∀ z : Pt n Bool, z = Sum.inl (Sum.inr i₁) ∨ z = Sum.inr false ∨ z = Sum.inr true →
        (∃ p, f k₀ z = φ (place e p)) → ∃ z, (z = f k₀ (Sum.inl (Sum.inr i₁)) ∨
          z = f k₀ (Sum.inr false) ∨ z = f k₀ (Sum.inr true)) ∧ (∃ p, z = φ (place e p)) ∧
            ∀ b, z ≠ φ (Sum.inl b) := by
      rintro _ (rfl | rfl | rfl) hp
      · exact ⟨_, Or.inl rfl, hp, nb⟩
      · exact ⟨_, Or.inr (Or.inl rfl), hp, nw _⟩
      · exact ⟨_, Or.inr (Or.inr rfl), hp, nw _⟩
    have fν : sideν i₁ j₁ = Sum.inl (Sum.inr i₁) ∨ sideν i₁ j₁ = Sum.inr false ∨
        sideν i₁ j₁ = Sum.inr true := by unfold sideν; split_ifs <;> simp
    have fμ : sideμ i₁ j₁ = Sum.inl (Sum.inr i₁) ∨ sideμ i₁ j₁ = Sum.inr false ∨
        sideμ i₁ j₁ = Sum.inr true := by unfold sideμ; split_ifs <;> simp
    rcases side_cases h12 with ⟨-, a1, -⟩ | ⟨-, -, a2⟩
    · obtain ⟨p, hp⟩ := sur (Sum.inr i₂)
      exact extra _ fν ⟨p, by rw [e1, a1, hp]⟩
    · obtain ⟨p, hp⟩ := sur (Sum.inr i₂)
      exact extra _ fμ ⟨p, by rw [e2, a2, hp]⟩
  have inj : ∀ z : S → V, (∀ e, (∃ p, z e = φ (place e p)) ∧ ∀ b, z e ≠ φ (Sum.inl b)) →
      Injective z := by
    intro z hz e e' h
    by_contra hne
    obtain ⟨⟨p, hp⟩, hb⟩ := hz e
    obtain ⟨⟨p', hp'⟩, -⟩ := hz e'
    obtain ⟨b, hb'⟩ := place_two hne (φ.injective (hp.symm.trans (h.trans hp')))
    exact hb b (hp.trans (by rw [hb']))
  rcases closing_sides hs0 ha with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · choose α hα using hA
    choose β hβ using hB
    choose z hz hz' using fun e : S => step e _ _ (Or.inl ⟨rfl, rfl⟩) _ _ (hα e.1.1) (hβ e.1.2)
    have := closing_count Prod.fst z (inj z hz') (fun i => f k₀ (Sum.inl (Sum.inr (α i)))) _ _ hz
    omega
  · choose α hα using hA
    choose β hβ using hB
    choose z hz hz' using fun e : S => step e _ _ (Or.inr ⟨rfl, rfl⟩) _ _ (hβ e.1.2) (hα e.1.1)
    have := closing_count Prod.snd z (inj z hz') (fun i => f k₀ (Sum.inl (Sum.inr (β i)))) _ _ hz
    omega

theorem edge_ends {x y : Fin s ⊕ Fin s} (h : (EdgeGraph S).Adj x y) : ∃ e : S, Ends e x y := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨i, j, hS, rfl, rfl⟩ | ⟨i, j, hS, rfl, rfl⟩
  · exact ⟨⟨(i, j), hS⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(i, j), hS⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem ends_unique {e : S} {x y y' : Fin s ⊕ Fin s} (h : Ends e x y) (h' : Ends e x y') : y = y' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rfl
  · cases h
  · cases h
  · rfl

def idx : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => i.val) fun j => j.val

theorem up_free {f : I → Pt n (Fin n) → V} (F : FinalProperties upν upμ r f) (hs : 4 ≤ s)
    (hn : 4 ≤ n) (hc : ¬ (EdgeGraph S).IsAcyclic) : (Pasted n S).Free (closingGraph f F.inj) := by
  classical
  rintro ⟨φ⟩
  obtain ⟨k₀, g, hg, hg', ha, H⟩ := closing_placed (up_template (by omega)) F hs hn φ
  have hs0 : 0 < s := by omega
  have hidx : ∀ x y, idx (g x) = idx (g y) → x = y := by
    intro x y h
    rcases hx : g x with i | i <;> rcases hy : g y with j | j <;> rw [hx, hy] at h <;>
      have h : i = j := Fin.ext h
    · exact hg (by rw [hx, hy, h])
    · exact (closing_partner hs0 ha hx (h ▸ hy)).elim
    · exact (closing_partner hs0 ha hy (h ▸ hx)).elim
    · exact hg (by rw [hx, hy, h])
  have step : ∀ x y, (EdgeGraph S).Adj x y → idx (g y) < idx (g x) → ∃ e : S, Ends e x y ∧
      ∃ p, f k₀ (Sum.inl (Sum.swap (g x))) = φ (place e p) := by
    intro x y hxy hlt
    obtain ⟨e, he⟩ := edge_ends hxy
    refine ⟨e, he, ?_⟩
    have he' : Ends e y x := he.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
    have fin : ∀ k i₂ j₂, i₂ ≠ j₂ → f k₀ (Sum.inl (Sum.swap (g x))) = f k (upν i₂ j₂) →
        (∀ w, ∃ p, f k (Sum.inl w) = φ (place e p)) →
        ∃ p, f k₀ (Sum.inl (Sum.swap (g x))) = φ (place e p) := by
      intro k i₂ j₂ h12 e1 sur
      rcases up_cases h12 with ⟨-, a⟩ | ⟨-, a⟩ <;> rw [e1, a] <;> exact sur _
    have hadj : (Crown n).Adj (g x) (g y) := by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha _ _
      · exact (ha _ _).symm
    rcases crown_sides hadj with ⟨i, j, hij, hx, hy⟩ | ⟨j, i, hij, hx, hy⟩
    · obtain ⟨k, i₂, j₂, h12, e1, -, sur⟩ := H e x y he i j hx hy
      have hlt : j < i := by rw [hx, hy] at hlt; exact hlt
      refine fin k i₂ j₂ h12 ?_ sur
      rw [← e1, hx, show upν i j = Sum.inl (Sum.inr i) from ite_eq_right hlt.asymm]
      rfl
    · obtain ⟨k, i₂, j₂, h12, e1, -, sur⟩ := H e y x he' i j hy hx
      have hlt : i < j := by rw [hx, hy] at hlt; exact hlt
      refine fin k i₂ j₂ h12 ?_ sur
      rw [← e1, hx, show upν i j = Sum.inl (Sum.inl j) from ite_eq_left hlt]
      rfl
  unfold SimpleGraph.IsAcyclic at hc
  push Not at hc
  obtain ⟨v, c, hc⟩ := hc
  obtain ⟨x, hx, hmax⟩ := c.support.toFinset.exists_max_image (fun x => idx (g x))
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hx
  have hc' := hc.rotate hx
  have hv : ∀ y, y ∈ (c.rotate x hx).support → (EdgeGraph S).Adj x y → idx (g y) < idx (g x) := by
    intro y hy hxy
    refine lt_of_le_of_ne (hmax y (List.mem_toFinset.2
      ((SimpleGraph.Walk.mem_support_rotate_iff c x hx).1 hy))) (fun e => hxy.ne (hidx _ _ e).symm)
  have a1 := (c.rotate x hx).adj_snd hc'.not_nil
  have a2 := ((c.rotate x hx).adj_penultimate hc'.not_nil).symm
  obtain ⟨e, he, p, hp⟩ := step _ _ a1 (hv _ ((c.rotate x hx).getVert_mem_support _) a1)
  obtain ⟨e', he', p', hp'⟩ := step _ _ a2 (hv _ ((c.rotate x hx).getVert_mem_support _) a2)
  have hne : e ≠ e' := by
    rintro rfl
    exact hc'.snd_ne_penultimate (ends_unique he he')
  obtain ⟨b, hb⟩ := place_two hne (φ.injective (hp.symm.trans hp'))
  rw [hb, ← hg'] at hp
  have h := Sum.inl.inj (F.inj k₀ hp)
  have hb : b = x := by
    refine hidx _ _ ?_
    rw [← h]
    rcases g x with i | i <;> rfl
  subst hb
  rcases hb : g b with i | i <;> rw [hb] at h <;> cases h

theorem pasted_bipartite : (Pasted n S).IsBipartite := by
  let side : Vertex n s S → Fin 2 := Sum.elim (Sum.elim (fun _ => 0) fun _ => 1)
    fun x => Sum.elim (fun _ => 0) (fun _ => 1) x.2.1
  have hp : ∀ (e : S) (x : Fin n ⊕ Fin n),
      side (place e x) = Sum.elim (fun _ => 0) (fun _ => 1) x := by
    rintro e (i | j)
    · by_cases hi : i.val = 0 <;> simp [place, hi, side]
    · by_cases hj : j.val = 1 <;> simp [place, hj, side]
  have key : ∀ v w : Vertex n s S, ((∃ i j, v = Sum.inl (Sum.inl i) ∧ w = Sum.inl (Sum.inr j)) ∨
      ∃ e : S, ∃ x y, (Crown n).Adj x y ∧ v = place e x ∧ w = place e y) → side v ≠ side w := by
    rintro _ _ (⟨i, j, rfl, rfl⟩ | ⟨e, x, y, h, rfl, rfl⟩)
    · exact (by decide : (0 : Fin 2) ≠ 1)
    · rw [hp, hp]
      rcases h with ⟨i, j, -, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩
      · exact (by decide : (0 : Fin 2) ≠ 1)
      · exact (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨SimpleGraph.Coloring.mk side ?_⟩
  intro v w h
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
  · exact key v w h
  · exact (key w v h).symm

theorem closing_cycle (hn : 4 ≤ n) : ¬ (Crown n).IsAcyclic := by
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

end Placed

universe u

theorem is_pair {s : ℕ} (hs : 4 ≤ s) (S : Finset (Fin s × Fin s)) (hS : ¬ Forced S) (n : ℕ)
    (hn : 4 ≤ n) :
    FiniteHalf (Pasted n S) (Crown n) ∧ CountableHalf.{u} (Pasted n S) (Crown n) := by
  refine ⟨fun R hR => ?_, countable_half pasted_bipartite (closing_cycle hn)⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  by_cases hc : (EdgeGraph S).IsAcyclic
  · obtain ⟨V, I, f, hV, F⟩ := system_holds (side_template (by omega : 2 ≤ n))
      ⟨_, _, _, h01, rfl⟩ hR
    have h : ¬ (S.card ≤ (S.image Prod.fst).card + 2 ∨ S.card ≤ (S.image Prod.snd).card + 2) :=
      fun h => hS ⟨hc, h⟩
    rw [not_or, not_le, not_le] at h
    exact ⟨V, hV, closingGraph f F.inj, side_free F hs hn h.1 h.2, closing_mono hR F⟩
  · obtain ⟨V, I, f, hV, F⟩ := system_holds (up_template (by omega : 2 ≤ n))
      ⟨_, _, _, h01, rfl⟩ hR
    exact ⟨V, hV, closingGraph f F.inj, up_free F hs hn hc, closing_mono hR F⟩

end Erdos596.PastedCrowns.Positive

namespace Erdos596.PastedCrowns

open SimpleGraph

universe u

namespace Negative

theorem pair_head {K : Type} [Fintype K] [DecidableEq K] (l : ℕ) :
    ∃ N, ∀ {n : ℕ} (S : Finset (Fin n)) (χ : Fin n → Fin n → K), N ≤ S.card →
      ∃ H ⊆ S, H.card = l ∧ ∃ g : Fin n → K, ∀ x ∈ H, ∀ y ∈ H, x < y → χ x y = g x := by
  induction l with
  | zero => exact ⟨0, fun S χ _ => ⟨∅, by simp, rfl, fun x => χ x x, by simp⟩⟩
  | succ l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨Fintype.card K * N + 1, fun {n} S χ hS => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hmin⟩ : ∃ x ∈ S, ∀ y ∈ S, x ≤ y :=
      ⟨S.min' hne, S.min'_mem hne, fun y hy => S.min'_le y hy⟩
    obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := S.erase x)
      (t := Finset.univ) (f := χ x) (n := N) (fun _ _ => Finset.mem_univ _)
      ⟨χ x x, Finset.mem_univ _⟩ (by rw [Finset.card_univ, Finset.card_erase_of_mem hx]; omega)
    obtain ⟨H, h1, h2, g, hg⟩ := hN _ χ hc
    have h3 : ∀ y ∈ H, y ∈ S ∧ x < y ∧ χ x y = c := fun y hy => by
      have h4 := Finset.mem_filter.1 (h1 hy)
      have h5 := Finset.mem_erase.1 h4.1
      exact ⟨h5.2, lt_of_le_of_ne (hmin y h5.2) (Ne.symm h5.1), h4.2⟩
    refine ⟨insert x H, Finset.insert_subset hx fun y hy => (h3 y hy).1, ?_,
      Function.update g x c, ?_⟩
    · rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (h3 x h).2.1, h2]
    · intro y hy z hz hyz
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · rw [Function.update_self]
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact (lt_irrefl _ hyz).elim
        · exact (h3 z hz').2.2
      · rw [Function.update_of_ne (h3 y hy').2.1.ne']
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact (lt_asymm hyz (h3 y hy').2.1).elim
        · exact hg y hy' z hz' hyz

theorem pair_ramsey {K : Type} [Fintype K] [Nonempty K] (q : ℕ) :
    ∃ N, ∀ n, N ≤ n → ∀ χ : Fin n → Fin n → K, ∃ ι : Fin q → Fin n, StrictMono ι ∧
      ∃ c, ∀ i j, i < j → χ (ι i) (ι j) = c := by
  classical
  obtain ⟨N, hN⟩ := pair_head (K := K) (Fintype.card K * q)
  refine ⟨N, fun n hn χ => ?_⟩
  obtain ⟨H, -, h2, g, hg⟩ := hN Finset.univ χ (by simpa using hn)
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := H)
    (t := Finset.univ) (f := g) (n := q) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty (by rw [Finset.card_univ, h2])
  obtain ⟨H', h3, h4⟩ := Finset.exists_subset_card_eq hc
  refine ⟨H'.orderEmbOfFin h4, (H'.orderEmbOfFin h4).strictMono, c, fun i j hij => ?_⟩
  have h5 := Finset.mem_filter.1 (h3 (H'.orderEmbOfFin_mem h4 i))
  have h6 := Finset.mem_filter.1 (h3 (H'.orderEmbOfFin_mem h4 j))
  rw [hg _ h5.1 _ h6.1 ((H'.orderEmbOfFin h4).strictMono hij), h5.2]

def Rich {V : Type u} (M : ℕ) (A : Set (Finset V)) (Z : Finset V) : Prop :=
  ∀ X : Finset V, X.card ≤ M → ∃ B ∈ A, ∀ x ∈ B, x ∈ X → x ∈ Z

theorem kernel (M k : ℕ) : ∃ g : ℕ, ∀ {V : Type u} (A : Set (Finset V)), (∀ B ∈ A, B.card ≤ k) →
    ∃ T : Finset V, T.card ≤ g ∧ ∀ B ∈ A, ∃ Z ⊆ B, Z ⊆ T ∧ Rich M A Z := by
  classical
  induction k with
  | zero =>
    refine ⟨0, fun A hA => ⟨∅, by simp, fun B hB => ⟨∅, by simp, by simp, fun X _ => ⟨B, hB, ?_⟩⟩⟩⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 (hA B hB))]
    simp
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨M + M * g, fun {V} A hA => ?_⟩
    by_cases h0 : Rich M A ∅
    · exact ⟨∅, by simp, fun B _ => ⟨∅, by simp, by simp, h0⟩⟩
    · simp only [Rich, not_forall, not_exists, not_and] at h0
      obtain ⟨X, hX, hX'⟩ := h0
      have link := fun x : V => hg {B | ∃ C ∈ A, x ∈ C ∧ B = C.erase x} (by
        rintro _ ⟨C, hC, hx, rfl⟩
        have := hA C hC
        rw [Finset.card_erase_of_mem hx]
        omega)
      choose T hT hT' using link
      refine ⟨X ∪ X.biUnion T, ?_, fun B hB => ?_⟩
      · calc _ ≤ X.card + (X.biUnion T).card := Finset.card_union_le _ _
          _ ≤ X.card + X.card * g := by
            gcongr; exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hT x
          _ ≤ _ := by gcongr
      · obtain ⟨x, hxB, hxX⟩ : ∃ x ∈ B, x ∈ X := by
          by_contra! h
          obtain ⟨x, hx, hx', -⟩ := hX' B hB
          exact h x hx hx'
        obtain ⟨Z, h1, h2, h3⟩ := hT' x _ ⟨B, hB, hxB, rfl⟩
        refine ⟨insert x Z, Finset.insert_subset hxB fun y hy => Finset.mem_of_mem_erase (h1 hy),
          Finset.insert_subset (Finset.mem_union_left _ hxX) fun y hy =>
            Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hxX, h2 hy⟩), fun X' hX'' => ?_⟩
        obtain ⟨_, ⟨C, hC, hxC, rfl⟩, h4⟩ := h3 X' hX''
        refine ⟨C, hC, fun y hy hy' => ?_⟩
        by_cases hyx : y = x
        · exact hyx ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h4 y (Finset.mem_erase.2 ⟨hyx, hy⟩) hy')

theorem finite_colouring (D : ℕ) {E : Type u} [DecidableEq E] (o : E → Finset E)
    (ho : ∀ e, (o e).card ≤ D) (S : Finset E) :
    ∃ c : E → Fin (2 * D + 1), ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → e' ∈ o e → c e ≠ c e' := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain rfl | hS := S.eq_empty_or_nonempty
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨x, hx, hd⟩ : ∃ x ∈ S, (S.filter fun e => x ∈ o e).card ≤ D := by
      by_contra! h
      have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := S)
        (fun e x => x ∈ o e)
      have h2 : ∑ e ∈ S, (S.bipartiteAbove (fun e x => x ∈ o e) e).card ≤ S.card * D :=
        Finset.sum_le_card_nsmul _ _ _ fun e _ =>
          (Finset.card_le_card fun y hy => (Finset.mem_filter.1 hy).2).trans (ho e)
      have h3 : S.card • (D + 1) ≤ ∑ x ∈ S, (S.bipartiteBelow (fun e x => x ∈ o e) x).card :=
        Finset.card_nsmul_le_sum _ _ _ fun x hx => h x hx
      have := hS.card_pos
      rw [smul_eq_mul] at h3
      nlinarith
    obtain ⟨c, hc⟩ := ih _ (Finset.erase_ssubset hx)
    obtain ⟨k, hk⟩ : ∃ k, k ∉ (o x ∪ S.filter fun e => x ∈ o e).image c := by
      by_contra! h
      have h1 := Finset.card_le_card (fun k _ => h k : (Finset.univ : Finset (Fin (2 * D + 1))) ⊆ _)
      have h2 := Finset.card_image_le (s := o x ∪ S.filter fun e => x ∈ o e) (f := c)
      have h3 := Finset.card_union_le (o x) (S.filter fun e => x ∈ o e)
      have := ho x
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, not_exists, not_and] at hk
    refine ⟨Function.update c x k, fun e he e' he' hne ho' => ?_⟩
    grind [Function.update_apply]

theorem colouring (D : ℕ) {E : Type u} (o : E → Finset E) (ho : ∀ e, (o e).card ≤ D) :
    ∃ c : E → Fin (2 * D + 1), ∀ e e', e ≠ e' → e' ∈ o e → c e ≠ c e' := by
  classical
  choose f hf using finite_colouring D o ho
  obtain ⟨c, hc⟩ := Finset.rado_selection f
  refine ⟨c, fun e e' hne he' => ?_⟩
  obtain ⟨t, ht, h⟩ := hc {e, e'}
  rw [h e (by simp), h e' (by simp)]
  exact hf t e (ht (by simp)) e' (ht (by simp)) hne he'

theorem pick {s : ℕ} (hs : 2 ≤ s) (S : Finset (Fin s × Fin s))
    (hS : S.card ≤ (S.image Prod.fst).card + 2) :
    ∃ g₁ g₂ : Fin s × Fin s, g₁.2 ≠ g₂.2 ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ g₁ → e ≠ g₂ → e' ≠ g₁ → e' ≠ g₂ → e.1 = e'.1 → e = e' := by
  classical
  obtain ⟨T, hT, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := Prod.fst)
    (S : Set (Fin s × Fin s)) (S.image Prod.fst) (by simp [Set.SurjOn])
  have hTS : T ⊆ S := by exact_mod_cast hT
  have hc : (S \ T).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hTS]
    have := Finset.card_image_of_injOn hinj
    rw [himg] at this
    omega
  have hother : ∀ y : Fin s, ∃ y', y ≠ y' := fun y => by
    by_cases h : y.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [e] at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [e] at h⟩
  have hT2 : ∀ e ∈ S, e ∉ S \ T → e ∈ T := fun e he h => by
    by_contra h'
    exact h (Finset.mem_sdiff.2 ⟨he, h'⟩)
  obtain ⟨u, v, huv, hS'⟩ : ∃ u v, (u = v ∨ (u ≠ v ∧ v ∈ S \ T)) ∧ S \ T ⊆ {u, v} := by
    rcases Nat.lt_or_ge (S \ T).card 2 with h | h
    · by_cases h0 : (S \ T).Nonempty
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.1
          (le_antisymm (by omega : (S \ T).card ≤ 1) (Finset.card_pos.2 h0))
        exact ⟨u, u, Or.inl rfl, by simp [hu]⟩
      · have z : Fin s × Fin s := (⟨0, by omega⟩, ⟨0, by omega⟩)
        exact ⟨z, z, Or.inl rfl, by simp [Finset.not_nonempty_iff_eq_empty.1 h0]⟩
    · obtain ⟨u, v, huv, h2⟩ := Finset.card_eq_two.1 (le_antisymm hc h)
      exact ⟨u, v, Or.inr ⟨huv, by simp [h2]⟩, h2.le⟩
  have hmem : ∀ e ∈ S, e ≠ u → e ≠ v → e ∈ T := fun e he h1 h2 => hT2 e he fun h => by
    have := hS' h
    simp [h1, h2] at this
  rcases huv with rfl | ⟨huv, hv⟩
  · obtain ⟨y, hy⟩ := hother u.2
    exact ⟨u, (u.1, y), hy, fun e he e' he' h1 _ h3 _ h5 =>
      hinj (hmem e he h1 h1) (hmem e' he' h3 h3) h5⟩
  · by_cases h2 : u.2 = v.2
    · have hv1 : v.1 ∈ T.image Prod.fst := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hv).1
      obtain ⟨t, ht, htv⟩ := Finset.mem_image.1 hv1
      have htne : t ≠ v := fun h => (Finset.mem_sdiff.1 hv).2 (h ▸ ht)
      refine ⟨u, t, fun h => htne (Prod.ext htv (h.symm.trans h2)), ?_⟩
      intro e he e' he' h3 h4 h5 h6 h7
      by_cases hev : e = v <;> by_cases hev' : e' = v
      · rw [hev, hev']
      · exact (h6 (hinj (hmem e' he' h5 hev') ht (by rw [← h7, hev, htv]))).elim
      · exact (h4 (hinj (hmem e he h3 hev) ht (by rw [h7, hev', htv]))).elim
      · exact hinj (hmem e he h3 hev) (hmem e' he' h5 hev') h7
    · exact ⟨u, v, h2, fun e he e' he' h1 h2 h3 h4 h5 =>
        hinj (hmem e he h1 h2) (hmem e' he' h3 h4) h5⟩

theorem earlier_unique {V : Type} {G : SimpleGraph V} (hG : G.IsAcyclic) {r u v : V}
    (hr : G.Reachable r v) (huv : G.Adj u v) (hd : G.dist r u < G.dist r v)
    {p : G.Walk r v} (hp : p.IsPath) (hl : p.length = G.dist r v) : u = p.penultimate := by
  refine hG.eq_penultimate_of_adj_end hp huv.symm ?_
  by_contra h
  obtain ⟨q, hq, hq'⟩ := (hr.trans huv.symm.reachable).exists_path_of_dist
  have := congrArg Walk.length (Subtype.ext_iff.1 ((hG.subsingleton_path r u).elim ⟨q, hq⟩
    ⟨_, hp.concat h huv.symm⟩))
  simp only [Walk.length_concat] at this
  omega

theorem forest_index {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ idx : V → ℕ, idx.Injective ∧ (∀ v, idx v < Fintype.card V * Fintype.card V) ∧
      ∀ u u' v, G.Adj u v → G.Adj u' v → idx u < idx v → idx u' < idx v → u = u' := by
  classical
  let r : V → V := fun v => (G.connectedComponentMk v).out
  have hr : ∀ v, G.Reachable (r v) v := fun v =>
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  have hrr : ∀ u v, G.Adj u v → r u = r v := fun u v h => by
    simp only [r, ConnectedComponent.sound h.reachable]
  let d : V → ℕ := fun v => G.dist (r v) v
  have hd : ∀ v, d v < Fintype.card V := fun v => by
    obtain ⟨p, hp, hl⟩ := (hr v).exists_path_of_dist
    have := hp.length_lt
    simp only [d]
    omega
  let c := Fintype.equivFin V
  have hlt : ∀ u v, G.Adj u v → d u * Fintype.card V + c u < d v * Fintype.card V + c v →
      d u < d v := fun u v h h' => by
    have h1 : d u ≠ d v := by
      have := hG.dist_ne_of_adj h (hr u)
      simp only [d, ← hrr u v h]
      exact this
    by_contra h2
    have h3 : d v + 1 ≤ d u := by omega
    have h4 := Nat.mul_le_mul_right (Fintype.card V) h3
    have := (c v).isLt
    rw [Nat.add_mul] at h4
    omega
  refine ⟨fun v => d v * Fintype.card V + c v, fun u v h => ?_, fun v => ?_, ?_⟩
  · have h1 := congrArg (· % Fintype.card V) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (c u).isLt,
      Nat.mod_eq_of_lt (c v).isLt] at h1
    exact c.injective (Fin.ext h1)
  · have h1 := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt (hd v))
    have := (c v).isLt
    rw [Nat.succ_mul] at h1
    simp only
    omega
  · intro u u' v h h' hu hu'
    obtain ⟨p, hp, hl⟩ := (hr v).exists_path_of_dist
    have h1 := hlt u v h hu
    have h2 := hlt u' v h' hu'
    simp only [d, hrr u v h, hrr u' v h'] at h1 h2
    exact (earlier_unique hG (hr v) h h1 hp hl).trans (earlier_unique hG (hr v) h' h2 hp hl).symm

def Emb {W : Type u} (n : ℕ) (H : SimpleGraph W) (ψ : Fin n ⊕ Fin n → W) : Prop :=
  ψ.Injective ∧ ∀ x y, (Crown n).Adj x y → H.Adj (ψ x) (ψ y)

theorem crown_lr {n : ℕ} {i j : Fin n} : (Crown n).Adj (Sum.inl i) (Sum.inr j) ↔ i ≠ j := by
  simp [Crown]

theorem crown_rl {n : ℕ} {i j : Fin n} : (Crown n).Adj (Sum.inr i) (Sum.inl j) ↔ i ≠ j := by
  simp [Crown]

theorem crown_ll {n : ℕ} {i j : Fin n} : ¬ (Crown n).Adj (Sum.inl i) (Sum.inl j) := by
  simp [Crown]

theorem crown_rr {n : ℕ} {i j : Fin n} : ¬ (Crown n).Adj (Sum.inr i) (Sum.inr j) := by
  simp [Crown]

theorem perm_pair {n : ℕ} (o l i j : Fin n) (hol : o ≠ l) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin n), π o = i ∧ π l = j := by
  refine ⟨(Equiv.swap o i).trans (Equiv.swap (Equiv.swap o i l) j), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hol ?_) hij
    exact (Equiv.swap o i).injective ((Equiv.swap_apply_left o i).trans h)
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem arc {W : Type u} {n : ℕ} (hn : 2 ≤ n) {H : SimpleGraph W} {ψ : Fin n ⊕ Fin n → W}
    (hψ : Emb n H ψ) {x y : Fin n ⊕ Fin n} (hxy : (Crown n).Adj x y) :
    ∃ ψ', Emb n H ψ' ∧ ψ' (Sum.inl ⟨0, by omega⟩) = ψ x ∧ ψ' (Sum.inr ⟨1, by omega⟩) = ψ y ∧
      ∀ z, ∃ z', ψ' z = ψ z' := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  rcases hxy with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · obtain ⟨π, h1, h2⟩ := perm_pair _ _ i j h01 hij
    refine ⟨fun z => ψ (Sum.map π π z), ⟨hψ.1.comp (π.injective.sumMap π.injective), ?_⟩,
      by simp [h1], by simp [h2], fun z => ⟨_, rfl⟩⟩
    rintro (a | a) (b | b) h
    · exact (crown_ll h).elim
    · exact hψ.2 _ _ (crown_lr.2 fun e => crown_lr.1 h (π.injective e))
    · exact hψ.2 _ _ (crown_rl.2 fun e => crown_rl.1 h (π.injective e))
    · exact (crown_rr h).elim
  · obtain ⟨π, h1, h2⟩ := perm_pair _ _ i j h01 hij
    refine ⟨fun z => ψ (Sum.map π π z).swap,
      ⟨hψ.1.comp (Sum.swap_leftInverse.injective.comp (π.injective.sumMap π.injective)), ?_⟩,
      by simp [h1], by simp [h2], fun z => ⟨_, rfl⟩⟩
    rintro (a | a) (b | b) h
    · exact (crown_ll h).elim
    · exact hψ.2 _ _ (crown_rl.2 fun e => crown_lr.1 h (π.injective e))
    · exact hψ.2 _ _ (crown_lr.2 fun e => crown_rl.1 h (π.injective e))
    · exact (crown_rr h).elim

def fam {W : Type u} (n : ℕ) (H : SimpleGraph W) (e : Sym2 W) : Set (Finset W) :=
  {A | ∃ ψ, Emb n H ψ ∧ ∃ x y, (Crown n).Adj x y ∧ s(ψ x, ψ y) = e ∧
    ∀ w, w ∈ A ↔ (∃ z, ψ z = w) ∧ w ∉ e}

theorem rich_copy {W : Type u} {n M : ℕ} (hn : 2 ≤ n) {H : SimpleGraph W} {u v : W} {Z : Finset W}
    (h : Rich M (fam n H s(u, v)) Z) (X : Finset W) (hX : X.card ≤ M) :
    ∃ ψ, Emb n H ψ ∧ ψ (Sum.inl ⟨0, by omega⟩) = u ∧ ψ (Sum.inr ⟨1, by omega⟩) = v ∧
      ∀ z, ψ z ∈ X → ψ z ∈ Z ∨ ψ z = u ∨ ψ z = v := by
  obtain ⟨A, ⟨ψ, hψ, x, y, hxy, he, hA⟩, hAX⟩ := h X hX
  have key : ∀ x y, (Crown n).Adj x y → ψ x = u → ψ y = v →
      ∃ ψ, Emb n H ψ ∧ ψ (Sum.inl ⟨0, by omega⟩) = u ∧ ψ (Sum.inr ⟨1, by omega⟩) = v ∧
        ∀ z, ψ z ∈ X → ψ z ∈ Z ∨ ψ z = u ∨ ψ z = v := by
    intro x y hxy hx hy
    obtain ⟨ψ', h1, h2, h3, h4⟩ := arc hn hψ hxy
    refine ⟨ψ', h1, h2.trans hx, h3.trans hy, fun z hz => ?_⟩
    obtain ⟨z', hz'⟩ := h4 z
    by_cases h5 : ψ' z ∈ s(u, v)
    · exact Or.inr (Sym2.mem_iff.1 h5)
    · exact Or.inl (hAX _ ((hA _).2 ⟨⟨z', hz'.symm⟩, h5⟩) hz)
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key x y hxy h1 h2
  · exact key y x hxy.symm h2 h1

theorem embed {n s : ℕ} (hn : 2 ≤ n) {W : Type u} {H : SimpleGraph W} (S : Finset (Fin s × Fin s))
    (p q : Fin s → W) (hp : p.Injective) (hq : q.Injective) (hpq : ∀ i j, H.Adj (p i) (q j))
    (Z : Fin s × Fin s → Finset W) (hZ : ∀ e ∈ S, (Z e).card ≤ 1)
    (hr : ∀ e ∈ S, Rich (2 * s + s * s + s * s * (2 * n)) (fam n H s(p e.1, q e.2)) (Z e))
    (hZp : ∀ e ∈ S, ∀ i, p i ∉ Z e ∧ q i ∉ Z e)
    (hZd : ∀ e ∈ S, ∀ e' ∈ S, ∀ w, w ∈ Z e → w ∈ Z e' → e = e') :
    (Pasted n S).IsContained H := by
  classical
  let P : Finset W := (Finset.univ.image p ∪ Finset.univ.image q) ∪ S.biUnion Z
  have hSc : S.card ≤ s * s := by simpa using Finset.card_le_univ S
  have hP : P.card ≤ 2 * s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q) (S.biUnion Z)
    have h2 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have h3 := Finset.card_image_le (s := Finset.univ) (f := p)
    have h4 := Finset.card_image_le (s := Finset.univ) (f := q)
    have h5 := Finset.card_biUnion_le_card_mul S Z 1 hZ
    simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
    simp only [P]
    omega
  have hPp : ∀ i, p i ∈ P := fun i => by simp [P]
  have hPq : ∀ i, q i ∈ P := fun i => by simp [P]
  have hPZ : ∀ e ∈ S, ∀ w ∈ Z e, w ∈ P := fun e he w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hw⟩)
  have claim : ∀ U ⊆ S, ∃ ψ : Fin s × Fin s → Fin n ⊕ Fin n → W, ∀ e ∈ U,
      (Emb n H (ψ e) ∧ ψ e (Sum.inl ⟨0, by omega⟩) = p e.1 ∧ ψ e (Sum.inr ⟨1, by omega⟩) = q e.2 ∧
        ∀ z, ψ e z ∈ P → ψ e z ∈ Z e ∨ ψ e z = p e.1 ∨ ψ e z = q e.2) ∧
      ∀ e' ∈ U, e ≠ e' → ∀ x y, ψ e x = ψ e' y → ∃ i, ψ e x = p i ∨ ψ e x = q i := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨fun e _ => p e.1, by simp⟩
    | insert e U he ih =>
      intro hU
      obtain ⟨ψ, hψ⟩ := ih fun x hx => hU (Finset.mem_insert_of_mem hx)
      have heS := hU (Finset.mem_insert_self e U)
      have hUc : U.card ≤ s * s :=
        (Finset.card_le_card fun x hx => hU (Finset.mem_insert_of_mem hx)).trans hSc
      have hX : (P ∪ U.biUnion fun e' => Finset.univ.image (ψ e')).card ≤
          2 * s + s * s + s * s * (2 * n) := by
        have h1 := Finset.card_union_le P (U.biUnion fun e' => Finset.univ.image (ψ e'))
        have h2 := Finset.card_biUnion_le_card_mul U (fun e' => Finset.univ.image (ψ e')) (2 * n)
          fun e' _ => Finset.card_image_le.trans (by simp; omega)
        have h3 := Nat.mul_le_mul_right (2 * n) hUc
        omega
      obtain ⟨θ, h1, h2, h3, h4⟩ := rich_copy hn (hr e heS) _ hX
      have hne : ∀ e' ∈ U, e' ≠ e := fun e' he' h => he (h ▸ he')
      have cross : ∀ e' ∈ U, ∀ x y, θ x = ψ e' y → ∃ i, θ x = p i ∨ θ x = q i := by
        intro e' he' x y hxy
        have h5 : θ x ∈ U.biUnion fun e' => Finset.univ.image (ψ e') :=
          Finset.mem_biUnion.2 ⟨e', he', Finset.mem_image.2 ⟨y, Finset.mem_univ _, hxy.symm⟩⟩
        rcases h4 x (Finset.mem_union_right _ h5) with h6 | h6 | h6
        · have h7 := hPZ e heS _ h6
          rw [hxy] at h7
          rcases (hψ e' he').1.2.2.2 y h7 with h8 | h8 | h8
          · rw [← hxy] at h8
            exact (hne e' he' (hZd e' (hU (Finset.mem_insert_of_mem he')) e heS _ h8 h6)).elim
          · exact ⟨_, Or.inl (hxy.trans h8)⟩
          · exact ⟨_, Or.inr (hxy.trans h8)⟩
        · exact ⟨_, Or.inl h6⟩
        · exact ⟨_, Or.inr h6⟩
      refine ⟨Function.update ψ e θ, fun e₁ he₁ => ?_⟩
      rcases Finset.mem_insert.1 he₁ with rfl | he₁'
      · rw [Function.update_self]
        refine ⟨⟨h1, h2, h3, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩, ?_⟩
        intro e' he' hee' x y hxy
        have he'' := (Finset.mem_insert.1 he').resolve_left (Ne.symm hee')
        rw [Function.update_of_ne (hne _ he'')] at hxy
        exact cross e' he'' x y hxy
      · rw [Function.update_of_ne (hne _ he₁')]
        refine ⟨(hψ e₁ he₁').1, fun e' he' hee' x y hxy => ?_⟩
        rcases Finset.mem_insert.1 he' with rfl | he''
        · rw [Function.update_self] at hxy
          rw [hxy]
          exact cross e₁ he₁' y x hxy.symm
        · rw [Function.update_of_ne (hne _ he'')] at hxy
          exact (hψ e₁ he₁').2 e' he'' hee' x y hxy
  obtain ⟨ψ, hψ⟩ := claim S (Finset.Subset.refl _)
  let Φ : Vertex n s S → W := Sum.elim (Sum.elim p q) fun z => ψ z.1.1 z.2.1
  have hplace : ∀ (e : S) x, Φ (place e x) = ψ e.1 x := by
    rintro e (i | j)
    · by_cases h : i.val = 0
      · have h1 : i = ⟨0, by omega⟩ := Fin.ext h
        simp only [place, h, dite_eq_left, Φ, Sum.elim_inl]
        rw [h1]
        exact (hψ e.1 e.2).1.2.1.symm
      · simp [place, h, Φ]
    · by_cases h : j.val = 1
      · have h1 : j = ⟨1, by omega⟩ := Fin.ext h
        simp only [place, h, dite_eq_left, Φ, Sum.elim_inl, Sum.elim_inr]
        rw [h1]
        exact (hψ e.1 e.2).1.2.2.1.symm
      · simp [place, h, Φ]
  have hcore : ∀ (e : S) (x : {x : Fin n ⊕ Fin n // ¬ Root x}) i, ψ e.1 x.1 ≠ p i ∧ ψ e.1 x.1 ≠ q i := by
    intro e x i
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hψ e.1 e.2
    have h5 : ψ e.1 x.1 ≠ p e.1.1 := fun h => x.2 (by
      rw [h1.1 (h.trans h2.symm)]; rfl)
    have h6 : ψ e.1 x.1 ≠ q e.1.2 := fun h => x.2 (by
      rw [h1.1 (h.trans h3.symm)]; rfl)
    constructor
    · intro h
      rcases h4 x.1 (h ▸ hPp i) with h7 | h7 | h7
      · exact (hZp e.1 e.2 i).1 (h ▸ h7)
      · exact h5 h7
      · exact h6 h7
    · intro h
      rcases h4 x.1 (h ▸ hPq i) with h7 | h7 | h7
      · exact (hZp e.1 e.2 i).2 (h ▸ h7)
      · exact h5 h7
      · exact h6 h7
  have hinj : Φ.Injective := by
    rintro ((i | i) | ⟨e, x⟩) ((j | j) | ⟨e', x'⟩) h
    · rw [hp h]
    · exact ((hpq i j).ne h).elim
    · exact ((hcore e' x' i).1 h.symm).elim
    · exact ((hpq j i).ne h.symm).elim
    · rw [hq h]
    · exact ((hcore e' x' i).2 h.symm).elim
    · exact ((hcore e x j).1 h).elim
    · exact ((hcore e x j).2 h).elim
    · by_cases hee : e.1 = e'.1
      · obtain rfl := Subtype.ext hee
        exact congrArg (fun x => Sum.inr (e, x)) (Subtype.ext ((hψ e.1 e.2).1.1.1 h))
      · obtain ⟨i, h1 | h1⟩ := (hψ e.1 e.2).2 e'.1 e'.2 hee x.1 x'.1 h
        · exact ((hcore e x i).1 h1).elim
        · exact ((hcore e x i).2 h1).elim
  have hrel : ∀ v w, ((∃ i j, v = Sum.inl (Sum.inl i) ∧ w = Sum.inl (Sum.inr j)) ∨
      ∃ e : S, ∃ x y, (Crown n).Adj x y ∧ v = place e x ∧ w = place e y) → H.Adj (Φ v) (Φ w) := by
    rintro v w (⟨i, j, rfl, rfl⟩ | ⟨e, x, y, hxy, rfl, rfl⟩)
    · exact hpq i j
    · rw [hplace, hplace]
      exact (hψ e.1 e.2).1.1.2 x y hxy
  refine ⟨⟨⟨Φ, ?_⟩, hinj⟩⟩
  intro v w hvw
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 hvw).2 with h | h
  · exact hrel v w h
  · exact (hrel w v h).symm

def Placed {W : Type u} {s : ℕ} (H : SimpleGraph W) (P : W → W → W → Prop)
    (S : Finset (Fin s × Fin s)) : Prop :=
  ∃ (p q : Fin s → W) (w : Fin s × Fin s → W), p.Injective ∧ q.Injective ∧
    (∀ i j, H.Adj (p i) (q j)) ∧ (∀ e ∈ S, P (p e.1) (q e.2) (w e)) ∧
    (∀ e ∈ S, ∀ i, w e ≠ p i ∧ w e ≠ q i) ∧ ∀ e ∈ S, ∀ e' ∈ S, w e = w e' → e = e'

theorem placed_swap {W : Type u} {s : ℕ} {H : SimpleGraph W} {P : W → W → W → Prop}
    (hP : ∀ u v w, P u v w → P v u w) {S : Finset (Fin s × Fin s)}
    (h : Placed H P (S.image Prod.swap)) : Placed H P S := by
  obtain ⟨p, q, w, h1, h2, h3, h4, h5, h6⟩ := h
  have hm : ∀ e ∈ S, e.swap ∈ S.image Prod.swap := fun e he => Finset.mem_image_of_mem _ he
  exact ⟨q, p, fun e => w e.swap, h2, h1, fun i j => (h3 j i).symm,
    fun e he => hP _ _ _ (h4 _ (hm e he)), fun e he i => ⟨(h5 _ (hm e he) i).2, (h5 _ (hm e he) i).1⟩,
    fun e he e' he' h => Prod.swap_injective (h6 _ (hm e he) _ (hm e' he') h)⟩

theorem placed_forest {W : Type u} {s N : ℕ} {H : SimpleGraph W} {P : W → W → W → Prop}
    (a b : Fin N → W) (ha : a.Injective) (hb : b.Injective) (hab : ∀ i j, a i ≠ b j)
    (hadj : ∀ i j, i ≠ j → H.Adj (a i) (b j)) (r : Fin N → Fin N → Prop)
    (hr : ∀ i j, i ≠ j → r i j ∨ r j i)
    (h1 : ∀ i j, i ≠ j → r i j → P (a i) (b j) (a j))
    (h2 : ∀ i j, i ≠ j → r j i → P (a i) (b j) (b i)) (S : Finset (Fin s × Fin s))
    (idx : Fin s ⊕ Fin s → Fin N) (hidx : idx.Injective)
    (hS : ∀ u u' v, (EdgeGraph S).Adj u v → (EdgeGraph S).Adj u' v → r (idx u) (idx v) →
      r (idx u') (idx v) → u = u') : Placed H P S := by
  classical
  have hne : ∀ i j, idx (Sum.inl i) ≠ idx (Sum.inr j) := fun i j h => by simpa using hidx h
  have hE : ∀ e ∈ S, (EdgeGraph S).Adj (Sum.inl e.1) (Sum.inr e.2) := fun e he =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp, Or.inl ⟨e.1, e.2, he, rfl, rfl⟩⟩
  refine ⟨fun i => a (idx (Sum.inl i)), fun j => b (idx (Sum.inr j)), fun e =>
    if r (idx (Sum.inl e.1)) (idx (Sum.inr e.2)) then a (idx (Sum.inr e.2))
    else b (idx (Sum.inl e.1)), fun i j h => by simpa using hidx (ha h),
    fun i j h => by simpa using hidx (hb h), fun i j => hadj _ _ (hne i j), ?_, ?_, ?_⟩
  · intro e _
    dsimp only
    split_ifs with h
    · exact h1 _ _ (hne _ _) h
    · exact h2 _ _ (hne _ _) ((hr _ _ (hne _ _)).resolve_left h)
  · intro e _ i
    dsimp only
    split_ifs with h
    · exact ⟨fun h' => hne i e.2 (ha h').symm, hab _ _⟩
    · exact ⟨(hab _ _).symm, fun h' => hne e.1 i (hb h')⟩
  · intro e he e' he' h
    dsimp only at h
    split_ifs at h with h3 h4 h4
    · have h5 : e.2 = e'.2 := by simpa using hidx (ha h)
      have h6 := hS (Sum.inl e.1) (Sum.inl e'.1) (Sum.inr e.2) (hE e he) (h5 ▸ hE e' he') h3 (h5 ▸ h4)
      exact Prod.ext (by simpa using h6) h5
    · exact (hab _ _ h).elim
    · exact (hab _ _ h.symm).elim
    · have h5 : e.1 = e'.1 := by simpa using hidx (hb h)
      have h6 := hS (Sum.inr e.2) (Sum.inr e'.2) (Sum.inl e.1) (hE e he).symm
        (h5 ▸ (hE e' he').symm) ((hr _ _ (hne _ _)).resolve_left h3)
        (h5 ▸ (hr _ _ (hne _ _)).resolve_left h4)
      exact Prod.ext h5 (by simpa using h6)

def Mid {W : Type u} (r : W → W → Prop) (u v w : W) : Prop := (r u w ∧ r w v) ∨ (r v w ∧ r w u)

def Aft {W : Type u} (r : W → W → Prop) (u v w : W) : Prop := r u w ∧ r v w

theorem placed_side {W : Type u} {s N : ℕ} (hs : 2 ≤ s) (hN : 3 * s ≤ N) {H : SimpleGraph W}
    {P : W → W → W → Prop} (a b : Fin N → W) (ha : a.Injective) (hb : b.Injective)
    (hab : ∀ i j, a i ≠ b j) (hadj : ∀ i j, i ≠ j → H.Adj (a i) (b j)) (r : W → W → Prop)
    (tr : ∀ x y z, r x y → r y z → r x z) (irr : ∀ x, ¬ r x x)
    (h1 : ∀ i, r (a i) (b i)) (h2 : ∀ i j, i < j → r (b i) (b j))
    (h3 : ∀ i j, i ≠ j → P (a i) (b j) (b i))
    (h4 : ∀ i j w, i ≠ j → P (a i) (b j) w → w = b i ∨ ∀ k, w ≠ a k ∧ w ≠ b k)
    (hmid : ∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Mid r (a i) (b j) w) →
      ∃ w, P (a k) (b l) w ∧ Mid r (a k) (b l) w)
    (haft : ∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Aft r (a i) (b j) w) →
      ∃ w, P (a k) (b l) w ∧ Aft r (a k) (b l) w)
    (S : Finset (Fin s × Fin s)) (hS : S.card ≤ (S.image Prod.fst).card + 2) : Placed H P S := by
  classical
  obtain ⟨g₁, g₂, hg, hpick⟩ := pick hs S hS
  have h01 : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by simp
  have long : ∀ i j, i < j → ∃ w, P (a i) (b j) w ∧ (∀ k, w ≠ a k ∧ w ≠ b k) ∧ r (b j) w := by
    intro i j hij
    obtain ⟨w, hw, hw1, hw2⟩ := haft _ _ i j h01.ne' hij.ne ⟨_, h3 _ _ h01.ne', h1 _, h2 _ _ h01⟩
    refine ⟨w, hw, (h4 i j w hij.ne hw).resolve_left ?_, hw2⟩
    rintro rfl
    exact irr _ (tr _ _ _ (h2 i j hij) hw2)
  have short : ∀ i j, j < i → ∃ w, P (a i) (b j) w ∧ (∀ k, w ≠ a k ∧ w ≠ b k) ∧ r w (b i) := by
    intro i j hij
    obtain ⟨w, hw, hw1⟩ := hmid _ _ i j h01.ne hij.ne' ⟨_, h3 _ _ h01.ne, Or.inl ⟨h1 _, h2 _ _ h01⟩⟩
    have hw2 : r w (b i) := by
      rcases hw1 with h | h
      · exact tr _ _ _ h.2 (h2 j i hij)
      · exact tr _ _ _ h.2 (h1 i)
    exact ⟨w, hw, (h4 i j w hij.ne' hw).resolve_left fun h => irr _ (h ▸ hw2), hw2⟩
  let f : Fin s → Fin N := fun x => ⟨s + x, by omega⟩
  let g : Fin s → Fin N := fun y => if y = g₁.2 then ⟨2 * s + y, by omega⟩ else ⟨y, by omega⟩
  have hf : ∀ x x', f x = f x' → x = x' := fun x x' h => by
    have := Fin.ext_iff.1 h
    simp only [f] at this
    exact Fin.ext (by omega)
  have hgi : ∀ y y', g y = g y' → y = y' := fun y y' h => by
    have := Fin.ext_iff.1 h
    simp only [g] at this
    split_ifs at this <;> simp only at this <;> exact Fin.ext (by omega)
  have hfg : ∀ x y, f x ≠ g y := fun x y h => by
    have := Fin.ext_iff.1 h
    simp only [f, g] at this
    split_ifs at this <;> simp only at this <;> omega
  have hl : ∀ x, f x < g g₁.2 := fun x => by
    simp only [f, g, ite_eq_left, Fin.lt_def]
    omega
  have hsh : ∀ x, g g₂.2 < f x := fun x => by
    simp only [f, g, ite_eq_right (Ne.symm hg), Fin.lt_def]
    omega
  obtain ⟨w₁, hw1, hw1', hw1''⟩ := long _ _ (hl g₁.1)
  obtain ⟨w₂, hw2, hw2', hw2''⟩ := short _ _ (hsh g₂.1)
  have hww : w₁ ≠ w₂ := fun h => irr w₂ (by
    have := tr _ _ _ (tr _ _ _ hw2'' (h2 _ _ (hl g₂.1))) hw1''
    rwa [h] at this)
  have hgg : g₂ ≠ g₁ := fun h => hg (h ▸ rfl)
  refine ⟨fun i => a (f i), fun j => b (g j), fun e => if e = g₁ then w₁ else if e = g₂ then w₂
    else b (f e.1), fun i j h => hf _ _ (ha h), fun i j h => hgi _ _ (hb h),
    fun i j => hadj _ _ (hfg i j), ?_, ?_, ?_⟩
  · intro e _
    dsimp only
    split_ifs with h h'
    · exact h ▸ hw1
    · exact h' ▸ hw2
    · exact h3 _ _ (hfg _ _)
  · intro e _ i
    dsimp only
    split_ifs with h h'
    · exact ⟨(hw1' _).1, (hw1' _).2⟩
    · exact ⟨(hw2' _).1, (hw2' _).2⟩
    · exact ⟨(hab _ _).symm, fun h => hfg _ _ (hb h)⟩
  · intro e he e' he' h
    dsimp only at h
    split_ifs at h with c1 c2 c3 c4 c5 c6 c7 c8
    · exact c1.trans c2.symm
    · exact (hww h).elim
    · exact ((hw1' _).2 h).elim
    · exact (hww h.symm).elim
    · exact c4.trans c6.symm
    · exact ((hw2' _).2 h).elim
    · exact ((hw1' _).2 h.symm).elim
    · exact ((hw2' _).2 h.symm).elim
    · exact hpick e he e' he' (by assumption) (by assumption) (by assumption) (by assumption)
        (hf _ _ (hb h))

theorem placed_side_all {W : Type u} [LinearOrder W] {s N : ℕ} (hs : 2 ≤ s) (hN : 3 * s ≤ N)
    {H : SimpleGraph W} {P : W → W → W → Prop} (a b : Fin N → W) (ha : a.Injective)
    (hb : b.Injective) (hab : ∀ i j, a i ≠ b j) (hadj : ∀ i j, i ≠ j → H.Adj (a i) (b j))
    (h1 : (∀ i, a i < b i) ∨ ∀ i, b i < a i)
    (h2 : (∀ i j, i < j → b i < b j) ∨ ∀ i j, i < j → b j < b i)
    (h3 : ∀ i j, i ≠ j → P (a i) (b j) (b i))
    (h4 : ∀ i j w, i ≠ j → P (a i) (b j) w → w = b i ∨ ∀ k, w ≠ a k ∧ w ≠ b k)
    (hmid : ∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Mid (· < ·) (a i) (b j) w) →
      ∃ w, P (a k) (b l) w ∧ Mid (· < ·) (a k) (b l) w)
    (haft : ∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Aft (· < ·) (a i) (b j) w) →
      ∃ w, P (a k) (b l) w ∧ Aft (· < ·) (a k) (b l) w)
    (hbef : ∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Aft (· > ·) (a i) (b j) w) →
      ∃ w, P (a k) (b l) w ∧ Aft (· > ·) (a k) (b l) w)
    (S : Finset (Fin s × Fin s)) (hS : S.card ≤ (S.image Prod.fst).card + 2) : Placed H P S := by
  have hflip : ∀ u v w : W, Mid (· > ·) u v w ↔ Mid (· < ·) u v w := fun u v w => by
    simp only [Mid, gt_iff_lt]
    tauto
  have go : ∀ (r : W → W → Prop), (∀ x y z, r x y → r y z → r x z) → (∀ x, ¬ r x x) →
      ∀ ρ : Fin N → Fin N, ρ.Injective → (∀ i, r (a i) (b i)) →
      (∀ i j, i < j → r (b (ρ i)) (b (ρ j))) →
      (∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Mid r (a i) (b j) w) →
        ∃ w, P (a k) (b l) w ∧ Mid r (a k) (b l) w) →
      (∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Aft r (a i) (b j) w) →
        ∃ w, P (a k) (b l) w ∧ Aft r (a k) (b l) w) → Placed H P S := by
    intro r tr irr ρ hρ h5 h6 h7 h8
    exact placed_side hs hN (fun i => a (ρ i)) (fun i => b (ρ i)) (ha.comp hρ) (hb.comp hρ)
      (fun i j => hab _ _) (fun i j h => hadj _ _ (hρ.ne h)) r tr irr (fun i => h5 _) h6
      (fun i j h => h3 _ _ (hρ.ne h))
      (fun i j w h hw => (h4 _ _ w (hρ.ne h) hw).imp_right fun h' k => h' _)
      (fun i j k l h h' => h7 _ _ _ _ (hρ.ne h) (hρ.ne h'))
      (fun i j k l h h' => h8 _ _ _ _ (hρ.ne h) (hρ.ne h')) S hS
  have hrev : ∀ i j : Fin N, i < j → j.rev < i.rev := fun i j h => Fin.rev_lt_rev.2 h
  have hmid' : ∀ i j k l, i ≠ j → k ≠ l → (∃ w, P (a i) (b j) w ∧ Mid (· > ·) (a i) (b j) w) →
      ∃ w, P (a k) (b l) w ∧ Mid (· > ·) (a k) (b l) w := by
    simp only [hflip]
    exact hmid
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact go (· < ·) (fun _ _ _ => lt_trans) lt_irrefl id Function.injective_id h1 h2 hmid haft
  · exact go (· < ·) (fun _ _ _ => lt_trans) lt_irrefl Fin.rev Fin.rev_injective h1
      (fun i j h => h2 _ _ (hrev i j h)) hmid haft
  · exact go (· > ·) (fun _ _ _ => gt_trans) lt_irrefl Fin.rev Fin.rev_injective h1
      (fun i j h => h2 _ _ (hrev i j h)) hmid' hbef
  · exact go (· > ·) (fun _ _ _ => gt_trans) lt_irrefl id Function.injective_id h1 h2 hmid' hbef

theorem homogeneous_placed {W : Type u} [LinearOrder W] {s n : ℕ} (hs : 4 ≤ s) {H : SimpleGraph W}
    {P : W → W → W → Prop} (hP : ∀ u v w, P u v w → P v u w) {φ : Fin n ⊕ Fin n → W}
    (hφ : Emb n H φ) (S : Finset (Fin s × Fin s)) (hS : Forced S)
    (hram : ∀ χ : Fin n → Fin n → Bool × Bool × Bool × Bool × Bool,
      ∃ ι : Fin (2 * s * (2 * s) + 3 * s + 1) → Fin n, StrictMono ι ∧
        ∃ c, ∀ i j, i < j → χ (ι i) (ι j) = c)
    (dich : ∀ i j, i ≠ j → (P (φ (Sum.inl i)) (φ (Sum.inr j)) (φ (Sum.inr i)) ∧
        ∀ z, P (φ (Sum.inl i)) (φ (Sum.inr j)) (φ z) → z = Sum.inr i) ∨
      (P (φ (Sum.inl i)) (φ (Sum.inr j)) (φ (Sum.inl j)) ∧
        ∀ z, P (φ (Sum.inl i)) (φ (Sum.inr j)) (φ z) → z = Sum.inl j))
    (hmid : ∀ x y x' y', (Crown n).Adj x y → (Crown n).Adj x' y' →
      (∃ w, P (φ x) (φ y) w ∧ Mid (· < ·) (φ x) (φ y) w) →
      ∃ w, P (φ x') (φ y') w ∧ Mid (· < ·) (φ x') (φ y') w)
    (haft : ∀ x y x' y', (Crown n).Adj x y → (Crown n).Adj x' y' →
      (∃ w, P (φ x) (φ y) w ∧ Aft (· < ·) (φ x) (φ y) w) →
      ∃ w, P (φ x') (φ y') w ∧ Aft (· < ·) (φ x') (φ y') w)
    (hbef : ∀ x y x' y', (Crown n).Adj x y → (Crown n).Adj x' y' →
      (∃ w, P (φ x) (φ y) w ∧ Aft (· > ·) (φ x) (φ y) w) →
      ∃ w, P (φ x') (φ y') w ∧ Aft (· > ·) (φ x') (φ y') w) : Placed H P S := by
  classical
  let pt : Fin n → Fin n → Prop := fun i j => P (φ (Sum.inl i)) (φ (Sum.inr j)) (φ (Sum.inr i))
  obtain ⟨ι, hι, ⟨c₁, c₂, c₃, c₄, c₅⟩, hc⟩ := hram fun i j => (decide (pt i j), decide (pt j i),
    decide (φ (Sum.inr i) < φ (Sum.inr j)), decide (φ (Sum.inl i) < φ (Sum.inl j)),
    decide (φ (Sum.inl i) < φ (Sum.inr i)))
  simp only [Prod.mk.injEq] at hc
  let κ : Fin (2 * s * (2 * s) + 3 * s) → Fin n := fun i => ι i.castSucc
  have hκ : κ.Injective := fun i j h => Fin.castSucc_injective _ (hι.injective h)
  let a := fun i => φ (Sum.inl (κ i))
  let b := fun i => φ (Sum.inr (κ i))
  have ha : a.Injective := fun i j h => hκ (Sum.inl_injective (hφ.1 h))
  have hb : b.Injective := fun i j h => hκ (Sum.inr_injective (hφ.1 h))
  have hab : ∀ i j, a i ≠ b j := fun i j h => by simpa using hφ.1 h
  have hcr : ∀ i j, i ≠ j → (Crown n).Adj (Sum.inl (κ i)) (Sum.inr (κ j)) := fun i j h =>
    crown_lr.2 (hκ.ne h)
  have hcr' : ∀ i j, i ≠ j → (Crown n).Adj (Sum.inr (κ i)) (Sum.inl (κ j)) := fun i j h =>
    crown_rl.2 (hκ.ne h)
  have hadj : ∀ i j, i ≠ j → H.Adj (a i) (b j) := fun i j h => hφ.2 _ _ (hcr i j h)
  have hc' : ∀ i j : Fin (2 * s * (2 * s) + 3 * s), i < j → i.castSucc < j.castSucc := fun i j h => h
  have e1 : ∀ i j, i < j → (pt (κ i) (κ j) ↔ c₁ = true) := fun i j h => by
    rw [← (hc _ _ (hc' i j h)).1, decide_eq_true_iff]
  have e2 : ∀ i j, i < j → (pt (κ j) (κ i) ↔ c₂ = true) := fun i j h => by
    rw [← (hc _ _ (hc' i j h)).2.1, decide_eq_true_iff]
  have e3 : ∀ i j, i < j → (b i < b j ↔ c₃ = true) := fun i j h => by
    rw [← (hc _ _ (hc' i j h)).2.2.1, decide_eq_true_iff]
  have e4 : ∀ i j, i < j → (a i < a j ↔ c₄ = true) := fun i j h => by
    rw [← (hc _ _ (hc' i j h)).2.2.2.1, decide_eq_true_iff]
  have e5 : ∀ i, (a i < b i ↔ c₅ = true) := fun i => by
    rw [← (hc _ _ (Fin.castSucc_lt_last i)).2.2.2.2, decide_eq_true_iff]
  have mono : ∀ (f : Fin (2 * s * (2 * s) + 3 * s) → W), f.Injective → ∀ c : Bool,
      (∀ i j, i < j → (f i < f j ↔ c = true)) →
      (∀ i j, i < j → f i < f j) ∨ ∀ i j, i < j → f j < f i := by
    rintro f hf (_ | _) h
    · exact Or.inr fun i j hij => lt_of_le_of_ne (not_lt.1 fun h' => by simpa using (h i j hij).1 h')
        (hf.ne hij.ne')
    · exact Or.inl fun i j hij => (h i j hij).2 rfl
  have hab' : (∀ i, a i < b i) ∨ ∀ i, b i < a i := by
    rcases c₅ with _ | _
    · exact Or.inr fun i => lt_of_le_of_ne (not_lt.1 fun h' => by simpa using (e5 i).1 h')
        (hab i i).symm
    · exact Or.inl fun i => (e5 i).2 rfl
  have hpt : ∀ i j, i ≠ j → pt (κ i) (κ j) → P (a i) (b j) (b i) ∧
      ∀ z, P (a i) (b j) (φ z) → z = Sum.inr (κ i) := by
    intro i j hij h
    refine ⟨h, ?_⟩
    rcases dich _ _ (hκ.ne hij) with h' | h'
    · exact h'.2
    · exact (by simpa using h'.2 _ h : False).elim
  have hnpt : ∀ i j, i ≠ j → ¬ pt (κ i) (κ j) → P (a i) (b j) (a j) ∧
      ∀ z, P (a i) (b j) (φ z) → z = Sum.inl (κ j) := by
    intro i j hij h
    exact (dich _ _ (hκ.ne hij)).resolve_left fun h' => h h'.1
  have hcard : 2 * s * (2 * s) ≤ 2 * s * (2 * s) + 3 * s := by omega
  have hswap1 : ((S.image Prod.swap).image Prod.fst).card = (S.image Prod.snd).card := by
    rw [Finset.image_image]
    rfl
  have hswap2 : (S.image Prod.swap).card = S.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have side : ∀ (a b : Fin (2 * s * (2 * s) + 3 * s) → W),
      (∀ S : Finset (Fin s × Fin s), S.card ≤ (S.image Prod.fst).card + 2 → Placed H P S) →
      Placed H P S := by
    intro _ _ h
    rcases hS.2 with h' | h'
    · exact h S h'
    · exact placed_swap hP (h _ (by rw [hswap1, hswap2]; exact h'))
  obtain ⟨idx, hidx, hlt, hun⟩ := forest_index hS.1
  have hcV : Fintype.card (Fin s ⊕ Fin s) = 2 * s := by simp; omega
  rw [hcV] at hlt
  let jdx : Fin s ⊕ Fin s → Fin (2 * s * (2 * s) + 3 * s) := fun v => ⟨idx v, (hlt v).trans_le hcard⟩
  have hjdx : jdx.Injective := fun u v h => hidx (Fin.ext_iff.1 h)
  rcases c₁ with _ | _ <;> rcases c₂ with _ | _
  · have h3 : ∀ i j, i ≠ j → ¬ pt (κ i) (κ j) := fun i j hij h => by
      rcases lt_or_gt_of_ne hij with h' | h'
      · simpa using (e1 i j h').1 h
      · simpa using (e2 j i h').1 h
    refine side a b fun S' hS' => placed_side_all (by omega) (by omega) b a hb ha
      (fun i j => (hab j i).symm) (fun i j h => (hadj j i h.symm).symm) hab'.symm (mono a ha c₄ e4)
      (fun i j h => hP _ _ _ (hnpt j i h.symm (h3 _ _ h.symm)).1) ?_
      (fun i j k l h h' => hmid _ _ _ _ (hcr' i j h) (hcr' k l h'))
      (fun i j k l h h' => haft _ _ _ _ (hcr' i j h) (hcr' k l h'))
      (fun i j k l h h' => hbef _ _ _ _ (hcr' i j h) (hcr' k l h')) S' hS'
    intro i j w hij hw
    by_cases hz : ∃ z, φ z = w
    · obtain ⟨z, rfl⟩ := hz
      exact Or.inl (congrArg φ ((hnpt j i hij.symm (h3 _ _ hij.symm)).2 z (hP _ _ _ hw)))
    · exact Or.inr fun k => ⟨fun h => hz ⟨_, h.symm⟩, fun h => hz ⟨_, h.symm⟩⟩
  · refine placed_forest a b ha hb hab hadj (· < ·) (fun i j h => lt_or_gt_of_ne h)
      (fun i j h h' => (hnpt i j h fun h'' => by simpa using (e1 i j h').1 h'').1)
      (fun i j h h' => (e2 j i h').2 rfl) S jdx hjdx fun u u' v h h' h1 h2 => ?_
    exact hun u u' v h h' h1 h2
  · refine placed_forest a b ha hb hab hadj (· > ·) (fun i j h => (lt_or_gt_of_ne h).symm)
      (fun i j h h' => (hnpt i j h fun h'' => by simpa using (e2 j i h').1 h'').1)
      (fun i j h h' => (e1 i j h').2 rfl) S (fun v => (jdx v).rev)
      (Fin.rev_injective.comp hjdx) fun u u' v h h' h1 h2 => ?_
    exact hun u u' v h h' (Fin.rev_lt_rev.1 h1) (Fin.rev_lt_rev.1 h2)
  · have h3 : ∀ i j, i ≠ j → pt (κ i) (κ j) := fun i j hij => by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact (e1 i j h').2 rfl
      · exact (e2 j i h').2 rfl
    refine side a b fun S' hS' => placed_side_all (by omega) (by omega) a b ha hb hab hadj hab'
      (mono b hb c₃ e3) (fun i j h => (hpt i j h (h3 _ _ h)).1) ?_
      (fun i j k l h h' => hmid _ _ _ _ (hcr i j h) (hcr k l h'))
      (fun i j k l h h' => haft _ _ _ _ (hcr i j h) (hcr k l h'))
      (fun i j k l h h' => hbef _ _ _ _ (hcr i j h) (hcr k l h')) S' hS'
    intro i j w hij hw
    by_cases hz : ∃ z, φ z = w
    · obtain ⟨z, rfl⟩ := hz
      exact Or.inl (congrArg φ ((hpt i j hij (h3 _ _ hij)).2 z hw))
    · exact Or.inr fun k => ⟨fun h => hz ⟨_, h.symm⟩, fun h => hz ⟨_, h.symm⟩⟩

def Pt {W : Type u} (T : Sym2 W → Finset W) (M n : ℕ) (H : SimpleGraph W) (e : Sym2 W) (w : W) :
    Prop :=
  w ∈ T e ∧ w ∉ e ∧ Rich M (fam n H e) {w}

theorem mono_facts {W : Type u} {n M : ℕ} {H : SimpleGraph W} {T : Sym2 W → Finset W}
    (hT : ∀ e, ∀ B ∈ fam n H e, ∃ Z ⊆ B, Z ⊆ T e ∧ Rich M (fam n H e) Z) {γ : Type} (c : Sym2 W → γ)
    (hc : ∀ e x y, e ≠ s(x, y) → (x ∈ T e ∨ x ∈ e) → (y ∈ T e ∨ y ∈ e) → c e ≠ c s(x, y))
    {φ : Fin n ⊕ Fin n → W} (hφ : Emb n H φ) (k : γ)
    (hk : ∀ x y, (Crown n).Adj x y → c s(φ x, φ y) = k) {i j : Fin n} (hij : i ≠ j) :
    Rich M (fam n H s(φ (Sum.inl i), φ (Sum.inr j))) ∅ ∨
      (Pt T M n H s(φ (Sum.inl i), φ (Sum.inr j)) (φ (Sum.inr i)) ∧
        ∀ z, Pt T M n H s(φ (Sum.inl i), φ (Sum.inr j)) (φ z) → z = Sum.inr i) ∨
      (Pt T M n H s(φ (Sum.inl i), φ (Sum.inr j)) (φ (Sum.inl j)) ∧
        ∀ z, Pt T M n H s(φ (Sum.inl i), φ (Sum.inr j)) (φ z) → z = Sum.inl j) := by
  classical
  have h0 := hk _ _ (crown_lr.2 hij)
  have F1 : ∀ z, φ z ∈ T s(φ (Sum.inl i), φ (Sum.inr j)) →
      φ z ∉ s(φ (Sum.inl i), φ (Sum.inr j)) → z = Sum.inr i ∨ z = Sum.inl j := by
    rintro (m | m) h1 h2
    · by_cases hm : m = j
      · exact Or.inr (hm ▸ rfl)
      · exact (hc _ (φ (Sum.inl m)) (φ (Sum.inr j)) (fun h => h2 (by rw [h]; exact Sym2.mem_mk_left _ _))
          (Or.inl h1) (Or.inr (Sym2.mem_mk_right _ _))
          (h0.trans (hk _ _ (crown_lr.2 hm)).symm)).elim
    · by_cases hm : i = m
      · exact Or.inl (hm ▸ rfl)
      · exact (hc _ (φ (Sum.inl i)) (φ (Sum.inr m)) (fun h => h2 (by rw [h]; exact Sym2.mem_mk_right _ _))
          (Or.inr (Sym2.mem_mk_left _ _)) (Or.inl h1)
          (h0.trans (hk _ _ (crown_lr.2 hm)).symm)).elim
  have F2 : φ (Sum.inr i) ∈ T s(φ (Sum.inl i), φ (Sum.inr j)) →
      φ (Sum.inl j) ∈ T s(φ (Sum.inl i), φ (Sum.inr j)) → False := by
    intro h1 h2
    refine hc _ (φ (Sum.inl j)) (φ (Sum.inr i)) (fun h => ?_) (Or.inl h2) (Or.inl h1)
      (h0.trans (hk _ _ (crown_lr.2 hij.symm)).symm)
    have h3 : φ (Sum.inl i) ∈ s(φ (Sum.inl j), φ (Sum.inr i)) := h ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h3 with h4 | h4
    · exact hij (Sum.inl_injective (hφ.1 h4))
    · simpa using hφ.1 h4
  obtain ⟨Z, h1, h2, h3⟩ := hT s(φ (Sum.inl i), φ (Sum.inr j))
    ((Finset.univ.image φ).filter fun w => w ∉ s(φ (Sum.inl i), φ (Sum.inr j)))
    ⟨φ, hφ, _, _, crown_lr.2 hij, rfl, fun w => by simp⟩
  have hZ : ∀ w ∈ Z, (∃ z, φ z = w) ∧ w ∉ s(φ (Sum.inl i), φ (Sum.inr j)) := fun w hw => by
    have := Finset.mem_filter.1 (h1 hw)
    exact ⟨by simpa using this.1, this.2⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact Or.inl h3
  right
  obtain ⟨⟨z, rfl⟩, hz⟩ := hZ w hw
  have uniq : ∀ z', φ z' ∈ T s(φ (Sum.inl i), φ (Sum.inr j)) →
      φ z' ∉ s(φ (Sum.inl i), φ (Sum.inr j)) → z' = z := by
    intro z' h4 h5
    have h6 := h2 hw
    rcases F1 z h6 hz with rfl | rfl <;> rcases F1 z' h4 h5 with rfl | rfl
    · rfl
    · exact (F2 h6 h4).elim
    · exact (F2 h4 h6).elim
    · rfl
  have hZz : Z = {φ z} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun w' hw' => ?_⟩
    obtain ⟨⟨z', rfl⟩, hz'⟩ := hZ w' hw'
    rw [uniq z' (h2 hw') hz']
  have hPz : Pt T M n H s(φ (Sum.inl i), φ (Sum.inr j)) (φ z) := ⟨h2 hw, hz, hZz ▸ h3⟩
  rcases F1 z (h2 hw) hz with rfl | rfl
  · exact Or.inl ⟨hPz, fun z' h => uniq z' h.1 h.2.1⟩
  · exact Or.inr ⟨hPz, fun z' h => uniq z' h.1 h.2.1⟩

def BMid {W : Type u} (Q : Sym2 W → W → Prop) (r : W → W → Prop) (e : Sym2 W) : Prop :=
  ∃ w, Q e w ∧ ∃ x y, e = s(x, y) ∧ r x w ∧ r w y

def BAft {W : Type u} (Q : Sym2 W → W → Prop) (r : W → W → Prop) (e : Sym2 W) : Prop :=
  ∃ w, Q e w ∧ ∀ x ∈ e, r x w

theorem bmid_iff {W : Type u} (Q : Sym2 W → W → Prop) (r : W → W → Prop) (u v : W) :
    BMid Q r s(u, v) ↔ ∃ w, Q s(u, v) w ∧ Mid r u v w := by
  refine exists_congr fun w => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, y, he, h⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨u, v, rfl, h⟩
    · exact ⟨v, u, Sym2.eq_swap, h⟩

theorem baft_iff {W : Type u} (Q : Sym2 W → W → Prop) (r : W → W → Prop) (u v : W) :
    BAft Q r s(u, v) ↔ ∃ w, Q s(u, v) w ∧ Aft r u v w := by
  refine exists_congr fun w => and_congr_right fun _ => ?_
  simp [Aft, Sym2.mem_iff]

theorem not_pair (s : ℕ) (hs : 4 ≤ s) :
    ∃ n₀ : ℕ, ∀ S : Finset (Fin s × Fin s), Forced S → ∀ n : ℕ, n₀ ≤ n →
      ∃ R : ℕ, 1 ≤ R ∧ ∀ (W : Type u) (H : SimpleGraph W),
        Arrows H (Crown n) R → (Pasted n S).IsContained H := by
  classical
  obtain ⟨N₀, hN₀⟩ := pair_ramsey (K := Bool × Bool × Bool × Bool × Bool)
    (2 * s * (2 * s) + 3 * s + 1)
  refine ⟨max N₀ (2 * s + 2), fun S hS n hn => ?_⟩
  have hn1 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 * s + 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨g, hg⟩ := kernel.{u} (2 * s + s * s + s * s * (2 * n)) (2 * n)
  let K := Fin (2 * (g + 3).choose 2 + 1) × Bool × Bool × Bool × Bool
  refine ⟨Fintype.card K, Fintype.card_pos, fun W H harr => ?_⟩
  have hfam : ∀ e, ∀ B ∈ fam n H e, B.card ≤ 2 * n := by
    rintro e B ⟨ψ, -, -, -, -, -, hB⟩
    have h1 : B ⊆ Finset.univ.image ψ := fun w hw => by simpa using ((hB w).1 hw).1
    refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
    simp
    omega
  choose T hTc hT using fun e => hg (fam n H e) (hfam e)
  obtain ⟨c, hc⟩ := colouring ((g + 3).choose 2) (fun e => (T e ∪ e.toFinset).sym2) fun e => by
    rw [Finset.card_sym2]
    have h1 := Finset.card_union_le (T e) e.toFinset
    have h2 := hTc e
    have h3 := Sym2.card_toFinset e
    exact Nat.choose_le_choose 2 (by split_ifs at h3 <;> omega)
  let _ : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let M := 2 * s + s * s + s * s * (2 * n)
  let Q := Pt T M n H
  let col : Sym2 W → K := fun e => (c e, decide (Rich M (fam n H e) ∅), decide (BMid Q (· < ·) e),
    decide (BAft Q (· < ·) e), decide (BAft Q (· > ·) e))
  obtain ⟨φ, k, hk⟩ := harr fun e => Fintype.equivFin K (col e.1)
  have hφ : Emb n H φ := ⟨φ.injective, fun x y h => φ.toHom.map_adj h⟩
  have hcol : ∀ x y x' y', (Crown n).Adj x y → (Crown n).Adj x' y' →
      col s(φ x, φ y) = col s(φ x', φ y') := fun x y x' y' h h' =>
    (Fintype.equivFin K).injective ((hk x y h).trans (hk x' y' h').symm)
  have h01 : (Crown n).Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩) := crown_lr.2 (by simp)
  have hcT : ∀ e x y, e ≠ s(x, y) → (x ∈ T e ∨ x ∈ e) → (y ∈ T e ∨ y ∈ e) → c e ≠ c s(x, y) :=
    fun e x y h h1 h2 => hc e _ h (Finset.mk_mem_sym2_iff.2
      ⟨by simpa [Sym2.mem_toFinset] using h1, by simpa [Sym2.mem_toFinset] using h2⟩)
  have hfacts := fun (i j : Fin n) (hij : i ≠ j) => mono_facts hT c hcT hφ _
    (fun x y h => congrArg Prod.fst (hcol x y _ _ h h01)) hij
  by_cases h0 : Rich M (fam n H s(φ (Sum.inl ⟨0, by omega⟩), φ (Sum.inr ⟨1, by omega⟩))) ∅
  · have hall : ∀ x y, (Crown n).Adj x y → Rich M (fam n H s(φ x, φ y)) ∅ := fun x y h => by
      have h1 := congrArg (fun t : K => t.2.1) (hcol x y _ _ h h01)
      exact (decide_eq_decide.1 h1).2 h0
    have hne : ∀ x y : Fin s, (⟨x, by omega⟩ : Fin n) ≠ ⟨s + y, by omega⟩ := fun x y h => by
      have := Fin.ext_iff.1 h
      simp only at this
      omega
    refine embed (by omega) S (fun x => φ (Sum.inl ⟨x, by omega⟩))
      (fun y => φ (Sum.inr ⟨s + y, by omega⟩)) (fun x y h => ?_) (fun x y h => ?_)
      (fun x y => hφ.2 _ _ (crown_lr.2 (hne x y))) (fun _ => ∅) (by simp)
      (fun e _ => hall _ _ (crown_lr.2 (hne _ _))) (by simp) (by simp)
    · simpa [Fin.ext_iff] using hφ.1 h
    · simpa [Fin.ext_iff] using hφ.1 h
  · have hall : ∀ x y, (Crown n).Adj x y → ¬ Rich M (fam n H s(φ x, φ y)) ∅ := fun x y h h' => by
      have h1 := congrArg (fun t : K => t.2.1) (hcol x y _ _ h h01)
      exact h0 ((decide_eq_decide.1 h1).1 h')
    obtain ⟨p, q, w, h1, h2, h3, h4, h5, h6⟩ := homogeneous_placed hs
      (P := fun u v w => Q s(u, v) w) (fun u v w h => by rwa [Sym2.eq_swap]) hφ S hS (hN₀ n hn1)
      (fun i j hij => (hfacts i j hij).resolve_left (hall _ _ (crown_lr.2 hij)))
      (fun x y x' y' h h' h1 => (bmid_iff Q _ _ _).1 ((decide_eq_decide.1
        (congrArg (fun t : K => t.2.2.1) (hcol x y x' y' h h'))).1 ((bmid_iff Q _ _ _).2 h1)))
      (fun x y x' y' h h' h1 => (baft_iff Q _ _ _).1 ((decide_eq_decide.1
        (congrArg (fun t : K => t.2.2.2.1) (hcol x y x' y' h h'))).1 ((baft_iff Q _ _ _).2 h1)))
      (fun x y x' y' h h' h1 => (baft_iff Q _ _ _).1 ((decide_eq_decide.1
        (congrArg (fun t : K => t.2.2.2.2) (hcol x y x' y' h h'))).1 ((baft_iff Q _ _ _).2 h1)))
    refine embed (by omega) S p q h1 h2 h3 (fun e => {w e}) (by simp) (fun e he => (h4 e he).2.2)
      (fun e he i => ⟨by simpa using (h5 e he i).1.symm, by simpa using (h5 e he i).2.symm⟩) ?_
    intro e he e' he' x hx hx'
    exact h6 e he e' he' ((Finset.mem_singleton.1 hx).symm.trans (Finset.mem_singleton.1 hx'))

end Negative

theorem main_theorem (s : ℕ) (hs : 4 ≤ s) :
    (∀ S : Finset (Fin s × Fin s), ¬ Forced S → ∀ n : ℕ, 4 ≤ n →
      FiniteHalf (Pasted n S) (Crown n) ∧ CountableHalf.{u} (Pasted n S) (Crown n)) ∧
    ∃ n₀ : ℕ, ∀ S : Finset (Fin s × Fin s), Forced S → ∀ n : ℕ, n₀ ≤ n →
      ∃ R : ℕ, 1 ≤ R ∧ ∀ (W : Type u) (H : SimpleGraph W),
        Arrows H (Crown n) R → (Pasted n S).IsContained H := by
  exact ⟨Positive.is_pair.{u} hs, Negative.not_pair.{u} s hs⟩

end Erdos596.PastedCrowns
