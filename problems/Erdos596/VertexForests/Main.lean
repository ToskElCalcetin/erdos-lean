import Mathlib

set_option autoImplicit false

namespace Erdos596.VertexForests

open SimpleGraph

universe u

def HasMonoCopy {V W K : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (χ : G.edgeSet → K) : Prop :=
  ∃ φ : SimpleGraph.Copy F G, ∃ k, ∀ a b, ∀ h : F.Adj a b,
    χ ⟨s(φ a, φ b), φ.toHom.map_adj h⟩ = k

def Arrows {V W : Type*} (H : SimpleGraph W) (F : SimpleGraph V) (R : ℕ) : Prop :=
  ∀ χ : H.edgeSet → Fin R, HasMonoCopy F H χ

def FiniteHalf {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), G₁.Free H ∧ Arrows H G₂ R

def CountableHalf {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∀ (W : Type u) (H : SimpleGraph W), G₁.Free H → ∃ χ : H.edgeSet → ℕ, ¬ HasMonoCopy G₂ H χ

def Unavoidable {U V : Type} (T : SimpleGraph U) (F : SimpleGraph V) : Prop :=
  ∃ R : ℕ, 1 ≤ R ∧ ∀ (W : Type u) (H : SimpleGraph W), Arrows H F R → T.IsContained H

structure VertexForest {U V : Type} (T : SimpleGraph U) (F : SimpleGraph V) (k : ℕ) where
  copy : Fin k → SimpleGraph.Copy F T
  verts : ∀ x, ∃ j a, copy j a = x
  edges : ∀ x y, T.Adj x y → ∃ j a b, F.Adj a b ∧ copy j a = x ∧ copy j b = y
  glue : ∀ j, ∀ i < j, ∀ i' < j, ∀ a a' b b',
    copy j a = copy i b → copy j a' = copy i' b' → a = a'

def OrbitCondition {V : Type} (F : SimpleGraph V) (C : F.Coloring Bool) : Prop :=
  ∀ f a b, C a = C b → ∃ x, F.Adj a x ∧ F.Adj b x ∧ ∃ α : F ≃g F, α f = x

def Biclique {V : Type} (F : SimpleGraph V) (P : Finset V × Finset V) : Prop :=
  P.1.card = 4 ∧ P.2.card = 4 ∧ ∀ x ∈ P.1, ∀ y ∈ P.2, F.Adj x y

def Crosses {V : Type} (P : Finset V × Finset V) (e : Sym2 V) : Prop :=
  ∃ x ∈ P.1, ∃ y ∈ P.2, e = s(x, y)

def Solid {V : Type} (F : SimpleGraph V) : Prop :=
  Nonempty V ∧ (∀ v, ∃ P, Biclique F P ∧ (v ∈ P.1 ∨ v ∈ P.2)) ∧
    ∀ P Q, Biclique F P → Biclique F Q →
      Relation.ReflTransGen (fun P Q => Biclique F Q ∧
        ∃ e e', e ≠ e' ∧ Crosses P e ∧ Crosses P e' ∧ Crosses Q e ∧ Crosses Q e') P Q

end Erdos596.VertexForests

namespace Erdos596.VertexForests.Cell

def CellGraph {J Z : Type} (o o' : J) (T : Set (J → Z)) : SimpleGraph Z :=
  SimpleGraph.fromRel fun p q => ∃ c ∈ T, p = c o ∧ q = c o'

section Pasting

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

structure Glue (Q : Picture m) (τ : J → Λ) where
  H : Type
  N : Type
  pos : H → J
  A : Set Q.V
  U : N → Q.V → H
  finH : Finite H
  finN : Finite N
  nonN : Nonempty N
  lev : ∀ u, ∀ v ∈ A, τ (pos (U u v)) = Q.lam v
  inj : ∀ u, InjOn (U u) A

section Step

variable (Q : Picture m) {C : Set (J → Z)} {τ : J → Λ} (g : Glue Q τ)

open Classical in
noncomputable def phi (u : g.N) (v : Q.V) : g.H ⊕ (g.N × Q.V) :=
  if v ∈ g.A then Sum.inl (g.U u v) else Sum.inr (u, v)

theorem phi_inside {u : g.N} {v : Q.V} (hv : v ∈ g.A) : Q.phi g u v = Sum.inl (g.U u v) := by
  simp [phi, hv]

theorem phi_outside {u : g.N} {v : Q.V} (hv : v ∉ g.A) : Q.phi g u v = Sum.inr (u, v) := by
  simp [phi, hv]

theorem lam_phi (u : g.N) (v : Q.V) :
    Sum.elim (τ ∘ g.pos) (fun x : g.N × Q.V => Q.lam x.2) (Q.phi g u v) = Q.lam v := by
  by_cases hv : v ∈ g.A
  · rw [Q.phi_inside g hv]; exact g.lev u v hv
  · rw [Q.phi_outside g hv]; rfl

noncomputable def step : Picture m where
  V := g.H ⊕ (g.N × Q.V)
  I := g.N × Q.I
  lam := Sum.elim (τ ∘ g.pos) (fun x => Q.lam x.2)
  f i z := Q.phi g i.1 (Q.f i.2 z)
  p i := Q.p i.2
  finV := by
    have := g.finH; have := g.finN; have := Q.finV
    infer_instance
  finI := by
    have := g.finN; have := Q.finI
    infer_instance
  hp i z := by rw [Q.lam_phi g, Q.hp]
  surj x := by
    obtain ⟨u⟩ := g.nonN
    obtain ⟨i, hi⟩ := Q.surj x
    exact ⟨(u, i), hi⟩

theorem phi_inj (u : g.N) : Injective (Q.phi g u) := by
  intro v w e
  by_cases hv : v ∈ g.A <;> by_cases hw : w ∈ g.A
  · rw [Q.phi_inside g hv, Q.phi_inside g hw] at e
    exact g.inj u hv hw (Sum.inl.inj e)
  · rw [Q.phi_inside g hv, Q.phi_outside g hw] at e; cases e
  · rw [Q.phi_outside g hv, Q.phi_inside g hw] at e; cases e
  · rw [Q.phi_outside g hv, Q.phi_outside g hw] at e
    exact congrArg Prod.snd (Sum.inr.inj e)

theorem phi_eq {u u' : g.N} {v v' : Q.V} (hu : u ≠ u') (e : Q.phi g u v = Q.phi g u' v') :
    v ∈ g.A ∧ v' ∈ g.A ∧ g.U u v = g.U u' v' := by
  by_cases hv : v ∈ g.A <;> by_cases hw : v' ∈ g.A
  · rw [Q.phi_inside g hv, Q.phi_inside g hw] at e
    exact ⟨hv, hw, Sum.inl.inj e⟩
  · rw [Q.phi_inside g hv, Q.phi_outside g hw] at e; cases e
  · rw [Q.phi_outside g hv, Q.phi_inside g hw] at e; cases e
  · rw [Q.phi_outside g hv, Q.phi_outside g hw] at e
    exact absurd (congrArg Prod.fst (Sum.inr.inj e)) hu

theorem phi_inl {u : g.N} {v : Q.V} {x : g.H} (e : Q.phi g u v = Sum.inl x) :
    v ∈ g.A ∧ g.U u v = x := by
  by_cases hv : v ∈ g.A
  · rw [Q.phi_inside g hv] at e; exact ⟨hv, Sum.inl.inj e⟩
  · rw [Q.phi_outside g hv] at e; cases e

theorem cells_step {s : J → (Q.step g).V} :
    s ∈ cells C (Q.step g).f ↔ ∃ u, ∃ s₀ ∈ cells C Q.f, Q.phi g u ∘ s₀ = s := by
  constructor
  · rintro ⟨⟨u, i⟩, c, hc, rfl⟩
    exact ⟨u, Q.f i ∘ c, ⟨i, c, hc, rfl⟩, rfl⟩
  · rintro ⟨u, _, ⟨i, c, hc, rfl⟩, rfl⟩
    exact ⟨(u, i), c, hc, rfl⟩

theorem phi_D {u : g.N} {s : J → Q.V} (hs : ∀ j, s j ∈ g.A) :
    Q.phi g u ∘ s = Sum.inl ∘ (g.U u ∘ s) := by
  funext j; exact Q.phi_inside g (hs j)

end Step

variable (Q : Picture m) {C : Set (J → Z)} {τ : J → Λ}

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

theorem clean_step (g : Glue Q τ) (hF : Strong C m) (hτ : τ ∈ cells C m) (hL : Clean C Q.f) :
    Clean C (Q.step g).f := by
  rintro ⟨u, i⟩ ⟨u', i'⟩ hne
  by_cases hu : u = u'
  · subst hu
    obtain ⟨c, hc, H⟩ := hL i i' (fun e => hne (by rw [e]))
    exact ⟨c, hc, fun z hz z' hz' e => H z hz z' hz' (Q.phi_inj g u e)⟩
  · obtain ⟨c, hc, H⟩ := hF τ hτ (Q.p i)
    refine ⟨c, hc, fun z hz z' _ e => H z hz ?_⟩
    obtain ⟨hv, -, -⟩ := Q.phi_eq g hu e
    rw [← Q.hp, ← g.lev u _ hv]
    exact ⟨_, rfl⟩

theorem clean_zero [Finite M] [Finite Z] (hC : C.Nonempty) : Clean C (pictureZero m).f := by
  intro i i' hne
  obtain ⟨c, hc⟩ := hC
  exact ⟨c, hc, fun z _ z' _ e => absurd (congrArg Prod.fst e) hne⟩

def Extends (r : ℕ) (C : Set (J → Z)) (τ : J → Λ) (Q Q' : Picture m) : Prop :=
  ∀ χ : (J → Q'.V) → Fin r, ∃ (ψ : Q.V → Q'.V) (g : Q.I → Q'.I) (k : Fin r),
    (∀ i, Q'.p (g i) = Q.p i) ∧ (∀ i z, Q'.f (g i) z = ψ (Q.f i z)) ∧ ∀ s ∈ Q.D C τ, χ (ψ ∘ s) = k

theorem step_extends (g : Glue Q τ) {r : ℕ} (hA : ∀ s ∈ Q.D C τ, ∀ j, s j ∈ g.A)
    (hF : Arrow r (Q.D C τ) g.U) : Extends r C τ Q (Q.step g) := by
  intro χ
  obtain ⟨u, k, hk⟩ := hF (fun s => χ (Sum.inl ∘ s))
  refine ⟨Q.phi g u, fun i => (u, i), k, fun _ => rfl, fun _ _ => rfl, fun s hs => ?_⟩
  rw [← hk s hs]
  exact congrArg χ (Q.phi_D g (hA s hs))

def thin (h : Horizontal (Q.D C τ)) : Glue Q τ where
  H := h.H
  N := h.N
  pos := h.pos
  A := supp (Q.D C τ)
  U := h.U
  finH := h.finH
  finN := h.finN
  nonN := h.nonN
  lev := by
    rintro u _ ⟨s, hs, j, rfl⟩
    rw [h.pos_U u s hs j, ← hs.2]; rfl
  inj := h.inj

theorem thin_D (h : Horizontal (Q.D C τ)) {u : h.N} {s : J → Q.V} (hs : s ∈ Q.D C τ) :
    Q.phi (Q.thin h) u ∘ s = Sum.inl ∘ (h.U u ∘ s) :=
  Q.phi_D (Q.thin h) (fun j => mem_supp hs j)

theorem thin_extends (h : Horizontal (Q.D C τ)) {r : ℕ} (hF : Arrow r (Q.D C τ) h.U) :
    Extends r C τ Q (Q.step (Q.thin h)) :=
  Q.step_extends (Q.thin h) (fun _ hs j => mem_supp hs j) hF

end Picture

theorem partite_construction [Finite J] [Finite Z] [Finite Λ] [Finite M] {m : M → Z → Λ}
    (C : Set (J → Z)) (r : ℕ) (hr0 : 0 < r) (hr : Arrow r C m)
    (Inv : Picture m → Set (J → Λ) → Prop) (h0 : Inv (Picture.pictureZero m) (cells C m))
    (hs : ∀ Q T, T ⊆ cells C m → Inv Q T → ∀ τ ∈ T, ∃ Q' : Picture m,
      Picture.Extends r C τ Q Q' ∧ Inv Q' (T \ {τ})) :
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
      obtain ⟨Q', hF, hI'⟩ := hs Q T hT hI τ hτ
      refine ih Q' (T \ {τ}) (fun x hx => hT hx.1) ?_ hI' ?_
      · have := Set.ncard_sdiff_singleton_add_one hτ (Set.toFinite T)
        omega
      · intro χ
        obtain ⟨ψ, g', k, hp, hf, hk⟩ := hF χ
        obtain ⟨g, h2, h3⟩ := hA (fun s => χ (ψ ∘ s))
        have hf' : ∀ i (c : J → Z), Q'.f (g' i) ∘ c = ψ ∘ (Q.f i ∘ c) :=
          fun i c => funext fun j => hf i (c j)
        refine ⟨fun a => g' (g a), fun a => (hp _).trans (h2 a), ?_⟩
        intro a c hc a' c' hc' e hn
        rw [hf', hf']
        by_cases ht : m a ∘ c = τ
        · have aux : ∀ b, ∀ d ∈ C, m b ∘ d = τ → χ (ψ ∘ (Q.f (g b) ∘ d)) = k := by
            intro b d hd hb
            refine hk _ ⟨⟨g b, d, hd, rfl⟩, ?_⟩
            rw [← hb]; funext j
            exact (Q.hp (g b) (d j)).trans (by rw [h2]; rfl)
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
        idx v < idx v' → ord (h.U u v) < ord (h.U u v')) := by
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
  refine ⟨h, ?_, ?_, ?_, ?_⟩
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
    Control G (cells C (Q.step (Q.thin h)).f) := by
  intro s hs s' hs' hne
  rw [Q.cells_step (Q.thin h)] at hs hs'
  obtain ⟨u, s, hs, rfl⟩ := hs
  obtain ⟨u', s', hs', rfl⟩ := hs'
  by_cases hu : u = u'
  · subst hu
    exact hG.down _ (hQ s hs s' hs' (fun e => hne (by rw [e]))) _
      (fun j j' e => Q.phi_inj (Q.thin h) u e)
  have hσ := Q.lam_cells hs
  have hσ' := Q.lam_cells hs'
  by_cases e1 : Q.lam ∘ s = Q.lam ∘ s'
  · by_cases e2 : Q.lam ∘ s = τ
    · have hD : s ∈ Q.D C τ := ⟨hs, e2⟩
      have hD' : s' ∈ Q.D C τ := ⟨hs', e1.symm.trans e2⟩
      refine hG.down _ (hh (fun a ha b hb hab => hQ a ha.1 b hb.1 hab) _ (mem_cells h.U hD u) _
        (mem_cells h.U hD' u') ?_) _ ?_
      · intro e
        exact hne ((Q.thin_D h hD).trans ((congrArg (Sum.inl ∘ ·) e).trans (Q.thin_D h hD').symm))
      · intro j j' e
        exact Sum.inl.inj ((congrFun (Q.thin_D h hD) j).symm.trans
          (Eq.trans e (congrFun (Q.thin_D h hD') j')))
    · refine hG.down _ (hG.comp _ (hm _ hσ _ hτ e2) _ (hm _ hτ _ hσ (Ne.symm e2))) _ ?_
      intro j j' e
      obtain ⟨hv, hv', e3⟩ := Q.phi_eq (Q.thin h) hu e
      refine ⟨h.pos (h.U u (s j)), ((Q.thin h).lev u _ hv).symm, ?_⟩
      have h4 := (Q.thin h).lev u' _ hv'
      rw [← e3] at h4
      exact h4.trans (congrFun e1 j').symm
  · refine hG.down _ (hm _ hσ _ hσ' e1) _ (fun j j' e => ?_)
    have h5 := congrArg (Q.step (Q.thin h)).lam e
    exact (Q.lam_phi (Q.thin h) u (s j)).symm.trans (h5.trans (Q.lam_phi (Q.thin h) u' (s' j')))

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
      ∀ τ ∈ T, ∃ Q' : Picture hj.U, Picture.Extends r D τ Q Q' ∧ (Clean D Q'.f ∧
        ∀ G, Admissible G → Control G D → Control G (cells D Q'.f)) := by
    intro Q T hT hI τ ht
    have := Q.finV
    obtain ⟨h, h1, -, h3, -⟩ := cpl_hj (Q.D D τ) (Q.D_partite (hτ τ (hT ht))) r hr
    exact ⟨_, Q.thin_extends h h1, Q.clean_step (Q.thin h) hF (hT ht) hI.1, fun G hG' hGD =>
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
    (hI : OmegaInv C Q) : OmegaInv C (Q.step (Q.thin h)) := by
  obtain ⟨hF, hQ, hG⟩ := hI
  have claim : ∀ u u', u ≠ u' → ∃ E ∈ Q.D C τ, ∀ v v', Q.phi (Q.thin h) u v = Q.phi (Q.thin h) u' v' →
      v ∈ range E := by
    intro u u' hu
    obtain ⟨E, hE, H⟩ := hL u u' hu
    refine ⟨E, hE, fun v v' e => ?_⟩
    obtain ⟨hv, hv', e'⟩ := Q.phi_eq (Q.thin h) hu e
    exact H v hv v' hv' e'
  refine ⟨?_, ?_, ?_⟩
  · rintro s hs ⟨u', i⟩
    obtain ⟨u, s₀, hs₀, rfl⟩ := (Q.cells_step (Q.thin h)).1 hs
    by_cases hu : u' = u
    · subst hu
      obtain ⟨c, hc, H⟩ := hF s₀ hs₀ i
      exact ⟨c, hc, fun z hz ⟨j, hj⟩ => H z hz ⟨j, Q.phi_inj (Q.thin h) u' hj⟩⟩
    · obtain ⟨E, hE, H⟩ := claim u' u hu
      obtain ⟨c, hc, H'⟩ := hF E hE.1 i
      exact ⟨c, hc, fun z hz ⟨j, hj⟩ => H' z hz (H _ (s₀ j) hj.symm)⟩
  · rintro ⟨u, i⟩ ⟨u', i'⟩ hne
    by_cases hu : u = u'
    · subst hu
      obtain ⟨c, hc, H⟩ := hQ i i' (fun e => hne (by rw [e]))
      exact ⟨c, hc, fun z hz z' hz' e => H z hz z' hz' (Q.phi_inj (Q.thin h) u e)⟩
    · obtain ⟨E, hE, H⟩ := claim u u' hu
      obtain ⟨c, hc, H'⟩ := hF E hE.1 i
      exact ⟨c, hc, fun z hz z' _ e => H' z hz (H _ _ e)⟩
  · intro G hA hC t ht t' ht' hne
    have hq := hG G hA hC
    obtain ⟨u, s, hs, rfl⟩ := (Q.cells_step (Q.thin h)).1 ht
    obtain ⟨u', s', hs', rfl⟩ := (Q.cells_step (Q.thin h)).1 ht'
    by_cases hu : u = u'
    · subst hu
      exact hA.down _ (hq s hs s' hs' fun e => hne (by rw [e])) _
        (fun j j' e => Q.phi_inj (Q.thin h) u e)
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
      exact (Q.thin_D h hE).trans ((congrArg (Sum.inl ∘ ·) e2).trans (Q.thin_D h hE').symm)
    · intro j j' e
      obtain ⟨k, hk⟩ := H _ _ e
      obtain ⟨k', hk'⟩ := H' _ _ e.symm
      refine ⟨k, k', hk.symm, ?_, hk'⟩
      have e' := (Q.phi_eq (Q.thin h) hu e).2.2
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
        ∃ Q' : Picture m, Picture.Extends r C τ Q Q' ∧ OmegaInv C Q' := by
      intro Q T hT hI τ hτ
      have hi : Injective τ := by
        obtain ⟨a, c, hc, rfl⟩ := hT hτ
        exact (a.2.comp (hmono c hc)).injective
      have := Q.finV
      obtain ⟨h, h1, -, h3, h4⟩ :=
        hCPL J Q.V (Q.D C τ) (Q.D_nonempty (hT hτ)) (Q.D_partite hi) r hr
      exact ⟨_, Q.thin_extends h h1, omega_step Q h hi h3 h4 hI⟩
    obtain ⟨Q, ⟨hF, hL, hG⟩, hA⟩ := partite_construction (m := m) C r hr
      (omega_ramsey hmono hr hN) (fun Q _ => OmegaInv C Q) (omega_zero hne) hs
    obtain ⟨i, -⟩ := hA (fun _ => ⟨0, hr⟩)
    refine ⟨Q.V, Q.I, Q.f, Q.lam, Q.finV, Q.finI, ⟨i⟩, fun i => ?_, hA, hF, hL, hG⟩
    have e : Q.lam ∘ Q.f i = m (Q.p i) := funext (Q.hp i)
    rw [e]
    exact (Q.p i).2

end Vertical

section Frames

variable {J V : Type}

def EndsDet (o o' : J) (D : Set (J → V)) : Prop :=
  ∀ s ∈ D, ∀ s' ∈ D, s o = s' o → s o' = s' o' → s = s'

def NoFour (o o' : J) (D : Set (J → V)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a o = b o → c o = d o → a o' = c o' → b o' = d o' →
    a o = c o ∨ a o' = b o'

def Tog (D : Set (J → V)) (x y : V) : Prop := ∃ d ∈ D, x ∈ range d ∧ y ∈ range d

structure Good (o o' : J) (D : Set (J → V)) : Prop where
  ends : EndsDet o o' D
  four : NoFour o o' D
  clique : ∀ κ : Set V, κ.Nonempty → (∀ x ∈ κ, ∀ y ∈ κ, Tog D x y) → ∃ d ∈ D, κ ⊆ range d

def Neighbors {H N : Type} (o o' : J) (D : Set (J → V)) (U : N → V → H) (E : Set (J → H)) : Prop :=
  (∀ u, ∀ s ∈ E, ∀ s' ∈ E, s o' = s' o' → s o ≠ s' o → s o ∈ U u '' supp D → s' o ∈ U u '' supp D →
    ∃ d ∈ D, U u ∘ d = s) ∧
  (∀ u, ∀ s ∈ E, ∀ s' ∈ E, s o = s' o → s o' ≠ s' o' → s o' ∈ U u '' supp D →
    s' o' ∈ U u '' supp D → ∃ d ∈ D, U u ∘ d = s)

structure XiProperties {D : Set (J → V)} (o o' : J) (h : Horizontal D) (E : Set (J → h.H)) :
    Prop where
  cells_sub : cells D h.U ⊆ E
  pos_E : ∀ s ∈ E, ∀ j, h.pos (s j) = j
  ends : EndsDet o o' E
  four : NoFour o o' E
  x1 : ∀ s ∈ E, ∀ u, ∃ d ∈ D, ∀ v ∈ supp D, h.U u v ∈ range s → v ∈ range d
  x2 : Neighbors o o' D h.U E
  x3 : ∀ u u', u ≠ u' → ∃ y, ∀ v ∈ supp D, ∀ v' ∈ supp D, h.U u v = h.U u' v' →
    ∃ d ∈ D, d o' = y ∧ v ∈ range d

structure CleaningProperties {D : Set (J → V)} (o o' : J) (h : Horizontal D) : Prop where
  ends : EndsDet o o' (cells D h.U)
  four : NoFour o o' (cells D h.U)
  nb : Neighbors o o' D h.U (cells D h.U)
  clean : Clean D h.U

structure Frame (o o' : J) (D : Set (J → V)) (W : Set V) (pos : V → J) (R : V → V → Prop) :
    Prop where
  mem : ∀ d ∈ D, ∀ j, d j ∈ W
  typ : ∀ d ∈ D, ∀ j, pos (d j) = j
  symm : ∀ x y, R x y → R y x
  ne : ∀ x ∈ W, ∀ y ∈ W, R x y → pos x ≠ pos y
  tog : ∀ d ∈ D, ∀ j k, j ≠ k → R (d j) (d k)
  edge : ∀ x ∈ W, ∀ y ∈ W, R x y → pos x = o → pos y = o' → ∃ d ∈ D, d o = x ∧ d o' = y
  ends : EndsDet o o' D
  four : NoFour o o' D
  tri : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, R x y → R x z → R y z → pos x = o → pos y = o' →
    ∃ d ∈ D, d o = x ∧ d o' = y ∧ z ∈ range d

structure Paste (W : Set V) (pos : V → J) where
  H : Type
  N : Type
  posH : H → J
  U : N → V → H
  finH : Finite H
  finN : Finite N
  nonN : Nonempty N
  pos_U : ∀ u, ∀ v ∈ W, posH (U u v) = pos v
  inj : ∀ u, InjOn (U u) W

structure PasteProps (o o' : J) (D : Set (J → V)) {W : Set V} {pos : V → J} (h : Paste W pos) :
    Prop where
  ends : EndsDet o o' (cells D h.U)
  four : NoFour o o' (cells D h.U)
  back : ∀ s ∈ cells D h.U, ∀ s' ∈ cells D h.U, ∀ u, s o' = s' o' → s o ≠ s' o →
    s o ∈ h.U u '' W → s' o ∈ h.U u '' W → s o' ∈ h.U u '' W
  back' : ∀ s ∈ cells D h.U, ∀ s' ∈ cells D h.U, ∀ u, s o = s' o → s o' ≠ s' o' →
    s o' ∈ h.U u '' W → s' o' ∈ h.U u '' W → s o ∈ h.U u '' W

def PasteDown {W : Set V} {pos : V → J} (R : V → V → Prop) (h : Paste W pos) : Prop :=
  ∀ u u', u ≠ u' → ∀ p ∈ W, ∀ q ∈ W, ∀ p' ∈ W, ∀ q' ∈ W, h.U u p = h.U u' p' →
    h.U u q = h.U u' q' → R p' q' → R p q

def PasteNb (o o' : J) {W : Set V} {pos : V → J} (R : V → V → Prop) (h : Paste W pos) : Prop :=
  ∀ u u', u ≠ u' → ∀ p ∈ W, ∀ q ∈ W, p ≠ q → h.U u p ∈ h.U u' '' W → h.U u q ∈ h.U u' '' W →
    pos p = pos q → (pos p = o ∨ pos p = o') →
      pos p = o ∧ ∃ y ∈ W, pos y = o' ∧ R p y ∧ R q y

def PasteNear {W : Set V} {pos : V → J} (R : V → V → Prop) (h : Paste W pos) : Prop :=
  ∀ u u', u ≠ u' → ∀ p ∈ W, ∀ q ∈ W, p ≠ q → h.U u p ∈ h.U u' '' W → h.U u q ∈ h.U u' '' W → R p q

def Join (o o' : J) (D : Set (J → V)) (x y : V) : Prop :=
  ∃ s ∈ D, (s o = x ∧ s o' = y) ∨ (s o = y ∧ s o' = x)

def Bound (o o' : J) (C : Set (J → V)) (p : ℕ) : Prop :=
  ∀ c ∈ C, ∀ a : Fin p → V, Injective a → (∀ k, a k ∈ range c) → ∀ z, (∀ k, Join o o' C z (a k)) →
    False

end Frames

def LemmaXi : Prop := ∀ (J V : Type) [Finite J] [Finite V] (o o' : J), o ≠ o' →
  ∀ D : Set (J → V), D.Nonempty → Partite D → Good o o' D → ∀ r, 0 < r →
    ∃ h : Horizontal D, Arrow r D h.U ∧ ∃ E, XiProperties o o' h E

def LemmaCleaning : Prop := ∀ (J V : Type) [Finite J] [Finite V] (o o' : J), o ≠ o' →
  ∀ D : Set (J → V), D.Nonempty → Partite D → Good o o' D → ∀ r, 0 < r →
    ∃ h : Horizontal D, Arrow r D h.U ∧ CleaningProperties o o' h

def LemmaPasteX : Prop := ∀ (J V : Type) [Finite J] [Finite V] (o o' : J), o ≠ o' →
  ∀ (D : Set (J → V)) (W : Set V) (pos : V → J) (R : V → V → Prop), Frame o o' D W pos R →
    ∀ r, 0 < r → ∃ h : Paste W pos, Arrow r D h.U ∧ PasteProps o o' D h ∧ PasteDown R h ∧
      PasteNb o o' R h

def LemmaPasteC : Prop := ∀ (J V : Type) [Finite J] [Finite V] (o o' : J), o ≠ o' →
  ∀ (D : Set (J → V)) (W : Set V) (pos : V → J) (R : V → V → Prop), Frame o o' D W pos R →
    ∀ r, 0 < r → ∃ h : Paste W pos, Arrow r D h.U ∧ PasteProps o o' D h ∧ PasteNear R h

section FinalStatement

variable {J Z Λ M : Type}

structure Vert (o o' : J) (C : Set (J → Z)) (r : ℕ) (m : M → Z → Λ) : Prop where
  cinj : ∀ c ∈ C, Injective c
  inj : ∀ a, InjOn (m a) (supp C)
  arrow : Arrow r C m
  strong : Strong C m
  ends : ∀ t ∈ cells C m, ∀ t' ∈ cells C m, t o ∈ range t' → t o' ∈ range t' → t = t'

structure FinalProperties {I V : Type} (o o' : J) (C : Set (J → Z)) (f : I → Z → V) : Prop where
  ends : ∀ s ∈ cells C f, ∀ s' ∈ cells C f, s o = s' o → s o' = s' o' → s = s'
  flip : ∀ s ∈ cells C f, ∀ s' ∈ cells C f, s o = s' o' → s o' = s' o → False
  clean : Clean C f
  copy : ∀ i, ∀ z ∈ supp C, ∀ w ∈ supp C, Join o o' (cells C f) (f i z) (f i w) → Join o o' C z w
  big : ∀ p, Bound o o' C p → ∀ a b : Fin p → V, Injective a → Injective b →
    (∀ k l, Join o o' (cells C f) (a k) (b l)) →
      ∃ i, (∀ k, a k ∈ f i '' supp C) ∧ ∀ k, b k ∈ f i '' supp C

end FinalStatement

def LemmaFinal : Prop := ∀ (J Z Λ M : Type) [Finite J] [Finite Z] [Finite Λ] [Finite M] (o o' : J),
  o ≠ o' → ∀ C : Set (J → Z), C.Nonempty → ∀ r, 0 < r → ∀ m : M → Z → Λ, Vert o o' C r m →
    ∃ Q : Picture m, Arrow r C Q.f ∧ FinalProperties o o' C Q.f

section XiTemplate

variable {J V : Type} {o o' : J} {D : Set (J → V)}

def xiLow (o' : J) (d : J → V) : J → V × V := fun j => (d j, d o')

def XiLow (o' : J) (D : Set (J → V)) : Set (J → V × V) := xiLow o' '' D

theorem xiLow_partite (hP : Partite D) : Partite (XiLow o' D) := by
  rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩ j j' e
  exact hP d hd d' hd' j j' (congrArg Prod.fst e)

abbrev XiK (g : Horizontal (XiLow o' D)) : Type := (J → g.H) ⊕ g.H

abbrev XiZ (g : Horizontal (XiLow o' D)) : Type := g.N × (V ⊕ V × XiK g)

open Classical in
noncomputable def xiKK {G : Type} (o : J) (p : J → G) (j : J) : (J → G) ⊕ G :=
  if j = o then Sum.inl p else Sum.inr (p j)

theorem xiKK_self {G : Type} (p : J → G) : xiKK o p o = Sum.inl p := ite_eq_left rfl

theorem xiKK_ne {G : Type} (p : J → G) {j : J} (hj : j ≠ o) : xiKK o p j = Sum.inr (p j) :=
  ite_eq_right hj

theorem xiKK_inl {G : Type} {p x : J → G} {j : J} (h : Sum.inl x = xiKK o p j) :
    j = o ∧ x = p := by
  by_cases hj : j = o
  · subst hj; rw [xiKK_self] at h; exact ⟨rfl, Sum.inl.inj h⟩
  · rw [xiKK_ne p hj] at h; cases h

theorem xiKK_inr {G : Type} {p : J → G} {x : G} {j : J} (h : Sum.inr x = xiKK o p j) :
    j ≠ o ∧ x = p j := by
  by_cases hj : j = o
  · subst hj; rw [xiKK_self] at h; cases h
  · rw [xiKK_ne p hj] at h; exact ⟨hj, Sum.inr.inj h⟩

theorem xiKK_val {G : Type} {p p' : J → G} {j : J} (h : xiKK o p j = xiKK o p' j) :
    p j = p' j := by
  by_cases hj : j = o
  · subst hj; rw [xiKK_self, xiKK_self] at h; rw [Sum.inl.inj h]
  · rw [xiKK_ne p hj, xiKK_ne p' hj] at h; exact Sum.inr.inj h

theorem xi_at (hP : Partite D) {s a : J → V} (hs : s ∈ D) (ha : a ∈ D) {i : J}
    (h : a i ∈ range s) : s i = a i := by
  obtain ⟨k, hk⟩ := h
  obtain rfl := hP s hs a ha _ _ hk
  exact hk

theorem xi_three (hP : Partite D) (hD : Good o o' D) {i j : J} {a b c : J → V} (ha : a ∈ D)
    (hb : b ∈ D) (hc : c ∈ D) (e1 : a i = b i) (e2 : a j = c j) (e3 : b o' = c o') :
    ∃ s ∈ D, s i = a i ∧ s j = a j ∧ s o' = b o' := by
  have t1 : Tog D (a i) (a j) := ⟨a, ha, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
  have t2 : Tog D (a i) (b o') := ⟨b, hb, ⟨i, e1.symm⟩, ⟨o', rfl⟩⟩
  have t3 : Tog D (a j) (b o') := ⟨c, hc, ⟨j, e2.symm⟩, ⟨o', e3.symm⟩⟩
  have sy : ∀ {x y : V}, Tog D x y → Tog D y x := fun ⟨d, hd, h, h'⟩ => ⟨d, hd, h', h⟩
  have re : ∀ {x y : V}, Tog D x y → Tog D x x := fun ⟨d, hd, h, _⟩ => ⟨d, hd, h, h⟩
  obtain ⟨s, hs, H⟩ := hD.clique {a i, a j, b o'} ⟨_, Or.inl rfl⟩ (by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    exacts [re t1, t1, t2, sy t1, re t3, t3, sy t2, sy t3, re (sy t3)])
  exact ⟨s, hs, xi_at hP hs ha (H (Or.inl rfl)), xi_at hP hs ha (H (Or.inr (Or.inl rfl))),
    xi_at hP hs hb (H (Or.inr (Or.inr rfl)))⟩

variable {g : Horizontal (XiLow o' D)}

def XiShared (o : J) (g : Horizontal (XiLow o' D)) (q : g.N) (y : V) (k : XiK g) (v : V) : Prop :=
  ∃ d ∈ D, ∃ j, j ≠ o' ∧ d o' = y ∧ d j = v ∧ k = xiKK o (g.U q ∘ xiLow o' d) j

theorem xiLow_inj {q : g.N} {d d' : J → V} (hd : d ∈ D) (hd' : d' ∈ D) {j j' : J}
    (h : g.U q (xiLow o' d j) = g.U q (xiLow o' d' j')) : d j = d' j' ∧ d o' = d' o' := by
  have := g.inj q (mem_supp (C := XiLow o' D) ⟨d, hd, rfl⟩ j)
    (mem_supp (C := XiLow o' D) ⟨d', hd', rfl⟩ j') h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem xiKK_low (hP : Partite D) {q : g.N} {d d' : J → V} (hd : d ∈ D) (hd' : d' ∈ D) {j j' : J}
    (h : xiKK o (g.U q ∘ xiLow o' d) j = xiKK o (g.U q ∘ xiLow o' d') j') :
    j = j' ∧ d j = d' j ∧ d o' = d' o' := by
  by_cases hj : j = o
  · subst hj
    rw [xiKK_self] at h
    obtain ⟨rfl, e⟩ := xiKK_inl h
    exact ⟨rfl, xiLow_inj hd hd' (congrFun e _)⟩
  · rw [xiKK_ne _ hj] at h
    have := xiLow_inj hd hd' (xiKK_inr h).2
    obtain rfl := hP d hd d' hd' _ _ this.1
    exact ⟨rfl, this⟩

theorem xiKK_congr (hD : Good o o' D) (q : g.N) {d d' : J → V} (hd : d ∈ D) (hd' : d' ∈ D) {j : J}
    (h : d j = d' j) (h2 : d o' = d' o') :
    xiKK o (g.U q ∘ xiLow o' d) j = xiKK o (g.U q ∘ xiLow o' d') j := by
  by_cases hj : j = o
  · subst hj; rw [hD.ends d hd d' hd' h h2]
  · rw [xiKK_ne _ hj, xiKK_ne _ hj]
    exact congrArg Sum.inr (congrArg (g.U q) (Prod.ext h h2))

theorem xiLow_strong (hP : Partite D) (hS : Strong (XiLow o' D) g.U) {p : J → g.H}
    (hp : p ∈ cells (XiLow o' D) g.U) {q : g.N} {d e : J → V} (hd : d ∈ D) (he : e ∈ D) {i j : J}
    (h1 : p i = g.U q (xiLow o' d i)) (h3 : p j = g.U q (xiLow o' e j)) :
    ∃ c ∈ D, c i = d i ∧ c j = e j ∧ c o' = d o' := by
  obtain ⟨_, ⟨c, hc, rfl⟩, H⟩ := hS p hp q
  obtain ⟨k, hk⟩ := H _ (mem_supp (C := XiLow o' D) ⟨d, hd, rfl⟩ i) ⟨i, h1⟩
  obtain ⟨l, hl⟩ := H _ (mem_supp (C := XiLow o' D) ⟨e, he, rfl⟩ j) ⟨j, h3⟩
  exact ⟨c, hc, xi_at hP hc hd ⟨k, congrArg Prod.fst hk⟩, xi_at hP hc he ⟨l, congrArg Prod.fst hl⟩,
    congrArg Prod.snd hk⟩

theorem xiLow_pos {p : J → g.H} (hp : p ∈ cells (XiLow o' D) g.U) (j : J) : g.pos (p j) = j := by
  obtain ⟨q, c, hc, rfl⟩ := hp
  exact g.pos_U q c hc j

theorem xiLow_cell (q : g.N) {d : J → V} (hd : d ∈ D) :
    g.U q ∘ xiLow o' d ∈ cells (XiLow o' D) g.U :=
  mem_cells (C := XiLow o' D) g.U ⟨d, hd, rfl⟩ q

open Classical in
noncomputable def xiC (o : J) (g : Horizontal (XiLow o' D)) (q : g.N) (y : V) (k : XiK g) : XiZ g :=
  (q, if h : ∃ v, XiShared o g q y k v then Sum.inl h.choose else Sum.inr (y, k))

def xiCells (o : J) (g : Horizontal (XiLow o' D)) : Set (XiK g → XiZ g) :=
  {c | ∃ q y, c = xiC o g q y}

theorem xiC_cases (q : g.N) (y : V) (k : XiK g) :
    (∃ v, XiShared o g q y k v ∧ xiC o g q y k = (q, Sum.inl v)) ∨
      ((¬ ∃ v, XiShared o g q y k v) ∧ xiC o g q y k = (q, Sum.inr (y, k))) := by
  classical
  by_cases h : ∃ v, XiShared o g q y k v
  · exact Or.inl ⟨h.choose, h.choose_spec, congrArg (Prod.mk q) (dite_eq_left h)⟩
  · exact Or.inr ⟨h, congrArg (Prod.mk q) (dite_eq_right h)⟩

theorem xiC_fst (q : g.N) (y : V) (k : XiK g) : (xiC o g q y k).1 = q := rfl

theorem xiShared_unique (hP : Partite D) {q : g.N} {y v v' : V} {k : XiK g}
    (h : XiShared o g q y k v) (h' : XiShared o g q y k v') : v = v' := by
  obtain ⟨d, hd, j, _, _, rfl, e⟩ := h
  obtain ⟨d', hd', j', _, _, rfl, e'⟩ := h'
  obtain ⟨rfl, h, -⟩ := xiKK_low hP hd hd' (e.symm.trans e')
  exact h

theorem xiC_sh (hP : Partite D) (q : g.N) {d : J → V} (hd : d ∈ D) {j : J} (hj : j ≠ o') :
    xiC o g q (d o') (xiKK o (g.U q ∘ xiLow o' d) j) = (q, Sum.inl (d j)) := by
  have h : XiShared o g q (d o') (xiKK o (g.U q ∘ xiLow o' d) j) (d j) :=
    ⟨d, hd, j, hj, rfl, rfl, rfl⟩
  rcases xiC_cases (o := o) q (d o') (xiKK o (g.U q ∘ xiLow o' d) j) with ⟨v, hv, e⟩ | ⟨hn, _⟩
  · rw [e, xiShared_unique hP hv h]
  · exact absurd ⟨_, h⟩ hn

theorem xi_inv {q q' : g.N} {y v : V} {k : XiK g} (h : xiC o g q y k = (q', Sum.inl v)) :
    XiShared o g q y k v := by
  rcases xiC_cases (o := o) q y k with ⟨v', hv, e⟩ | ⟨_, e⟩
  · rw [← Sum.inl.inj (congrArg Prod.snd (e.symm.trans h))]; exact hv
  · cases congrArg Prod.snd (e.symm.trans h)

theorem xi_common (hP : Partite D) {q q' : g.N} {y y' : V} {k k' : XiK g}
    (h : xiC o g q y k = xiC o g q' y' k') : q = q' ∧
      ((∃ d ∈ D, ∃ d' ∈ D, ∃ j, j ≠ o' ∧ d o' = y ∧ d' o' = y' ∧ d j = d' j ∧
        k = xiKK o (g.U q ∘ xiLow o' d) j ∧ k' = xiKK o (g.U q' ∘ xiLow o' d') j) ∨
          (y = y' ∧ k = k')) := by
  refine ⟨congrArg Prod.fst h, ?_⟩
  rcases xiC_cases (o := o) q y k with ⟨v, hv, e⟩ | ⟨_, e⟩
  · obtain ⟨d, hd, j, hj, h2, h0, hk⟩ := hv
    obtain ⟨d', hd', j', _, h2', h0', hk'⟩ := xi_inv (h.symm.trans e)
    obtain rfl := hP d hd d' hd' _ _ (h0.trans h0'.symm)
    exact Or.inl ⟨d, hd, d', hd', j, hj, h2, h2', h0.trans h0'.symm, hk, hk'⟩
  · rcases xiC_cases (o := o) q' y' k' with ⟨v, _, e'⟩ | ⟨_, e'⟩
    · cases congrArg Prod.snd (e.symm.trans (h.trans e'))
    · have := Sum.inr.inj (congrArg Prod.snd (e.symm.trans (h.trans e')))
      exact Or.inr ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem xiC_inj (hP : Partite D) (hD : Good o o' D) (q : g.N) (y : V) :
    Injective (xiC o g q y) := by
  intro k k' h
  rcases (xi_common hP h).2 with ⟨d, hd, d', hd', j, _, h2, h2', h0, hk, hk'⟩ | ⟨_, h⟩
  · rw [hk, hk']; exact xiKK_congr hD q hd hd' h0 (h2.trans h2'.symm)
  · exact h

theorem xi_cont (hP : Partite D) {e : J → V} {q : g.N} {y : V}
    (h : ∀ k, xiC o g q (e o') k ∈ range (xiC o g q y)) : e o' = y := by
  obtain ⟨k₁, e₁⟩ := h (xiKK o (g.U q ∘ xiLow o' e) o)
  rcases (xi_common hP e₁).2 with ⟨d, hd, _, _, _, _, h2, _, _, _, _⟩ | ⟨h, _⟩
  · obtain ⟨k₂, e₂⟩ := h (xiKK o (g.U q ∘ xiLow o' d) o)
    rcases (xi_common hP e₂).2 with ⟨_, _, a, ha, _, _, _, a2, _, _, hk⟩ | ⟨h, _⟩
    · exact a2.symm.trans ((xiKK_low hP hd ha hk).2.2.symm.trans h2)
    · exact h.symm
  · exact h.symm

def XiG {G : Type} (o o' : J) (B : Set (J → G)) : Set (((J → G) ⊕ G) → ((J → G) ⊕ G) → Prop) :=
  {ρ | (∀ p b, ¬ ρ (Sum.inl p) (Sum.inr b) ∧ ¬ ρ (Sum.inr b) (Sum.inl p)) ∧
    (∀ p p' t t', ρ (Sum.inl p) (Sum.inl t) → ρ (Sum.inl p') (Sum.inl t') → p = p' ∧ t = t') ∧
    (∀ p t j b, j ≠ o → j ≠ o' → ρ (Sum.inl p) (Sum.inl t) → ρ (Sum.inr (p j)) (Sum.inr b) →
      b = t j) ∧
    ∀ i j a a' b b', ρ (Sum.inr a) (Sum.inr a') → ρ (Sum.inr b) (Sum.inr b') →
      ((∃ p ∈ B, p i = a ∧ p j = b) ↔ ∃ p ∈ B, p i = a' ∧ p j = b')}

theorem xiG_adm {G : Type} (B : Set (J → G)) : Admissible (XiG o o' B) where
  empty_mem := ⟨fun _ _ => ⟨id, id⟩, fun _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ h => h.elim⟩
  down ρ hρ σ h := ⟨fun p b => ⟨fun k => (hρ.1 p b).1 (h _ _ k), fun k => (hρ.1 p b).2 (h _ _ k)⟩,
    fun p p' t t' k k' => hρ.2.1 p p' t t' (h _ _ k) (h _ _ k'),
    fun p t j b h0 h2 k k' => hρ.2.2.1 p t j b h0 h2 (h _ _ k) (h _ _ k'),
    fun i j a a' b b' k k' => hρ.2.2.2 i j a a' b b' (h _ _ k) (h _ _ k')⟩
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
    · rintro i j a a' b b' ⟨m | m, h, h'⟩ ⟨n | n, k, k'⟩
      · exact absurd k (hρ.1 _ _).2
      · exact absurd h (hρ.1 _ _).2
      · exact absurd k (hρ.1 _ _).2
      · exact (hρ.2.2.2 _ _ _ _ _ _ h k).trans (hσ.2.2.2 _ _ _ _ _ _ h' k')

theorem xi_transfer (hP : Partite D) (hD : Good o o' D) (hS : Strong (XiLow o' D) g.U) {q : g.N}
    {d d' e e' : J → V} (hd : d ∈ D) (hd' : d' ∈ D) (he : e ∈ D) (he' : e' ∈ D) {i j k l : J}
    (h2' : d' o' = e' o') (hi : d i = d' i) (hj : e j = e' j) {a a' b b' : g.H}
    (ha : a = g.U q (xiLow o' d i)) (ha' : a' = g.U q (xiLow o' d' i))
    (hb : b = g.U q (xiLow o' e j)) (hb' : b' = g.U q (xiLow o' e' j))
    (h : ∃ p ∈ cells (XiLow o' D) g.U, p k = a ∧ p l = b) :
    ∃ p ∈ cells (XiLow o' D) g.U, p k = a' ∧ p l = b' := by
  obtain ⟨p, hp, p1, p3⟩ := h
  have pi : i = k := by
    rw [← xiLow_pos hp k, p1, ha]
    exact (xiLow_pos (xiLow_cell q hd) i).symm
  have pj : j = l := by
    rw [← xiLow_pos hp l, p3, hb]
    exact (xiLow_pos (xiLow_cell q he) j).symm
  subst pi pj
  obtain ⟨c, hc, c1, c3, c2⟩ := xiLow_strong hP hS hp hd he (p1.trans ha) (p3.trans hb)
  obtain ⟨s, hs, s1, s3, s2⟩ := xi_three hP hD hc hd' he' (c1.trans hi) (c3.trans hj) h2'
  refine ⟨_, xiLow_cell q hs, ?_, ?_⟩
  · rw [ha']; exact congrArg (g.U q) (Prod.ext (s1.trans (c1.trans hi)) s2)
  · rw [hb']; exact congrArg (g.U q) (Prod.ext (s3.trans (c3.trans hj)) (s2.trans h2'))

theorem xi_control (hP : Partite D) (hD : Good o o' D) (hS : Strong (XiLow o' D) g.U) :
    Control (XiG o o' (cells (XiLow o' D) g.U)) (xiCells o g) := by
  rintro _ ⟨q, y, rfl⟩ _ ⟨q', y', rfl⟩ hne
  have key : ∀ k k', rel (xiC o g q y) (xiC o g q' y') k k' → q = q' ∧ y ≠ y' ∧
      ∃ d ∈ D, ∃ d' ∈ D, ∃ j, j ≠ o' ∧ d o' = y ∧ d' o' = y' ∧ d j = d' j ∧
        k = xiKK o (g.U q ∘ xiLow o' d) j ∧ k' = xiKK o (g.U q' ∘ xiLow o' d') j := by
    intro k k' h
    obtain ⟨hq, h⟩ := xi_common hP h
    have hy : y ≠ y' := by rintro rfl; subst hq; exact hne rfl
    rcases h with h | ⟨h, _⟩
    · exact ⟨hq, hy, h⟩
    · exact absurd h hy
  refine ⟨fun p b => ⟨fun h => ?_, fun h => ?_⟩, fun p p' t t' h h' => ?_,
    fun p t j b h0 h2 h h' => ?_, fun k l a a' b b' h h' => ?_⟩
  · obtain ⟨_, _, _, _, _, _, j, _, _, _, _, hk, hk'⟩ := key _ _ h
    exact (xiKK_inr hk').1 (xiKK_inl hk).1
  · obtain ⟨_, _, _, _, _, _, j, _, _, _, _, hk, hk'⟩ := key _ _ h
    exact (xiKK_inr hk).1 (xiKK_inl hk').1
  · obtain ⟨rfl, hy, d, hd, d', hd', j, _, d2, d2', d0, hk, hk'⟩ := key _ _ h
    obtain ⟨_, _, e, he, e', he', j', _, e2, e2', e0, hl, hl'⟩ := key _ _ h'
    obtain ⟨rfl, rfl⟩ := xiKK_inl hk
    obtain ⟨_, rfl⟩ := xiKK_inl hk'
    obtain ⟨rfl, rfl⟩ := xiKK_inl hl
    obtain ⟨_, rfl⟩ := xiKK_inl hl'
    rcases hD.four d hd d' hd' e he e' he' d0 e0 (d2.trans e2.symm) (d2'.trans e2'.symm) with a | a
    · rw [hD.ends d hd e he a (d2.trans e2.symm),
        hD.ends d' hd' e' he' (d0.symm.trans (a.trans e0)) (d2'.trans e2'.symm)]
      exact ⟨rfl, rfl⟩
    · exact absurd (d2.symm.trans (a.trans d2')) hy
  · obtain ⟨rfl, hy, d, hd, d', hd', i, _, d2, d2', d0, hk, hk'⟩ := key _ _ h
    obtain ⟨_, _, e, he, e', he', i', hi', e2, e2', e0, hl, hl'⟩ := key _ _ h'
    obtain ⟨rfl, rfl⟩ := xiKK_inl hk
    obtain ⟨_, rfl⟩ := xiKK_inl hk'
    obtain ⟨n, hl⟩ := xiKK_inr hl
    obtain ⟨_, rfl⟩ := xiKK_inr hl'
    have w := xiLow_inj hd he hl
    obtain rfl := hP d hd e he _ _ w.1
    obtain ⟨s, hs, s0, sj, s2⟩ := xi_three hP hD hd hd' he' d0 (w.1.trans e0) (d2'.trans e2'.symm)
    have hs' := hD.ends s hs d' hd' (s0.trans d0) s2
    refine congrArg (g.U q) (Prod.ext ?_ (e2'.trans d2'.symm))
    show e' j = d' j
    rw [← hs', sj, w.1, e0]
  · obtain ⟨rfl, hy, d, hd, d', hd', i, _, d2, d2', d0, hk, hk'⟩ := key _ _ h
    obtain ⟨_, _, e, he, e', he', i', _, e2, e2', e0, hl, hl'⟩ := key _ _ h'
    have ha := (xiKK_inr hk).2
    have ha' := (xiKK_inr hk').2
    have hb := (xiKK_inr hl).2
    have hb' := (xiKK_inr hl').2
    have t := d2.trans e2.symm
    have t' := d2'.trans e2'.symm
    exact ⟨xi_transfer hP hD hS hd hd' he he' t' d0 e0 ha ha' hb hb',
      xi_transfer hP hD hS hd' hd he' he t d0.symm e0.symm ha' ha hb' hb⟩

end XiTemplate

section XiOrder

variable {J V : Type} {o o' : J} {D : Set (J → V)} {g : Horizontal (XiLow o' D)}

open Classical in
noncomputable def xiBlock [Finite J] (o j : J) : ℕ :=
  if j = o then 0 else 1 + (Finite.equivFin J j).val

theorem xiBlock_self [Finite J] : xiBlock o o = 0 := ite_eq_left rfl

theorem xiBlock_inj [Finite J] {i j : J} (h : xiBlock o i = xiBlock o j) : i = j := by
  have ne : ∀ {k : J}, k ≠ o → xiBlock o k = 1 + (Finite.equivFin J k).val := fun hk =>
    ite_eq_right hk
  by_cases hi : i = o <;> by_cases hj : j = o
  · exact hi.trans hj.symm
  · rw [hi, xiBlock_self, ne hj] at h; omega
  · rw [hj, xiBlock_self, ne hi] at h; omega
  · rw [ne hi, ne hj] at h
    exact (Finite.equivFin J).injective (Fin.ext (by omega))

noncomputable def xiKeyK [Finite J] [Finite g.H] (o : J) (ord : g.H → ℕ) (k : XiK g) :
    (ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiK g)) :=
  toLex (toLex (Sum.elim (fun p => (0, ord (p o))) (fun x => (xiBlock o (g.pos x), ord x)) k),
    Finite.equivFin _ k)

theorem xiKeyK_inj [Finite J] [Finite g.H] (ord : g.H → ℕ) : Injective (xiKeyK (g := g) o ord) :=
  fun _ _ h => (Finite.equivFin _).injective (congrArg (fun t => (ofLex t).2) h)

noncomputable def xiKeyV [Finite J] [Finite V] (o : J) (typ : V → J) (v : V) : ℕ ×ₗ ℕ :=
  toLex (xiBlock o (typ v), (Finite.equivFin V v).val)

theorem xiKeyK_kk [Finite J] [Finite g.H] (ord : g.H → ℕ) (q : g.N) {d : J → V} (hd : d ∈ D)
    (j : J) : (ofLex (xiKeyK (g := g) o ord (xiKK o (g.U q ∘ xiLow o' d) j))).1 =
      toLex (xiBlock o j, ord (g.U q (xiLow o' d j))) := by
  by_cases hj : j = o
  · subst hj; rw [xiKK_self, xiBlock_self]; rfl
  · rw [xiKK_ne _ hj]
    show toLex (xiBlock o (g.pos (g.U q (xiLow o' d j))), ord (g.U q (xiLow o' d j))) = _
    rw [show g.pos (g.U q (xiLow o' d j)) = j from xiLow_pos (xiLow_cell q hd) j]

theorem xiKeyV_lt [Finite J] [Finite V] [Finite g.H] {typ : V → J}
    (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)
    {ord : g.H → ℕ} (ho : ∀ u v v', g.pos (g.U u v) = g.pos (g.U u v') →
      (Finite.equivFin V v.1).val < (Finite.equivFin V v'.1).val → ord (g.U u v) < ord (g.U u v'))
    (q : g.N) {d d' : J → V} (hd : d ∈ D) (hd' : d' ∈ D) {j j' : J}
    (h : xiKeyV o typ (d j) < xiKeyV o typ (d' j')) :
    xiKeyK (g := g) o ord (xiKK o (g.U q ∘ xiLow o' d) j) <
      xiKeyK (g := g) o ord (xiKK o (g.U q ∘ xiLow o' d') j') := by
  rw [Prod.Lex.lt_iff]
  left
  rw [xiKeyK_kk ord q hd, xiKeyK_kk ord q hd', Prod.Lex.toLex_lt_toLex]
  have h := Prod.Lex.toLex_lt_toLex.1 h
  simp only [ht d hd, ht d' hd'] at h
  refine h.imp id fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
  obtain rfl := xiBlock_inj h1
  exact ho q (xiLow o' d j) (xiLow o' d' j)
    ((xiLow_pos (xiLow_cell q hd) j).trans (xiLow_pos (xiLow_cell q hd') j).symm) h2

open Classical in
noncomputable def xiKeyZ [Finite J] [Finite V] [Finite g.H] (o : J) (typ : V → J) (ord : g.H → ℕ) :
    XiZ g → WithBot (ℕ ×ₗ ℕ) ×ₗ WithBot ((ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiK g)))
  | (_, Sum.inl v) => toLex (xiKeyV o typ v, ⊥)
  | (q, Sum.inr (y, k)) => toLex (((Set.toFinite {v : V | ∃ k', XiShared o g q y k' v ∧
      xiKeyK (g := g) o ord k' < xiKeyK (g := g) o ord k}).toFinset).sup
        (fun v => (xiKeyV o typ v : WithBot (ℕ ×ₗ ℕ))), (xiKeyK (g := g) o ord k))

theorem xi_mono [Finite J] [Finite V] [Finite g.H] {typ : V → J} (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)
    {ord : g.H → ℕ} (ho : ∀ u v v', g.pos (g.U u v) = g.pos (g.U u v') →
      (Finite.equivFin V v.1).val < (Finite.equivFin V v'.1).val → ord (g.U u v) < ord (g.U u v'))
    (hP : Partite D) (hD : Good o o' D) (q : g.N) (y : V) {k k' : XiK g}
    (h : xiKeyK (g := g) o ord k < xiKeyK (g := g) o ord k') :
    xiKeyZ o typ ord (xiC o g q y k) < xiKeyZ o typ ord (xiC o g q y k') := by
  have key : ∀ {k k' : XiK g} {v v' : V}, XiShared o g q y k v → XiShared o g q y k' v' →
      xiKeyK (g := g) o ord k < xiKeyK (g := g) o ord k' → xiKeyV o typ v < xiKeyV o typ v' := by
    rintro k k' v v' ⟨d, hd, j, _, d2, rfl, rfl⟩ ⟨d', hd', j', _, d2', rfl, rfl⟩ h
    rcases lt_trichotomy (xiKeyV o typ (d j)) (xiKeyV o typ (d' j')) with h' | h' | h'
    · exact h'
    · have e : d j = d' j' := (Finite.equivFin V).injective
        (Fin.ext (congrArg (fun t => (ofLex t).2) h'))
      obtain rfl := hP d hd d' hd' _ _ e
      rw [xiKK_congr hD q hd hd' e (d2.trans d2'.symm)] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (xiKeyV_lt ht ho q hd' hd h')) (lt_irrefl _)
  rcases xiC_cases (o := o) q y k with ⟨v, hv, e⟩ | ⟨_, e⟩ <;>
  rcases xiC_cases (o := o) q y k' with ⟨v', hv', e'⟩ | ⟨_, e'⟩ <;> rw [e, e']
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (WithBot.coe_lt_coe.2 (key hv hv' h)))
  · refine Prod.Lex.toLex_lt_toLex.2 ?_
    have hle : (xiKeyV o typ v : WithBot (ℕ ×ₗ ℕ)) ≤
        ((Set.toFinite {v : V | ∃ k₁, XiShared o g q y k₁ v ∧
          xiKeyK (g := g) o ord k₁ < xiKeyK (g := g) o ord k'}).toFinset).sup
            (fun v => (xiKeyV o typ v : WithBot (ℕ ×ₗ ℕ))) :=
      Finset.le_sup (f := fun v => (xiKeyV o typ v : WithBot (ℕ ×ₗ ℕ)))
        ((Set.Finite.mem_toFinset _).2 ⟨k, hv, h⟩)
    exact hle.lt_or_eq.imp id fun a => ⟨a, WithBot.bot_lt_coe _⟩
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_))
    intro w hw
    obtain ⟨k₁, h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hw
    exact WithBot.coe_lt_coe.2 (key h1 hv' (h2.trans h))
  · refine Prod.Lex.toLex_lt_toLex.2 ?_
    have hle : ((Set.toFinite {v : V | ∃ k₁, XiShared o g q y k₁ v ∧
        xiKeyK (g := g) o ord k₁ < xiKeyK (g := g) o ord k}).toFinset).sup
          (fun v => (xiKeyV o typ v : WithBot (ℕ ×ₗ ℕ))) ≤
        ((Set.toFinite {v : V | ∃ k₁, XiShared o g q y k₁ v ∧
        xiKeyK (g := g) o ord k₁ < xiKeyK (g := g) o ord k'}).toFinset).sup
          (fun v => (xiKeyV o typ v : WithBot (ℕ ×ₗ ℕ))) := by
      refine Finset.sup_mono fun w hw => ?_
      obtain ⟨k₁, h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hw
      exact (Set.Finite.mem_toFinset _).2 ⟨k₁, h1, h2.trans h⟩
    exact hle.lt_or_eq.imp id fun a => ⟨a, WithBot.coe_lt_coe.2 h⟩

end XiOrder

section XiHorizontal

variable {J V W I : Type} {o o' : J} {D : Set (J → V)} {g : Horizontal (XiLow o' D)} {typ : V → J}
  {f : I → XiZ g → W}

structure XiSystem (o : J) (f : I → XiZ g → W) : Prop where
  inj : ∀ i, Injective (f i)
  strong : Strong (xiCells o g) f
  clean : Clean (xiCells o g) f
  ctrl : Control (XiG o o' (cells (XiLow o' D) g.U)) (cells (xiCells o g) f)

abbrev XiCell (o : J) (f : I → XiZ g → W) : Type :=
  {e : XiK g → W // e ∈ cells (xiCells o g) f}

abbrev XiH (o : J) (f : I → XiZ g → W) : Type := (W × J) ⊕ XiCell o f

noncomputable def xiCopy (o : J) (f : I → XiZ g → W) (u : I × g.N) (y : V) : XiCell o f :=
  ⟨f u.1 ∘ xiC o g u.2 y, u.1, _, ⟨u.2, y, rfl⟩, rfl⟩

open Classical in
noncomputable def xiU (o : J) (typ : V → J) (f : I → XiZ g → W) (u : I × g.N) (v : V) : XiH o f :=
  if typ v = o' then Sum.inr (xiCopy o f u v) else Sum.inl (f u.1 (u.2, Sum.inl v), typ v)

def xiPos : XiH o f → J
  | Sum.inl x => x.2
  | Sum.inr _ => o'

open Classical in
noncomputable def xiPoint (e : XiCell o f) (p : J → g.H) (j : J) : XiH o f :=
  if j = o' then Sum.inr e else Sum.inl (e.1 (xiKK o p j), j)

def xiE (o : J) (f : I → XiZ g → W) : Set (J → XiH o f) :=
  {s | ∃ e, ∃ p ∈ cells (XiLow o' D) g.U, s = xiPoint e p}

theorem xiPoint_ne (e : XiCell o f) (p : J → g.H) {j : J} (hj : j ≠ o') :
    xiPoint e p j = Sum.inl (e.1 (xiKK o p j), j) := ite_eq_right hj

theorem xiPoint_end (e : XiCell o f) (p : J → g.H) : xiPoint e p o' = Sum.inr e := ite_eq_left rfl

theorem xiPoint_cell {e e' : XiCell o f} {p p' : J → g.H} (h : xiPoint e p o' = xiPoint e' p' o') :
    e = e' := by
  rw [xiPoint_end, xiPoint_end] at h
  exact Sum.inr.inj h

theorem xiPos_point (e : XiCell o f) (p : J → g.H) (j : J) : xiPos (xiPoint e p j) = j := by
  by_cases hj : j = o'
  · subst hj; rw [xiPoint_end]; rfl
  · rw [xiPoint_ne e p hj]; rfl

section Typed

variable (ht : ∀ d ∈ D, ∀ j, typ (d j) = j)

include ht

theorem xiU_ne {d : J → V} (hd : d ∈ D) {j : J} (hj : j ≠ o') (u : I × g.N) :
    xiU o typ f u (d j) = Sum.inl (f u.1 (u.2, Sum.inl (d j)), j) := by
  have h := ht d hd j
  unfold xiU
  rw [h]
  exact ite_eq_right hj

theorem xiU_end {d : J → V} (hd : d ∈ D) (u : I × g.N) :
    xiU o typ f u (d o') = Sum.inr (xiCopy o f u (d o')) := ite_eq_left (ht d hd o')

theorem xiPos_U {d : J → V} (hd : d ∈ D) (u : I × g.N) (j : J) :
    xiPos (xiU o typ f u (d j)) = j := by
  by_cases hj : j = o'
  · subst hj; rw [xiU_end ht hd]; rfl
  · rw [xiU_ne ht hd hj]; rfl

theorem xi_type {u : I × g.N} {v : V} (hv : v ∈ supp D) {j : J}
    (h : xiPos (xiU o typ f u v) = j) : ∃ d ∈ D, d j = v := by
  obtain ⟨d, hd, k, rfl⟩ := hv
  rw [xiPos_U ht hd] at h
  exact ⟨d, hd, by rw [h]⟩

end Typed

theorem xiCopy_sh (hP : Partite D) {d : J → V} (hd : d ∈ D) {j : J} (hj : j ≠ o')
    (u : I × g.N) :
    (xiCopy o f u (d o')).1 (xiKK o (g.U u.2 ∘ xiLow o' d) j) = f u.1 (u.2, Sum.inl (d j)) :=
  congrArg (f u.1) (xiC_sh hP u.2 hd hj)

theorem xiU_comp (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hP : Partite D) {d : J → V} (hd : d ∈ D)
    (u : I × g.N) : xiU o typ f u ∘ d = xiPoint (xiCopy o f u (d o')) (g.U u.2 ∘ xiLow o' d) := by
  funext j
  by_cases hj : j = o'
  · subst hj; rw [xiPoint_end]; exact xiU_end ht hd u
  · rw [xiPoint_ne _ _ hj, xiCopy_sh hP hd hj]; exact xiU_ne ht hd hj u

theorem xi_supps (hP : Partite D) {d : J → V} (hd : d ∈ D) {j : J} (hj : j ≠ o') (q : g.N) :
    (q, Sum.inl (d j)) ∈ supp (xiCells o g) := ⟨_, ⟨q, d o', rfl⟩, _, xiC_sh hP q hd hj⟩

theorem xi_suppc (q : g.N) (y : V) (k : XiK g) : xiC o g q y k ∈ supp (xiCells o g) :=
  ⟨_, ⟨q, y, rfl⟩, _, rfl⟩

theorem xiCopy_inj (hS : XiSystem o f) (hP : Partite D) {d : J → V} {u : I × g.N}
    {y : V} (h : xiCopy o f u (d o') = xiCopy o f u y) : d o' = y :=
  xi_cont (o := o) hP (q := u.2)
    (fun j => ⟨j, (hS.inj _ (congrFun (congrArg Subtype.val h) j)).symm⟩)

theorem xi_clean (hS : XiSystem o f) {u u' : I × g.N} (hu : u ≠ u') {z z' : XiZ g}
    (hz : z ∈ supp (xiCells o g)) (hz' : z' ∈ supp (xiCells o g)) (h1 : z.1 = u.2)
    (h2 : z'.1 = u'.2) (h : f u.1 z = f u'.1 z') : ∃ y, ∀ z ∈ supp (xiCells o g),
      ∀ z' ∈ supp (xiCells o g), f u.1 z = f u'.1 z' → z ∈ range (xiC o g u.2 y) := by
  have hi : u.1 ≠ u'.1 := by
    intro e
    rw [← e] at h
    exact hu (Prod.ext e (by rw [← h1, ← h2, hS.inj _ h]))
  obtain ⟨_, ⟨q, y, rfl⟩, H⟩ := hS.clean _ _ hi
  obtain ⟨j, hj⟩ := H z hz z' hz' h
  have : q = u.2 := by rw [← h1, ← hj, xiC_fst]
  subst this
  exact ⟨y, H⟩

theorem xi_strong (hS : XiSystem o f) (e : XiCell o f) (u : I × g.N) {z : XiZ g}
    (hz : z ∈ supp (xiCells o g)) (h1 : z.1 = u.2) (h : f u.1 z ∈ range e.1) :
    ∃ y, ∀ z ∈ supp (xiCells o g), f u.1 z ∈ range e.1 → z ∈ range (xiC o g u.2 y) := by
  obtain ⟨_, ⟨q, y, rfl⟩, H⟩ := hS.strong e.1 e.2 u.1
  obtain ⟨j, hj⟩ := H z hz h
  have : q = u.2 := by rw [← h1, ← hj, xiC_fst]
  subst this
  exact ⟨y, H⟩

theorem xi_range (hP : Partite D) {q : g.N} {y : V} {e : J → V} (he : e ∈ D) {j : J}
    (h : (q, Sum.inl (e j)) ∈ range (xiC o g q y)) : ∃ d ∈ D, d o' = y ∧ d j = e j := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨d, hd, j', _, h2, h0, _⟩ := xi_inv hk
  obtain rfl := hP d hd e he _ _ h0
  exact ⟨d, hd, h2, h0⟩

theorem xi_ctrl (hS : XiSystem o f) {e e' : XiCell o f} (h : e ≠ e') :
    rel e.1 e'.1 ∈ XiG o o' (cells (XiLow o' D) g.U) :=
  hS.ctrl _ e.2 _ e'.2 (fun k => h (Subtype.ext k))

theorem xi_cellInj (hS : XiSystem o f) (hP : Partite D) (hD : Good o o' D) (e : XiCell o f) :
    Injective e.1 := by
  obtain ⟨_, i, _, ⟨q, y, rfl⟩, rfl⟩ := e
  exact (hS.inj i).comp (xiC_inj hP hD q y)

theorem xiPoint_eq {e e' : XiCell o f} {p p' : J → g.H} {j : J} (hj : j ≠ o')
    (h : xiPoint e p j = xiPoint e' p' j) : e.1 (xiKK o p j) = e'.1 (xiKK o p' j) := by
  rw [xiPoint_ne _ _ hj, xiPoint_ne _ _ hj] at h
  exact congrArg Prod.fst (Sum.inl.inj h)

theorem xiPoint_o (ho : o ≠ o') {e e' : XiCell o f} {p p' : J → g.H}
    (h : xiPoint e p o = xiPoint e' p' o) : e.1 (Sum.inl p) = e'.1 (Sum.inl p') := by
  have h := xiPoint_eq ho h
  rwa [xiKK_self, xiKK_self] at h

theorem xi_ends (ho : o ≠ o') (hS : XiSystem o f) (hP : Partite D) (hD : Good o o' D) :
    EndsDet o o' (xiE o f) := by
  rintro _ ⟨e, p, hp, rfl⟩ _ ⟨e', p', hp', rfl⟩ h0 h2
  obtain rfl := xiPoint_cell h2
  rw [Sum.inl.inj (xi_cellInj hS hP hD e (xiPoint_o ho h0))]

theorem xi_four (ho : o ≠ o') (hS : XiSystem o f) : NoFour o o' (xiE o f) := by
  rintro _ ⟨a, p, _, rfl⟩ _ ⟨b, t, _, rfl⟩ _ ⟨c, p', _, rfl⟩ _ ⟨d, t', _, rfl⟩ h0 h0' h2 h2'
  obtain rfl := xiPoint_cell h2
  obtain rfl := xiPoint_cell h2'
  by_cases h : a = b
  · subst h; exact Or.inr (by rw [xiPoint_end, xiPoint_end])
  · obtain ⟨rfl, -⟩ := (xi_ctrl hS h).2.1 p p' t t' (xiPoint_o ho h0) (xiPoint_o ho h0')
    exact Or.inl rfl

theorem xi_pair (hP : Partite D) (hG : Strong (XiLow o' D) g.U) {e : XiCell o f} {u : I × g.N}
    {y : V} (K : rel e.1 (xiCopy o f u y).1 ∈ XiG o o' (cells (XiLow o' D) g.U)) {p : J → g.H}
    (hp : p ∈ cells (XiLow o' D) g.U) {i j : J} (hi : i ≠ o') (hj : j ≠ o') {c c' : J → V}
    (hc : c ∈ D) (hc' : c' ∈ D)
    (h : rel e.1 (xiCopy o f u y).1 (xiKK o p i) (xiKK o (g.U u.2 ∘ xiLow o' c) i))
    (h' : rel e.1 (xiCopy o f u y).1 (xiKK o p j) (xiKK o (g.U u.2 ∘ xiLow o' c') j)) :
    Tog D (c i) (c' j) := by
  by_cases i0 : i = o <;> by_cases j0 : j = o
  · subst i0; subst j0
    rw [xiKK_self, xiKK_self] at h h'
    exact ⟨c, hc, ⟨_, rfl⟩, _, (xiLow_inj hc hc' (congrFun (K.2.1 _ _ _ _ h h').2 _)).1⟩
  · subst i0
    rw [xiKK_self, xiKK_self] at h
    rw [xiKK_ne _ j0, xiKK_ne _ j0] at h'
    exact ⟨c, hc, ⟨_, rfl⟩, _, (xiLow_inj hc' hc (K.2.2.1 _ _ j _ j0 hj h h')).1.symm⟩
  · subst j0
    rw [xiKK_self, xiKK_self] at h'
    rw [xiKK_ne _ i0, xiKK_ne _ i0] at h
    exact ⟨c', hc', ⟨_, (xiLow_inj hc hc' (K.2.2.1 _ _ i _ i0 hi h' h)).1.symm⟩, _, rfl⟩
  · rw [xiKK_ne _ i0, xiKK_ne _ i0] at h
    rw [xiKK_ne _ j0, xiKK_ne _ j0] at h'
    obtain ⟨p', hp', p1, p3⟩ := (K.2.2.2 i j _ _ _ _ h h').1 ⟨p, hp, rfl, rfl⟩
    obtain ⟨b, hb, b1, b3, -⟩ := xiLow_strong hP hG hp' (q := u.2) hc hc' p1 p3
    exact ⟨b, hb, ⟨_, b1⟩, _, b3⟩

theorem xi_x1 (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem o f) (hP : Partite D)
    (hD : Good o o' D) (hG : Strong (XiLow o' D) g.U) (hne : D.Nonempty) :
    ∀ s ∈ xiE o f, ∀ u, ∃ d ∈ D, ∀ v ∈ supp D, xiU o typ f u v ∈ range s → v ∈ range d := by
  rintro _ ⟨e, p, hp, rfl⟩ u
  have fin : (∃ d ∈ D, ∀ d' ∈ D, ∀ j, xiU o typ f u (d' j) = xiPoint e p j → d' j ∈ range d) →
      ∃ d ∈ D, ∀ v ∈ supp D, xiU o typ f u v ∈ range (xiPoint e p) → v ∈ range d := by
    rintro ⟨d, hd, H⟩
    refine ⟨d, hd, ?_⟩
    rintro _ ⟨d', hd', j, rfl⟩ ⟨k, hk⟩
    have hjk : k = j := by rw [← xiPos_point e p k, hk, xiPos_U ht hd']
    subst hjk
    exact H d' hd' k hk.symm
  apply fin
  have sh : ∀ {d : J → V}, d ∈ D → ∀ {j : J}, j ≠ o' → xiU o typ f u (d j) = xiPoint e p j →
      e.1 (xiKK o p j) = f u.1 (u.2, Sum.inl (d j)) := by
    intro d hd j hj h
    rw [xiU_ne ht hd hj, xiPoint_ne _ _ hj] at h
    exact (congrArg Prod.fst (Sum.inl.inj h)).symm
  have sy : ∀ {d : J → V}, d ∈ D → xiU o typ f u (d o') = xiPoint e p o' →
      xiCopy o f u (d o') = e := by
    intro d hd h
    rw [xiU_end ht hd, xiPoint_end] at h
    exact Sum.inr.inj h
  by_cases hs : ∃ j, j ≠ o' ∧ ∃ d ∈ D, xiU o typ f u (d j) = xiPoint e p j
  · obtain ⟨j₀, hj₀, d₀, hd₀, h₀⟩ := hs
    by_cases hy : ∃ d₂ ∈ D, xiCopy o f u (d₂ o') = e
    · obtain ⟨d₂, hd₂, rfl⟩ := hy
      obtain ⟨_, ⟨c, hc, rfl⟩, H⟩ := hG p hp u.2
      have inv : ∀ {d : J → V}, d ∈ D → ∀ {j : J}, j ≠ o' →
          xiU o typ f u (d j) = xiPoint (xiCopy o f u (d₂ o')) p j →
          c o' = d₂ o' ∧ d j ∈ range c := by
        intro d hd j hj h
        obtain ⟨a, ha, j', _, a2, a0, hk⟩ := xi_inv (hS.inj _ (sh hd hj h))
        obtain rfl := hP a ha d hd _ _ a0
        obtain ⟨k, hk⟩ := H _ (mem_supp (C := XiLow o' D) ⟨a, ha, rfl⟩ j') ⟨j', xiKK_val hk⟩
        exact ⟨(congrArg Prod.snd hk).trans a2, k, (congrArg Prod.fst hk).trans a0⟩
      refine ⟨c, hc, fun d hd j h => ?_⟩
      by_cases hj : j = o'
      · subst hj
        exact ⟨_, (inv hd₀ hj₀ h₀).1.trans (xiCopy_inj hS hP (sy hd h)).symm⟩
      · exact (inv hd hj h).2
    · obtain ⟨y, H⟩ := xi_strong hS e u (xi_supps hP hd₀ hj₀ u.2) rfl ⟨_, sh hd₀ hj₀ h₀⟩
      have inv : ∀ {d : J → V}, d ∈ D → ∀ {j : J}, j ≠ o' →
          xiU o typ f u (d j) = xiPoint e p j → ∃ c ∈ D, c o' = y ∧ c j = d j ∧
            rel e.1 (xiCopy o f u y).1 (xiKK o p j) (xiKK o (g.U u.2 ∘ xiLow o' c) j) := by
        intro d hd j hj h
        obtain ⟨c, hc, c2, c0⟩ := xi_range hP hd (H _ (xi_supps hP hd hj u.2) ⟨_, sh hd hj h⟩)
        refine ⟨c, hc, c2, c0, ?_⟩
        show e.1 _ = _
        rw [sh hd hj h, ← c2, xiCopy_sh hP hc hj, c0]
      obtain ⟨c₀, hc₀, rfl, -⟩ := inv hd₀ hj₀ h₀
      have K := xi_ctrl hS (e := e) (e' := xiCopy o f u (c₀ o'))
        (fun k => hy ⟨c₀, hc₀, k.symm⟩)
      obtain ⟨d, hd, hκ⟩ := hD.clique {v | v = c₀ o' ∨ ∃ i, i ≠ o' ∧ ∃ a ∈ D, a i = v ∧
          xiU o typ f u (a i) = xiPoint e p i} ⟨_, Or.inl rfl⟩ (by
        rintro v (rfl | ⟨i, hi, a, ha, rfl, h⟩) w (rfl | ⟨j, hj, b, hb, rfl, h'⟩)
        · exact ⟨c₀, hc₀, ⟨_, rfl⟩, _, rfl⟩
        · obtain ⟨c, hc, c2, c0, -⟩ := inv hb hj h'
          exact ⟨c, hc, ⟨_, c2⟩, _, c0⟩
        · obtain ⟨c, hc, c2, c0, -⟩ := inv ha hi h
          exact ⟨c, hc, ⟨_, c0⟩, _, c2⟩
        · obtain ⟨c, hc, c2, c0, r⟩ := inv ha hi h
          obtain ⟨c', hc', c2', c0', r'⟩ := inv hb hj h'
          rw [← c0, ← c0']
          exact xi_pair hP hG K hp hi hj hc hc' r r')
      refine ⟨d, hd, fun a ha j h => ?_⟩
      by_cases hj : j = o'
      · subst hj
        exact absurd ⟨a, ha, sy ha h⟩ hy
      · exact hκ (Or.inr ⟨j, hj, a, ha, rfl, h⟩)
  · have hs : ∀ {d : J → V}, d ∈ D → ∀ {j : J}, xiU o typ f u (d j) = xiPoint e p j → j = o' :=
      fun {d} hd {j} h => by_contra fun hj => hs ⟨j, hj, d, hd, h⟩
    by_cases hy : ∃ d₂ ∈ D, xiCopy o f u (d₂ o') = e
    · obtain ⟨d₂, hd₂, h₂⟩ := hy
      refine ⟨d₂, hd₂, fun d hd j h => ?_⟩
      obtain rfl := hs hd h
      exact ⟨_, xiCopy_inj hS hP (h₂.trans (sy hd h).symm)⟩
    · obtain ⟨d₀, hd₀⟩ := hne
      refine ⟨d₀, hd₀, fun d hd j h => ?_⟩
      obtain rfl := hs hd h
      exact absurd ⟨d, hd, sy hd h⟩ hy

theorem xi_im (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) {e : XiCell o f} {p : J → g.H} {u : I × g.N}
    {j : J} (h : xiPoint e p j ∈ xiU o typ f u '' supp D) :
    ∃ d ∈ D, xiU o typ f u (d j) = xiPoint e p j := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨d, hd, rfl⟩ := xi_type ht hv (j := j) (by rw [h, xiPos_point])
  exact ⟨d, hd, h⟩

theorem xi_x2 (ho : o ≠ o') (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem o f)
    (hP : Partite D) : Neighbors o o' D (xiU o typ f) (xiE o f) := by
  have shift : ∀ {d : J → V}, d ∈ D → ∀ {e : XiCell o f} {p : J → g.H} {u : I × g.N},
      xiU o typ f u (d o) = xiPoint e p o → f u.1 (u.2, Sum.inl (d o)) = e.1 (Sum.inl p) := by
    intro d hd e p u k
    rw [xiU_ne ht hd ho, xiPoint_ne _ _ ho, xiKK_self] at k
    exact congrArg Prod.fst (Sum.inl.inj k)
  constructor
  · rintro u _ ⟨e, p, _, rfl⟩ _ ⟨e', p', _, rfl⟩ h2 h0 hs hs'
    obtain rfl := xiPoint_cell h2
    obtain ⟨d, hd, k⟩ := xi_im ht hs
    obtain ⟨d', hd', k'⟩ := xi_im ht hs'
    have k := shift hd k
    have k' := shift hd' k'
    obtain ⟨y, H⟩ := xi_strong hS e u (xi_supps hP hd ho u.2) rfl ⟨_, k.symm⟩
    obtain ⟨a, ha, rfl, a0⟩ := xi_range hP hd (H _ (xi_supps hP hd ho u.2) ⟨_, k.symm⟩)
    obtain ⟨b, hb, b2, b0⟩ := xi_range hP hd' (H _ (xi_supps hP hd' ho u.2) ⟨_, k'.symm⟩)
    have hp : p ≠ p' := by rintro rfl; exact h0 rfl
    have r1 : e.1 (Sum.inl p) = (xiCopy o f u (a o')).1 (Sum.inl (g.U u.2 ∘ xiLow o' a)) := by
      rw [← xiKK_self (o := o) (g.U u.2 ∘ xiLow o' a), xiCopy_sh hP ha ho, a0, k]
    have r2 : e.1 (Sum.inl p') = (xiCopy o f u (a o')).1 (Sum.inl (g.U u.2 ∘ xiLow o' b)) := by
      rw [← b2, ← xiKK_self (o := o) (g.U u.2 ∘ xiLow o' b), xiCopy_sh hP hb ho, b0, k']
    have he : e = xiCopy o f u (a o') := by
      by_contra he
      exact hp ((xi_ctrl hS he).2.1 _ _ _ _ r1 r2).1
    subst he
    obtain ⟨c, hc, j, _, c2, _, hj⟩ := xi_inv (hS.inj _ k).symm
    obtain ⟨_, rfl⟩ := xiKK_inl hj
    refine ⟨c, hc, ?_⟩
    rw [xiU_comp ht hP hc, c2]
  · rintro u _ ⟨e, p, _, rfl⟩ _ ⟨e', p', _, rfl⟩ h0 h2 hs hs'
    have h0 := xiPoint_o ho h0
    obtain ⟨d, hd, k⟩ := xi_im ht hs
    obtain ⟨d', hd', k'⟩ := xi_im ht hs'
    rw [xiU_end ht hd, xiPoint_end] at k
    rw [xiU_end ht hd', xiPoint_end] at k'
    obtain rfl : xiCopy o f u (d o') = e := Sum.inr.inj k
    obtain rfl : xiCopy o f u (d' o') = e' := Sum.inr.inj k'
    rcases (xi_common hP (hS.inj _ h0)).2 with ⟨c, hc, _, _, j, _, c2, _, _, hj, _⟩ | ⟨h, _⟩
    · obtain ⟨_, rfl⟩ := xiKK_inl hj
      refine ⟨c, hc, ?_⟩
      rw [xiU_comp ht hP hc, c2]
    · exact absurd (by rw [xiPoint_end, xiPoint_end, h]) h2

theorem xi_x3 (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem o f) (hP : Partite D)
    (hne : D.Nonempty) {u u' : I × g.N} (hu : u ≠ u') : ∃ y, ∀ v ∈ supp D, ∀ v' ∈ supp D,
      xiU o typ f u v = xiU o typ f u' v' → ∃ d ∈ D, d o' = y ∧ v ∈ range d := by
  have key : ∀ v ∈ supp D, ∀ v' ∈ supp D, xiU o typ f u v = xiU o typ f u' v' →
      ∃ z ∈ supp (xiCells o g), ∃ z' ∈ supp (xiCells o g), z.1 = u.2 ∧ z'.1 = u'.2 ∧
        f u.1 z = f u'.1 z' := by
    rintro _ ⟨d, hd, j, rfl⟩ v' hv' h
    obtain ⟨d', hd', rfl⟩ := xi_type ht hv' (j := j) (by rw [← h, xiPos_U ht hd])
    by_cases hj : j = o'
    · subst hj
      rw [xiU_end ht hd, xiU_end ht hd'] at h
      exact ⟨_, xi_suppc u.2 (d j) (xiKK o (g.U u.2 ∘ xiLow j d) o), _, xi_suppc u'.2 (d' j) _,
        rfl, rfl, congrFun (congrArg Subtype.val (Sum.inr.inj h)) _⟩
    · rw [xiU_ne ht hd hj, xiU_ne ht hd' hj] at h
      exact ⟨_, xi_supps hP hd hj u.2, _, xi_supps hP hd' hj u'.2, rfl, rfl,
        congrArg Prod.fst (Sum.inl.inj h)⟩
  by_cases hv : ∃ v ∈ supp D, ∃ v' ∈ supp D, xiU o typ f u v = xiU o typ f u' v'
  · obtain ⟨v, hv, v', hv', h⟩ := hv
    obtain ⟨z, hz, z', hz', h1, h2, h3⟩ := key v hv v' hv' h
    obtain ⟨y, H⟩ := xi_clean hS hu hz hz' h1 h2 h3
    refine ⟨y, ?_⟩
    rintro _ ⟨d, hd, j, rfl⟩ v' hv' h
    obtain ⟨d', hd', rfl⟩ := xi_type ht hv' (j := j) (by rw [← h, xiPos_U ht hd])
    by_cases hj : j = o'
    · subst hj
      rw [xiU_end ht hd, xiU_end ht hd'] at h
      exact ⟨d, hd, xi_cont (o := o) hP (fun k => H _ (xi_suppc _ _ k) _ (xi_suppc u'.2 (d' j) k)
        (congrFun (congrArg Subtype.val (Sum.inr.inj h)) k)), j, rfl⟩
    · rw [xiU_ne ht hd hj, xiU_ne ht hd' hj] at h
      obtain ⟨c, hc, c2, cj⟩ := xi_range hP hd (H _ (xi_supps hP hd hj u.2) _
        (xi_supps hP hd' hj u'.2) (congrArg Prod.fst (Sum.inl.inj h)))
      exact ⟨c, hc, c2, j, cj⟩
  · obtain ⟨d, _⟩ := hne
    exact ⟨d o, fun v h v' h' e => absurd ⟨v, h, v', h', e⟩ hv⟩

noncomputable def xiHorizontal [Finite J] [Finite W] [Finite I] [Nonempty I]
    (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem o f) (hP : Partite D) : Horizontal D where
  H := XiH o f
  N := I × g.N
  pos := xiPos
  U := xiU o typ f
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
    have hj : j = j' := by rw [← xiPos_U (o := o) (f := f) ht hd u j, h, xiPos_U ht hd']
    subst hj
    by_cases hj : j = o'
    · subst hj
      rw [xiU_end ht hd, xiU_end ht hd'] at h
      exact xiCopy_inj hS hP (Sum.inr.inj h)
    · rw [xiU_ne ht hd hj, xiU_ne ht hd' hj] at h
      exact Sum.inl.inj (congrArg Prod.snd (hS.inj _ (congrArg Prod.fst (Sum.inl.inj h))))

theorem xi_prop [Finite J] [Finite W] [Finite I] [Nonempty I] (ho : o ≠ o')
    (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hS : XiSystem o f) (hP : Partite D) (hD : Good o o' D)
    (hne : D.Nonempty) (hG : Strong (XiLow o' D) g.U) :
    XiProperties o o' (xiHorizontal ht hS hP) (xiE o f) where
  cells_sub := by
    rintro _ ⟨u, d, hd, rfl⟩
    exact ⟨_, _, xiLow_cell u.2 hd, xiU_comp ht hP hd u⟩
  pos_E := by
    rintro _ ⟨e, p, _, rfl⟩ j
    exact xiPos_point e p j
  ends := xi_ends ho hS hP hD
  four := xi_four ho hS
  x1 := xi_x1 ht hS hP hD hG hne
  x2 := xi_x2 ho ht hS hP
  x3 _ _ hu := xi_x3 ht hS hP hne hu

theorem xi_arrow (ht : ∀ d ∈ D, ∀ j, typ (d j) = j) (hP : Partite D) {r r' : ℕ} (hr : 0 < r)
    (φ : ((J → g.H) → Fin r) ≃ Fin r') (hF : Arrow r' (xiCells o g) f)
    (hA : Arrow r (XiLow o' D) g.U) : Arrow r D (xiU o typ f) := by
  classical
  intro χ
  obtain ⟨i, k, hk⟩ := hF (fun e => φ (fun p =>
    if he : e ∈ cells (xiCells o g) f then χ (xiPoint ⟨e, he⟩ p) else ⟨0, hr⟩))
  obtain ⟨q, c, hc⟩ := hA (φ.symm k)
  refine ⟨(i, q), c, fun d hd => ?_⟩
  have h := congrFun (φ.eq_symm_apply.2 (hk (xiC o g q (d o')) ⟨q, d o', rfl⟩))
    (g.U q ∘ xiLow o' d)
  rw [← hc (xiLow o' d) ⟨d, hd, rfl⟩, ← h, xiU_comp ht hP hd]
  exact (dite_eq_left (t := fun he : f i ∘ xiC o g q (d o') ∈ cells (xiCells o g) f =>
    χ (xiPoint ⟨_, he⟩ (g.U q ∘ xiLow o' d))) (xiCopy o f (i, q) (d o')).2).symm

end XiHorizontal

theorem lemma_xi : LemmaXi := by
  intro J V _ _ o o' ho D hne hP hD r hr
  have : Nonempty J := ⟨o⟩
  have hO := lemma_omega lemma_cpl
  obtain ⟨typ, ht⟩ := cpl_pos hP
  obtain ⟨g, hA, hG, -, hord⟩ := cpl_hj (XiLow o' D) (xiLow_partite hP) r hr
  obtain ⟨ord, hord⟩ := hord (fun v => (Finite.equivFin V v.1).val)
  have := g.finH
  have := g.finN
  let κ : XiZ g → (WithBot (ℕ ×ₗ ℕ) ×ₗ WithBot ((ℕ ×ₗ ℕ) ×ₗ Fin (Nat.card (XiK g)))) ×ₗ
      Fin (Nat.card (XiZ g)) := fun z => toLex (xiKeyZ o typ ord z, Finite.equivFin _ z)
  have hκ : Injective κ := fun z z' h =>
    (Finite.equivFin _).injective (congrArg (fun t => (ofLex t).2) h)
  let oJ : LinearOrder (XiK g) := LinearOrder.lift' (xiKeyK (g := g) o ord) (xiKeyK_inj ord)
  let oZ : LinearOrder (XiZ g) := LinearOrder.lift' κ hκ
  have hr' : 0 < Nat.card ((J → g.H) → Fin r) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact Nat.card_pos
  obtain ⟨N, hN⟩ := lemma_ramsey (Nat.card (XiK g)) (Nat.card (XiZ g)) _ hr'
  obtain ⟨q⟩ := g.nonN
  obtain ⟨d, hd⟩ := id hne
  obtain ⟨W, I, f, tag, hW, hI, hI', het, hF, hFu, hL, hK⟩ :=
    @hO _ _ _ _ oJ oZ (xiCells o g) ⟨_, q, d o', rfl⟩ (by
      rintro _ ⟨q, y, rfl⟩ j j' h
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (xi_mono ht hord hP hD q y h))) _ hr' N hN
  have hS : XiSystem o f := ⟨fun i z z' h => (het i).injective (congrArg tag h), hFu, hL,
    hK _ (xiG_adm _) (xi_control hP hD hG)⟩
  exact ⟨xiHorizontal ht hS hP, xi_arrow ht hP hr (Finite.equivFin _) hF hA, xiE o f,
    xi_prop ho ht hS hP hD hne hG⟩

section Steps

variable {J Z Λ M : Type} {m : M → Z → Λ} {C : Set (J → Z)} {o o' : J}

def Near {X : Type} (F : Set (Set X)) (x y : X) : Prop := x ≠ y ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A

def Edge {X : Type} (o o' : J) (S : Set (J → X)) (x y : X) : Prop := ∃ s ∈ S, s o = x ∧ s o' = y

def Tri (o o' : J) (Q : Picture m) (F : Set (Set Q.V)) (τ : J → Λ) : Prop :=
  ∀ x y z, Q.lam x = τ o → Q.lam y = τ o' → Q.lam z ∈ range τ → Near F x y → Near F x z →
    Near F y z → ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A

theorem near_symm {X : Type} {F : Set (Set X)} {x y : X} (h : Near F x y) : Near F y x :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩

theorem noFour_edge {X : Type} {S : Set (J → X)} : NoFour o o' S ↔ ∀ x x' y y', Edge o o' S x y →
    Edge o o' S x y' → Edge o o' S x' y → Edge o o' S x' y' → x = x' ∨ y = y' := by
  constructor
  · rintro H _ _ _ _ ⟨a, ha, rfl, rfl⟩ ⟨b, hb, e1, rfl⟩ ⟨c, hc, rfl, e2⟩ ⟨d, hd, e3, e4⟩
    exact H a ha b hb c hc d hd e1.symm e3.symm e2.symm e4.symm
  · intro H a ha b hb c hc d hd e1 e2 e3 e4
    exact H _ _ _ _ ⟨a, ha, rfl, rfl⟩ ⟨b, hb, e1.symm, rfl⟩ ⟨c, hc, rfl, e3.symm⟩
      ⟨d, hd, e2.symm, e4.symm⟩

def lvl (Q : Picture m) (τ : J → Λ) : Set Q.V := {v | Q.lam v ∈ range τ}

noncomputable def lpos (o : J) (Q : Picture m) (τ : J → Λ) (v : Q.V) : J :=
  @invFun J Λ ⟨o⟩ τ (Q.lam v)

theorem lam_lpos {Q : Picture m} {τ : J → Λ} {v : Q.V} (h : v ∈ lvl Q τ) :
    τ (lpos o Q τ v) = Q.lam v := @invFun_eq J Λ ⟨o⟩ τ (Q.lam v) h

theorem lpos_eq {Q : Picture m} {τ : J → Λ} (hτ : Injective τ) {v : Q.V} {j : J}
    (h : Q.lam v = τ j) : lpos o Q τ v = j := hτ ((lam_lpos ⟨j, h.symm⟩).trans h)

theorem frame_of {Q : Picture m} {F : Set (Set Q.V)} {τ : J → Λ} (hτ : Injective τ)
    (h1 : ∀ s ∈ cells C Q.f, ∃ A ∈ F, range s ⊆ A) (h2 : ∀ A ∈ F, InjOn Q.lam A)
    (h3 : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, Q.lam x = τ o → Q.lam y = τ o' →
      ∃ d ∈ Q.D C τ, d o = x ∧ d o' = y ∧ ∀ z ∈ A, Q.lam z ∈ range τ → z ∈ range d)
    (h4 : EndsDet o o' (Q.D C τ)) (h5 : NoFour o o' (Q.D C τ)) (h6 : Tri o o' Q F τ) :
    Frame o o' (Q.D C τ) (lvl Q τ) (lpos o Q τ) (Near F) where
  mem d hd j := ⟨j, (congrFun hd.2 j).symm⟩
  typ d hd j := lpos_eq hτ (congrFun hd.2 j)
  symm _ _ := near_symm
  ne x hx y hy h e := by
    obtain ⟨hne, A, hA, hxA, hyA⟩ := h
    exact hne (h2 A hA hxA hyA (by rw [← lam_lpos (o := o) hx, e, lam_lpos hy]))
  tog d hd j k hjk := by
    obtain ⟨A, hA, H⟩ := h1 d hd.1
    refine ⟨fun e => hjk (hτ ?_), A, hA, H ⟨j, rfl⟩, H ⟨k, rfl⟩⟩
    rw [← hd.2]
    exact congrArg Q.lam e
  edge x hx y hy h e e' := by
    obtain ⟨hne, A, hA, hxA, hyA⟩ := h
    obtain ⟨d, hd, h, h', -⟩ := h3 A hA x hxA y hyA (by rw [← e, lam_lpos hx])
      (by rw [← e', lam_lpos hy])
    exact ⟨d, hd, h, h'⟩
  ends := h4
  four := h5
  tri x hx y hy z hz hxy hxz hyz e e' := by
    have ex : Q.lam x = τ o := by rw [← e, lam_lpos hx]
    have ey : Q.lam y = τ o' := by rw [← e', lam_lpos hy]
    obtain ⟨A, hA, hxA, hyA, hzA⟩ := h6 x y z ex ey hz hxy hxz hyz
    obtain ⟨d, hd, h, h', H⟩ := h3 A hA x hxA y hyA ex ey
    exact ⟨d, hd, h, h', H z hzA hz⟩

def glueOf {Q : Picture m} {τ : J → Λ} (h : Paste (lvl Q τ) (lpos o Q τ)) : Q.Glue τ where
  H := h.H
  N := h.N
  pos := h.posH
  A := lvl Q τ
  U := h.U
  finH := h.finH
  finN := h.finN
  nonN := h.nonN
  lev u v hv := by rw [h.pos_U u v hv]; exact lam_lpos hv
  inj := h.inj

theorem glue_extends {Q : Picture m} {τ : J → Λ} (h : Paste (lvl Q τ) (lpos o Q τ)) {r : ℕ}
    (hA : Arrow r (Q.D C τ) h.U) : Picture.Extends r C τ Q (Q.step (glueOf h)) :=
  Q.step_extends (glueOf h) (fun _ hs j => ⟨j, (congrFun hs.2 j).symm⟩) hA

theorem phi_inr {Q : Picture m} {τ : J → Λ} {g : Q.Glue τ} {u u' : g.N} {v p : Q.V}
    (e : Q.phi g u v = Sum.inr (u', p)) : u = u' ∧ v = p ∧ v ∉ g.A := by
  by_cases hv : v ∈ g.A
  · rw [Q.phi_inside g hv] at e; cases e
  · rw [Q.phi_outside g hv] at e
    have := Sum.inr.inj e
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this, hv⟩

def stepSets {Q : Picture m} {τ : J → Λ} (g : Q.Glue τ) (F : Set (Set Q.V)) :
    Set (Set (Q.step g).V) := {A | ∃ u, ∃ B ∈ F, Q.phi g u '' B = A}

variable {Q : Picture m} {τ : J → Λ} {h : Paste (lvl Q τ) (lpos o Q τ)} {F : Set (Set Q.V)}

theorem near_private {u : h.N} {p : Q.V} {y : (Q.step (glueOf h)).V}
    (H : Near (stepSets (glueOf h) F) (Sum.inr (u, p)) y) :
    Q.phi (glueOf h) u p = Sum.inr (u, p) ∧ ∃ q, Q.phi (glueOf h) u q = y := by
  obtain ⟨-, _, ⟨u', B, -, rfl⟩, ⟨p', -, e⟩, q, -, e'⟩ := H
  obtain ⟨rfl, rfl, -⟩ := phi_inr e
  exact ⟨e, q, e'⟩

theorem near_down (hd : PasteDown (Near F) h) {u : h.N} {x y : Q.V}
    (H : Near (stepSets (glueOf h) F) (Q.phi (glueOf h) u x) (Q.phi (glueOf h) u y)) :
    Near F x y := by
  obtain ⟨hne, _, ⟨u', B, hB, rfl⟩, ⟨p, hp, e⟩, q, hq, e'⟩ := H
  by_cases hu : u = u'
  · subst hu
    rw [Q.phi_inj (glueOf h) u e] at hp
    rw [Q.phi_inj (glueOf h) u e'] at hq
    exact ⟨fun h => hne (congrArg _ h), B, hB, hp, hq⟩
  · obtain ⟨h1, h2, h3⟩ := Q.phi_eq (glueOf h) hu e.symm
    obtain ⟨h1', h2', h3'⟩ := Q.phi_eq (glueOf h) hu e'.symm
    refine hd u u' hu x h1 y h1' p h2 q h2' h3 h3' ⟨fun h => hne ?_, B, hB, hp, hq⟩
    rw [← e, ← e', h]

theorem near_three {x y z : (Q.step (glueOf h)).V} (hxy : Near (stepSets (glueOf h) F) x y)
    (hxz : Near (stepSets (glueOf h) F) x z) (hyz : Near (stepSets (glueOf h) F) y z) :
    (∃ u p q r, Q.phi (glueOf h) u p = x ∧ Q.phi (glueOf h) u q = y ∧ Q.phi (glueOf h) u r = z) ∨
      ∃ a b c, x = Sum.inl a ∧ y = Sum.inl b ∧ z = Sum.inl c := by
  rcases x with a | ⟨u, p⟩
  · rcases y with b | ⟨u, p⟩
    · rcases z with c | ⟨u, p⟩
      · exact Or.inr ⟨a, b, c, rfl, rfl, rfl⟩
      · obtain ⟨h1, q, h2⟩ := near_private (near_symm hxz)
        obtain ⟨-, r, h3⟩ := near_private (near_symm hyz)
        exact Or.inl ⟨u, q, r, p, h2, h3, h1⟩
    · obtain ⟨h1, q, h2⟩ := near_private (near_symm hxy)
      obtain ⟨-, r, h3⟩ := near_private hyz
      exact Or.inl ⟨u, q, p, r, h2, h1, h3⟩
  · obtain ⟨h1, q, h2⟩ := near_private hxy
    obtain ⟨-, r, h3⟩ := near_private hxz
    exact Or.inl ⟨u, p, q, r, h1, h2, h3⟩

theorem lam_step (u : h.N) (p : Q.V) :
    (Q.step (glueOf h)).lam (Q.phi (glueOf h) u p) = Q.lam p := Q.lam_phi (glueOf h) u p

theorem lam_inl (a : h.H) : (Q.step (glueOf h)).lam (Sum.inl a) ∈ range τ := ⟨h.posH a, rfl⟩

theorem tri_step (hd : PasteDown (Near F) h) {t : J → Λ} (ht : Tri o o' Q F t)
    (hne : t o ∈ range τ → t o' ∈ range τ → False) :
    Tri o o' (Q.step (glueOf h)) (stepSets (glueOf h) F) t := by
  intro x y z ex ey ez hxy hxz hyz
  rcases near_three hxy hxz hyz with ⟨u, p, q, r, rfl, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl, rfl⟩
  · obtain ⟨A, hA, h1, h2, h3⟩ := ht p q r ((lam_step u p).symm.trans ex)
      ((lam_step u q).symm.trans ey) (by rw [← lam_step (h := h) u r]; exact ez) (near_down hd hxy) (near_down hd hxz)
      (near_down hd hyz)
    exact ⟨_, ⟨u, A, hA, rfl⟩, ⟨p, h1, rfl⟩, ⟨q, h2, rfl⟩, ⟨r, h3, rfl⟩⟩
  · exact (hne (ex ▸ lam_inl a) (ey ▸ lam_inl b)).elim

theorem edge_step {x y : (Q.step (glueOf h)).V}
    (H : Edge o o' (cells C (Q.step (glueOf h)).f) x y) :
    ∃ u p q, Edge o o' (cells C Q.f) p q ∧ Q.phi (glueOf h) u p = x ∧ Q.phi (glueOf h) u q = y := by
  obtain ⟨s, hs, rfl, rfl⟩ := H
  obtain ⟨u, a, ha, rfl⟩ := (Q.cells_step (glueOf h)).1 hs
  exact ⟨u, a o, a o', ⟨a, ha, rfl, rfl⟩, rfl, rfl⟩

theorem ends_step (h1 : EndsDet o o' (cells C Q.f)) (h2 : EndsDet o o' (cells (Q.D C τ) h.U))
    (hD : ∀ s ∈ cells C Q.f, s o ∈ lvl Q τ → s o' ∈ lvl Q τ → s ∈ Q.D C τ) :
    EndsDet o o' (cells C (Q.step (glueOf h)).f) := by
  intro s hs s' hs' e e'
  obtain ⟨u, a, ha, rfl⟩ := (Q.cells_step (glueOf h)).1 hs
  obtain ⟨u', b, hb, rfl⟩ := (Q.cells_step (glueOf h)).1 hs'
  by_cases hu : u = u'
  · subst hu
    rw [h1 a ha b hb (Q.phi_inj _ u e) (Q.phi_inj _ u e')]
  · obtain ⟨a0, b0, e0⟩ := Q.phi_eq (glueOf h) hu e
    obtain ⟨a2, b2, e2⟩ := Q.phi_eq (glueOf h) hu e'
    have hA := hD a ha a0 a2
    have hB := hD b hb b0 b2
    have := h2 _ (mem_cells h.U hA u) _ (mem_cells h.U hB u') e0 e2
    rw [Q.phi_D (glueOf h) (fun j => ⟨j, (congrFun hA.2 j).symm⟩),
      Q.phi_D (glueOf h) (fun j => ⟨j, (congrFun hB.2 j).symm⟩)]
    exact congrArg (Sum.inl ∘ ·) this

theorem edge_inl (hD : ∀ s ∈ cells C Q.f, s o ∈ lvl Q τ → s o' ∈ lvl Q τ → s ∈ Q.D C τ)
    {a b : h.H} (H : Edge o o' (cells C (Q.step (glueOf h)).f) (Sum.inl a) (Sum.inl b)) :
    Edge o o' (cells (Q.D C τ) h.U) a b := by
  obtain ⟨u, _, _, ⟨s, hs, rfl, rfl⟩, e, e'⟩ := edge_step H
  obtain ⟨h1, h2⟩ := Q.phi_inl (glueOf h) e
  obtain ⟨h1', h2'⟩ := Q.phi_inl (glueOf h) e'
  exact ⟨_, mem_cells h.U (hD s hs h1 h1') u, h2, h2'⟩

end Steps

section Fillers

variable {J V : Type}

abbrev Filled (J V : Type) : Type := V ⊕ ((J → Option V) × J)

def fill (k : J → Option V) (j : J) : Filled J V := (k j).elim (Sum.inr (k, j)) Sum.inl

structure FillOk (o o' : J) (W : Set V) (pos : V → J) (R : V → V → Prop) (k : J → Option V) :
    Prop where
  mem : ∀ j v, k j = some v → v ∈ W ∧ pos v = j
  tog : ∀ i j v w, i ≠ j → k i = some v → k j = some w → R v w
  ends : k o = none ∨ k o' = none

def filled (o o' : J) (D : Set (J → V)) (W : Set V) (pos : V → J) (R : V → V → Prop) :
    Set (J → Filled J V) :=
  {s | (∃ d ∈ D, Sum.inl ∘ d = s) ∨ ∃ k, FillOk o o' W pos R k ∧ fill k = s}

theorem fill_inl {k : J → Option V} {j : J} {v : V} (h : fill k j = Sum.inl v) : k j = some v := by
  unfold fill at h
  cases hk : k j with
  | none => rw [hk] at h; cases h
  | some w => rw [hk] at h; rw [Sum.inl.inj h]

theorem fill_none {k : J → Option V} {j : J} (h : k j = none) : fill k j = Sum.inr (k, j) := by
  simp [fill, h]

theorem fill_some {k : J → Option V} {j : J} {v : V} (h : k j = some v) : fill k j = Sum.inl v := by
  simp [fill, h]

theorem fill_inr {k k' : J → Option V} {j i : J} (h : fill k j = Sum.inr (k', i)) : k = k' := by
  cases hk : k j with
  | none => rw [fill_none hk] at h; exact congrArg Prod.fst (Sum.inr.inj h)
  | some w => rw [fill_some hk] at h; cases h

variable {o o' : J} {D : Set (J → V)} {W : Set V} {pos : V → J} {R : V → V → Prop}

theorem filled_new {s : J → Filled J V} (hs : s ∈ filled o o' D W pos R) {k : J → Option V} {i j : J}
    (h : s j = Sum.inr (k, i)) : s = fill k := by
  rcases hs with ⟨d, -, rfl⟩ | ⟨k', -, rfl⟩
  · cases h
  · rw [fill_inr h]

theorem filled_old (F : Frame o o' D W pos R) {s : J → Filled J V} (hs : s ∈ filled o o' D W pos R)
    {j : J} {v : V} (h : s j = Sum.inl v) : v ∈ W ∧ pos v = j := by
  rcases hs with ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain rfl := Sum.inl.inj h
    exact ⟨F.mem d hd j, F.typ d hd j⟩
  · exact hk.mem j v (fill_inl h)

theorem filled_typ (F : Frame o o' D W pos R) {s : J → Filled J V}
    (hs : s ∈ filled o o' D W pos R) (j : J) : Sum.elim pos Prod.snd (s j) = j := by
  rcases h : s j with v | ⟨k, i⟩
  · exact (filled_old F hs h).2
  · rw [filled_new hs h] at h
    cases hk : k j with
    | none => rw [fill_none hk] at h; exact (congrArg Prod.snd (Sum.inr.inj h)).symm
    | some w => rw [fill_some hk] at h; cases h

theorem filled_partite (F : Frame o o' D W pos R) : Partite (filled o o' D W pos R) := by
  intro s hs s' hs' j j' e
  rw [← filled_typ F hs j, e, filled_typ F hs' j']

theorem filled_rel (F : Frame o o' D W pos R) {s : J → Filled J V}
    (hs : s ∈ filled o o' D W pos R) {v w : V} (hne : v ≠ w) (hv : Sum.inl v ∈ range s)
    (hw : Sum.inl w ∈ range s) : R v w := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hw
  have hij : i ≠ j := fun e => hne (Sum.inl.inj (hi.symm.trans ((congrArg s e).trans hj)))
  rcases hs with ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain rfl := Sum.inl.inj hi
    obtain rfl := Sum.inl.inj hj
    exact F.tog d hd i j hij
  · exact hk.tog i j v w hij (fill_inl hi) (fill_inl hj)

theorem filled_clique (F : Frame o o' D W pos R) (ho : o ≠ o') {κ : Set V} (hW : κ ⊆ W)
    (hR : ∀ v ∈ κ, ∀ w ∈ κ, v ≠ w → R v w) :
    ∃ s ∈ filled o o' D W pos R, Sum.inl '' κ ⊆ range s := by
  classical
  by_cases h : ∃ x ∈ κ, ∃ y ∈ κ, pos x = o ∧ pos y = o'
  · obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    have hxy : x ≠ y := fun e => ho (congrArg pos e)
    obtain ⟨d, hd, h1, h2⟩ := F.edge x (hW hx) y (hW hy) (hR x hx y hy hxy) rfl rfl
    refine ⟨_, Or.inl ⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ range d := by
      by_cases hzx : z = x
      · exact ⟨_, h1.trans hzx.symm⟩
      by_cases hzy : z = y
      · exact ⟨_, h2.trans hzy.symm⟩
      obtain ⟨d', hd', h1', h2', h3⟩ := F.tri x (hW hx) y (hW hy) z (hW hz) (hR x hx y hy hxy)
        (hR x hx z hz (Ne.symm hzx)) (hR y hy z hz (Ne.symm hzy)) rfl rfl
      rwa [F.ends d hd d' hd' (h1.trans h1'.symm) (h2.trans h2'.symm)]
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, rfl⟩
  · let k : J → Option V := fun j => if h : ∃ v ∈ κ, pos v = j then some h.choose else none
    have hk : ∀ j v, k j = some v → v ∈ κ ∧ pos v = j := by
      intro j v e
      by_cases hj : ∃ v ∈ κ, pos v = j
      · simp only [k, dite_eq_left hj] at e
        rw [← Option.some.inj e]
        exact hj.choose_spec
      · simp only [k, dite_eq_right hj] at e
        cases e
    refine ⟨fill k, Or.inr ⟨k, ⟨fun j v e => ⟨hW (hk j v e).1, (hk j v e).2⟩, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro i j v w hij hv hw
      refine hR v (hk i v hv).1 w (hk j w hw).1 (fun e => hij ?_)
      rw [← (hk i v hv).2, ← (hk j w hw).2, e]
    · by_contra hcon
      rw [not_or] at hcon
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hcon.1
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hcon.2
      exact h ⟨x, (hk _ x hx).1, y, (hk _ y hy).1, (hk _ x hx).2, (hk _ y hy).2⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨pos v, ?_⟩
      have hj : ∃ w ∈ κ, pos w = pos v := ⟨v, hv, rfl⟩
      have e : k (pos v) = some hj.choose := by simp only [k, dite_eq_left hj]
      rw [fill_some e]
      by_contra hne
      have hne' : hj.choose ≠ v := fun e => hne (congrArg _ e)
      exact F.ne _ (hW hj.choose_spec.1) _ (hW hv) (hR _ hj.choose_spec.1 _ hv hne')
        hj.choose_spec.2

theorem filled_mem (F : Frame o o' D W pos R) (ho : o ≠ o') {v : V} (hv : v ∈ W) :
    Sum.inl v ∈ supp (filled o o' D W pos R) := by
  obtain ⟨s, hs, h⟩ := filled_clique F ho (κ := {v}) (by simpa using hv)
    (by rintro _ rfl _ rfl h; exact absurd rfl h)
  exact ⟨s, hs, h ⟨v, rfl, rfl⟩⟩

theorem filled_tog (F : Frame o o' D W pos R) (ho : o ≠ o') {v w : V} (hv : v ∈ W) (hw : w ∈ W)
    (h : R v w) : ∃ s ∈ filled o o' D W pos R, Sum.inl v ∈ range s ∧ Sum.inl w ∈ range s := by
  obtain ⟨s, hs, H⟩ := filled_clique F ho (κ := {v, w}) (by rintro _ (rfl | rfl) <;> assumption)
    (by
      rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · exact h
      · exact F.symm _ _ h
      · exact absurd rfl hne)
  exact ⟨s, hs, H ⟨v, Or.inl rfl, rfl⟩, H ⟨w, Or.inr rfl, rfl⟩⟩

theorem filled_ends {s : J → Filled J V} (hs : s ∈ filled o o' D W pos R) :
    (∃ d ∈ D, Sum.inl ∘ d = s) ∨ ∃ k, s = fill k ∧ (s o = Sum.inr (k, o) ∨ s o' = Sum.inr (k, o')) := by
  rcases hs with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, rfl, hk.ends.imp fill_none fill_none⟩

theorem filled_good (F : Frame o o' D W pos R) (ho : o ≠ o') :
    Good o o' (filled o o' D W pos R) := by
  have key : ∀ s ∈ filled o o' D W pos R, (∃ d ∈ D, Sum.inl ∘ d = s) ∨
      (∀ s' ∈ filled o o' D W pos R, s o = s' o → s = s') ∨
      ∀ s' ∈ filled o o' D W pos R, s o' = s' o' → s = s' := by
    intro s hs
    rcases filled_ends hs with h | ⟨k, rfl, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl fun s' hs' e => (filled_new hs' (e.symm.trans h)).symm)
    · exact Or.inr (Or.inr fun s' hs' e => (filled_new hs' (e.symm.trans h)).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs s' hs' h1 h2
    rcases key s hs with ⟨d, hd, rfl⟩ | h | h
    · rcases key s' hs' with ⟨d', hd', rfl⟩ | h | h
      · rw [F.ends d hd d' hd' (Sum.inl.inj h1) (Sum.inl.inj h2)]
      · exact (h _ hs h1.symm).symm
      · exact (h _ hs h2.symm).symm
    · exact h _ hs' h1
    · exact h _ hs' h2
  · intro a ha b hb c hc d hd h1 h2 h3 h4
    rcases key a ha with ⟨a, ha', rfl⟩ | h | h
    · rcases key b hb with ⟨b, hb', rfl⟩ | h | h
      · rcases key c hc with ⟨c, hc', rfl⟩ | h | h
        · rcases key d hd with ⟨d, hd', rfl⟩ | h | h
          · exact (F.four a ha' b hb' c hc' d hd' (Sum.inl.inj h1) (Sum.inl.inj h2)
              (Sum.inl.inj h3) (Sum.inl.inj h4)).imp (congrArg _) (congrArg _)
          · have e := h _ hc h2.symm
            exact Or.inr (h3.trans ((congrFun e o').symm.trans h4.symm))
          · have e := h _ hb h4.symm
            exact Or.inl (h1.trans ((congrFun e o).symm.trans h2.symm))
        · have e := h _ hd h2
          exact Or.inr (h3.trans ((congrFun e o').trans h4.symm))
        · have e := h _ ha h3.symm
          exact Or.inl (congrFun e o).symm
      · have e := h _ ha h1.symm
        exact Or.inr (congrFun e o').symm
      · have e := h _ hd h4
        exact Or.inl (h1.trans ((congrFun e o).trans h2.symm))
    · exact Or.inr (congrFun (h _ hb h1) o')
    · exact Or.inl (congrFun (h _ hc h3) o)
  · intro κ hne hκ
    by_cases hn : ∃ k i, Sum.inr (k, i) ∈ κ
    · obtain ⟨k, i, hk⟩ := hn
      obtain ⟨s, hs, ⟨j, hj⟩, -⟩ := hκ _ hk _ hk
      refine ⟨s, hs, fun x hx => ?_⟩
      obtain ⟨s', hs', ⟨j', hj'⟩, h⟩ := hκ _ hk x hx
      rwa [filled_new hs hj, ← filled_new hs' hj']
    · have hold : ∀ x ∈ κ, ∃ v, x = Sum.inl v := by
        rintro (v | ⟨k, i⟩) hx
        · exact ⟨v, rfl⟩
        · exact absurd ⟨k, i, hx⟩ hn
      obtain ⟨s, hs, H⟩ := filled_clique (κ := Sum.inl ⁻¹' κ) F ho
        (by
          intro v hv
          obtain ⟨s, hs, ⟨j, hj⟩, -⟩ := hκ _ hv _ hv
          exact (filled_old F hs hj).1)
        (by
          intro v hv w hw h
          obtain ⟨s, hs, h1, h2⟩ := hκ _ hv _ hw
          exact filled_rel F hs h h1 h2)
      refine ⟨s, hs, fun x hx => ?_⟩
      obtain ⟨v, rfl⟩ := hold x hx
      exact H ⟨v, hx, rfl⟩

def filledPaste (F : Frame o o' D W pos R) (ho : o ≠ o') (h : Horizontal (filled o o' D W pos R)) :
    Paste W pos where
  H := h.H
  N := h.N
  posH := h.pos
  U u v := h.U u (Sum.inl v)
  finH := h.finH
  finN := h.finN
  nonN := h.nonN
  pos_U := by
    intro u v hv
    obtain ⟨s, hs, j, hj⟩ := filled_mem F ho hv
    rw [← hj, h.pos_U u s hs j, (filled_old F hs hj).2]
  inj := fun u v hv w hw e =>
    Sum.inl.inj (h.inj u (filled_mem F ho hv) (filled_mem F ho hw) e)

theorem filledPaste_arrow (F : Frame o o' D W pos R) (ho : o ≠ o')
    (h : Horizontal (filled o o' D W pos R)) {r : ℕ} (hA : Arrow r (filled o o' D W pos R) h.U) :
    Arrow r D (filledPaste F ho h).U := by
  intro χ
  obtain ⟨u, k, hk⟩ := hA χ
  exact ⟨u, k, fun c hc => hk _ (Or.inl ⟨c, hc, rfl⟩)⟩

theorem filledPaste_cells (F : Frame o o' D W pos R) (ho : o ≠ o')
    (h : Horizontal (filled o o' D W pos R)) :
    cells D (filledPaste F ho h).U ⊆ cells (filled o o' D W pos R) h.U := by
  rintro _ ⟨u, c, hc, rfl⟩
  exact ⟨u, _, Or.inl ⟨c, hc, rfl⟩, rfl⟩

theorem filled_two (F : Frame o o' D W pos R) {s s' : J → Filled J V}
    (hs : s ∈ filled o o' D W pos R) (hs' : s' ∈ filled o o' D W pos R) (hne : s ≠ s') {j : J}
    (e : s j = s' j) : ∃ v ∈ W, s j = Sum.inl v := by
  rcases h : s j with v | ⟨k, i⟩
  · exact ⟨v, (filled_old F hs h).1, rfl⟩
  · exact absurd ((filled_new hs h).trans (filled_new hs' (e ▸ h)).symm) hne

theorem filledPaste_props (F : Frame o o' D W pos R) (ho : o ≠ o')
    (h : Horizontal (filled o o' D W pos R)) {E : Set (J → h.H)}
    (hE : cells (filled o o' D W pos R) h.U ⊆ E) (h1 : EndsDet o o' E) (h2 : NoFour o o' E)
    (h3 : Neighbors o o' (filled o o' D W pos R) h.U E) : PasteProps o o' D (filledPaste F ho h) := by
  have hsub := (filledPaste_cells F ho h).trans hE
  have hW : ∀ u, ∀ x ∈ (filledPaste F ho h).U u '' W, x ∈ h.U u '' supp (filled o o' D W pos R) := by
    rintro u _ ⟨v, hv, rfl⟩
    exact ⟨_, filled_mem F ho hv, rfl⟩
  have key : ∀ (j : J) (s s' : J → h.H) (u : h.N), s j = s' j → s ≠ s' →
      (∃ d ∈ filled o o' D W pos R, h.U u ∘ d = s) → (∃ d ∈ filled o o' D W pos R, h.U u ∘ d = s') →
      s j ∈ (filledPaste F ho h).U u '' W := by
    rintro j _ _ u e hne ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
    have e' : d j = d' j := h.inj u (mem_supp hd j) (mem_supp hd' j) e
    obtain ⟨v, hv, hv'⟩ := filled_two F hd hd' (fun e => hne (by rw [e])) e'
    exact ⟨v, hv, (congrArg (h.U u) hv').symm⟩
  refine ⟨fun s hs s' hs' => h1 s (hsub hs) s' (hsub hs'), fun a ha b hb c hc d hd =>
    h2 a (hsub ha) b (hsub hb) c (hsub hc) d (hsub hd), ?_, ?_⟩
  · intro s hs s' hs' u e hne hx hx'
    exact key o' s s' u e (fun e => hne (congrFun e o))
      (h3.1 u s (hsub hs) s' (hsub hs') e hne (hW u _ hx) (hW u _ hx'))
      (h3.1 u s' (hsub hs') s (hsub hs) e.symm hne.symm (hW u _ hx') (hW u _ hx))
  · intro s hs s' hs' u e hne hx hx'
    exact key o s s' u e (fun e => hne (congrFun e o'))
      (h3.2 u s (hsub hs) s' (hsub hs') e hne (hW u _ hx) (hW u _ hx'))
      (h3.2 u s' (hsub hs') s (hsub hs) e.symm hne.symm (hW u _ hx') (hW u _ hx))

theorem filled_nonempty [Finite J] : (filled o o' D W pos R).Nonempty :=
  ⟨_, Or.inr ⟨fun _ => none, ⟨by simp, by simp, Or.inl rfl⟩, rfl⟩⟩

end Fillers

theorem paste_x (hX : LemmaXi) : LemmaPasteX := by
  intro J V _ _ o o' ho D W pos R F r hr
  obtain ⟨h, hA, E, hE⟩ := hX J (Filled J V) o o' ho _ filled_nonempty (filled_partite F)
    (filled_good F ho) r hr
  refine ⟨filledPaste F ho h, filledPaste_arrow F ho h hA,
    filledPaste_props F ho h hE.cells_sub hE.ends hE.four hE.x2, ?_, ?_⟩
  · intro u u' _ p hp q hq p' hp' q' hq' e1 e2 hR
    obtain ⟨s, hs, ⟨i, hi⟩, j, hj⟩ := filled_tog F ho hp' hq' hR
    obtain ⟨d, hd, H⟩ := hE.x1 _ (hE.cells_sub (mem_cells h.U hs u')) u
    refine filled_rel F hd ?_ (H _ (filled_mem F ho hp) ⟨i, ?_⟩) (H _ (filled_mem F ho hq) ⟨j, ?_⟩)
    · rintro rfl
      refine F.ne p' hp' q' hq' hR (congrArg pos ?_)
      exact (filledPaste F ho h).inj u' hp' hq' (e1.symm.trans e2)
    · exact (congrArg (h.U u') hi).trans e1.symm
    · exact (congrArg (h.U u') hj).trans e2.symm
  · rintro u u' hu p hp q hq hne ⟨p', hp', e1⟩ ⟨q', hq', e2⟩ hpq hoo
    obtain ⟨y, H⟩ := hE.x3 u u' hu
    obtain ⟨d, hd, hy, i, hi⟩ := H _ (filled_mem F ho hp) _ (filled_mem F ho hp') e1.symm
    obtain ⟨d', hd', hy', i', hi'⟩ := H _ (filled_mem F ho hq) _ (filled_mem F ho hq') e2.symm
    have h1 := (filled_old F hd hi).2
    have h2 := (filled_old F hd' hi').2
    have hpo : pos p = o := by
      refine hoo.resolve_right fun hpo => hne ?_
      rw [← h1, hpo] at hi
      rw [← h2, ← hpq, hpo] at hi'
      exact Sum.inl.inj (hi.symm.trans ((hy.trans hy'.symm).trans hi'))
    have hdd : d ≠ d' := by
      rintro rfl
      refine hne (Sum.inl.inj (hi.symm.trans ((congrArg d ?_).trans hi')))
      rw [← h1, ← h2, hpq]
    obtain ⟨w, hw, hw'⟩ := filled_two F hd hd' hdd (hy.trans hy'.symm)
    have hwo := (filled_old F hd hw').2
    refine ⟨hpo, w, hw, hwo, ?_, ?_⟩
    · refine filled_rel F hd (fun e => ho ?_) ⟨i, hi⟩ ⟨o', hw'⟩
      rw [← hpo, ← hwo, e]
    · refine filled_rel F hd' (fun e => ho ?_) ⟨i', hi'⟩ ⟨o', (hy'.trans hy.symm).trans hw'⟩
      rw [← hpo, ← hwo, hpq, e]

theorem paste_c (hC : LemmaCleaning) : LemmaPasteC := by
  intro J V _ _ o o' ho D W pos R F r hr
  obtain ⟨h, hA, hE⟩ := hC J (Filled J V) o o' ho _ filled_nonempty (filled_partite F)
    (filled_good F ho) r hr
  refine ⟨filledPaste F ho h, filledPaste_arrow F ho h hA,
    filledPaste_props F ho h subset_rfl hE.ends hE.four hE.nb, ?_⟩
  rintro u u' hu p hp q hq hne ⟨p', hp', e1⟩ ⟨q', hq', e2⟩
  obtain ⟨d, hd, H⟩ := hE.clean u u' hu
  exact filled_rel F hd hne (H _ (filled_mem F ho hp) _ (filled_mem F ho hp') e1.symm)
    (H _ (filled_mem F ho hq) _ (filled_mem F ho hq') e2.symm)

section Cleaning

def cellSets {J Z V I : Type} (C : Set (J → Z)) (f : I → Z → V) : Set (Set V) :=
  {A | ∃ s ∈ cells C f, range s = A}

theorem cellSets_step {J Z Λ M : Type} {m : M → Z → Λ} {C : Set (J → Z)} {o : J} {Q : Picture m}
    {τ : J → Λ} {h : Paste (lvl Q τ) (lpos o Q τ)} :
    cellSets C (Q.step (glueOf h)).f = stepSets (glueOf h) (cellSets C Q.f) := by
  ext A
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, a, ha, rfl⟩ := (Q.cells_step (glueOf h)).1 hs
    exact ⟨u, _, ⟨a, ha, rfl⟩, (range_comp _ _).symm⟩
  · rintro ⟨u, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, (Q.cells_step (glueOf h)).2 ⟨u, a, ha, rfl⟩, range_comp _ _⟩

variable {J V : Type} {o o' : J} {D : Set (J → V)} {v : Horizontal D}

structure CleaningInv (o o' : J) (v : Horizontal D) (Q : Picture v.U) (T : Set (J → v.H)) :
    Prop where
  r1 : EndsDet o o' (cells D Q.f)
  r2 : NoFour o o' (cells D Q.f)
  r3 : Clean D Q.f
  r4 : ∀ τ ∈ T, Tri o o' Q (cellSets D Q.f) τ

theorem cleaning_zero [Finite V] [Finite v.N] (hb : Good o o' D) (hne : D.Nonempty) :
    CleaningInv o o' v (Picture.pictureZero v.U) (cells D v.U) where
  r1 := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ e0 e2
    obtain rfl : i = i' := congrArg Prod.fst e0
    rw [hb.ends a ha b hb' (congrArg Prod.snd e0) (congrArg Prod.snd e2)]
  r2 := by
    rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ _ ⟨j, c, hc, rfl⟩ _ ⟨j', d, hd, rfl⟩ e0 e0' e2 e2'
    obtain rfl : i = i' := congrArg Prod.fst e0
    obtain rfl : i = j := congrArg Prod.fst e2
    obtain rfl : i = j' := congrArg Prod.fst e0'
    exact (hb.four a ha b hb' c hc d hd (congrArg Prod.snd e0) (congrArg Prod.snd e0')
      (congrArg Prod.snd e2) (congrArg Prod.snd e2')).imp
      (congrArg (Prod.mk i)) (congrArg (Prod.mk i))
  r3 := Picture.clean_zero hne
  r4 := by
    have key : ∀ x y : v.N × V, Near (cellSets D (Picture.pictureZero v.U).f) x y →
        x.1 = y.1 ∧ Tog D x.2 y.2 := by
      rintro _ _ ⟨-, _, ⟨_, ⟨i, a, ha, rfl⟩, rfl⟩, ⟨j, rfl⟩, k, rfl⟩
      exact ⟨rfl, a, ha, ⟨j, rfl⟩, k, rfl⟩
    rintro τ - ⟨i, x⟩ ⟨i', y⟩ ⟨i'', z⟩ - - - hxy hxz hyz
    obtain ⟨e, h1⟩ := key _ _ hxy
    obtain ⟨e', h2⟩ := key _ _ hxz
    obtain ⟨-, h3⟩ := key _ _ hyz
    dsimp only at e e' h1 h2 h3
    subst e
    subst e'
    have sym : ∀ a b, Tog D a b → Tog D b a ∧ Tog D a a ∧ Tog D b b :=
      fun a b ⟨d, hd, h, h'⟩ => ⟨⟨d, hd, h', h⟩, ⟨d, hd, h, h⟩, d, hd, h', h'⟩
    obtain ⟨d, hd, H⟩ := hb.clique {x, y, z} ⟨x, Or.inl rfl⟩ (by
      rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl)
      · exact (sym _ _ h1).2.1
      · exact h1
      · exact h2
      · exact (sym _ _ h1).1
      · exact (sym _ _ h1).2.2
      · exact h3
      · exact (sym _ _ h2).1
      · exact (sym _ _ h3).1
      · exact (sym _ _ h3).2.2)
    refine ⟨_, ⟨_, ⟨i, d, hd, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := H (Or.inl rfl); exact ⟨j, congrArg (Prod.mk i) hj⟩
    · obtain ⟨j, hj⟩ := H (Or.inr (Or.inl rfl)); exact ⟨j, congrArg (Prod.mk i) hj⟩
    · obtain ⟨j, hj⟩ := H (Or.inr (Or.inr rfl)); exact ⟨j, congrArg (Prod.mk i) hj⟩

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

variable {E : Set (J → v.H)} {Q : Picture v.U} {T : Set (J → v.H)} {τ : J → v.H}

theorem cleaning_up (hv : XiProperties o o' v E) {i : Q.I} {s s' : J → Q.V} (j k : J)
    (hx : Neighbors o o' D v.U E → s k = s' k → Q.lam (s j) ≠ Q.lam (s' j) →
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

theorem cleaning_neighbors (hv : XiProperties o o' v E) (hI : CleaningInv o o' v Q T) :
    Neighbors o o' D Q.f (cells D Q.f) := by
  constructor
  · intro i s hs s' hs' e hne h0 h0'
    have H := fun a ha b hb (hx : Neighbors o o' D v.U E) (e : a o' = b o') =>
      hx.1 (Q.p i) _ (hv.cells_sub (Q.lam_cells (s := a) ha)) _ (hv.cells_sub (Q.lam_cells (s := b) hb))
        (congrArg Q.lam e)
    obtain ⟨d, hd, ed, d0⟩ := cleaning_up hv o o' (H s hs s' hs') e hne h0 h0'
    obtain ⟨d', hd', ed', d0'⟩ := cleaning_up hv o o' (H s' hs' s hs) e.symm hne.symm h0' h0
    have d2 : d o' = d' o' := v.inj (Q.p i) (mem_supp hd o') (mem_supp hd' o')
      ((congrFun ed o').trans ((congrArg Q.lam e).trans (congrFun ed' o').symm))
    have := (hI.r2 _ (mem_cells Q.f hd i) s hs _ (mem_cells Q.f hd' i) s' hs' d0 d0'
      (congrArg (Q.f i) d2) e).resolve_left (fun h => hne (d0.symm.trans (h.trans d0')))
    exact ⟨d, hd, hI.r1 _ (mem_cells Q.f hd i) s hs d0 this⟩
  · intro i s hs s' hs' e hne h0 h0'
    have H := fun a ha b hb (hx : Neighbors o o' D v.U E) (e : a o = b o) =>
      hx.2 (Q.p i) _ (hv.cells_sub (Q.lam_cells (s := a) ha)) _ (hv.cells_sub (Q.lam_cells (s := b) hb))
        (congrArg Q.lam e)
    obtain ⟨d, hd, ed, d0⟩ := cleaning_up hv o' o (H s hs s' hs') e hne h0 h0'
    obtain ⟨d', hd', ed', d0'⟩ := cleaning_up hv o' o (H s' hs' s hs) e.symm hne.symm h0' h0
    have d2 : d o = d' o := v.inj (Q.p i) (mem_supp hd o) (mem_supp hd' o)
      ((congrFun ed o).trans ((congrArg Q.lam e).trans (congrFun ed' o).symm))
    have := (hI.r2 _ (mem_cells Q.f hd i) _ (mem_cells Q.f hd' i) s hs s' hs'
      (congrArg (Q.f i) d2) e d0 d0').resolve_right (fun h => hne (d0.symm.trans (h.trans d0')))
    exact ⟨d, hd, hI.r1 _ (mem_cells Q.f hd i) s hs this d0⟩

section Types

variable (hv : XiProperties o o' v E)

include hv

theorem typ_cell {s : J → Q.V} (hs : s ∈ cells D Q.f) (j : J) : v.pos (Q.lam (s j)) = j :=
  hv.pos_E _ (hv.cells_sub (Q.lam_cells hs)) j

theorem near_edge {p q : Q.V} (h : Near (cellSets D Q.f) p q) (hp : v.pos (Q.lam p) = o)
    (hq : v.pos (Q.lam q) = o') : Edge o o' (cells D Q.f) p q := by
  obtain ⟨-, _, ⟨s, hs, rfl⟩, ⟨i, rfl⟩, j, rfl⟩ := h
  rw [typ_cell hv hs] at hp hq
  subst hp
  subst hq
  exact ⟨s, hs, rfl, rfl⟩

theorem edge_typ {p q : Q.V} (h : Edge o o' (cells D Q.f) p q) :
    v.pos (Q.lam p) = o ∧ v.pos (Q.lam q) = o' := by
  obtain ⟨s, hs, rfl, rfl⟩ := h
  exact ⟨typ_cell hv hs o, typ_cell hv hs o'⟩

theorem edge_near (ho : o ≠ o') {p q : Q.V} (h : Edge o o' (cells D Q.f) p q) :
    Near (cellSets D Q.f) p q := by
  have := edge_typ hv h
  obtain ⟨s, hs, rfl, rfl⟩ := h
  exact ⟨fun e => ho (this.1.symm.trans ((congrArg (fun x => v.pos (Q.lam x)) e).trans this.2)),
    _, ⟨s, hs, rfl⟩, ⟨o, rfl⟩, o', rfl⟩

theorem tau_pos (hτ : τ ∈ cells D v.U) (j : J) : v.pos (τ j) = j := hv.pos_E _ (hv.cells_sub hτ) j

theorem tau_inj (hτ : τ ∈ cells D v.U) : Injective τ := fun i j e =>
  (tau_pos hv hτ i).symm.trans ((congrArg v.pos e).trans (tau_pos hv hτ j))

theorem tau_det (hτ : τ ∈ cells D v.U) {t : J → v.H} (ht : t ∈ cells D v.U) (h : t o ∈ range τ)
    (h' : t o' ∈ range τ) : t = τ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  obtain rfl : k = o := (tau_pos hv hτ k).symm.trans ((congrArg v.pos hk).trans (tau_pos hv ht _))
  obtain rfl : k' = o' := (tau_pos hv hτ k').symm.trans
    ((congrArg v.pos hk').trans (tau_pos hv ht _))
  exact hv.ends t (hv.cells_sub ht) τ (hv.cells_sub hτ) hk.symm hk'.symm

theorem cleaning_mem_D (hτ : τ ∈ cells D v.U) {s : J → Q.V} (hs : s ∈ cells D Q.f)
    (h : s o ∈ lvl Q τ) (h' : s o' ∈ lvl Q τ) : s ∈ Q.D D τ :=
  ⟨hs, tau_det hv hτ (Q.lam_cells hs) h h'⟩

theorem lpos_typ (hτ : τ ∈ cells D v.U) {p : Q.V} (h : p ∈ lvl Q τ) :
    lpos o Q τ p = v.pos (Q.lam p) :=
  (tau_pos hv hτ _).symm.trans (congrArg v.pos (lam_lpos h))

theorem cleaning_frame (hτ : τ ∈ cells D v.U) (hI : CleaningInv o o' v Q T) (hT : τ ∈ T) :
    Frame o o' (Q.D D τ) (lvl Q τ) (lpos o Q τ) (Near (cellSets D Q.f)) := by
  refine frame_of (tau_inj hv hτ) (fun s hs => ⟨_, ⟨s, hs, rfl⟩, subset_rfl⟩) ?_ ?_
    (fun s hs s' hs' => hI.r1 s hs.1 s' hs'.1)
    (fun a ha b hb c hc d hd => hI.r2 a ha.1 b hb.1 c hc.1 d hd.1) (hI.r4 τ hT)
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    rw [← typ_cell hv hs i, e, typ_cell hv hs j]
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e e'
    have hi := typ_cell hv hs i
    have hj := typ_cell hv hs j
    rw [e, tau_pos hv hτ] at hi
    rw [e', tau_pos hv hτ] at hj
    subst hi
    subst hj
    exact ⟨s, cleaning_mem_D hv hτ hs ⟨_, e.symm⟩ ⟨_, e'.symm⟩, rfl, rfl, fun z hz _ => hz⟩

end Types

section Step

variable {h : Paste (lvl Q τ) (lpos o Q τ)}

theorem edge_private {u : h.N} {p : Q.V} {y : (Q.step (glueOf h)).V}
    (H : Edge o o' (cells D (Q.step (glueOf h)).f) (Sum.inr (u, p)) y) :
    Q.phi (glueOf h) u p = Sum.inr (u, p) ∧
      ∃ q, Edge o o' (cells D Q.f) p q ∧ Q.phi (glueOf h) u q = y := by
  obtain ⟨u', p', q, h1, h2, h3⟩ := edge_step H
  obtain ⟨rfl, rfl, -⟩ := phi_inr h2
  exact ⟨h2, q, h1, h3⟩

theorem edge_private' {u : h.N} {q : Q.V} {x : (Q.step (glueOf h)).V}
    (H : Edge o o' (cells D (Q.step (glueOf h)).f) x (Sum.inr (u, q))) :
    Q.phi (glueOf h) u q = Sum.inr (u, q) ∧ q ∉ lvl Q τ ∧
      ∃ p, Edge o o' (cells D Q.f) p q ∧ Q.phi (glueOf h) u p = x := by
  obtain ⟨u', p, q', h1, h2, h3⟩ := edge_step H
  obtain ⟨rfl, rfl, h4⟩ := phi_inr h3
  exact ⟨h3, h4, p, h1, h2⟩

variable (ho : o ≠ o') (hv : XiProperties o o' v E) (hτ : τ ∈ cells D v.U)
  (hI : CleaningInv o o' v Q T) (hp : PasteProps o o' (Q.D D τ) h)
  (hd : PasteDown (Near (cellSets D Q.f)) h) (hn : PasteNb o o' (Near (cellSets D Q.f)) h)

include ho hv hd in
theorem edge_down {u : h.N} {p q : Q.V}
    (H : Edge o o' (cells D (Q.step (glueOf h)).f) (Q.phi (glueOf h) u p) (Q.phi (glueOf h) u q)) :
    Edge o o' (cells D Q.f) p q := by
  have h1 := edge_near hv ho H
  rw [cellSets_step] at h1
  obtain ⟨h2, h3⟩ := edge_typ hv H
  exact near_edge hv (near_down hd h1) ((congrArg v.pos (lam_step u p)).symm.trans h2)
    ((congrArg v.pos (lam_step u q)).symm.trans h3)

include ho hv hτ hI hp hd hn

theorem cleaning_four {u : h.N} {p : Q.V} {x' y y' : (Q.step (glueOf h)).V}
    (h1 : Edge o o' (cells D (Q.step (glueOf h)).f) (Sum.inr (u, p)) y)
    (h2 : Edge o o' (cells D (Q.step (glueOf h)).f) (Sum.inr (u, p)) y')
    (h3 : Edge o o' (cells D (Q.step (glueOf h)).f) x' y)
    (h4 : Edge o o' (cells D (Q.step (glueOf h)).f) x' y') : Sum.inr (u, p) = x' ∨ y = y' := by
  obtain ⟨hx, q, e1, rfl⟩ := edge_private h1
  obtain ⟨-, q', e2, rfl⟩ := edge_private h2
  by_cases hin : ∃ a, Q.phi (glueOf h) u a = x'
  · obtain ⟨a, rfl⟩ := hin
    exact (noFour_edge.1 hI.r2 p a q q' e1 e2 (edge_down ho hv hd h3) (edge_down ho hv hd h4)).imp
      (fun e => hx.symm.trans (congrArg _ e)) (congrArg _)
  right
  by_contra hne
  obtain ⟨w, a, b, e3, hxa, hyb⟩ := edge_step h3
  obtain ⟨w', a', b', e4, hxa', hyb'⟩ := edge_step h4
  have hw : u ≠ w := by rintro rfl; exact hin ⟨a, hxa⟩
  have hw' : u ≠ w' := by rintro rfl; exact hin ⟨a', hxa'⟩
  obtain ⟨q1, b1, eb⟩ := Q.phi_eq (glueOf h) hw hyb.symm
  obtain ⟨q1', b1', eb'⟩ := Q.phi_eq (glueOf h) hw' hyb'.symm
  by_cases hww : w = w'
  · subst hww
    have hq := (lpos_typ hv hτ q1).trans (edge_typ hv e1).2
    have hq' := (lpos_typ hv hτ q1').trans (edge_typ hv e2).2
    exact ho ((hn u w hw q q1 q' q1' (fun e => hne (congrArg _ e)) ⟨b, b1, eb.symm⟩
      ⟨b', b1', eb'.symm⟩ (hq.trans hq'.symm) (Or.inr hq)).1.symm.trans hq)
  · obtain ⟨a1, a1', ea⟩ := Q.phi_eq (glueOf h) hww (hxa.trans hxa'.symm)
    obtain ⟨s, hs, rfl, rfl⟩ := e3
    obtain ⟨s', hs', rfl, rfl⟩ := e4
    obtain ⟨c, hc, hc'⟩ := hp.back' _ (mem_cells h.U (cleaning_mem_D hv hτ hs a1 b1) w) _
      (mem_cells h.U (cleaning_mem_D hv hτ hs' a1' b1') w') u ea
      (fun e => hne (congrArg _ (h.inj u q1 q1' (eb.trans (e.trans eb'.symm)))))
      ⟨q, q1, eb⟩ ⟨q', q1', eb'⟩
    exact hin ⟨c, (Q.phi_inside (glueOf h) hc).trans ((congrArg Sum.inl hc').trans
      ((Q.phi_inside (glueOf h) a1).symm.trans hxa))⟩

theorem cleaning_four' {u : h.N} {q : Q.V} {x x' y' : (Q.step (glueOf h)).V}
    (h1 : Edge o o' (cells D (Q.step (glueOf h)).f) x (Sum.inr (u, q)))
    (h2 : Edge o o' (cells D (Q.step (glueOf h)).f) x' (Sum.inr (u, q)))
    (h3 : Edge o o' (cells D (Q.step (glueOf h)).f) x y')
    (h4 : Edge o o' (cells D (Q.step (glueOf h)).f) x' y') : x = x' ∨ Sum.inr (u, q) = y' := by
  obtain ⟨hy, hq, p, e1, rfl⟩ := edge_private' h1
  obtain ⟨-, -, p', e2, rfl⟩ := edge_private' h2
  by_cases hin : ∃ a, Q.phi (glueOf h) u a = y'
  · obtain ⟨a, rfl⟩ := hin
    exact (noFour_edge.1 hI.r2 p p' q a e1 (edge_down ho hv hd h3) e2 (edge_down ho hv hd h4)).imp
      (congrArg _) (fun e => hy.symm.trans (congrArg _ e))
  left
  by_contra hne
  obtain ⟨w, a, b, e3, hxa, hyb⟩ := edge_step h3
  obtain ⟨w', a', b', e4, hxa', hyb'⟩ := edge_step h4
  have hw : u ≠ w := by rintro rfl; exact hin ⟨b, hyb⟩
  have hw' : u ≠ w' := by rintro rfl; exact hin ⟨b', hyb'⟩
  obtain ⟨p1, a1, ea⟩ := Q.phi_eq (glueOf h) hw hxa.symm
  obtain ⟨p1', a1', ea'⟩ := Q.phi_eq (glueOf h) hw' hxa'.symm
  by_cases hww : w = w'
  · subst hww
    have hpo := (lpos_typ hv hτ p1).trans (edge_typ hv e1).1
    have hpo' := (lpos_typ hv hτ p1').trans (edge_typ hv e2).1
    obtain ⟨-, z, hz, hzo, n1, n2⟩ := hn u w hw p p1 p' p1' (fun e => hne (congrArg _ e))
      ⟨a, a1, ea.symm⟩ ⟨a', a1', ea'.symm⟩ (hpo.trans hpo'.symm) (Or.inl hpo)
    have hzo' := (lpos_typ hv hτ hz).symm.trans hzo
    rcases noFour_edge.1 hI.r2 p p' q z e1 (near_edge hv n1 (edge_typ hv e1).1 hzo') e2
      (near_edge hv n2 (edge_typ hv e2).1 hzo') with e | e
    · exact hne (congrArg _ e)
    · exact hq (e ▸ hz)
  · obtain ⟨b1, b1', eb⟩ := Q.phi_eq (glueOf h) hww (hyb.trans hyb'.symm)
    obtain ⟨s, hs, rfl, rfl⟩ := e3
    obtain ⟨s', hs', rfl, rfl⟩ := e4
    obtain ⟨c, hc, hc'⟩ := hp.back _ (mem_cells h.U (cleaning_mem_D hv hτ hs a1 b1) w) _
      (mem_cells h.U (cleaning_mem_D hv hτ hs' a1' b1') w') u eb
      (fun e => hne (congrArg _ (h.inj u p1 p1' (ea.trans (e.trans ea'.symm)))))
      ⟨p, p1, ea⟩ ⟨p', p1', ea'⟩
    exact hin ⟨c, (Q.phi_inside (glueOf h) hc).trans ((congrArg Sum.inl hc').trans
      ((Q.phi_inside (glueOf h) b1).symm.trans hyb))⟩

theorem cleaning_step (hT : T ⊆ cells D v.U) :
    CleaningInv o o' v (Q.step (glueOf h)) (T \ {τ}) where
  r1 := ends_step hI.r1 hp.ends (fun _ hs => cleaning_mem_D hv hτ hs)
  r2 := by
    rw [noFour_edge]
    intro x x' y y' h1 h2 h3 h4
    rcases x with a | ⟨u, p⟩
    · rcases x' with a' | ⟨u, p⟩
      · rcases y with b | ⟨u, q⟩
        · rcases y' with b' | ⟨u, q⟩
          · have H := fun {a b : h.H} => edge_inl (h := h) (a := a) (b := b)
              (fun s hs => cleaning_mem_D hv hτ hs)
            exact (noFour_edge.1 hp.four a a' b b' (H h1) (H h2) (H h3) (H h4)).imp
              (congrArg _) (congrArg _)
          · exact (cleaning_four' ho hv hτ hI hp hd hn h2 h4 h1 h3).imp_right Eq.symm
        · exact cleaning_four' ho hv hτ hI hp hd hn h1 h3 h2 h4
      · exact (cleaning_four ho hv hτ hI hp hd hn h3 h4 h1 h2).imp_left Eq.symm
    · exact cleaning_four ho hv hτ hI hp hd hn h1 h2 h3 h4
  r3 := Q.clean_step (glueOf h) (fun s hs => hv.x1 s (hv.cells_sub hs)) hτ hI.r3
  r4 t ht := by
    rw [cellSets_step]
    exact tri_step hd (hI.r4 t ht.1) (fun h1 h2 => ht.2 (tau_det hv hτ (hT ht.1) h1 h2))

end Step

theorem lemma_cleaning (hX : LemmaXi) (hP : LemmaPasteX) : LemmaCleaning := by
  intro J V _ _ o o' ho D hne hp hb r hr
  obtain ⟨v, hF, E, hv⟩ := hX J V o o' ho D hne hp hb r hr
  have := v.finH
  have := v.finN
  obtain ⟨Q, hI, hQ⟩ := partite_construction D r hr hF (CleaningInv o o' v) (cleaning_zero hb hne) (by
    intro Q T hT hI τ hτ
    have := Q.finV
    obtain ⟨h, hA, h1, h2, h3⟩ := hP J Q.V o o' ho _ _ _ _ (cleaning_frame hv (hT hτ) hI hτ) r hr
    exact ⟨_, glue_extends h hA, cleaning_step ho hv (hT hτ) hI h1 h2 h3 hT⟩)
  exact ⟨cleaningHorizontal Q, hQ, hI.r1, hI.r2, cleaning_neighbors hv hI, hI.r3⟩

end Cleaning

section Final

variable {J Z Λ M : Type} {m : M → Z → Λ} {C : Set (J → Z)} {o o' : J} {r : ℕ}

def copySets {I V : Type} (C : Set (J → Z)) (f : I → Z → V) : Set (Set V) :=
  {A | ∃ i, f i '' supp C = A}

theorem copySets_step {Q : Picture m} {τ : J → Λ} {h : Paste (lvl Q τ) (lpos o Q τ)} :
    copySets C (Q.step (glueOf h)).f = stepSets (glueOf h) (copySets C Q.f) := by
  ext A
  constructor
  · rintro ⟨⟨u, i⟩, rfl⟩
    exact ⟨u, _, ⟨i, rfl⟩, image_image _ _ _⟩
  · rintro ⟨u, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨(u, i), (image_image (Q.phi (glueOf h) u) (Q.f i) (supp C)).symm⟩

theorem join_edge {X : Type} {S : Set (J → X)} {x y : X} :
    Join o o' S x y ↔ Edge o o' S x y ∨ Edge o o' S y x := by
  constructor
  · rintro ⟨s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, hs, Or.inl h⟩
    · exact ⟨s, hs, Or.inr h⟩

theorem join_swap {X : Type} {S : Set (J → X)} {x y : X} (h : Join o o' S x y) :
    Join o o' S y x := join_edge.2 (join_edge.1 h).symm

theorem bound_two (hne : C.Nonempty) {p : ℕ} (hp : Bound o o' C p) : 1 < p := by
  obtain ⟨c, hc⟩ := hne
  by_contra h
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · exact hp c hc (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (c o) (fun k => k.elim0)
  · exact hp c hc (fun _ => c o') (injective_of_subsingleton _) (fun _ => ⟨o', rfl⟩) (c o)
      (fun _ => ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩)

structure FinalInv (o o' : J) (C : Set (J → Z)) (Q : Picture m) (T : Set (J → Λ)) : Prop where
  p1 : EndsDet o o' (cells C Q.f)
  p2 : Clean C Q.f
  p3 : ∀ v, ∀ N : Set Q.V, (∃ x ∈ N, ∃ y ∈ N, x ≠ y) → (∀ x ∈ N, Join o o' (cells C Q.f) v x) →
    (∀ x ∈ N, ∀ y ∈ N, x ≠ y → Near (copySets C Q.f) x y) →
      ∃ i, v ∈ Q.f i '' supp C ∧ N ⊆ Q.f i '' supp C
  p4 : ∀ t ∈ T, NoFour o o' (Q.D C t)
  p5 : ∀ p, Bound o o' C p → ∀ a b : Fin p → Q.V, Injective a → Injective b →
    (∀ k l, Join o o' (cells C Q.f) (a k) (b l)) →
      ∃ i, (∀ k, a k ∈ Q.f i '' supp C) ∧ ∀ k, b k ∈ Q.f i '' supp C
  p6 : ∀ t ∈ T, Tri o o' Q (copySets C Q.f) t

section Vertical

variable (ho : o ≠ o') (hV : Vert o o' C r m)

include hV

theorem vert_inj {t : J → Λ} (ht : t ∈ cells C m) : Injective t := by
  obtain ⟨a, c, hc, rfl⟩ := ht
  exact fun i j e => hV.cinj c hc (hV.inj a (mem_supp hc i) (mem_supp hc j) e)

theorem vert_cell {t : J → Λ} (ht : t ∈ cells C m) {a : M} {z w : Z} (hz : z ∈ supp C)
    (hw : w ∈ supp C) (e : m a z = t o) (e' : m a w = t o') :
    ∃ c ∈ C, m a ∘ c = t ∧ c o = z ∧ c o' = w := by
  obtain ⟨c, hc, H⟩ := hV.strong t ht a
  obtain ⟨j, rfl⟩ := H z hz ⟨o, e.symm⟩
  obtain ⟨j', rfl⟩ := H w hw ⟨o', e'.symm⟩
  have h : t = m a ∘ c := hV.ends t ht _ (mem_cells m hc a) ⟨j, e⟩ ⟨j', e'⟩
  subst h
  exact ⟨c, hc, rfl, hV.inj a (mem_supp hc _) (mem_supp hc _) e.symm,
    hV.inj a (mem_supp hc _) (mem_supp hc _) e'.symm⟩

theorem near_lam {Q : Picture m} {x y : Q.V} (h : Near (copySets C Q.f) x y) :
    Q.lam x ≠ Q.lam y := by
  obtain ⟨hne, _, ⟨i, rfl⟩, ⟨z, hz, rfl⟩, w, hw, rfl⟩ := h
  exact fun e => hne (congrArg _ (Q.lam_injOn hV.inj i hz hw e))

theorem edge_of_near {Q : Picture m} {x y : Q.V} (h : Near (copySets C Q.f) x y) {t : J → Λ}
    (ht : t ∈ cells C m) (e : Q.lam x = t o) (e' : Q.lam y = t o') : Edge o o' (cells C Q.f) x y := by
  obtain ⟨-, _, ⟨i, rfl⟩, ⟨z, hz, rfl⟩, w, hw, rfl⟩ := h
  rw [Q.hp] at e e'
  obtain ⟨c, hc, -, rfl, rfl⟩ := vert_cell hV ht hz hw e e'
  exact ⟨_, mem_cells Q.f hc i, rfl, rfl⟩

include ho

theorem edge_lam {Q : Picture m} {x y : Q.V} (h : Edge o o' (cells C Q.f) x y) :
    Near (copySets C Q.f) x y ∧ ∃ t ∈ cells C m, Q.lam x = t o ∧ Q.lam y = t o' := by
  obtain ⟨s, hs, rfl, rfl⟩ := h
  have ht := Q.lam_cells hs
  refine ⟨⟨fun e => ho (vert_inj hV ht (congrArg Q.lam e)), ?_⟩, _, ht, rfl, rfl⟩
  obtain ⟨i, c, hc, rfl⟩ := hs
  exact ⟨_, ⟨i, rfl⟩, ⟨_, mem_supp hc _, rfl⟩, _, mem_supp hc _, rfl⟩

theorem join_near {Q : Picture m} {x y : Q.V} (h : Join o o' (cells C Q.f) x y) :
    Near (copySets C Q.f) x y := by
  rcases join_edge.1 h with h | h
  · exact (edge_lam ho hV h).1
  · exact near_symm (edge_lam ho hV h).1

theorem final_copy {Q : Picture m} (i : Q.I) {z w : Z} (hz : z ∈ supp C) (hw : w ∈ supp C)
    (h : Join o o' (cells C Q.f) (Q.f i z) (Q.f i w)) : Join o o' C z w := by
  have aux : ∀ z ∈ supp C, ∀ w ∈ supp C, Edge o o' (cells C Q.f) (Q.f i z) (Q.f i w) →
      Edge o o' C z w := by
    intro z hz w hw h
    obtain ⟨-, t, ht, e, e'⟩ := edge_lam ho hV h
    rw [Q.hp] at e e'
    obtain ⟨c, hc, -, h1, h2⟩ := vert_cell hV ht hz hw e e'
    exact ⟨c, hc, h1, h2⟩
  exact join_edge.2 ((join_edge.1 h).imp (aux z hz w hw) (aux w hw z hz))

theorem final_flip {Q : Picture m} {s s' : J → Q.V} (hs : s ∈ cells C Q.f) (hs' : s' ∈ cells C Q.f)
    (e : s o = s' o') (e' : s o' = s' o) : False := by
  have ht := Q.lam_cells hs
  have h : Q.lam ∘ s = Q.lam ∘ s' := hV.ends _ ht _ (Q.lam_cells hs') ⟨o', (congrArg Q.lam e).symm⟩
    ⟨o, (congrArg Q.lam e').symm⟩
  exact ho (vert_inj hV ht ((congrArg Q.lam e).trans (congrFun h o').symm))

theorem final_zero [Finite M] [Finite Z] (hne : C.Nonempty) :
    FinalInv o o' C (Picture.pictureZero m) (cells C m) := by
  have key : ∀ x y : M × Z, Near (copySets C (Picture.pictureZero m).f) x y →
      x.1 = y.1 ∧ x.2 ∈ supp C ∧ y.2 ∈ supp C := by
    rintro _ _ ⟨-, _, ⟨i, rfl⟩, ⟨z, hz, rfl⟩, w, hw, rfl⟩
    exact ⟨rfl, hz, hw⟩
  have key' : ∀ x y : M × Z, Join o o' (cells C (Picture.pictureZero m).f) x y →
      x.1 = y.1 ∧ x.2 ∈ supp C ∧ y.2 ∈ supp C := fun x y h => key x y (join_near ho hV h)
  have mem : ∀ (i : M) (x : M × Z), i = x.1 → x.2 ∈ supp C →
      x ∈ (Picture.pictureZero m).f i '' supp C := by
    rintro _ x rfl h
    exact ⟨x.2, h, rfl⟩
  refine ⟨?_, Picture.clean_zero hne, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, a, ha, rfl⟩ _ ⟨i', b, hb', rfl⟩ e0 e2
    obtain rfl : i = i' := congrArg Prod.fst e0
    have h := hV.ends _ (mem_cells m ha i) _ (mem_cells m hb' i)
      ⟨o, (congrArg (m i) (congrArg Prod.snd e0)).symm⟩
      ⟨o', (congrArg (m i) (congrArg Prod.snd e2)).symm⟩
    refine funext fun j => congrArg (Prod.mk i) ?_
    exact hV.inj i (mem_supp ha j) (mem_supp hb' j) (congrFun h j)
  · rintro v N ⟨x, hx, -⟩ h -
    exact ⟨v.1, mem _ v rfl (key' _ _ (h x hx)).2.1, fun y hy =>
      mem _ y (key' _ _ (h y hy)).1 (key' _ _ (h y hy)).2.2⟩
  · rintro t - _ ⟨⟨i, a, ha, rfl⟩, ea⟩ _ - _ ⟨⟨i', c, hc, rfl⟩, ec⟩ _ - - - e -
    obtain rfl : i = i' := congrArg Prod.fst e
    refine Or.inl (congrArg (Prod.mk i) ?_)
    exact hV.inj i (mem_supp ha _) (mem_supp hc _) (congrFun (ea.trans ec.symm) o)
  · intro p hp a b _ _ h
    have hp0 : 0 < p := (Nat.zero_lt_one).trans (bound_two hne hp)
    have e : ∀ k, (a k).1 = (a ⟨0, hp0⟩).1 := fun k =>
      (key' _ _ (h k ⟨0, hp0⟩)).1.trans (key' _ _ (h ⟨0, hp0⟩ ⟨0, hp0⟩)).1.symm
    exact ⟨(a ⟨0, hp0⟩).1, fun k => mem _ _ (e k).symm (key' _ _ (h k ⟨0, hp0⟩)).2.1,
      fun k => mem _ _ (key' _ _ (h ⟨0, hp0⟩ k)).1 (key' _ _ (h ⟨0, hp0⟩ k)).2.2⟩
  · rintro t - x y z - - - hxy hxz -
    exact ⟨_, ⟨x.1, rfl⟩, mem _ x rfl (key _ _ hxy).2.1, mem _ y (key _ _ hxy).1 (key _ _ hxy).2.2,
      mem _ z (key _ _ hxz).1 (key _ _ hxz).2.2⟩

omit ho in
theorem final_frame {Q : Picture m} {T : Set (J → Λ)} (hI : FinalInv o o' C Q T) {τ : J → Λ}
    (hτ : τ ∈ cells C m) (hT : τ ∈ T) :
    Frame o o' (Q.D C τ) (lvl Q τ) (lpos o Q τ) (Near (copySets C Q.f)) := by
  refine frame_of (vert_inj hV hτ) ?_ ?_ ?_ (fun s hs s' hs' => hI.p1 s hs.1 s' hs'.1) (hI.p4 τ hT)
    (hI.p6 τ hT)
  · rintro _ ⟨i, c, hc, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact ⟨_, mem_supp hc j, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [Q.lam_injOn hV.inj i hz hw e]
  · rintro _ ⟨i, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e e'
    rw [Q.hp] at e e'
    obtain ⟨c, hc, h, rfl, rfl⟩ := vert_cell hV hτ hz hw e e'
    refine ⟨Q.f i ∘ c, ⟨mem_cells Q.f hc i, (funext fun j => Q.hp i (c j)).trans h⟩, rfl, rfl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨j, hj⟩
    refine ⟨j, congrArg (Q.f i) (hV.inj (Q.p i) (mem_supp hc j) hx ?_)⟩
    rw [← Q.hp i x, ← hj, ← h]
    rfl

end Vertical

section FinalStep

variable {Q : Picture m} {T : Set (J → Λ)} {τ : J → Λ} {h : Paste (lvl Q τ) (lpos o Q τ)}

theorem paste_down (hn : PasteNear (Near (copySets C Q.f)) h) :
    PasteDown (Near (copySets C Q.f)) h := by
  intro u u' hu p hp q hq p' hp' q' hq' e e' hR
  refine hn u u' hu p hp q hq ?_ ⟨p', hp', e.symm⟩ ⟨q', hq', e'.symm⟩
  rintro rfl
  exact hR.1 (h.inj u' hp' hq' (e.symm.trans e'))

theorem near_up {u : h.N} {p q : Q.V} (H : Near (copySets C Q.f) p q) :
    Near (copySets C (Q.step (glueOf h)).f) (Q.phi (glueOf h) u p) (Q.phi (glueOf h) u q) := by
  obtain ⟨hne, A, hA, hp, hq⟩ := H
  rw [copySets_step]
  exact ⟨fun e => hne (Q.phi_inj (glueOf h) u e), _, ⟨u, A, hA, rfl⟩, ⟨p, hp, rfl⟩, q, hq, rfl⟩

theorem near_cross (hn : PasteNear (Near (copySets C Q.f)) h) {u w : h.N} (hu : u ≠ w)
    {q q' b b' : Q.V} (e : Q.phi (glueOf h) w b = Q.phi (glueOf h) u q)
    (e' : Q.phi (glueOf h) w b' = Q.phi (glueOf h) u q')
    (hne : Q.phi (glueOf h) u q ≠ Q.phi (glueOf h) u q') :
    Near (copySets C (Q.step (glueOf h)).f) (Q.phi (glueOf h) u q) (Q.phi (glueOf h) u q') := by
  obtain ⟨q1, b1, eb⟩ := Q.phi_eq (glueOf h) hu e.symm
  obtain ⟨q1', b1', eb'⟩ := Q.phi_eq (glueOf h) hu e'.symm
  exact near_up (hn u w hu q q1 q' q1' (fun e => hne (congrArg _ e)) ⟨b, b1, eb.symm⟩
    ⟨b', b1', eb'.symm⟩)

theorem near_priv {u : h.N} {p : Q.V} {y : (Q.step (glueOf h)).V}
    (H : Near (copySets C (Q.step (glueOf h)).f) (Sum.inr (u, p)) y) :
    Q.phi (glueOf h) u p = Sum.inr (u, p) ∧ ∃ q, Q.phi (glueOf h) u q = y := by
  rw [copySets_step] at H
  exact near_private H

theorem final_cycle (hn : PasteNear (Near (copySets C Q.f)) h) {u : h.N} {p : Q.V}
    {x' y y' : (Q.step (glueOf h)).V}
    (h1 : Near (copySets C (Q.step (glueOf h)).f) (Sum.inr (u, p)) y)
    (h2 : Near (copySets C (Q.step (glueOf h)).f) (Sum.inr (u, p)) y')
    (h3 : Near (copySets C (Q.step (glueOf h)).f) x' y)
    (h4 : Near (copySets C (Q.step (glueOf h)).f) x' y')
    (hy : ¬ Near (copySets C (Q.step (glueOf h)).f) y y')
    (hx : ∀ a b, x' = Sum.inl a → y = Sum.inl b → False) :
    (∃ a, Q.phi (glueOf h) u a = x') ∨ y = y' := by
  obtain ⟨-, q, rfl⟩ := near_priv h1
  obtain ⟨-, q', rfl⟩ := near_priv h2
  rcases x' with a | ⟨w, a⟩
  · rcases hb : Q.phi (glueOf h) u q with b | ⟨w, b⟩
    · exact (hx a b rfl hb).elim
    · obtain ⟨hw, -, -⟩ := phi_inr hb
      rw [hb] at h3
      obtain ⟨-, c, hc⟩ := near_priv (near_symm h3)
      exact Or.inl ⟨c, by rw [hw]; exact hc⟩
  · obtain ⟨ha, b, hb⟩ := near_priv h3
    obtain ⟨-, b', hb'⟩ := near_priv h4
    by_cases hu : u = w
    · subst hu
      exact Or.inl ⟨a, ha⟩
    · right
      by_contra hne
      exact hy (near_cross hn hu hb hb' hne)

variable (ho : o ≠ o') (hV : Vert o o' C r m)

include ho hV in
theorem edge_dn (hn : PasteNear (Near (copySets C Q.f)) h) {u : h.N} {p q : Q.V}
    (H : Edge o o' (cells C (Q.step (glueOf h)).f) (Q.phi (glueOf h) u p) (Q.phi (glueOf h) u q)) :
    Edge o o' (cells C Q.f) p q := by
  obtain ⟨h1, t, ht, e, e'⟩ := edge_lam ho hV H
  rw [copySets_step] at h1
  exact edge_of_near hV (near_down (paste_down hn) h1) ht ((lam_step u p).symm.trans e)
    ((lam_step u q).symm.trans e')

include ho hV in
theorem join_dn (hn : PasteNear (Near (copySets C Q.f)) h) {u : h.N} {p q : Q.V}
    (H : Join o o' (cells C (Q.step (glueOf h)).f) (Q.phi (glueOf h) u p) (Q.phi (glueOf h) u q)) :
    Join o o' (cells C Q.f) p q :=
  join_edge.2 ((join_edge.1 H).imp (edge_dn ho hV hn) (edge_dn ho hV hn))

variable (hτ : τ ∈ cells C m)

include hV hτ

theorem final_mem_D {s : J → Q.V} (hs : s ∈ cells C Q.f) (h : s o ∈ lvl Q τ) (h' : s o' ∈ lvl Q τ) :
    s ∈ Q.D C τ := ⟨hs, hV.ends _ (Q.lam_cells hs) τ hτ h h'⟩

theorem posH_cell {s : J → h.H} (hs : s ∈ cells (Q.D C τ) h.U) (j : J) : h.posH (s j) = j := by
  obtain ⟨u, d, hd, rfl⟩ := hs
  have hj := congrFun hd.2 j
  exact (h.pos_U u (d j) ⟨j, hj.symm⟩).trans (lpos_eq (vert_inj hV hτ) hj)

theorem join_inl {a b : h.H}
    (H : Join o o' (cells C (Q.step (glueOf h)).f) (Sum.inl a) (Sum.inl b)) :
    (Edge o o' (cells (Q.D C τ) h.U) a b ∧ h.posH a = o ∧ h.posH b = o') ∨
      (Edge o o' (cells (Q.D C τ) h.U) b a ∧ h.posH a = o' ∧ h.posH b = o) := by
  have aux : ∀ a b, Edge o o' (cells (Q.D C τ) h.U) a b → h.posH a = o ∧ h.posH b = o' := by
    rintro _ _ ⟨s, hs, rfl, rfl⟩
    exact ⟨posH_cell hV hτ hs o, posH_cell hV hτ hs o'⟩
  rcases join_edge.1 H with H | H
  · have := edge_inl (fun s hs => final_mem_D hV hτ hs) H
    exact Or.inl ⟨this, aux _ _ this⟩
  · have := edge_inl (fun s hs => final_mem_D hV hτ hs) H
    exact Or.inr ⟨this, (aux _ _ this).symm⟩

include ho

theorem join_o {a b : h.H} (H : Join o o' (cells C (Q.step (glueOf h)).f) (Sum.inl a) (Sum.inl b))
    (ha : h.posH a = o) : Edge o o' (cells (Q.D C τ) h.U) a b ∧ h.posH b = o' := by
  rcases join_inl hV hτ H with ⟨h1, -, h2⟩ | ⟨-, h1, -⟩
  · exact ⟨h1, h2⟩
  · exact absurd (ha.symm.trans h1) ho

theorem join_o' {a b : h.H} (H : Join o o' (cells C (Q.step (glueOf h)).f) (Sum.inl a) (Sum.inl b))
    (ha : h.posH a = o') : Edge o o' (cells (Q.D C τ) h.U) b a ∧ h.posH b = o := by
  rcases join_inl hV hτ H with ⟨-, h1, -⟩ | ⟨h1, -, h2⟩
  · exact absurd (h1.symm.trans ha) ho
  · exact ⟨h1, h2⟩

omit ho in
theorem join_ends {a b : h.H} (H : Join o o' (cells C (Q.step (glueOf h)).f) (Sum.inl a) (Sum.inl b)) :
    h.posH a = o ∨ h.posH a = o' := (join_inl hV hτ H).imp (fun h => h.2.1) (fun h => h.2.1)

theorem final_p3 (hI : FinalInv o o' C Q T) (hn : PasteNear (Near (copySets C Q.f)) h) :
    ∀ v, ∀ N : Set (Q.step (glueOf h)).V, (∃ x ∈ N, ∃ y ∈ N, x ≠ y) →
      (∀ x ∈ N, Join o o' (cells C (Q.step (glueOf h)).f) v x) →
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → Near (copySets C (Q.step (glueOf h)).f) x y) →
      ∃ i, v ∈ (Q.step (glueOf h)).f i '' supp C ∧ N ⊆ (Q.step (glueOf h)).f i '' supp C := by
  intro v N ⟨x, hx, y, hy, hxy⟩ hj hN
  have H : ∃ u : h.N, (∃ p, Q.phi (glueOf h) u p = v) ∧ ∀ x ∈ N, ∃ p, Q.phi (glueOf h) u p = x := by
    rcases v with a | ⟨u, p⟩
    · by_cases hp : ∃ u p, Sum.inr (u, p) ∈ N
      · obtain ⟨u, p, hp⟩ := hp
        obtain ⟨h1, h2⟩ := near_priv (near_symm (join_near ho hV (hj _ hp)))
        refine ⟨u, h2, fun z hz => ?_⟩
        by_cases hz' : Sum.inr (u, p) = z
        · exact ⟨p, h1.trans hz'⟩
        · exact (near_priv (hN _ hp z hz hz')).2
      · rcases x with x | ⟨u, p⟩
        · rcases y with y | ⟨u, p⟩
          · refine absurd (congrArg τ (?_ : h.posH x = h.posH y)) (near_lam hV (hN _ hx _ hy hxy))
            rcases join_ends hV hτ (hj _ hx) with e | e
            · exact (join_o ho hV hτ (hj _ hx) e).2.trans (join_o ho hV hτ (hj _ hy) e).2.symm
            · exact (join_o' ho hV hτ (hj _ hx) e).2.trans (join_o' ho hV hτ (hj _ hy) e).2.symm
          · exact absurd ⟨u, p, hy⟩ hp
        · exact absurd ⟨u, p, hx⟩ hp
    · exact ⟨u, ⟨p, (near_priv (join_near ho hV (hj x hx))).1⟩, fun z hz =>
        (near_priv (join_near ho hV (hj z hz))).2⟩
  obtain ⟨u, ⟨p, rfl⟩, H⟩ := H
  obtain ⟨x', rfl⟩ := H x hx
  obtain ⟨y', rfl⟩ := H y hy
  obtain ⟨i, ⟨z, hz, h1⟩, h2⟩ := hI.p3 p (Q.phi (glueOf h) u ⁻¹' N)
    ⟨x', hx, y', hy, fun e => hxy (congrArg _ e)⟩ (fun x hx => join_dn ho hV hn (hj _ hx))
    (fun x hx y hy hne => by
      have := hN _ hx _ hy (fun e => hne (Q.phi_inj (glueOf h) u e))
      rw [copySets_step] at this
      exact near_down (paste_down hn) this)
  refine ⟨(u, i), ⟨z, hz, congrArg (Q.phi (glueOf h) u) h1⟩, fun z hz => ?_⟩
  obtain ⟨z', rfl⟩ := H z hz
  obtain ⟨w, hw, e⟩ := h2 hz
  exact ⟨w, hw, congrArg (Q.phi (glueOf h) u) e⟩

theorem final_p4 (hI : FinalInv o o' C Q T) (hn : PasteNear (Near (copySets C Q.f)) h) {t : J → Λ}
    (ht : t ∈ T) (htc : t ∈ cells C m) (hne : t ≠ τ) : NoFour o o' ((Q.step (glueOf h)).D C t) := by
  have cv : ∀ x y, Edge o o' ((Q.step (glueOf h)).D C t) x y →
      Edge o o' (cells C (Q.step (glueOf h)).f) x y ∧ (Q.step (glueOf h)).lam x = t o ∧
        (Q.step (glueOf h)).lam y = t o' := by
    rintro _ _ ⟨s, hs, rfl, rfl⟩
    exact ⟨⟨s, hs.1, rfl, rfl⟩, congrFun hs.2 o, congrFun hs.2 o'⟩
  have no : ∀ a b, (Q.step (glueOf h)).lam (Sum.inl a) = t o →
      (Q.step (glueOf h)).lam (Sum.inl b) = t o' → False := fun a b e e' =>
    hne (hV.ends t htc τ hτ ⟨_, e⟩ ⟨_, e'⟩)
  have dn : ∀ u p q, Edge o o' ((Q.step (glueOf h)).D C t) (Q.phi (glueOf h) u p)
      (Q.phi (glueOf h) u q) → Edge o o' (Q.D C t) p q := by
    intro u p q H
    obtain ⟨h1, h2, h3⟩ := cv _ _ H
    obtain ⟨s, hs, rfl, rfl⟩ := edge_dn ho hV hn h1
    exact ⟨s, ⟨hs, hV.ends _ (Q.lam_cells hs) t htc ⟨o, h2.symm.trans (lam_step u _)⟩
      ⟨o', h3.symm.trans (lam_step u _)⟩⟩, rfl, rfl⟩
  rw [noFour_edge]
  intro x x' y y' h1 h2 h3 h4
  have n := fun {x y} (h : Edge o o' ((Q.step (glueOf h)).D C t) x y) =>
    (edge_lam ho hV (cv x y h).1).1
  have fin : ∀ u p, Q.phi (glueOf h) u p = x → (∃ p', Q.phi (glueOf h) u p' = x') →
      (∃ q, Q.phi (glueOf h) u q = y) → (∃ q', Q.phi (glueOf h) u q' = y') → x = x' ∨ y = y' := by
    rintro u p rfl ⟨p', rfl⟩ ⟨q, rfl⟩ ⟨q', rfl⟩
    exact (noFour_edge.1 (hI.p4 t ht) p p' q q' (dn _ _ _ h1) (dn _ _ _ h2) (dn _ _ _ h3)
      (dn _ _ _ h4)).imp (congrArg _) (congrArg _)
  have same : ∀ {x y : (Q.step (glueOf h)).V}, (Q.step (glueOf h)).lam x = (Q.step (glueOf h)).lam y →
      ¬ Near (copySets C (Q.step (glueOf h)).f) x y := fun e h => near_lam hV h e
  rcases x with a | ⟨u, p⟩
  · rcases y with b | ⟨u, q⟩
    · exact (no a b (cv _ _ h1).2.1 (cv _ _ h1).2.2).elim
    · obtain ⟨hq, p, hp⟩ := near_priv (near_symm (n h1))
      rcases final_cycle hn (near_symm (n h1)) (near_symm (n h3)) (near_symm (n h2))
        (near_symm (n h4)) (same ((cv _ _ h1).2.1.trans (cv _ _ h3).2.1.symm))
        (by rintro b a' rfl e; exact no a b (cv _ _ h2).2.1 (cv _ _ h2).2.2) with H | H
      · exact fin u p hp (near_priv (near_symm (n h3))).2 ⟨q, hq⟩ H
      · exact Or.inl H
  · obtain ⟨hp, hq⟩ := near_priv (n h1)
    rcases final_cycle hn (n h1) (n h2) (n h3) (n h4)
      (same ((cv _ _ h1).2.2.trans (cv _ _ h2).2.2.symm))
      (by rintro a b rfl rfl; exact no a b (cv _ _ h3).2.1 (cv _ _ h3).2.2) with H | H
    · exact fin u p hp H hq (near_priv (n h2)).2
    · exact Or.inr H

theorem final_side (hI : FinalInv o o' C Q T) (hn : PasteNear (Near (copySets C Q.f)) h)
    (hp : PasteProps o o' (Q.D C τ) h) {p : ℕ} (hb : Bound o o' C p) (hp2 : 1 < p)
    {a b : Fin p → (Q.step (glueOf h)).V} (ib : Injective b)
    (H : ∀ k l, Join o o' (cells C (Q.step (glueOf h)).f) (a k) (b l)) {u : h.N} {x : Q.V} {k₀ : Fin p}
    (h0 : a k₀ = Sum.inr (u, x)) :
    (∀ l, ∃ q, Q.phi (glueOf h) u q = b l) ∧ ∀ k, ∃ q, Q.phi (glueOf h) u q = a k := by
  have hB : ∀ l, ∃ q, Q.phi (glueOf h) u q = b l := fun l =>
    (near_priv (h0 ▸ join_near ho hV (H k₀ l))).2
  refine ⟨hB, fun k => ?_⟩
  choose q hq using hB
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp2⟩ := by simp
  by_contra hnot
  rcases hk : a k with a' | ⟨w, y⟩
  · have hin : ∀ l, ∃ b', b l = Sum.inl b' := by
      intro l
      rcases hl : b l with b' | ⟨w, y⟩
      · exact ⟨b', rfl⟩
      · obtain ⟨hw, -, -⟩ := phi_inr ((hq l).trans hl)
        have h1 := near_symm (join_near ho hV (H k l))
        rw [hl, ← hw] at h1
        exact (hnot (near_priv h1).2).elim
    choose b' hb' using hin
    have hu : ∀ l, b' l ∈ h.U u '' lvl Q τ := fun l =>
      ⟨q l, Q.phi_inl (glueOf h) ((hq l).trans (hb' l))⟩
    have hj : ∀ l, Join o o' (cells C (Q.step (glueOf h)).f) (Sum.inl a') (Sum.inl (b' l)) :=
      fun l => by rw [← hk, ← hb' l]; exact H k l
    have hne : b' ⟨0, by omega⟩ ≠ b' ⟨1, hp2⟩ := fun e => h01 (ib (by rw [hb', hb', e]))
    have fin : a' ∈ h.U u '' lvl Q τ → False := by
      rintro ⟨c, hc, hc'⟩
      exact hnot ⟨c, (Q.phi_inside (glueOf h) hc).trans ((congrArg Sum.inl hc').trans hk.symm)⟩
    have h0 := hu ⟨0, by omega⟩
    have h1 := hu ⟨1, hp2⟩
    rcases join_ends hV hτ (hj ⟨0, by omega⟩) with e | e
    · obtain ⟨⟨s, hs, e1, e2⟩, -⟩ := join_o ho hV hτ (hj ⟨0, by omega⟩) e
      obtain ⟨⟨s', hs', e1', e2'⟩, -⟩ := join_o ho hV hτ (hj ⟨1, hp2⟩) e
      rw [← e2] at hne h0
      rw [← e2'] at hne h1
      exact fin (e1 ▸ hp.back' s hs s' hs' u (e1.trans e1'.symm) hne h0 h1)
    · obtain ⟨⟨s, hs, e1, e2⟩, -⟩ := join_o' ho hV hτ (hj ⟨0, by omega⟩) e
      obtain ⟨⟨s', hs', e1', e2'⟩, -⟩ := join_o' ho hV hτ (hj ⟨1, hp2⟩) e
      rw [← e1] at hne h0
      rw [← e1'] at hne h1
      exact fin (e2 ▸ hp.back s hs s' hs' u (e2.trans e2'.symm) hne h0 h1)
  · have hB' : ∀ l, Q.phi (glueOf h) w y = Sum.inr (w, y) ∧ ∃ c, Q.phi (glueOf h) w c = b l :=
      fun l => near_priv (hk ▸ join_near ho hV (H k l))
    have hu : u ≠ w := by
      rintro rfl
      exact hnot ⟨y, (hB' k).1.trans hk.symm⟩
    have hc := fun l => (hB' l).2
    choose c hc using hc
    obtain ⟨i, ⟨z, hz, hz'⟩, hN⟩ := final_p3 ho hV hτ hI hn (a k₀) (range b)
      ⟨_, ⟨⟨0, by omega⟩, rfl⟩, _, ⟨⟨1, hp2⟩, rfl⟩, fun e => h01 (ib e)⟩
      (by rintro _ ⟨l, rfl⟩; exact H k₀ l)
      (by
        rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩ hne
        have := near_cross hn hu ((hc l).trans (hq l).symm) ((hc l').trans (hq l').symm)
          (by rw [hq, hq]; exact hne)
        rwa [hq, hq] at this)
    choose β hβ hβ' using fun l => hN ⟨l, rfl⟩
    obtain ⟨d, hd, hd'⟩ := hV.strong τ hτ ((Q.step (glueOf h)).p i)
    refine hb d hd β (fun l l' e => ib (by rw [← hβ', ← hβ', e])) (fun l => hd' _ (hβ l) ?_) z
      (fun l => final_copy ho hV i hz (hβ l) (by rw [hz', hβ']; exact H k₀ l))
    rw [← (Q.step (glueOf h)).hp, hβ', ← hq l]
    exact (Q.phi_eq (glueOf h) hu ((hq l).trans (hc l).symm)).1.imp
      (fun _ e => e.trans (lam_step u (q l)).symm)

theorem final_p5 (hne : C.Nonempty) (hI : FinalInv o o' C Q T)
    (hn : PasteNear (Near (copySets C Q.f)) h) (hp : PasteProps o o' (Q.D C τ) h) {p : ℕ}
    (hb : Bound o o' C p) (a b : Fin p → (Q.step (glueOf h)).V) (ia : Injective a) (ib : Injective b)
    (H : ∀ k l, Join o o' (cells C (Q.step (glueOf h)).f) (a k) (b l)) :
    ∃ i, (∀ k, a k ∈ (Q.step (glueOf h)).f i '' supp C) ∧
      ∀ k, b k ∈ (Q.step (glueOf h)).f i '' supp C := by
  have hp2 := bound_two hne hb
  have fin : ∀ u : h.N, (∀ k, ∃ q, Q.phi (glueOf h) u q = a k) →
      (∀ k, ∃ q, Q.phi (glueOf h) u q = b k) → ∃ i, (∀ k, a k ∈ (Q.step (glueOf h)).f i '' supp C) ∧
        ∀ k, b k ∈ (Q.step (glueOf h)).f i '' supp C := by
    intro u h1 h2
    choose a' ha using h1
    choose b' hb' using h2
    obtain ⟨i, h1, h2⟩ := hI.p5 p hb a' b' (fun k l e => ia (by rw [← ha, ← ha, e]))
      (fun k l e => ib (by rw [← hb', ← hb', e]))
      (fun k l => join_dn (u := u) ho hV hn (by rw [ha, hb']; exact H k l))
    refine ⟨(u, i), fun k => ?_, fun k => ?_⟩
    · obtain ⟨z, hz, e⟩ := h1 k
      exact ⟨z, hz, (congrArg _ e).trans (ha k)⟩
    · obtain ⟨z, hz, e⟩ := h2 k
      exact ⟨z, hz, (congrArg _ e).trans (hb' k)⟩
  by_cases h1 : ∃ k u x, a k = Sum.inr (u, x)
  · obtain ⟨k, u, x, h1⟩ := h1
    obtain ⟨h2, h3⟩ := final_side ho hV hτ hI hn hp hb hp2 ib H h1
    exact fin u h3 h2
  by_cases h2 : ∃ k u x, b k = Sum.inr (u, x)
  · obtain ⟨k, u, x, h2⟩ := h2
    obtain ⟨h2, h3⟩ := final_side ho hV hτ hI hn hp hb hp2 ia (fun k l => join_swap (H l k)) h2
    exact fin u h2 h3
  exfalso
  have ha : ∀ k, ∃ c, a k = Sum.inl c := by
    intro k
    rcases e : a k with c | ⟨u, x⟩
    · exact ⟨c, rfl⟩
    · exact absurd ⟨k, u, x, e⟩ h1
  have hb' : ∀ k, ∃ c, b k = Sum.inl c := by
    intro k
    rcases e : b k with c | ⟨u, x⟩
    · exact ⟨c, rfl⟩
    · exact absurd ⟨k, u, x, e⟩ h2
  choose a' ha using ha
  choose b' hb' using hb'
  have J1 : ∀ k l, Join o o' (cells C (Q.step (glueOf h)).f) (Sum.inl (a' k)) (Sum.inl (b' l)) :=
    fun k l => by rw [← ha, ← hb']; exact H k l
  have J2 := fun k l => join_swap (J1 k l)
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp2⟩ := by simp
  have na : a' ⟨0, by omega⟩ ≠ a' ⟨1, hp2⟩ := fun e => h01 (ia (by rw [ha, ha, e]))
  have nb : b' ⟨0, by omega⟩ ≠ b' ⟨1, hp2⟩ := fun e => h01 (ib (by rw [hb', hb', e]))
  rcases join_ends hV hτ (J1 ⟨0, by omega⟩ ⟨0, by omega⟩) with e | e
  · obtain ⟨e1, l1⟩ := join_o ho hV hτ (J1 ⟨0, by omega⟩ ⟨0, by omega⟩) e
    obtain ⟨e2, -⟩ := join_o ho hV hτ (J1 ⟨0, by omega⟩ ⟨1, hp2⟩) e
    obtain ⟨e3, l3⟩ := join_o' ho hV hτ (J2 ⟨1, hp2⟩ ⟨0, by omega⟩) l1
    obtain ⟨e4, -⟩ := join_o ho hV hτ (J1 ⟨1, hp2⟩ ⟨1, hp2⟩) l3
    exact (noFour_edge.1 hp.four _ _ _ _ e1 e2 e3 e4).elim na nb
  · obtain ⟨e1, l1⟩ := join_o' ho hV hτ (J1 ⟨0, by omega⟩ ⟨0, by omega⟩) e
    obtain ⟨e2, -⟩ := join_o' ho hV hτ (J1 ⟨0, by omega⟩ ⟨1, hp2⟩) e
    obtain ⟨e3, l3⟩ := join_o ho hV hτ (J2 ⟨1, hp2⟩ ⟨0, by omega⟩) l1
    obtain ⟨e4, -⟩ := join_o' ho hV hτ (J1 ⟨1, hp2⟩ ⟨1, hp2⟩) l3
    exact (noFour_edge.1 hp.four _ _ _ _ e1 e3 e2 e4).elim nb na

theorem final_step (hne : C.Nonempty) (hI : FinalInv o o' C Q T)
    (hn : PasteNear (Near (copySets C Q.f)) h) (hp : PasteProps o o' (Q.D C τ) h)
    (hT : T ⊆ cells C m) : FinalInv o o' C (Q.step (glueOf h)) (T \ {τ}) where
  p1 := ends_step hI.p1 hp.ends (fun _ hs => final_mem_D hV hτ hs)
  p2 := Q.clean_step (glueOf h) hV.strong hτ hI.p2
  p3 := final_p3 ho hV hτ hI hn
  p4 t ht := final_p4 ho hV hτ hI hn ht.1 (hT ht.1) ht.2
  p5 _ hb := final_p5 ho hV hτ hne hI hn hp hb
  p6 t ht := by
    rw [copySets_step]
    exact tri_step (paste_down hn) (hI.p6 t ht.1)
      (fun h1 h2 => ht.2 (hV.ends t (hT ht.1) τ hτ h1 h2))

end FinalStep

theorem lemma_final (hP : LemmaPasteC) : LemmaFinal := by
  intro J Z Λ M _ _ _ _ o o' ho C hne r hr m hV
  obtain ⟨Q, hI, hQ⟩ := partite_construction C r hr hV.arrow (FinalInv o o' C)
    (final_zero ho hV hne) (by
      intro Q T hT hI τ hτ
      have := Q.finV
      obtain ⟨h, hA, h1, h2⟩ := hP J Q.V o o' ho _ _ _ _ (final_frame hV hI (hT hτ) hτ) r hr
      exact ⟨_, glue_extends h hA, final_step ho hV (hT hτ) hne hI h2 h1 hT⟩)
  exact ⟨Q, hQ, hI.p1, fun s hs s' hs' => final_flip ho hV hs hs', hI.p2,
    fun i z hz w hw => final_copy ho hV i hz hw, hI.p5⟩

end Final

section Assemble

variable {J Z : Type}

theorem join_symm {V : Type} {o o' : J} {D : Set (J → V)} {x y : V} (h : Join o o' D x y) :
    Join o o' D y x := h.imp fun _ h => ⟨h.1, h.2.symm⟩

theorem cellGraph_adj {o o' : J} {T : Set (J → Z)} (hT : ∀ c ∈ T, c o ≠ c o') {p q : Z} :
    (CellGraph o o' T).Adj p q ↔ Join o o' T p q := by
  unfold CellGraph Join
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨c, hc, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩⟩
    · exact ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hT c hc, Or.inl ⟨c, hc, rfl, rfl⟩⟩
    · exact ⟨(hT c hc).symm, Or.inr ⟨c, hc, rfl, rfl⟩⟩

def EndsRel (o o' : J) : Set (J → J → Prop) := {ρ | ¬ ((∃ j, ρ o j) ∧ ∃ j, ρ o' j)}

theorem endsRel_adm (o o' : J) : Admissible (EndsRel o o') where
  empty_mem := fun ⟨⟨_, h⟩, _⟩ => h
  down _ hρ _ h := fun ⟨⟨a, ha⟩, b, hb⟩ => hρ ⟨⟨a, h _ _ ha⟩, b, h _ _ hb⟩
  comp _ hρ _ _ := fun ⟨⟨_, a, ha, _⟩, _, b, hb, _⟩ => hρ ⟨⟨a, ha⟩, b, hb⟩

theorem vert_exists [Finite J] [LinearOrder J] [Finite Z] [LinearOrder Z] (hO : LemmaOmega)
    (hR : LemmaRamsey) (o o' : J) (T : Set (J → Z)) (hT : T.Nonempty) (hmono : ∀ c ∈ T, StrictMono c)
    (hD : ∀ c ∈ T, ∀ c' ∈ T, c o ∈ range c' → c o' ∈ range c' → c = c') (r : ℕ) (hr : 0 < r) :
    ∃ (Λ M : Type) (m : M → Z → Λ), Finite Λ ∧ Finite M ∧ Vert o o' T r m := by
  obtain ⟨N, hN⟩ := hR (Nat.card J) (Nat.card Z) r hr
  obtain ⟨V, I, f, tag, h1, h2, -, h4, h5, h6, -, h8⟩ := hO J Z T hT hmono r hr N hN
  have h9 := h8 _ (endsRel_adm o o') (by
    intro c hc c' hc' hne
    exact fun ⟨⟨j, hj⟩, j', hj'⟩ => hne (hD c hc c' hc' ⟨j, hj.symm⟩ ⟨j', hj'.symm⟩))
  refine ⟨V, I, f, h1, h2, fun c hc => (hmono c hc).injective, fun a => (h4 a).injective.of_comp.injOn, h5, h6, ?_⟩
  rintro t ht t' ht' ⟨j, hj⟩ ⟨j', hj'⟩
  by_contra hne
  exact h9 t ht t' ht' hne ⟨⟨j, hj.symm⟩, j', hj'.symm⟩

variable {I V : Type} {o o' : J} {T : Set (J → Z)} {f : I → Z → V}

def outGraph (o o' : J) (T : Set (J → Z)) (f : I → Z → V) (hf : ∀ s ∈ cells T f, s o ≠ s o') :
    SimpleGraph (V ⊕ (I × Z)) where
  Adj x y := ∃ v w, x = Sum.inl v ∧ y = Sum.inl w ∧ Join o o' (cells T f) v w
  symm := ⟨fun _ _ ⟨v, w, h, h', k⟩ => ⟨w, v, h', h, join_symm k⟩⟩
  loopless := ⟨by
    rintro _ ⟨v, w, rfl, e, s, hs, h⟩
    obtain rfl := Sum.inl.inj e
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact hf s hs (h.trans h'.symm)⟩

open Classical in
noncomputable def outCopy (T : Set (J → Z)) (f : I → Z → V) (i : I) (z : Z) : V ⊕ (I × Z) :=
  if z ∈ supp T then Sum.inl (f i z) else Sum.inr (i, z)

theorem outCopy_in {i : I} {z : Z} (hz : z ∈ supp T) : outCopy T f i z = Sum.inl (f i z) := by
  simp [outCopy, hz]

theorem outCopy_out {i : I} {z : Z} (hz : z ∉ supp T) : outCopy T f i z = Sum.inr (i, z) := by
  simp [outCopy, hz]

theorem outCopy_inl {i : I} {z : Z} {v : V} (h : outCopy T f i z = Sum.inl v) :
    z ∈ supp T ∧ f i z = v := by
  by_cases hz : z ∈ supp T
  · rw [outCopy_in hz] at h; exact ⟨hz, Sum.inl.inj h⟩
  · rw [outCopy_out hz] at h; cases h

theorem outCopy_eq {i i' : I} {z z' : Z} (hi : i ≠ i') (h : outCopy T f i z = outCopy T f i' z') :
    z ∈ supp T ∧ z' ∈ supp T ∧ f i z = f i' z' := by
  by_cases hz : z ∈ supp T
  · rw [outCopy_in hz] at h
    obtain ⟨h1, h2⟩ := outCopy_inl h.symm
    exact ⟨hz, h1, h2.symm⟩
  · by_cases hz' : z' ∈ supp T
    · rw [outCopy_in hz'] at h
      exact absurd (outCopy_inl h).1 hz
    · rw [outCopy_out hz, outCopy_out hz'] at h
      exact absurd (congrArg Prod.fst (Sum.inr.inj h)) hi

theorem outCopy_cell {i : I} {c : J → Z} (hc : c ∈ T) :
    outCopy T f i ∘ c = Sum.inl ∘ (f i ∘ c) := funext fun j => outCopy_in (mem_supp hc j)

theorem out_join_up {i : I} {p q : Z} (h : Join o o' T p q) :
    Join o o' (cells T f) (f i p) (f i q) := by
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨_, mem_cells f hc i, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, mem_cells f hc i, Or.inr ⟨rfl, rfl⟩⟩

theorem join_supp {p q : Z} (h : Join o o' T p q) : p ∈ supp T ∧ q ∈ supp T := by
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨mem_supp hc _, mem_supp hc _⟩
  · exact ⟨mem_supp hc _, mem_supp hc _⟩

theorem out_big [Finite Z] {hf : ∀ s ∈ cells T f, s o ≠ s o'} (hF : FinalProperties o o' T f)
    (hT : ∀ c ∈ T, c o ≠ c o') (p : ℕ)
    (hp : ∀ c ∈ T, ∀ A : Finset Z, (A : Set Z) ⊆ range c →
      (∃ z, ∀ a ∈ A, (CellGraph o o' T).Adj z a) → A.card < p) (hne : T.Nonempty)
    (X Y : Finset (V ⊕ (I × Z))) (hX : X.card = p) (hY : Y.card = p)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, (outGraph o o' T f hf).Adj x y) :
    ∃ i, (X : Set (V ⊕ (I × Z))) ⊆ range (outCopy T f i) ∧
      (Y : Set (V ⊕ (I × Z))) ⊆ range (outCopy T f i) := by
  classical
  have hb : Bound o o' T p := by
    intro c hc a ha hac z hz
    have := hp c hc (Finset.univ.image a)
      (by intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx; exact hac k)
      ⟨z, by intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx; exact (cellGraph_adj hT).2 (hz k)⟩
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin] at this
    exact lt_irrefl _ this
  have hp0 : 0 < p := by
    obtain ⟨c, hc⟩ := hne
    exact lt_of_le_of_lt (Nat.zero_le _) (hp c hc ∅ (by simp) ⟨c o, by simp⟩)
  let eX := (Finset.equivFinOfCardEq hX).symm
  let eY := (Finset.equivFinOfCardEq hY).symm
  have hA := fun k l => hXY _ (eX k).2 _ (eY l).2
  have hx : ∀ k, ∃ v, (eX k).1 = Sum.inl v := fun k => by
    obtain ⟨v, _, h, -⟩ := hA k ⟨0, hp0⟩; exact ⟨v, h⟩
  have hy : ∀ k, ∃ v, (eY k).1 = Sum.inl v := fun k => by
    obtain ⟨_, v, -, h, -⟩ := hA ⟨0, hp0⟩ k; exact ⟨v, h⟩
  choose a ha using hx
  choose b hb' using hy
  obtain ⟨i, h1, h2⟩ := hF.big p hb a b
    (fun k l e => eX.injective (Subtype.ext (by rw [ha, ha, e])))
    (fun k l e => eY.injective (Subtype.ext (by rw [hb', hb', e])))
    (fun k l => by
      obtain ⟨v, w, e, e', h⟩ := hA k l
      rw [ha] at e; rw [hb'] at e'
      rw [Sum.inl.inj e, Sum.inl.inj e']; exact h)
  refine ⟨i, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨z, hz, e⟩ := h1 (eX.symm ⟨x, hx⟩)
    refine ⟨z, ?_⟩
    rw [outCopy_in hz, e, ← ha, eX.apply_symm_apply]
  · obtain ⟨z, hz, e⟩ := h2 (eY.symm ⟨x, hx⟩)
    refine ⟨z, ?_⟩
    rw [outCopy_in hz, e, ← hb', eY.apply_symm_apply]

end Assemble

theorem cell_of (hO : LemmaOmega) (hR : LemmaRamsey) (hL : LemmaFinal)
    {J Z : Type} [Finite J] [LinearOrder J] [Finite Z] [LinearOrder Z]
    (o o' : J) (ho : o ≠ o') (T : Set (J → Z)) (hT : T.Nonempty) (hmono : ∀ c ∈ T, StrictMono c)
    (hD : ∀ c ∈ T, ∀ c' ∈ T, c o ∈ Set.range c' → c o' ∈ Set.range c' → c = c') (R : ℕ) (hR1 : 1 ≤ R) :
    ∃ (W : Type) (_ : Finite W) (G : SimpleGraph W) (I : Type) (_ : Finite I) (f : I → Z → W),
      (∀ i, Function.Injective (f i)) ∧
      (∀ χ : G.edgeSet → Fin R, ∃ i, ∃ k, ∀ p q, (CellGraph o o' T).Adj p q →
        ∀ h : G.Adj (f i p) (f i q), χ ⟨s(f i p, f i q), h⟩ = k) ∧
      (∀ i p q, G.Adj (f i p) (f i q) ↔ (CellGraph o o' T).Adj p q) ∧
      (∀ x y, G.Adj x y → ∃ i p q, x = f i p ∧ y = f i q) ∧
      (∀ i i', i ≠ i' → ∃ c ∈ T, Set.range (f i) ∩ Set.range (f i') ⊆ Set.range (f i ∘ c)) ∧
      (∀ i i', ∀ c ∈ T, ∀ c' ∈ T,
        s(f i (c o), f i (c o')) = s(f i' (c' o), f i' (c' o')) → f i ∘ c = f i' ∘ c') ∧
      (∀ p : ℕ, (∀ c ∈ T, ∀ A : Finset Z, (A : Set Z) ⊆ Set.range c →
          (∃ z, ∀ a ∈ A, (CellGraph o o' T).Adj z a) → A.card < p) →
        ∀ X Y : Finset W, X.card = p → Y.card = p → (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
          ∃ i, (X : Set W) ⊆ Set.range (f i) ∧ (Y : Set W) ⊆ Set.range (f i)) := by
  classical
  obtain ⟨Λ, M, m, _, _, hV⟩ := vert_exists hO hR o o' T hT hmono hD R hR1
  obtain ⟨Q, hA, hF⟩ := hL J Z Λ M o o' ho T hT R hR1 m hV
  have := Q.finV
  have := Q.finI
  have hc : ∀ c ∈ T, c o ≠ c o' := fun c hc e => ho ((hmono c hc).injective e)
  have hinj := fun i => Q.f_injOn hV.inj i
  have hs : ∀ s ∈ cells T Q.f, s o ≠ s o' := by
    rintro _ ⟨i, c, hc', rfl⟩ e
    exact hc c hc' (hinj i (mem_supp hc' _) (mem_supp hc' _) e)
  have hadj : ∀ i p q, (outGraph o o' T Q.f hs).Adj (outCopy T Q.f i p) (outCopy T Q.f i q) ↔
      (CellGraph o o' T).Adj p q := by
    intro i p q
    rw [cellGraph_adj hc]
    constructor
    · rintro ⟨v, w, e, e', h⟩
      obtain ⟨hp, rfl⟩ := outCopy_inl e
      obtain ⟨hq, rfl⟩ := outCopy_inl e'
      exact hF.copy i p hp q hq h
    · intro h
      obtain ⟨hp, hq⟩ := join_supp h
      exact ⟨_, _, outCopy_in hp, outCopy_in hq, out_join_up h⟩
  refine ⟨Q.V ⊕ (Q.I × Z), inferInstance, outGraph o o' T Q.f hs, Q.I, inferInstance, outCopy T Q.f,
    ?_, ?_, hadj, ?_, ?_, ?_, ?_⟩
  · intro i p q e
    by_cases hp : p ∈ supp T
    · rw [outCopy_in hp] at e
      obtain ⟨hq, e⟩ := outCopy_inl e.symm
      exact hinj i hp hq e.symm
    · by_cases hq : q ∈ supp T
      · rw [outCopy_in hq] at e
        exact absurd (outCopy_inl e).1 hp
      · rw [outCopy_out hp, outCopy_out hq] at e
        exact congrArg Prod.snd (Sum.inr.inj e)
  · intro χ
    obtain ⟨i, k, hk⟩ := hA (fun t =>
      if h : (outGraph o o' T Q.f hs).Adj (Sum.inl (t o)) (Sum.inl (t o')) then
        χ ⟨s(Sum.inl (t o), Sum.inl (t o')), h⟩ else ⟨0, hR1⟩)
    refine ⟨i, k, fun p q hpq h => ?_⟩
    obtain ⟨c, hc', h'⟩ := (cellGraph_adj hc).1 hpq
    have hk' := hk c hc'
    have ha : (outGraph o o' T Q.f hs).Adj (Sum.inl ((Q.f i ∘ c) o)) (Sum.inl ((Q.f i ∘ c) o')) :=
      ⟨_, _, rfl, rfl, _, mem_cells Q.f hc' i, Or.inl ⟨rfl, rfl⟩⟩
    simp only [dite_eq_left ha] at hk'
    rw [← hk']
    refine congrArg χ (Subtype.ext ?_)
    show s(outCopy T Q.f i p, outCopy T Q.f i q) = s(Sum.inl (Q.f i (c o)), Sum.inl (Q.f i (c o')))
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [outCopy_in (mem_supp hc' _), outCopy_in (mem_supp hc' _)]
    · rw [outCopy_in (mem_supp hc' _), outCopy_in (mem_supp hc' _), Sym2.eq_swap]
  · rintro _ _ ⟨v, w, rfl, rfl, _, ⟨i, c, hc', rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, c o, c o', (outCopy_in (mem_supp hc' _)).symm, (outCopy_in (mem_supp hc' _)).symm⟩
    · exact ⟨i, c o', c o, (outCopy_in (mem_supp hc' _)).symm, (outCopy_in (mem_supp hc' _)).symm⟩
  · intro i i' hi
    obtain ⟨c, hc', H⟩ := hF.clean i i' hi
    refine ⟨c, hc', ?_⟩
    rintro _ ⟨⟨z, rfl⟩, z', e⟩
    obtain ⟨h1, h2, h3⟩ := outCopy_eq hi e.symm
    obtain ⟨j, rfl⟩ := H z h1 z' h2 h3
    exact ⟨j, rfl⟩
  · intro i i' c hc₁ c' hc₂ e
    rw [outCopy_in (mem_supp hc₁ _), outCopy_in (mem_supp hc₁ _), outCopy_in (mem_supp hc₂ _),
      outCopy_in (mem_supp hc₂ _), Sym2.eq_iff] at e
    rw [outCopy_cell hc₁, outCopy_cell hc₂]
    rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [hF.ends _ (mem_cells Q.f hc₁ i) _ (mem_cells Q.f hc₂ i') (Sum.inl.inj e) (Sum.inl.inj e')]
    · exact (hF.flip _ (mem_cells Q.f hc₁ i) _ (mem_cells Q.f hc₂ i') (Sum.inl.inj e)
        (Sum.inl.inj e')).elim
  · intro p hp X Y hX hY hXY
    exact out_big hF hc p hp hT X Y hX hY hXY

end Pasting

section Statement

open SimpleGraph

theorem cell_theorem {J Z : Type} [Finite J] [LinearOrder J] [Finite Z] [LinearOrder Z]
    (o o' : J) (ho : o ≠ o') (T : Set (J → Z)) (hT : T.Nonempty) (hmono : ∀ c ∈ T, StrictMono c)
    (hD : ∀ c ∈ T, ∀ c' ∈ T, c o ∈ Set.range c' → c o' ∈ Set.range c' → c = c') (R : ℕ) (hR : 1 ≤ R) :
    ∃ (W : Type) (_ : Finite W) (G : SimpleGraph W) (I : Type) (_ : Finite I) (f : I → Z → W),
      (∀ i, Function.Injective (f i)) ∧
      (∀ χ : G.edgeSet → Fin R, ∃ i, ∃ k, ∀ p q, (CellGraph o o' T).Adj p q →
        ∀ h : G.Adj (f i p) (f i q), χ ⟨s(f i p, f i q), h⟩ = k) ∧
      (∀ i p q, G.Adj (f i p) (f i q) ↔ (CellGraph o o' T).Adj p q) ∧
      (∀ x y, G.Adj x y → ∃ i p q, x = f i p ∧ y = f i q) ∧
      (∀ i i', i ≠ i' → ∃ c ∈ T, Set.range (f i) ∩ Set.range (f i') ⊆ Set.range (f i ∘ c)) ∧
      (∀ i i', ∀ c ∈ T, ∀ c' ∈ T,
        s(f i (c o), f i (c o')) = s(f i' (c' o), f i' (c' o')) → f i ∘ c = f i' ∘ c') ∧
      (∀ p : ℕ, (∀ c ∈ T, ∀ A : Finset Z, (A : Set Z) ⊆ Set.range c →
          (∃ z, ∀ a ∈ A, (CellGraph o o' T).Adj z a) → A.card < p) →
        ∀ X Y : Finset W, X.card = p → Y.card = p → (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
          ∃ i, (X : Set W) ⊆ Set.range (f i) ∧ (Y : Set W) ⊆ Set.range (f i)) :=
  cell_of (lemma_omega lemma_cpl) lemma_ramsey
    (lemma_final (paste_c (lemma_cleaning lemma_xi (paste_x lemma_xi))))
    o o' ho T hT hmono hD R hR

end Statement

section Colours

open Function Set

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

end Colours

end Erdos596.VertexForests.Cell

namespace Erdos596.VertexForests.Tool

open SimpleGraph

universe u

section Host

theorem solid_conn {V : Type} {F : SimpleGraph V} (hF : Solid F) : F.Preconnected := by
  obtain ⟨-, hcov, hch⟩ := hF
  have loc : ∀ P, Biclique F P → ∀ x y, (x ∈ P.1 ∨ x ∈ P.2) → (y ∈ P.1 ∨ y ∈ P.2) →
      F.Reachable x y := by
    rintro P ⟨c1, c2, hP⟩
    obtain ⟨p, hp⟩ : P.1.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q, hq⟩ : P.2.Nonempty := Finset.card_pos.1 (by omega)
    have key : ∀ x, (x ∈ P.1 ∨ x ∈ P.2) → F.Reachable p x := by
      rintro x (hx | hx)
      · exact (hP p hp q hq).reachable.trans (hP x hx q hq).symm.reachable
      · exact (hP p hp x hx).reachable
    exact fun x y hx hy => (key x hx).symm.trans (key y hy)
  intro x y
  obtain ⟨P, hP, hx⟩ := hcov x
  obtain ⟨Q, hQ, hy⟩ := hcov y
  have h := hch P Q hP hQ
  have h1 : Biclique F Q ∧ ∀ z, (z ∈ Q.1 ∨ z ∈ Q.2) → F.Reachable x z := by
    clear hQ hy
    induction h with
    | refl => exact ⟨hP, fun z hz => loc P hP x z hx hz⟩
    | tail _ h ih =>
      obtain ⟨h2, e, -, -, ⟨a, ha, b, hb, rfl⟩, -, ⟨a', ha', b', hb', h3⟩, -⟩ := h
      refine ⟨h2, fun z hz => (ih.2 a (Or.inl ha)).trans (loc _ h2 a z ?_ hz)⟩
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl ha'
      · exact Or.inr hb'
  exact h1.2 y hy

theorem iso_of_inj {V : Type} [Finite V] {F : SimpleGraph V} (h : F →g F)
    (hi : Function.Injective h) : ∃ α : F ≃g F, ∀ v, α v = h v := by
  classical
  have hb : Function.Bijective h := Finite.injective_iff_bijective.1 hi
  refine ⟨⟨Equiv.ofBijective h hb, fun {a b} => ⟨fun hab => ?_, fun hab => h.map_adj hab⟩⟩,
    fun v => rfl⟩
  have h2 : Function.Surjective h.mapEdgeSet :=
    Finite.surjective_of_injective (Hom.mapEdgeSet.injective h hi)
  obtain ⟨⟨e, he⟩, h3⟩ := h2 ⟨s(h a, h b), hab⟩
  have h4 : Sym2.map h e = Sym2.map h s(a, b) := congrArg Subtype.val h3
  rw [Sym2.map.injective hi h4] at he
  exact he

section Dress

variable {V : Type} (F : SimpleGraph V) (C : F.Coloring Bool) (e : Bool → V)

open Classical in
noncomputable def wing (t : Bool) (x : V) : V ⊕ Bool :=
  if F.Adj x (e t) then Sum.inr t else Sum.inl (e t)

noncomputable def dressed (x y : V) : Fin 4 → V ⊕ Bool :=
  ![Sum.inl x, wing F e false x, Sum.inl y, wing F e true x]

def dressing : Set (Fin 4 → V ⊕ Bool) :=
  {c | ∃ x y, C x ≠ C (e false) ∧ F.Adj x y ∧ c = dressed F e x y}

open Classical in
noncomputable def height : V ⊕ Bool → ℕ
  | Sum.inl v => if C v ≠ C (e false) then 0 else if v = e false then 2 else if v = e true then 4 else 3
  | Sum.inr t => bif t then 5 else 1

variable {F C e}

theorem wing_adj {t : Bool} {x : V} (h : F.Adj x (e t)) : wing F e t x = Sum.inr t := ite_eq_left h

theorem wing_not {t : Bool} {x : V} (h : ¬ F.Adj x (e t)) : wing F e t x = Sum.inl (e t) :=
  ite_eq_right h

theorem across {s : Bool} {x y : V} (h : F.Adj x y) : C x ≠ s ↔ C y = s := by
  have h1 := C.valid h
  revert h1
  cases C x <;> cases C y <;> cases s <;> decide

theorem dress_order [Finite V] (he : e false ≠ e true) (hC : C (e false) = C (e true)) :
    ∃ _ : LinearOrder (V ⊕ Bool), ∀ c ∈ dressing F C e, StrictMono c := by
  let κ : V ⊕ Bool → ℕ ×ₗ Fin (Nat.card (V ⊕ Bool)) := fun z => toLex (height F C e z, Finite.equivFin _ z)
  have hκ : Function.Injective κ := fun z z' h =>
    (Finite.equivFin _).injective (congrArg (fun t => (ofLex t).2) h)
  let o : LinearOrder (V ⊕ Bool) := LinearOrder.lift' κ hκ
  refine ⟨o, ?_⟩
  have key : ∀ z z', height F C e z < height F C e z' → κ z < κ z' := fun z z' h =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  rintro _ ⟨x, y, hx, hxy, rfl⟩
  have hy := (across (C := C) hxy).1 hx
  have h0 : height F C e (Sum.inl x) = 0 := ite_eq_left hx
  have h1 : height F C e (wing F e false x) = 1 ∨
      height F C e (wing F e false x) = 2 ∧ y ≠ e false := by
    by_cases h : F.Adj x (e false)
    · rw [wing_adj h]
      exact Or.inl rfl
    · rw [wing_not h]
      refine Or.inr ⟨by simp [height], fun h2 => h (h2 ▸ hxy)⟩
  have h3 : height F C e (wing F e true x) = 5 ∨
      height F C e (wing F e true x) = 4 ∧ y ≠ e true := by
    by_cases h : F.Adj x (e true)
    · rw [wing_adj h]
      exact Or.inl rfl
    · rw [wing_not h]
      refine Or.inr ⟨by simp [height, hC.symm, he.symm], fun h2 => h (h2 ▸ hxy)⟩
  have h2 : 2 ≤ height F C e (Sum.inl y) ∧ height F C e (Sum.inl y) ≤ 4 ∧
      (y ≠ e false → 3 ≤ height F C e (Sum.inl y)) ∧
      (y ≠ e true → height F C e (Sum.inl y) ≤ 3) := by
    simp only [height, hy, ne_eq, not_true_eq_false, ite_false]
    split_ifs <;> simp_all
  refine Fin.strictMono_iff_lt_succ.2 fun i => key _ _ ?_
  fin_cases i
  · change height F C e (Sum.inl x) < height F C e (wing F e false x)
    omega
  · change height F C e (wing F e false x) < height F C e (Sum.inl y)
    rcases h1 with h1 | ⟨h1, h4⟩
    · omega
    · have := h2.2.2.1 h4
      omega
  · change height F C e (Sum.inl y) < height F C e (wing F e true x)
    rcases h3 with h3 | ⟨h3, h4⟩
    · omega
    · have := h2.2.2.2 h4
      omega

theorem mem_dressed {x y : V} {z : V ⊕ Bool} (h : z ∈ Set.range (dressed F e x y)) :
    z = Sum.inl x ∨ z = wing F e false x ∨ z = Sum.inl y ∨ z = wing F e true x := by
  obtain ⟨i, rfl⟩ := h
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem wing_eq {t : Bool} {x a : V} (h : Sum.inl a = wing F e t x) : a = e t ∧ ¬ F.Adj x (e t) := by
  by_cases h1 : F.Adj x (e t)
  · rw [wing_adj h1] at h
    exact absurd h (by simp)
  · rw [wing_not h1] at h
    exact ⟨Sum.inl.inj h, h1⟩

theorem dress_single (hC : C (e false) = C (e true)) : ∀ c ∈ dressing F C e, ∀ c' ∈ dressing F C e,
    c 0 ∈ Set.range c' → c 2 ∈ Set.range c' → c = c' := by
  rintro _ ⟨x, y, hx, hxy, rfl⟩ _ ⟨x', y', hx', hxy', rfl⟩ h0 h2
  have hy := (across (C := C) hxy).1 hx
  have hy' := (across (C := C) hxy').1 hx'
  have h3 : x = x' := by
    rcases mem_dressed h0 with h | h | h | h
    · exact Sum.inl.inj h
    · exact absurd (congrArg C (wing_eq h).1) hx
    · exact absurd ((congrArg C (Sum.inl.inj h)).trans hy') hx
    · exact absurd ((congrArg C (wing_eq h).1).trans hC.symm) hx
  subst h3
  have h4 : y = y' := by
    rcases mem_dressed h2 with h | h | h | h
    · exact absurd ((congrArg C (Sum.inl.inj h)).symm.trans hy) hx
    · obtain ⟨rfl, h1⟩ := wing_eq h
      exact absurd hxy h1
    · exact Sum.inl.inj h
    · obtain ⟨rfl, h1⟩ := wing_eq h
      exact absurd hxy h1
  rw [h4]

theorem dress_adj {p q : V ⊕ Bool} : (Cell.CellGraph 0 2 (dressing F C e)).Adj p q ↔
    ∃ a b, F.Adj a b ∧ p = Sum.inl a ∧ q = Sum.inl b := by
  unfold Cell.CellGraph
  rw [fromRel_adj]
  constructor
  · rintro ⟨-, ⟨_, ⟨x, y, -, h, rfl⟩, rfl, rfl⟩ | ⟨_, ⟨x, y, -, h, rfl⟩, rfl, rfl⟩⟩
    · exact ⟨x, y, h, rfl, rfl⟩
    · exact ⟨y, x, h.symm, rfl, rfl⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    refine ⟨fun h1 => h.ne (Sum.inl.inj h1), ?_⟩
    by_cases h1 : C a = C (e false)
    · exact Or.inr ⟨_, ⟨b, a, (across (C := C) h.symm).2 h1, h.symm, rfl⟩, rfl, rfl⟩
    · exact Or.inl ⟨_, ⟨a, b, h1, h, rfl⟩, rfl, rfl⟩

theorem dress_small : ∀ c ∈ dressing F C e, ∀ A : Finset (V ⊕ Bool), (A : Set (V ⊕ Bool)) ⊆ Set.range c →
    (∃ z, ∀ a ∈ A, (Cell.CellGraph 0 2 (dressing F C e)).Adj z a) → A.card < 4 := by
  classical
  rintro _ ⟨x, y, hx, hxy, rfl⟩ A hA ⟨z, hz⟩
  by_contra! h
  have h1 : A ⊆ Finset.univ.image (dressed F e x y) := fun a ha => by
    obtain ⟨i, hi⟩ := hA (Finset.mem_coe.2 ha)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have h2 : A = Finset.univ.image (dressed F e x y) := Finset.eq_of_subset_of_card_le h1
    (Finset.card_image_le.trans (by simpa using h))
  obtain ⟨a, b, h3, rfl, h4⟩ := dress_adj.1 (hz (Sum.inl x)
    (by rw [h2]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩))
  obtain ⟨a', b', h5, h6, h7⟩ := dress_adj.1 (hz (Sum.inl y)
    (by rw [h2]; exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, rfl⟩))
  obtain rfl := Sum.inl.inj h4
  obtain rfl := Sum.inl.inj h6
  obtain rfl := Sum.inl.inj h7
  have k1 := C.valid h3
  have k2 := C.valid h5
  have k3 := C.valid hxy
  revert k1 k2 k3
  cases C a <;> cases C x <;> cases C y <;> decide

end Dress

section Split

variable {V W : Type} (F : SimpleGraph V) (C : F.Coloring Bool) (e : Bool → V)

abbrev Split (W : Type) : Type := (W × (Bool → W)) ⊕ W

open Classical in
noncomputable def raised (f : V ⊕ Bool → W) (v : V) : Split W :=
  if C v = C (e false) then Sum.inr (f (Sum.inl v))
    else Sum.inl (f (Sum.inl v), fun t => f (wing F e t v))

def shadow : Split W → W := Sum.elim (fun p => p.1) id

variable {F C e}

theorem raised_low {f : V ⊕ Bool → W} {v : V} (h : C v ≠ C (e false)) :
    raised F C e f v = Sum.inl (f (Sum.inl v), fun t => f (wing F e t v)) := ite_eq_right h

theorem raised_high {f : V ⊕ Bool → W} {v : V} (h : C v = C (e false)) :
    raised F C e f v = Sum.inr (f (Sum.inl v)) := ite_eq_left h

theorem shadow_raised (f : V ⊕ Bool → W) (v : V) :
    shadow (raised F C e f v) = f (Sum.inl v) := by
  by_cases h : C v = C (e false)
  · rw [raised_high h]
    rfl
  · rw [raised_low h]
    rfl

end Split

theorem host {V : Type} [Finite V] {F : SimpleGraph V} (C : F.Coloring Bool) (hF : Solid F)
    (e : Bool → V) (he : e false ≠ e true) (hC : C (e false) = C (e true)) (R : ℕ) (hR : 1 ≤ R) :
    ∃ (X : Type) (_ : Finite X) (H : SimpleGraph X) (side : X → Bool) (N : Bool → X → X),
      Arrows H F R ∧ ∀ ψ : SimpleGraph.Copy F H, ∃ α : F ≃g F, (∀ v, side (ψ v) = C (α v)) ∧
        ∀ v t, C (α v) ≠ C (e false) → ¬ F.Adj (α v) (e t) → ψ (α.symm (e t)) = N t (ψ v) := by
  classical
  obtain ⟨⟨v₀⟩, hcov, hch⟩ := id hF
  have hnb : ∀ v, ∃ w, F.Adj v w := by
    intro v
    obtain ⟨P, ⟨c1, c2, hP⟩, h | h⟩ := hcov v
    · obtain ⟨x, hx⟩ : P.2.Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨x, hP v h x hx⟩
    · obtain ⟨x, hx⟩ : P.1.Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨x, (hP x hx v h).symm⟩
  have hT : (dressing F C e).Nonempty := by
    obtain ⟨w, hw⟩ := hnb (e false)
    exact ⟨_, w, _, (across (C := C) hw.symm).2 rfl, hw.symm, rfl⟩
  obtain ⟨oZ, hmono⟩ := dress_order (F := F) (C := C) he hC
  obtain ⟨W, hW, G, I, hI, f, a0, a1, a2, -, a3, a4, a5⟩ :=
    Cell.cell_theorem 0 2 (by decide) (dressing F C e) hT hmono (dress_single hC) R hR
  have a5' := a5 4 dress_small
  clear a5
  have hf : ∀ {i a b}, F.Adj a b → G.Adj (f i (Sum.inl a)) (f i (Sum.inl b)) :=
    fun {i a b} h => (a2 i _ _).2 (dress_adj.2 ⟨a, b, h, rfl, rfl⟩)
  let H : SimpleGraph (Split W) :=
    { Adj := fun p q => ∃ i a b, F.Adj a b ∧ p = raised F C e (f i) a ∧ q = raised F C e (f i) b
      symm := ⟨fun p q ⟨i, a, b, h1, h2, h3⟩ => ⟨i, b, a, h1.symm, h3, h2⟩⟩
      loopless := ⟨by
        rintro p ⟨i, a, b, h1, h2, h3⟩
        have h4 := congrArg shadow (h2.symm.trans h3)
        rw [shadow_raised, shadow_raised] at h4
        exact h1.ne (Sum.inl.inj (a0 i h4))⟩ }
  have down : ∀ {p q}, H.Adj p q → G.Adj (shadow p) (shadow q) := by
    rintro p q ⟨i, a, b, h, rfl, rfl⟩
    rw [shadow_raised, shadow_raised]
    exact hf h
  have base : ∀ i i' a b a' b', C a ≠ C (e false) → C a' ≠ C (e false) → F.Adj a b → F.Adj a' b' →
      s(f i (Sum.inl a), f i (Sum.inl b)) = s(f i' (Sum.inl a'), f i' (Sum.inl b')) →
      raised F C e (f i) a = raised F C e (f i') a' ∧
        raised F C e (f i) b = raised F C e (f i') b' := by
    intro i i' a b a' b' ha ha' h h' hs
    have h1 := a4 i i' (dressed F e a b) ⟨a, b, ha, h, rfl⟩ (dressed F e a' b') ⟨a', b', ha', h', rfl⟩ hs
    rw [raised_low ha, raised_low ha', raised_high ((across (C := C) h).1 ha),
      raised_high ((across (C := C) h').1 ha')]
    refine ⟨congrArg Sum.inl (Prod.ext (congrFun h1 0) (funext fun t => ?_)),
      congrArg Sum.inr (congrFun h1 2)⟩
    cases t
    · exact congrFun h1 1
    · exact congrFun h1 3
  have orient : ∀ {p q}, H.Adj p q → ∃ i a b, C a ≠ C (e false) ∧ F.Adj a b ∧
      (p = raised F C e (f i) a ∧ q = raised F C e (f i) b ∨
        q = raised F C e (f i) a ∧ p = raised F C e (f i) b) := by
    rintro p q ⟨i, a, b, h, h1, h2⟩
    by_cases h3 : C a = C (e false)
    · exact ⟨i, b, a, (across (C := C) h.symm).2 h3, h.symm, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨i, a, b, h3, h, Or.inl ⟨h1, h2⟩⟩
  have uniq : ∀ {p q p' q'}, H.Adj p q → H.Adj p' q' → shadow p = shadow p' →
      shadow q = shadow q' → p = p' ∧ q = q' := by
    intro p q p' q' h h' h1 h2
    have h3 := down h
    obtain ⟨i, a, b, ha, hab, h4⟩ := orient h
    obtain ⟨i', a', b', ha', hab', h5⟩ := orient h'
    have h6 := base i i' a b a' b' ha ha' hab hab'
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [shadow_raised] at h1 h2 h3
    · exact h6 (by rw [h1, h2])
    · obtain ⟨h7, -⟩ := h6 (by rw [h1, h2, Sym2.eq_swap])
      have h8 := congrArg shadow h7
      rw [shadow_raised, shadow_raised, ← h2] at h8
      exact absurd h8 h3.ne
    · obtain ⟨h7, -⟩ := h6 (by rw [h1, h2, Sym2.eq_swap])
      have h8 := congrArg shadow h7
      rw [shadow_raised, shadow_raised, ← h1] at h8
      exact absurd h8 h3.ne'
    · exact (h6 (by rw [h1, h2])).symm
  refine ⟨Split W, inferInstance, H, Sum.elim (fun _ => !C (e false)) (fun _ => C (e false)),
    fun t => Sum.elim (fun p => Sum.inr (p.2 t)) Sum.inr, fun χ => ?_, fun ψ => ?_⟩
  · obtain ⟨χ', hχ'⟩ : ∃ χ' : G.edgeSet → Fin R, ∀ p q, ∀ h : H.Adj p q,
        χ' ⟨s(shadow p, shadow q), down h⟩ = χ ⟨s(p, q), h⟩ := by
      refine ⟨fun g => if h : ∃ g' : H.edgeSet, Sym2.map shadow g'.1 = g.1 then χ h.choose
        else ⟨0, hR⟩, fun p q h => ?_⟩
      have h1 : ∃ g' : H.edgeSet, Sym2.map shadow g'.1 = s(shadow p, shadow q) := ⟨⟨s(p, q), h⟩, rfl⟩
      refine (dite_eq_left h1).trans (congrArg χ (Subtype.ext ?_))
      have h2 := h1.choose_spec
      revert h2
      generalize h1.choose = g
      obtain ⟨g, hg⟩ := g
      induction g using Sym2.ind with
      | _ p' q' =>
        intro h2
        rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · obtain ⟨rfl, rfl⟩ := uniq hg h h3 h4
          rfl
        · obtain ⟨rfl, rfl⟩ := uniq hg (H.symm.symm _ _ h) h3 h4
          exact Sym2.eq_swap
    obtain ⟨i, k, hk⟩ := a1 χ'
    refine ⟨⟨⟨raised F C e (f i), fun {a b} h => ⟨i, a, b, h, rfl, rfl⟩⟩, fun a b h => ?_⟩, k,
      fun a b h => ?_⟩
    · have h1 := congrArg shadow h
      change shadow (raised F C e (f i) a) = shadow (raised F C e (f i) b) at h1
      rw [shadow_raised, shadow_raised] at h1
      exact Sum.inl.inj (a0 i h1)
    · have h1 : H.Adj (raised F C e (f i) a) (raised F C e (f i) b) := ⟨i, a, b, h, rfl, rfl⟩
      refine (hχ' _ _ h1).symm.trans ((congrArg χ' (Subtype.ext ?_)).trans
        (hk (Sum.inl a) (Sum.inl b) (dress_adj.2 ⟨a, b, h, rfl, rfl⟩) (hf h)))
      change s(shadow (raised F C e (f i) a), shadow (raised F C e (f i) b)) = _
      rw [shadow_raised, shadow_raised]
  · obtain ⟨φ, hφ⟩ : ∃ φ : V → W, ∀ v, φ v = shadow (ψ v) := ⟨_, fun _ => rfl⟩
    have adj : ∀ {a b}, F.Adj a b → G.Adj (φ a) (φ b) := fun {a b} h => by
      rw [hφ, hφ]
      exact down (ψ.toHom.map_adj h)
    have flat : ∀ {a a' b}, F.Adj a b → F.Adj a' b → φ a = φ a' → a = a' := fun {a a' b} h h' h1 => by
      rw [hφ, hφ] at h1
      exact ψ.injective (uniq (ψ.toHom.map_adj h) (ψ.toHom.map_adj h') h1 rfl).1
    have twin : ∀ {a b a' b'}, F.Adj a b → F.Adj a' b' → s(φ a, φ b) = s(φ a', φ b') →
        s(a, b) = s(a', b') := fun {a b a' b'} h h' h1 => by
      rw [hφ, hφ, hφ, hφ] at h1
      rcases Sym2.eq_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · obtain ⟨h5, h6⟩ := uniq (ψ.toHom.map_adj h) (ψ.toHom.map_adj h') h3 h4
        rw [ψ.injective h5, ψ.injective h6]
      · obtain ⟨h5, h6⟩ := uniq (ψ.toHom.map_adj h) (ψ.toHom.map_adj h'.symm) h3 h4
        rw [ψ.injective h5, ψ.injective h6, Sym2.eq_swap]
    have loc : ∀ P, Biclique F P → ∃ i, ∀ x, x ∈ P.1 ∨ x ∈ P.2 → φ x ∈ Set.range (f i) := by
      rintro P ⟨c1, c2, hP⟩
      obtain ⟨x₀, hx₀⟩ : P.1.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨y₀, hy₀⟩ : P.2.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨i, h1, h2⟩ := a5' (P.1.image φ) (P.2.image φ)
        (by rw [Finset.card_image_of_injOn (fun x hx x' hx' h =>
          flat (hP x (Finset.mem_coe.1 hx) y₀ hy₀) (hP x' (Finset.mem_coe.1 hx') y₀ hy₀) h), c1])
        (by rw [Finset.card_image_of_injOn (fun y hy y' hy' h =>
          flat (hP x₀ hx₀ y (Finset.mem_coe.1 hy)).symm (hP x₀ hx₀ y' (Finset.mem_coe.1 hy')).symm h),
          c2])
        (fun x hx y hy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
          exact adj (hP a ha b hb))
      refine ⟨i, fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact h1 (Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx))
      · exact h2 (Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx))
    have one : ∀ i i', i ≠ i' → ∃ g, ∀ p q, G.Adj p q → p ∈ Set.range (f i) → p ∈ Set.range (f i') →
        q ∈ Set.range (f i) → q ∈ Set.range (f i') → s(p, q) = g := by
      intro i i' h
      obtain ⟨c, hc, h1⟩ := a3 i i' h
      refine ⟨s(f i (c 0), f i (c 2)), fun p q hpq hp hp' hq hq' => ?_⟩
      obtain ⟨j, rfl⟩ := h1 ⟨hp, hp'⟩
      obtain ⟨j', rfl⟩ := h1 ⟨hq, hq'⟩
      have h2 := (a2 i _ _).1 hpq
      unfold Cell.CellGraph at h2
      rcases ((fromRel_adj _ _ _).1 h2).2 with ⟨c', hc', h3, h4⟩ | ⟨c', hc', h3, h4⟩
      · have h5 := dress_single hC c' hc' c hc ⟨j, h3⟩ ⟨j', h4⟩
        rw [h5] at h3 h4
        exact congrArg₂ (fun x y => s(f i x, f i y)) h3 h4
      · have h5 := dress_single hC c' hc' c hc ⟨j', h3⟩ ⟨j, h4⟩
        rw [h5] at h3 h4
        exact (congrArg₂ (fun x y => s(f i x, f i y)) h4 h3).trans Sym2.eq_swap
    have step : ∀ P Q i, Biclique F P → Biclique F Q →
        (∀ x, x ∈ P.1 ∨ x ∈ P.2 → φ x ∈ Set.range (f i)) →
        (∃ g g', g ≠ g' ∧ Crosses P g ∧ Crosses P g' ∧ Crosses Q g ∧ Crosses Q g') →
          ∀ x, x ∈ Q.1 ∨ x ∈ Q.2 → φ x ∈ Set.range (f i) := by
      rintro P Q i hP hQ h ⟨g, g', hne, h1, h2, h3, h4⟩
      obtain ⟨i', h'⟩ := loc Q hQ
      by_cases hi : i = i'
      · rw [hi]
        exact h'
      · exfalso
        obtain ⟨g₀, hg₀⟩ := one i i' hi
        have key : ∀ g, Crosses P g → Crosses Q g → ∃ a b, F.Adj a b ∧ g = s(a, b) ∧
            s(φ a, φ b) = g₀ := by
          rintro _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', h5⟩
          refine ⟨a, b, hP.2.2 a ha b hb, rfl, ?_⟩
          have h6 : φ a ∈ Set.range (f i') ∧ φ b ∈ Set.range (f i') := by
            rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨h' _ (Or.inl ha'), h' _ (Or.inr hb')⟩
            · exact ⟨h' _ (Or.inr hb'), h' _ (Or.inl ha')⟩
          exact hg₀ _ _ (adj (hP.2.2 a ha b hb)) (h a (Or.inl ha)) h6.1 (h b (Or.inr hb)) h6.2
        obtain ⟨a, b, hab, rfl, h5⟩ := key g h1 h3
        obtain ⟨a', b', hab', rfl, h6⟩ := key g' h2 h4
        exact hne (twin hab hab' (h5.trans h6.symm))
    obtain ⟨i, whole⟩ : ∃ i, ∀ x, φ x ∈ Set.range (f i) := by
      obtain ⟨P₀, hP₀, -⟩ := hcov v₀
      obtain ⟨i, hi⟩ := loc P₀ hP₀
      refine ⟨i, fun x => ?_⟩
      obtain ⟨Q, hQ, hxQ⟩ := hcov x
      have h := hch P₀ Q hP₀ hQ
      have h1 : Biclique F Q ∧ ∀ x, x ∈ Q.1 ∨ x ∈ Q.2 → φ x ∈ Set.range (f i) := by
        clear hxQ hQ
        induction h with
        | refl => exact ⟨hP₀, hi⟩
        | tail _ h ih => exact ⟨h.1, step _ _ i ih.1 h.1 ih.2 h.2⟩
      exact h1.2 x hxQ
    have pull : ∀ v, ∃ a, φ v = f i (Sum.inl a) := by
      intro v
      obtain ⟨w, hw⟩ := hnb v
      obtain ⟨p, hp⟩ := whole v
      obtain ⟨q, hq⟩ := whole w
      have h1 := adj hw
      rw [← hp, ← hq, a2] at h1
      obtain ⟨a, b, -, rfl, -⟩ := dress_adj.1 h1
      exact ⟨a, hp.symm⟩
    choose β hβ using pull
    have hom : ∀ {a b}, F.Adj a b → F.Adj (β a) (β b) := by
      intro a b h
      have h1 := adj h
      rw [hβ, hβ, a2] at h1
      obtain ⟨a', b', h2, h3, h4⟩ := dress_adj.1 h1
      rw [Sum.inl.inj h3, Sum.inl.inj h4]
      exact h2
    have lifted : ∀ v, ψ v = raised F C e (f i) (β v) := by
      intro v
      obtain ⟨w, hw⟩ := hnb v
      refine (uniq (ψ.toHom.map_adj hw) (⟨i, β v, β w, hom hw, rfl, rfl⟩ :
        H.Adj (raised F C e (f i) (β v)) (raised F C e (f i) (β w))) ?_ ?_).1
      · rw [shadow_raised, ← hβ, hφ]
        rfl
      · rw [shadow_raised, ← hβ, hφ]
        rfl
    obtain ⟨α, hα⟩ := iso_of_inj ⟨β, hom⟩ (fun a b h => ψ.injective (by
      change ψ a = ψ b
      rw [lifted, lifted]
      exact congrArg _ h))
    have hα' : ∀ v, ψ v = raised F C e (f i) (α v) := fun v => by
      rw [lifted, hα]
      rfl
    refine ⟨α, fun v => ?_, fun v t h1 h2 => ?_⟩
    · rw [hα']
      by_cases h : C (α v) = C (e false)
      · rw [raised_high h, h]
        rfl
      · rw [raised_low h]
        change (!C (e false)) = C (α v)
        revert h
        cases C (e false) <;> cases C (α v) <;> decide
    · have h3 : C (e t) = C (e false) := by
        cases t
        · rfl
        · exact hC.symm
      rw [hα', hα', RelIso.apply_symm_apply, raised_low h1, raised_high h3]
      change _ = Sum.inr (f i (wing F e t (α v)))
      rw [wing_not h2]

end Host

theorem star {V : Type} [Finite V] {F : SimpleGraph V} (C : F.Coloring Bool) (n : ℕ)
    (g h : Fin (n + 1) → V) (h0 : g 0 = h 0) :
    ∃ (U : Type) (_ : Finite U) (T : SimpleGraph U) (S : VertexForest T F (n + 1)),
      T.IsBipartite ∧ ∀ j, S.copy j (g j) = S.copy 0 (h j) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → V → Fin (n + 1) × V,
      ∀ j v, m j v = if v = g j then (0, h j) else (j, v) := ⟨_, fun _ _ => rfl⟩
  have hinj : ∀ j, Function.Injective (m j) := by
    intro j a b hab
    rw [hm, hm] at hab
    split_ifs at hab with h1 h2 h2
    · rw [h1, h2]
    · obtain ⟨rfl, h3⟩ := Prod.mk.inj hab
      exact absurd (h3.symm.trans h0.symm) h2
    · obtain ⟨rfl, h3⟩ := Prod.mk.inj hab
      exact absurd (h3.trans h0.symm) h1
    · exact (Prod.mk.inj hab).2
  have hzero : ∀ v, m 0 v = (0, v) := by
    intro v
    rw [hm]
    split_ifs with h1
    · rw [h1, h0]
    · rfl
  have hglue : ∀ i j a b, i < j → m j a = m i b → a = g j := by
    intro i j a b hij hab
    by_contra h1
    rw [hm, hm, ite_eq_right h1] at hab
    split_ifs at hab with h2
    · exact absurd (Prod.mk.inj hab).1 ((Fin.zero_le i).trans_lt hij).ne'
    · exact hij.ne' (Prod.mk.inj hab).1
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) × V → Bool, ∀ x, c x = (C x.2 ^^ (C (g x.1) ^^ C (h x.1))) :=
    ⟨_, fun _ => rfl⟩
  have hcm : ∀ j a, c (m j a) = (C a ^^ (C (g j) ^^ C (h j))) := by
    intro j a
    rw [hm]
    split_ifs with h1
    · rw [hc, h1, h0]
      cases C (h j) <;> cases C (g j) <;> cases C (h 0) <;> rfl
    · rw [hc]
  let U : Type := {x // ∃ j a, m j a = x}
  let T : SimpleGraph U :=
    { Adj := fun x y => ∃ j a b, F.Adj a b ∧ m j a = x.1 ∧ m j b = y.1
      symm := ⟨fun x y ⟨j, a, b, h1, h2, h3⟩ => ⟨j, b, a, h1.symm, h3, h2⟩⟩
      loopless := ⟨fun x ⟨j, a, b, h1, h2, h3⟩ => h1.ne (hinj j (h2.trans h3.symm))⟩ }
  let S : VertexForest T F (n + 1) :=
    { copy := fun j => ⟨⟨fun a => ⟨m j a, j, a, rfl⟩, fun {a b} h1 => ⟨j, a, b, h1, rfl, rfl⟩⟩,
        fun a b h1 => hinj j (congrArg Subtype.val h1)⟩
      verts := fun ⟨x, j, a, h1⟩ => ⟨j, a, Subtype.ext h1⟩
      edges := fun x y ⟨j, a, b, h1, h2, h3⟩ => ⟨j, a, b, h1, Subtype.ext h2, Subtype.ext h3⟩
      glue := fun j i hi i' hi' a a' b b' h1 h2 =>
        (hglue i j a b hi (congrArg Subtype.val h1)).trans
          (hglue i' j a' b' hi' (congrArg Subtype.val h2)).symm }
  refine ⟨U, inferInstance, T, S, ?_, fun j => Subtype.ext ?_⟩
  · refine (Coloring.mk (fun x : U => c x.1) ?_ : T.Coloring Bool).colorable
    rintro x y ⟨j, a, b, h1, h2, h3⟩
    rw [← h2, ← h3, hcm, hcm]
    have h4 := C.valid h1
    intro h5
    apply h4
    revert h5
    cases C a <;> cases C b <;> cases C (g j) <;> cases C (h j) <;> decide
  · change m j (g j) = m 0 (h j)
    rw [hzero, hm, ite_eq_left rfl]

section Final

theorem solid_side {V : Type} {F : SimpleGraph V} (C : F.Coloring Bool) (hF : Solid F) :
    ∀ s, ∃ a b, a ≠ b ∧ C a = s ∧ C b = s := by
  obtain ⟨⟨v⟩, hcov, -⟩ := hF
  obtain ⟨P, ⟨h1, h2, hP⟩, -⟩ := hcov v
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < P.1.card)
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < P.2.card)
  have h3 := C.valid (hP a ha c hc)
  have h4 := C.valid (hP b hb c hc)
  have h5 := C.valid (hP a ha d hd)
  intro s
  by_cases h : C a = s
  · refine ⟨a, b, hab, h, ?_⟩
    revert h3 h4 h
    cases C a <;> cases C b <;> cases C c <;> cases s <;> decide
  · refine ⟨c, d, hcd, ?_, ?_⟩
    · revert h3 h
      cases C a <;> cases C c <;> cases s <;> decide
    · revert h5 h
      cases C a <;> cases C d <;> cases s <;> decide

theorem solid_cycle {V : Type} {F : SimpleGraph V} (hF : Solid F) : ¬ F.IsAcyclic := by
  obtain ⟨⟨v⟩, hcov, -⟩ := hF
  obtain ⟨P, ⟨h1, h2, hP⟩, -⟩ := hcov v
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < P.1.card)
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < P.2.card)
  intro h
  have key : ∀ x, ∀ hx : x ∈ P.2, (Walk.cons (hP a ha x hx) (Walk.cons (hP b hb x hx).symm Walk.nil)).IsPath := by
    intro x hx
    have h3 := (hP a ha x hx).ne
    have h4 := (hP b hb x hx).ne'
    simp [Walk.cons_isPath_iff, h3, h4, hab]
  have h5 := (h.subsingleton_path a b).elim ⟨_, key c hc⟩ ⟨_, key d hd⟩
  have h6 := congrArg (fun p : F.Path a b => p.1.support) h5
  simp at h6
  exact hcd h6

theorem same_side {V : Type} {F : SimpleGraph V} (hF : F.Preconnected) (C D : F.Coloring Bool)
    (a b : V) : C a = C b ↔ D a = D b := by
  obtain ⟨w⟩ := hF a b
  exact Bool.eq_iff_iff.trans ((C.even_length_iff_congr w).symm.trans
    ((D.even_length_iff_congr w).trans Bool.eq_iff_iff.symm))

theorem iso_side {V : Type} {F : SimpleGraph V} (hF : F.Preconnected) (C : F.Coloring Bool)
    (α : F ≃g F) (a b : V) : C (α a) = C (α b) ↔ C a = C b :=
  same_side hF (C.comp α.toHom) C a b

theorem avoid {V : Type} [Finite V] (F : SimpleGraph V) (C : F.Coloring Bool)
    (hF : Solid F) (hO : ¬ OrbitCondition F C) :
    ∃ k ≤ 5, ∃ (U : Type) (T : SimpleGraph U), Nonempty (VertexForest T F k) ∧
      FiniteHalf T F ∧ CountableHalf.{u} T F := by
  have hconn := solid_conn hF
  obtain ⟨f, e, he, hC, hn⟩ : ∃ (f : V) (e : Bool → V), e false ≠ e true ∧ C (e false) = C (e true) ∧
      ∀ α : F ≃g F, ∃ t, ¬ F.Adj (α f) (e t) := by
    unfold OrbitCondition at hO
    push Not at hO
    obtain ⟨f, a, b, hab, h⟩ := hO
    obtain ⟨c, hc, hac⟩ : ∃ c, a ≠ c ∧ C a = C c := by
      obtain ⟨x, y, hxy, hx, hy⟩ := solid_side C hF (C a)
      by_cases h1 : a = x
      · exact ⟨y, h1 ▸ hxy, hy.symm⟩
      · exact ⟨x, h1, hx.symm⟩
    by_cases h1 : a = b
    · refine ⟨f, fun t => bif t then c else a, hc, hac, fun α => ⟨false, fun h2 => ?_⟩⟩
      exact h _ h2.symm (h1 ▸ h2.symm) α rfl
    · refine ⟨f, fun t => bif t then b else a, h1, hab, fun α => ?_⟩
      by_contra! h2
      exact h _ (h2 false).symm (h2 true).symm α rfl
  by_cases hsw : ∃ α : F ≃g F, ∃ a, C (α a) ≠ C a
  · obtain ⟨σ, a, ha⟩ := hsw
    have hpq : C f ≠ C (σ f) := by
      have h1 := iso_side hconn C σ f a
      revert h1 ha
      cases C (σ f) <;> cases C (σ a) <;> cases C f <;> cases C a <;> decide
    obtain ⟨U, _, T, S, hb, hS⟩ := star C 4 ![f, f, f, σ f, σ f] ![f, f, f, σ f, σ f] rfl
    refine ⟨5, le_rfl, U, T, ⟨S⟩, fun R hR => ?_, Cell.countable_half hb (solid_cycle hF)⟩
    obtain ⟨X, hX, H, side, N, harr, hcop⟩ := host C hF e he hC R hR
    refine ⟨X, hX, H, ?_, harr⟩
    rintro ⟨Φ⟩
    choose α hα hN using fun j => hcop (Φ.comp (S.copy j))
    have two : ∀ w i j t, i < j → S.copy i w = S.copy j w → C (α i w) ≠ C (e false) →
        ¬ F.Adj (α i w) (e t) → ¬ F.Adj (α j w) (e t) → False := by
      intro w i j t hij hw h1 h2 h3
      have h4 : (Φ.comp (S.copy i)) w = (Φ.comp (S.copy j)) w := congrArg Φ hw
      have h5 : C (α j w) ≠ C (e false) := by
        rw [← hα, ← h4, hα]
        exact h1
      have h6 := (hN i w t h1 h2).trans ((congrArg (N t) h4).trans (hN j w t h5 h3).symm)
      have h7 : S.copy i ((α i).symm (e t)) = S.copy j ((α j).symm (e t)) := Φ.injective h6
      have h8 := S.glue j i hij i hij _ _ _ _ hw.symm h7.symm
      apply h5
      rw [h8, RelIso.apply_symm_apply]
      cases t
      · rfl
      · exact hC.symm
    have three : ∀ w i j k, i < j → j < k → S.copy i w = S.copy j w → S.copy i w = S.copy k w →
        (∃ β : F ≃g F, β f = w) → C (α i w) = C (e false) := by
      rintro w i j k hij hjk h1 h2 ⟨β, rfl⟩
      by_contra h3
      have h4 : C (α j (β f)) ≠ C (e false) := by
        have h5 : (Φ.comp (S.copy i)) (β f) = (Φ.comp (S.copy j)) (β f) := congrArg Φ h1
        rw [← hα, ← h5, hα]
        exact h3
      obtain ⟨t, ht⟩ := hn (β.trans (α i))
      obtain ⟨t', ht'⟩ := hn (β.trans (α j))
      obtain ⟨s, hs⟩ := hn (β.trans (α k))
      by_cases h6 : t = t'
      · exact two _ i j t hij h1 h3 ht (h6 ▸ ht')
      by_cases h7 : t = s
      · exact two _ i k t (hij.trans hjk) h2 h3 ht (h7 ▸ hs)
      have h8 : t' = s := by
        revert h6 h7
        cases t <;> cases t' <;> cases s <;> decide
      exact two _ j k t' hjk (h1.symm.trans h2) h4 ht' (h8 ▸ hs)
    have h1 := three f 0 1 2 (by decide) (by decide) (hS 1).symm (hS 2).symm ⟨RelIso.refl _, rfl⟩
    have h2 := three (σ f) 0 3 4 (by decide) (by decide) (hS 3).symm (hS 4).symm ⟨σ, rfl⟩
    exact hpq ((iso_side hconn C (α 0) _ _).1 (h1.trans h2.symm))
  · push Not at hsw
    obtain ⟨a, -, -, ha, -⟩ := solid_side C hF false
    obtain ⟨b, -, -, hb', -⟩ := solid_side C hF true
    obtain ⟨U, _, T, S, hb, hS⟩ := star C 1 ![a, b] ![a, a] rfl
    refine ⟨2, by omega, U, T, ⟨S⟩, fun R hR => ?_, Cell.countable_half hb (solid_cycle hF)⟩
    obtain ⟨X, hX, H, side, N, harr, hcop⟩ := host C hF e he hC R hR
    refine ⟨X, hX, H, ?_, harr⟩
    rintro ⟨Φ⟩
    obtain ⟨α, hα, -⟩ := hcop (Φ.comp (S.copy 0))
    obtain ⟨β, hβ, -⟩ := hcop (Φ.comp (S.copy 1))
    have h1 : (Φ.comp (S.copy 1)) b = (Φ.comp (S.copy 0)) a := congrArg Φ (hS 1)
    have h2 := hβ b
    rw [h1, hα, hsw, hsw, ha, hb'] at h2
    exact Bool.false_ne_true h2

theorem lift_up {U V W : Type} {T : SimpleGraph U} {F : SimpleGraph V} {H : SimpleGraph W} {R : ℕ}
    (h1 : T.Free H) (h2 : Arrows H F R) :
    ∃ (X : Type u) (K : SimpleGraph X), T.Free K ∧ Arrows K F R := by
  refine ⟨ULift.{u} W, H.comap ULift.down, ?_, fun χ => ?_⟩
  · rintro ⟨φ⟩
    exact h1 ⟨⟨⟨fun a => (φ a).down, fun {a b} h => φ.toHom.map_adj h⟩,
      fun a b h => φ.injective (ULift.down_injective h)⟩⟩
  · obtain ⟨φ, k, hk⟩ := h2 fun e => χ ⟨e.1.map ULift.up, by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ x y => exact he⟩
    exact ⟨⟨⟨fun a => ULift.up (φ a), fun {a b} h => φ.toHom.map_adj h⟩,
      fun a b h => φ.injective (congrArg ULift.down h)⟩, k, fun a b h => hk a b h⟩

theorem diameter {V : Type} (F : SimpleGraph V) (C : F.Coloring Bool) (hF : Solid F)
    (hT : ∀ a b, ∃ α : F ≃g F, α a = b) : OrbitCondition F C ↔ F.ediam ≤ 3 := by
  constructor
  · intro h
    refine ediam_le_of_edist_le fun a b => ?_
    have two : ∀ a b, C a = C b → ∃ w : F.Walk a b, w.length = 2 := by
      intro a b hab
      obtain ⟨x, h1, h2, -⟩ := h a a b hab
      exact ⟨Walk.cons h1 (Walk.cons h2.symm Walk.nil), rfl⟩
    by_cases hab : C a = C b
    · obtain ⟨w, hw⟩ := two a b hab
      refine (edist_le w).trans ?_
      rw [hw]
      norm_num
    · obtain ⟨c, h1, -, -⟩ := h a a a rfl
      obtain ⟨w, hw⟩ := two c b (by
        have h2 := C.valid h1
        revert h2 hab
        cases C a <;> cases C b <;> cases C c <;> decide)
      refine (edist_le (Walk.cons h1 w)).trans ?_
      rw [Walk.length_cons, hw]
      norm_num
  · intro h f a b hab
    have key : ∃ x, F.Adj a x ∧ F.Adj b x := by
      have h1 : F.edist a b ≤ 3 := edist_le_ediam.trans h
      obtain ⟨w, hw⟩ := (solid_conn hF a b).exists_walk_length_eq_edist
      rw [← hw] at h1
      have h2 : w.length ≤ 3 := by exact_mod_cast h1
      have h3 : Even w.length := (C.even_length_iff_congr w).2 (by rw [hab])
      match w, h2, h3 with
      | Walk.nil, _, _ =>
        obtain ⟨P, ⟨h4, h5, hP⟩, h6 | h6⟩ := hF.2.1 a
        · obtain ⟨x, hx⟩ : P.2.Nonempty := Finset.card_pos.1 (by omega)
          exact ⟨x, hP a h6 x hx, hP a h6 x hx⟩
        · obtain ⟨x, hx⟩ : P.1.Nonempty := Finset.card_pos.1 (by omega)
          exact ⟨x, (hP x hx a h6).symm, (hP x hx a h6).symm⟩
      | Walk.cons h4 Walk.nil, _, h3 => exact absurd h3 (by simp)
      | Walk.cons h4 (Walk.cons h5 Walk.nil), _, _ => exact ⟨_, h4, h5.symm⟩
      | Walk.cons h4 (Walk.cons h5 (Walk.cons h6 Walk.nil)), _, h3 =>
        exact absurd h3 (by simp; decide)
      | Walk.cons h4 (Walk.cons h5 (Walk.cons h6 (Walk.cons h7 w))), h2, _ =>
        simp at h2
        omega
    obtain ⟨x, h1, h2⟩ := key
    exact ⟨x, h1, h2, hT f x⟩

end Final

end Erdos596.VertexForests.Tool

namespace Erdos596.VertexForests

open SimpleGraph

universe u

theorem fan_colouring_finite (D : ℕ) {E : Type u} [DecidableEq E] (o : E → Finset E)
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

theorem fan_colouring (D : ℕ) {E : Type u} (o : E → Finset E) (ho : ∀ e, (o e).card ≤ D) :
    ∃ c : E → Fin (2 * D + 1), ∀ e e', e ≠ e' → e' ∈ o e → c e ≠ c e' := by
  classical
  choose f hf using fan_colouring_finite D o ho
  obtain ⟨c, hc⟩ := Finset.rado_selection f
  refine ⟨c, fun e e' hne he' => ?_⟩
  obtain ⟨t, ht, h⟩ := hc {e, e'}
  rw [h e (by simp), h e' (by simp)]
  exact hf t e (ht (by simp)) e' (ht (by simp)) hne he'

def Rich {V : Type} {W : Type u} (F : SimpleGraph V) (H : SimpleGraph W) (I : Type) : ℕ → W → Prop
  | 0, _ => True
  | i + 1, v => Rich F H I i v ∧ ∀ (f : V) (s : I → W), ∃ φ : SimpleGraph.Copy F H,
      φ f = v ∧ (∀ a, Rich F H I i (φ a)) ∧ ∀ a, a ≠ f → ∀ n, φ a ≠ s n

theorem Rich.mono {V : Type} {W : Type u} {F : SimpleGraph V} {H : SimpleGraph W} {I : Type}
    {i j : ℕ} (hij : i ≤ j) {v : W} (h : Rich F H I j v) : Rich F H I i v := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih h.1

theorem plant {V : Type} {F : SimpleGraph V} {f₀ f₁ : V} (hf : f₁ ≠ f₀)
    {U : Type} {T : SimpleGraph U} {k : ℕ} (hT : VertexForest T F k)
    {W : Type u} {H : SimpleGraph W} {v₀ : W} (h₀ : Rich F H (Fin k × V) (k + 1) v₀) :
    T.IsContained H := by
  classical
  have grow : ∀ m ≤ k, ∃ φ : Fin k → SimpleGraph.Copy F H,
      (∀ i j : Fin k, i.val < m → j.val < m → ∀ a b, φ i a = φ j b ↔ hT.copy i a = hT.copy j b) ∧
        ∀ i : Fin k, i.val < m → ∀ a, Rich F H (Fin k × V) (k - m) (φ i a) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨φ, -⟩ := h₀.2 f₀ fun _ => v₀
      exact ⟨fun _ => φ, fun i _ hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ, h1, h2⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j : Fin k, j.val = m := ⟨⟨m, hm⟩, rfl⟩
      have hkm : k - m = k - (m + 1) + 1 := by omega
      obtain ⟨φ', h3, h4⟩ : ∃ φ' : SimpleGraph.Copy F H,
          (∀ a, Rich F H (Fin k × V) (k - (m + 1)) (φ' a)) ∧
            ∀ i : Fin k, i.val < m → ∀ a b, φ i b = φ' a ↔ hT.copy i b = hT.copy j a := by
        by_cases h : ∃ a, ∃ i : Fin k, i.val < m ∧ ∃ b, hT.copy j a = hT.copy i b
        · obtain ⟨a, i, hi, b, hab⟩ := h
          have h5 := h2 i hi b
          rw [hkm] at h5
          obtain ⟨φ', e1, e2, e3⟩ := h5.2 a fun n => φ n.1 n.2
          refine ⟨φ', e2, fun i' hi' a' b' => ?_⟩
          by_cases haa : a' = a
          · rw [haa, e1, hab]
            exact h1 i' i hi' hi b' b
          · refine ⟨fun h6 => absurd h6.symm (e3 a' haa (i', b')), fun h6 => absurd ?_ haa⟩
            exact hT.glue j i' (Fin.lt_def.2 (by omega)) i (Fin.lt_def.2 (by omega)) a' a b' b
              h6.symm hab
        · obtain ⟨φ₁, -, e2, e3⟩ := h₀.2 f₀ fun n => φ n.1 n.2
          have h5 : Rich F H (Fin k × V) (k - (m + 1) + 1) (φ₁ f₁) := (e2 f₁).mono (by omega)
          obtain ⟨φ', e4, e5, e6⟩ := h5.2 f₀ fun n => φ n.1 n.2
          refine ⟨φ', e5, fun i hi a b => ⟨fun h6 => absurd h6.symm ?_, fun h6 =>
            absurd ⟨a, i, hi, b, h6.symm⟩ h⟩⟩
          by_cases ha : a = f₀
          · rw [ha, e4]
            exact e3 f₁ hf (i, b)
          · exact e6 a ha (i, b)
      refine ⟨Function.update φ j φ', fun i i' hi hi' a b => ?_, fun i hi a => ?_⟩
      · by_cases hij : i = j
        · by_cases hij' : i' = j
          · subst hij hij'
            simp only [Function.update_self]
            exact φ'.injective.eq_iff.trans (hT.copy i').injective.eq_iff.symm
          · have hlt : i'.val < m := by
              have : i'.val ≠ j.val := fun h => hij' (Fin.ext h)
              omega
            rw [hij, Function.update_self, Function.update_of_ne hij', eq_comm, h4 i' hlt a b,
              eq_comm]
        · have hlt : i.val < m := by
            have : i.val ≠ j.val := fun h => hij (Fin.ext h)
            omega
          by_cases hij' : i' = j
          · rw [hij', Function.update_self, Function.update_of_ne hij, h4 i hlt b a]
          · have hlt' : i'.val < m := by
              have : i'.val ≠ j.val := fun h => hij' (Fin.ext h)
              omega
            rw [Function.update_of_ne hij, Function.update_of_ne hij']
            exact h1 i i' hlt hlt' a b
      · by_cases hij : i = j
        · rw [hij, Function.update_self]
          exact h3 a
        · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          rw [Function.update_of_ne hij]
          exact (h2 i (by omega) a).mono (by omega)
  obtain ⟨φ, h1, -⟩ := grow k le_rfl
  choose J A hA using hT.verts
  have hψ : ∀ j a, φ (J (hT.copy j a)) (A (hT.copy j a)) = φ j a := fun j a =>
    (h1 _ _ (J _).2 j.2 _ _).2 (hA _)
  refine ⟨⟨⟨fun x => φ (J x) (A x), fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩⟩
  · obtain ⟨j, a, b, hab, rfl, rfl⟩ := hT.edges x y hxy
    rw [hψ, hψ]
    exact (φ j).toHom.map_adj hab
  · have h2 := (h1 _ _ (J x).2 (J y).2 _ _).1 hxy
    rwa [hA, hA] at h2

theorem no_mono {V : Type} [Finite V] {F : SimpleGraph V} {C : F.Coloring Bool}
    (hC : ∀ s, ∃ a b, a ≠ b ∧ C a = s ∧ C b = s) (hO : OrbitCondition F C) {L I K : Type}
    {W : Type u} [LinearOrder W] {H : SimpleGraph W} (i : W → ℕ) (f : W → V) (c : W → K)
    (s : W → I → W) (φ : SimpleGraph.Copy F H) (e : W → L) (hi : ∀ v w, e v = e w → i v = i w)
    (hf : ∀ v w, e v = e w → f v = f w) (hc : ∀ v w, e v = e w → c v = c w)
    (hit : ∀ x, (∀ a, i (φ x) ≤ i (φ a)) → (∃ α : F ≃g F, α (f (φ x)) = x) →
      ∃ y, c (φ y) ≠ c (φ x) ∧ ∃ n, φ y = s (φ x) n)
    (p q : L × Set I × Set I) (hpq : ∀ a b, F.Adj a b →
      ((e (φ a), {n | φ b ≤ s (φ a) n}, {n | s (φ a) n ≤ φ b}) = p ∧ e (φ b) = q.1) ∨
      ((e (φ b), {n | φ a ≤ s (φ b) n}, {n | s (φ b) n ≤ φ a}) = p ∧ e (φ a) = q.1))
    (hle : ∀ a b, e (φ a) = p.1 → e (φ b) = q.1 → i (φ a) ≤ i (φ b)) : False := by
  classical
  have adj : ∀ a, ∃ x, F.Adj a x := fun a => by
    obtain ⟨x, h, -⟩ := hO a a a rfl
    exact ⟨x, h⟩
  have two : ∀ a, e (φ a) = p.1 ∨ e (φ a) = q.1 := fun a => by
    obtain ⟨x, h⟩ := adj a
    obtain ⟨h1, -⟩ | ⟨-, h1⟩ := hpq a x h
    · exact Or.inl (congrArg Prod.fst h1)
    · exact Or.inr h1
  obtain ⟨x₀, hx₀⟩ : ∃ x, e (φ x) = p.1 := by
    obtain ⟨a, -⟩ := hC true
    obtain ⟨x, h⟩ := adj a
    obtain ⟨h1, -⟩ | ⟨h1, -⟩ := hpq a x h
    · exact ⟨a, congrArg Prod.fst h1⟩
    · exact ⟨x, congrArg Prod.fst h1⟩
  have low : ∀ x, e (φ x) = p.1 → ∀ a, i (φ x) ≤ i (φ a) := fun x hx a => by
    obtain h | h := two a
    · exact (hi _ _ (hx.trans h.symm)).le
    · exact hle x a hx h
  by_cases hne : p.1 = q.1
  · have all : ∀ a, e (φ a) = p.1 := fun a => (two a).elim id fun h => h.trans hne.symm
    obtain ⟨y, h1, -⟩ := hit (f (φ x₀)) (low _ (all _)) ⟨RelIso.refl _,
      hf _ _ ((all _).trans (all _).symm)⟩
    exact h1 (hc _ _ ((all _).trans (all _).symm))
  have flip : ∀ a b, F.Adj a b → (e (φ a) = p.1 ↔ e (φ b) = q.1) := fun a b h => by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hpq a b h
    · exact ⟨fun _ => h2, fun _ => congrArg Prod.fst h1⟩
    · have h3 : e (φ b) = p.1 := congrArg Prod.fst h1
      exact ⟨fun h4 => absurd (h4.symm.trans h2) hne, fun h4 => absurd (h3.symm.trans h4) hne⟩
  have side : ∀ a b, C a = C b → (e (φ a) = p.1 ↔ e (φ b) = p.1) := fun a b h => by
    obtain ⟨x, h1, h2, -⟩ := hO a a b h
    rw [flip a x h1, flip b x h2]
  have hp : ∀ a, C a = C x₀ → e (φ a) = p.1 := fun a h => (side a x₀ h).2 hx₀
  obtain ⟨z, hz⟩ := adj x₀
  have hzq := (flip x₀ z hz).1 hx₀
  have hq : ∀ b, C b ≠ C x₀ → e (φ b) = q.1 := fun b h => by
    have h1 : C z ≠ C x₀ := (C.valid hz).symm
    have h2 : C b = C z := by
      revert h h1
      cases C b <;> cases C z <;> cases C x₀ <;> simp
    refine (two b).resolve_left fun h3 => hne ?_
    exact ((side b z h2).1 h3).symm.trans hzq
  let B : Set V := {b | C b ≠ C x₀}
  have hB : B.Nonempty := ⟨z, (C.valid hz).symm⟩
  obtain ⟨b₀, hb₀, hmin⟩ := Set.exists_min_image B φ B.toFinite hB
  obtain ⟨b₁, hb₁, hmax⟩ := Set.exists_max_image B φ B.toFinite hB
  have hbb : C b₀ = C b₁ := by
    have h1 : C b₀ ≠ C x₀ := hb₀
    have h2 : C b₁ ≠ C x₀ := hb₁
    revert h1 h2
    cases C b₀ <;> cases C b₁ <;> cases C x₀ <;> simp
  obtain ⟨x, h0, h1, α, hα⟩ := hO (f (φ x₀)) b₀ b₁ hbb
  have hx : e (φ x) = p.1 := by
    obtain h2 | h2 := two x
    · exact h2
    · exact absurd (((flip b₀ x h0).2 h2).symm.trans (hq b₀ hb₀)) hne
  obtain ⟨y, hy, n, hn⟩ := hit x (low x hx) ⟨α, by rw [hf _ _ (hx.trans hx₀.symm), hα]⟩
  have hyB : y ∈ B := fun h => hy (hc _ _ ((hp y h).trans hx.symm))
  have info : ∀ b, F.Adj b x →
      (e (φ x), {n | φ b ≤ s (φ x) n}, {n | s (φ x) n ≤ φ b}) = p := fun b hb => by
    obtain ⟨-, h2⟩ | ⟨h2, -⟩ := hpq b x hb
    · exact absurd (hx.symm.trans h2) hne
    · exact h2
  have h2 := (info b₀ h0).trans (info b₁ h1).symm
  have h3 : {n | φ b₀ ≤ s (φ x) n} = {n | φ b₁ ≤ s (φ x) n} := congrArg (fun r => r.2.1) h2
  have h4 : φ b₁ ≤ φ y := by
    have h5 : n ∈ {n | φ b₀ ≤ s (φ x) n} := by
      change φ b₀ ≤ s (φ x) n
      rw [← hn]
      exact hmin y hyB
    rw [h3] at h5
    rw [hn]
    exact h5
  have h6 : {n | s (φ x) n ≤ φ b₀} = {n | s (φ x) n ≤ φ b₁} := congrArg (fun r => r.2.2) h2
  have h7 : φ y ≤ φ b₀ := by
    have h5 : n ∈ {n | s (φ x) n ≤ φ b₁} := by
      change s (φ x) n ≤ φ b₁
      rw [← hn]
      exact hmax y hyB
    rw [← h6] at h5
    rw [hn]
    exact h5
  have one : ∀ b ∈ B, b = b₀ := fun b hb =>
    φ.injective (le_antisymm ((hmax b hb).trans (h4.trans h7)) (hmin b hb))
  obtain ⟨a, b, hab, ha, hb⟩ := hC (C z)
  have hzB : C z ≠ C x₀ := (C.valid hz).symm
  exact hab ((one a (by change C a ≠ _; rwa [ha])).trans
    (one b (by change C b ≠ _; rwa [hb])).symm)

theorem unavoidable_half {V : Type} [Finite V] (F : SimpleGraph V) (C : F.Coloring Bool)
    (hC : ∀ s, ∃ a b, a ≠ b ∧ C a = s ∧ C b = s) (hO : OrbitCondition F C)
    {U : Type} (T : SimpleGraph U) {k : ℕ} (hT : VertexForest T F k) : Unavoidable.{u} T F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f₁, f₀, hf, -⟩ := hC true
  let I := Fin k × V
  let L := Fin (k + 1) × V × Fin (2 * Fintype.card I + 1)
  let M := L × Set I × Set I
  have : Finite (Sym2 M) := Finite.of_surjective (fun z : M × M => s(z.1, z.2)) fun z => by
    induction z using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl⟩
  obtain ⟨R, ⟨ε⟩⟩ := Finite.exists_equiv_fin (Sym2 M)
  have m₀ : M := ((0, f₀, 0), ∅, ∅)
  refine ⟨R, (Nat.zero_le _).trans_lt (ε s(m₀, m₀)).2, fun W H hH => ?_⟩
  by_contra hTH
  have key : ∀ v : W, ∃ (i : Fin (k + 1)) (f : V) (s : I → W), Rich F H I i v ∧
      ∀ φ : SimpleGraph.Copy F H, φ f = v → (∀ a, Rich F H I i (φ a)) →
        ∃ a, a ≠ f ∧ ∃ n, φ a = s n := by
    intro v
    obtain ⟨i, hi, h1, h2⟩ : ∃ i < k + 1, Rich F H I i v ∧ ¬ Rich F H I (i + 1) v := by
      by_contra! h
      have h1 : ∀ i ≤ k + 1, Rich F H I i v := fun i => by
        induction i with
        | zero => exact fun _ => trivial
        | succ i ih => exact fun h2 => h i (by omega) (ih (by omega))
      exact hTH (plant hf hT (h1 (k + 1) le_rfl))
    have h3 : ¬ ∀ (f : V) (s : I → W), ∃ φ : SimpleGraph.Copy F H,
        φ f = v ∧ (∀ a, Rich F H I i (φ a)) ∧ ∀ a, a ≠ f → ∀ n, φ a ≠ s n := fun h => h2 ⟨h1, h⟩
    push Not at h3
    obtain ⟨f, s, h4⟩ := h3
    exact ⟨⟨i, hi⟩, f, s, h1, h4⟩
  choose i f s hr hs using key
  obtain ⟨c, hc⟩ := fan_colouring (Fintype.card I) (fun v => Finset.univ.image (s v))
    fun v => Finset.card_image_le
  have hcs : ∀ v n, v ≠ s v n → c v ≠ c (s v n) := fun v n h =>
    hc _ _ h (Finset.mem_image_of_mem _ (Finset.mem_univ n))
  let _ : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let e : W → L := fun v => (i v, f v, c v)
  let g : W → W → M := fun v w => (e v, {n | w ≤ s v n}, {n | s v n ≤ w})
  let χ : Sym2 W → Sym2 M := Sym2.lift ⟨fun v w => s(g v w, g w v), fun v w => Sym2.eq_swap⟩
  obtain ⟨φ, κ, hκ⟩ := hH fun d => ε (χ d.1)
  obtain ⟨⟨p, q⟩, hpq⟩ : ∃ z : M × M, s(z.1, z.2) = ε.symm κ := by
    induction ε.symm κ using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl⟩
  have mono : ∀ a b, F.Adj a b → (g (φ a) (φ b) = p ∧ g (φ b) (φ a) = q) ∨
      (g (φ a) (φ b) = q ∧ g (φ b) (φ a) = p) := fun a b h => by
    have h1 : s(g (φ a) (φ b), g (φ b) (φ a)) = s(p, q) := by
      rw [hpq, ← hκ a b h, Equiv.symm_apply_apply]
      rfl
    exact Sym2.eq_iff.1 h1
  have hi : ∀ v w, e v = e w → (i v).val = (i w).val := fun v w h =>
    congrArg (fun r : L => r.1.val) h
  have hfe : ∀ v w, e v = e w → f v = f w := fun v w h => congrArg (fun r : L => r.2.1) h
  have hce : ∀ v w, e v = e w → c v = c w := fun v w h => congrArg (fun r : L => r.2.2) h
  have hit : ∀ x, (∀ a, (i (φ x)).val ≤ (i (φ a)).val) → (∃ α : F ≃g F, α (f (φ x)) = x) →
      ∃ y, c (φ y) ≠ c (φ x) ∧ ∃ n, φ y = s (φ x) n := fun x h1 ⟨α, h2⟩ => by
    obtain ⟨a, h3, n, h4⟩ := hs (φ x) (φ.comp α.toCopy) (congrArg φ h2)
      fun a => (hr (φ (α a))).mono (h1 (α a))
    have h5 : φ (α a) = s (φ x) n := h4
    refine ⟨α a, ?_, n, h5⟩
    rw [h5]
    refine (hcs _ n fun h6 => h3 ?_).symm
    exact α.injective ((φ.injective (h6.trans h5.symm)).symm.trans h2.symm)
  obtain hle | hle := le_total p.1.1.val q.1.1.val
  · refine no_mono hC hO (fun v => (i v).val) f c s φ e hi hfe hce hit p q (fun a b h => ?_)
      fun a b h1 h2 => ?_
    · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := mono a b h
      · exact Or.inl ⟨h1, congrArg Prod.fst h2⟩
      · exact Or.inr ⟨h2, congrArg Prod.fst h1⟩
    · rw [← h1, ← h2] at hle
      exact hle
  · refine no_mono hC hO (fun v => (i v).val) f c s φ e hi hfe hce hit q p (fun a b h => ?_)
      fun a b h1 h2 => ?_
    · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := mono a b h
      · exact Or.inr ⟨h2, congrArg Prod.fst h1⟩
      · exact Or.inl ⟨h1, congrArg Prod.fst h2⟩
    · rw [← h1, ← h2] at hle
      exact hle

theorem avoidable_half {V : Type} [Finite V] (F : SimpleGraph V) (C : F.Coloring Bool)
    (hF : Solid F) (hO : ¬ OrbitCondition F C) :
    ∃ k ≤ 5, ∃ (U : Type) (T : SimpleGraph U), Nonempty (VertexForest T F k) ∧
      FiniteHalf T F ∧ CountableHalf.{u} T F :=
  Tool.avoid F C hF hO

theorem main_theorem {V : Type} [Finite V] (F : SimpleGraph V) (C : F.Coloring Bool)
    (hF : Solid F) :
    ((∀ (U : Type) (T : SimpleGraph U) (k : ℕ), Nonempty (VertexForest T F k) →
      Unavoidable.{u} T F) ↔ OrbitCondition F C) ∧
    (¬ OrbitCondition F C → ∃ k ≤ 5, ∃ (U : Type) (T : SimpleGraph U),
      Nonempty (VertexForest T F k) ∧ FiniteHalf T F ∧ CountableHalf.{u} T F) ∧
    ((∀ a b, ∃ α : F ≃g F, α a = b) → (OrbitCondition F C ↔ F.ediam ≤ 3)) := by
  refine ⟨⟨fun h => ?_, fun hO U T k ⟨hT⟩ => unavoidable_half F C (Tool.solid_side C hF) hO T hT⟩,
    avoidable_half F C hF, Tool.diameter F C hF⟩
  by_contra hO
  obtain ⟨k, -, U, T, hT, hfin, -⟩ := avoidable_half.{0} F C hF hO
  obtain ⟨R, hR, h1⟩ := h U T k hT
  obtain ⟨W, -, H, h2, h3⟩ := hfin R hR
  obtain ⟨X, K, h4, h5⟩ := Tool.lift_up.{u} h2 h3
  exact h4 (h1 X K h5)

end Erdos596.VertexForests
