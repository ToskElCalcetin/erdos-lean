import Mathlib

set_option autoImplicit false

namespace Erdos596.CellRamsey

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

def CellGraph {J Z : Type} (o o' : J) (T : Set (J → Z)) : SimpleGraph Z :=
  SimpleGraph.fromRel fun p q => ∃ c ∈ T, p = c o ∧ q = c o'

end Erdos596.CellRamsey

namespace Erdos596.CellRamsey.Tool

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

end Erdos596.CellRamsey.Tool

namespace Erdos596.CellRamsey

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
  Tool.cell_of (Tool.lemma_omega Tool.lemma_cpl) Tool.lemma_ramsey
    (Tool.lemma_final (Tool.paste_c (Tool.lemma_cleaning Tool.lemma_xi (Tool.paste_x Tool.lemma_xi))))
    o o' ho T hT hmono hD R hR

def Biclique {V : Type} (F : SimpleGraph V) (P : Finset V × Finset V) : Prop :=
  P.1.card = 4 ∧ P.2.card = 4 ∧ ∀ x ∈ P.1, ∀ y ∈ P.2, F.Adj x y

def Solid {V : Type} [DecidableEq V] (F : SimpleGraph V) : Prop :=
  Nonempty V ∧ (∀ v, ∃ P, Biclique F P ∧ v ∈ P.1 ∪ P.2) ∧
    ∀ P Q, Biclique F P → Biclique F Q →
      Relation.ReflTransGen
        (fun P Q => Biclique F Q ∧ 4 ≤ ((P.1 ∪ P.2) ∩ (Q.1 ∪ Q.2)).card) P Q

abbrev GluedVertex {V : Type} {k : ℕ} (e : Fin k → V × V) : Type :=
  Fin 2 ⊕ (Σ l : Fin k, {w : V // w ≠ (e l).1 ∧ w ≠ (e l).2})

def place {V : Type} [DecidableEq V] {k : ℕ} (e : Fin k → V × V) (l : Fin k) (w : V) :
    GluedVertex e :=
  if h : w = (e l).1 then Sum.inl 0
  else if h' : w = (e l).2 then Sum.inl 1
  else Sum.inr ⟨l, w, h, h'⟩

def Glued {V : Type} [DecidableEq V] (F : SimpleGraph V) {k : ℕ} (e : Fin k → V × V) :
    SimpleGraph (GluedVertex e) :=
  SimpleGraph.fromRel fun x y => ∃ l a b, F.Adj a b ∧ x = place e l a ∧ y = place e l b

end Erdos596.CellRamsey

namespace Erdos596.CellRamsey.Tool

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

open SimpleGraph

section SolidTools

variable {V : Type} {F : SimpleGraph V}

theorem sol_aut [Finite V] (α : V → V) (hi : Function.Injective α)
    (ha : ∀ u v, F.Adj u v → F.Adj (α u) (α v)) : ∃ β : F ≃g F, ∀ v, β v = α v := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm V, ∀ v, σ v = α v :=
    ⟨Equiv.ofBijective α (Finite.injective_iff_bijective.1 hi), fun _ => rfl⟩
  have h1 : ∀ n : ℕ, ∀ u v, F.Adj u v → F.Adj ((σ ^ n) u) ((σ ^ n) v) := fun n => by
    induction n with
    | zero => intro u v h; simpa using h
    | succ n ih =>
      intro u v h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, hσ]
      exact ha _ _ (ih u v h)
  refine ⟨⟨σ, fun {u v} => ⟨fun h => ?_, fun h => ?_⟩⟩, hσ⟩
  · have h2 := h1 (orderOf σ - 1) _ _ h
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ,
      Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at h2
    exact h2
  · rw [hσ, hσ]; exact ha _ _ h

variable [DecidableEq V]

theorem sol_nb {P : Finset V × Finset V} (hP : Biclique F P) {v : V} (hv : v ∈ P.1 ∪ P.2) :
    ∃ w ∈ P.1 ∪ P.2, F.Adj v w := by
  obtain ⟨c1, c2, h⟩ := hP
  rcases Finset.mem_union.1 hv with hv | hv
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < P.2.card)
    exact ⟨w, Finset.mem_union_right _ hw, h v hv w hw⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < P.1.card)
    exact ⟨w, Finset.mem_union_left _ hw, (h w hw v hv).symm⟩

theorem sol_copy [Finite V] (hF : Solid F) {J Z W I : Type} {T : Set (J → Z)} {ι : V → Z}
    {K : SimpleGraph Z} {G : SimpleGraph W} {f : I → Z → W}
    (hK : ∀ u v, K.Adj (ι u) (ι v) ↔ F.Adj u v) (hin : ∀ p q, K.Adj p q → p ∈ Set.range ι)
    (h3 : ∀ c ∈ T, ∀ A : Finset Z, (A : Set Z) ⊆ Set.range c → (∀ a ∈ A, a ∈ Set.range ι) →
      A.card < 4)
    (a2 : ∀ i p q, G.Adj (f i p) (f i q) ↔ K.Adj p q)
    (a3 : ∀ i i', i ≠ i' → ∃ c ∈ T, Set.range (f i) ∩ Set.range (f i') ⊆ Set.range (f i ∘ c))
    (a5 : ∀ X Y : Finset W, X.card = 4 → Y.card = 4 → (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
      ∃ i, (X : Set W) ⊆ Set.range (f i) ∧ (Y : Set W) ⊆ Set.range (f i))
    (φ : V → W) (hφ : Function.Injective φ) (ha : ∀ u v, F.Adj u v → G.Adj (φ u) (φ v)) :
    ∃ i, ∃ α : F ≃g F, ∀ v, φ v = f i (ι (α v)) := by
  classical
  obtain ⟨⟨v₀⟩, hcov, hch⟩ := hF
  have b : ∀ P, Biclique F P → ∃ i, ∀ v ∈ P.1 ∪ P.2, φ v ∈ Set.range (f i) := by
    rintro P ⟨c1, c2, hP⟩
    obtain ⟨i, h1, h2⟩ := a5 (P.1.map ⟨φ, hφ⟩) (P.2.map ⟨φ, hφ⟩) (by rw [Finset.card_map, c1])
      (by rw [Finset.card_map, c2]) (fun x hx y hy => by
        obtain ⟨a, h, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨b, h', rfl⟩ := Finset.mem_map.1 hy
        exact ha _ _ (hP a h b h'))
    refine ⟨i, fun v hv => ?_⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · exact h1 (Finset.mem_coe.2 (Finset.mem_map.2 ⟨v, hv, rfl⟩))
    · exact h2 (Finset.mem_coe.2 (Finset.mem_map.2 ⟨v, hv, rfl⟩))
  have st : ∀ P Q i, Biclique F P → Biclique F Q → (∀ v ∈ P.1 ∪ P.2, φ v ∈ Set.range (f i)) →
      4 ≤ ((P.1 ∪ P.2) ∩ (Q.1 ∪ Q.2)).card → ∀ v ∈ Q.1 ∪ Q.2, φ v ∈ Set.range (f i) := by
    intro P Q i hP hQ h1 h2
    obtain ⟨i', h4⟩ := b Q hQ
    by_cases h : i = i'
    · subst h; exact h4
    · exfalso
      obtain ⟨c, hc, h5⟩ := a3 i i' h
      have h6 : ∀ v, v ∈ (P.1 ∪ P.2) ∩ (Q.1 ∪ Q.2) →
          ∃ z, z ∈ Set.range c ∧ z ∈ Set.range ι ∧ f i z = φ v := fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_inter.1 hv
        obtain ⟨j, hj⟩ := h5 ⟨h1 v hv1, h4 v hv2⟩
        obtain ⟨w, hw, hvw⟩ := sol_nb hP hv1
        obtain ⟨q, hq⟩ := h1 w hw
        have h7 := ha _ _ hvw
        rw [← hj, ← hq] at h7
        exact ⟨c j, ⟨j, rfl⟩, hin (c j) q ((a2 i _ _).1 h7), hj⟩
      have hZ : Nonempty Z := ⟨ι v₀⟩
      choose! z hz1 hz2 hz3 using h6
      have h7 := h3 c hc (((P.1 ∪ P.2) ∩ (Q.1 ∪ Q.2)).image z)
        (fun x hx => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          exact hz1 v hv)
        (fun x hx => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          exact hz2 v hv)
      rw [Finset.card_image_of_injOn fun v hv v' hv' he => hφ (by
        rw [← hz3 v (Finset.mem_coe.1 hv), ← hz3 v' (Finset.mem_coe.1 hv'), he])] at h7
      omega
  obtain ⟨P₀, hP₀, -⟩ := hcov v₀
  obtain ⟨i, hi⟩ := b P₀ hP₀
  have all : ∀ v, φ v ∈ Set.range (f i) := fun v => by
    obtain ⟨Q, hQ, hv⟩ := hcov v
    have h : Biclique F Q ∧ ∀ v ∈ Q.1 ∪ Q.2, φ v ∈ Set.range (f i) := by
      have h := hch P₀ Q hP₀ hQ
      clear hv hQ
      induction h with
      | refl => exact ⟨hP₀, hi⟩
      | tail _ h ih => exact ⟨h.1, st _ _ i ih.1 h.1 ih.2 h.2⟩
    exact h.2 v hv
  have h7 : ∀ v, ∃ w, φ v = f i (ι w) := fun v => by
    obtain ⟨Q, hQ, hv⟩ := hcov v
    obtain ⟨w, -, hvw⟩ := sol_nb hQ hv
    obtain ⟨p, hp⟩ := all v
    obtain ⟨q, hq⟩ := all w
    have h := ha _ _ hvw
    rw [← hp, ← hq, a2] at h
    obtain ⟨x, hx⟩ := hin _ _ h
    exact ⟨x, by rw [hx, hp]⟩
  choose α hα using h7
  obtain ⟨β, hβ⟩ := sol_aut (F := F) α (fun u v h => hφ (by rw [hα u, hα v, h])) fun u v h => by
    have h1 := ha u v h
    rwa [hα u, hα v, a2, hK] at h1
  exact ⟨i, β, fun v => by rw [hβ]; exact hα v⟩

theorem sol_p1 {k : ℕ} (e : Fin k → V × V) (l : Fin k) : place e l (e l).1 = Sum.inl 0 := by
  simp [place]

theorem sol_p2 {k : ℕ} (e : Fin k → V × V) (l : Fin k) (h : (e l).1 ≠ (e l).2) :
    place e l (e l).2 = Sum.inl 1 := by
  simp [place, h.symm]

theorem sol_pi {k : ℕ} (e : Fin k → V × V) (l : Fin k) : Function.Injective (place e l) := by
  intro w w' h
  unfold place at h
  split_ifs at h <;> simp_all

theorem sol_pp {k : ℕ} (e : Fin k → V × V) {l l' : Fin k} (hl : l ≠ l') {w w' : V}
    (h : place e l w = place e l' w') : w = (e l).1 ∨ w = (e l).2 := by
  by_contra! h1
  unfold place at h
  rw [dite_eq_right h1.1, dite_eq_right h1.2] at h
  split_ifs at h
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
  exact hl h.1

theorem sol_half [Finite V] (hF : Solid F) {J Z : Type} [Finite J] [LinearOrder J] [Finite Z]
    [LinearOrder Z] {o o' : J} (ho : o ≠ o') {T : Set (J → Z)} (hT : T.Nonempty)
    (hmono : ∀ c ∈ T, StrictMono c)
    (hD : ∀ c ∈ T, ∀ c' ∈ T, c o ∈ Set.range c' → c o' ∈ Set.range c' → c = c') {ι : V → Z}
    (hι : Function.Injective ι) (hK : ∀ u v, (CellGraph o o' T).Adj (ι u) (ι v) ↔ F.Adj u v)
    (hin : ∀ p q, (CellGraph o o' T).Adj p q → p ∈ Set.range ι)
    (h3 : ∀ c ∈ T, ∀ A : Finset Z, (A : Set Z) ⊆ Set.range c → (∀ a ∈ A, a ∈ Set.range ι) →
      A.card < 4) {k : ℕ} (e : Fin k → V × V) (he : ∀ l, F.Adj (e l).1 (e l).2)
    (hno : ∀ (W I : Type) (f : I → Z → W) (i : Fin k → I) (α : Fin k → F ≃g F) (x y : W),
      (∀ i, Function.Injective (f i)) →
      (∀ i i', ∀ c ∈ T, ∀ c' ∈ T, s(f i (c o), f i (c o')) = s(f i' (c' o), f i' (c' o')) →
        f i ∘ c = f i' ∘ c') →
      (∀ l, f (i l) (ι (α l (e l).1)) = x) → (∀ l, f (i l) (ι (α l (e l).2)) = y) →
      (∀ l l', l ≠ l' → ∀ w w', f (i l) (ι (α l w)) = f (i l') (ι (α l' w')) →
        w = (e l).1 ∨ w = (e l).2) → False) : FiniteHalf (Glued F e) F := by
  intro R hR
  obtain ⟨W, hW, G, I, hI, f, a0, a1, a2, -, a3, a4, a5⟩ :=
    cell_theorem o o' ho T hT hmono hD R hR
  refine ⟨W, hW, G, ?_, fun χ => ?_⟩
  · rintro ⟨ψ⟩
    have h := fun l => sol_copy hF hK hin h3 a2 a3
      (a5 4 fun c hc A hA ⟨z, hz⟩ => h3 c hc A hA fun a ha => hin a z (hz a ha).symm)
      (fun w => ψ.toHom (place e l w)) (fun w w' h => sol_pi e l (ψ.injective' h))
      (fun u v h => ψ.toHom.map_adj ((fromRel_adj _ _ _).2
        ⟨fun h1 => h.ne (sol_pi e l h1), Or.inl ⟨l, u, v, h, rfl, rfl⟩⟩))
    choose i α hα using h
    refine hno W I f i α (ψ.toHom (Sum.inl 0)) (ψ.toHom (Sum.inl 1)) a0 a4 (fun l => ?_)
      (fun l => ?_) fun l l' hl w w' h => ?_
    · rw [← hα l, sol_p1]
    · rw [← hα l, sol_p2 e l (he l).ne]
    · rw [← hα l, ← hα l'] at h
      exact sol_pp e hl (ψ.injective' h)
  · obtain ⟨i, k, hk⟩ := a1 χ
    exact ⟨⟨⟨fun v => f i (ι v), fun {a b} h => (a2 i _ _).2 ((hK a b).2 h)⟩,
      fun a b h => hι (a0 i h)⟩, k, fun a b h => hk _ _ ((hK a b).2 h) _⟩

end SolidTools

section SolidFar

variable {V : Type}

def sol_key (ix : V → ℕ) (N : ℕ) : V ⊕ (V × V) × Fin 3 → ℕ ×ₗ ℕ
  | Sum.inl v => toLex (2 * ix v + 1, 0)
  | Sum.inr p => toLex (if p.2 = 0 then 0 else if p.2 = 1 then 2 * ix p.1.1 + 2 else 2 * N + 2,
      Nat.pair (ix p.1.1) (ix p.1.2))

theorem sol_key_inj {ix : V → ℕ} (hi : Function.Injective ix) {N : ℕ} (hN : ∀ v, ix v < N) :
    Function.Injective (sol_key ix N) := by
  rintro (v | ⟨⟨a, b⟩, i⟩) (w | ⟨⟨a', b'⟩, i'⟩) h
  · have h1 := congrArg (fun p => (ofLex p).1) h
    simp only [sol_key, ofLex_toLex] at h1
    rw [hi (by omega : ix v = ix w)]
  · have h1 := congrArg (fun p => (ofLex p).1) h
    simp only [sol_key, ofLex_toLex] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrArg (fun p => (ofLex p).1) h
    simp only [sol_key, ofLex_toLex] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrArg (fun p => (ofLex p).1) h
    have h2 := congrArg (fun p => (ofLex p).2) h
    simp only [sol_key, ofLex_toLex] at h1 h2
    obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h2
    have h5 := hN a
    obtain rfl := hi h3
    obtain rfl := hi h4
    have h6 : i = i' := by
      split_ifs at h1 <;> omega
    rw [h6]

def sol_c (ix : V → ℕ) (a b z : V) : Fin 5 → V ⊕ (V × V) × Fin 3 :=
  ![if ix z < ix a then Sum.inl z else Sum.inr ((a, b), 0), Sum.inl a,
    if ix a < ix z ∧ ix z < ix b then Sum.inl z else Sum.inr ((a, b), 1), Sum.inl b,
    if ix b < ix z then Sum.inl z else Sum.inr ((a, b), 2)]

theorem sol_c_lt {ix : V → ℕ} {N : ℕ} (hN : ∀ v, ix v < N) {a b : V} (z : V) (h : ix a < ix b)
    {i j : Fin 5} (hij : i < j) :
    sol_key ix N (sol_c ix a b z i) < sol_key ix N (sol_c ix a b z j) := by
  have h1 := hN a
  have h2 := hN b
  have key : StrictMono fun i => sol_key ix N (sol_c ix a b z i) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => Prod.Lex.lt_iff.2 (Or.inl ?_)
    fin_cases i
    · change (ofLex (sol_key ix N (if ix z < ix a then _ else _))).1 < 2 * ix a + 1
      split_ifs <;> simp [sol_key]
      omega
    · change 2 * ix a + 1 < (ofLex (sol_key ix N (if ix a < ix z ∧ ix z < ix b then _ else _))).1
      split_ifs <;> simp [sol_key]
      omega
    · change (ofLex (sol_key ix N (if ix a < ix z ∧ ix z < ix b then _ else _))).1 < 2 * ix b + 1
      split_ifs <;> simp [sol_key] <;> omega
    · change 2 * ix b + 1 < (ofLex (sol_key ix N (if ix b < ix z then _ else _))).1
      split_ifs <;> simp [sol_key] <;> omega
  exact key hij

theorem sol_c_val {ix : V → ℕ} {a b z v : V} {j : Fin 5} (h : sol_c ix a b z j = Sum.inl v) :
    v = a ∨ v = b ∨ v = z := by
  fin_cases j
  · change (if ix z < ix a then _ else _) = _ at h
    split_ifs at h
    exact Or.inr (Or.inr (Sum.inl.inj h).symm)
  · exact Or.inl (Sum.inl.inj h).symm
  · change (if ix a < ix z ∧ ix z < ix b then _ else _) = _ at h
    split_ifs at h
    exact Or.inr (Or.inr (Sum.inl.inj h).symm)
  · exact Or.inr (Or.inl (Sum.inl.inj h).symm)
  · change (if ix b < ix z then _ else _) = _ at h
    split_ifs at h
    exact Or.inr (Or.inr (Sum.inl.inj h).symm)

theorem sol_c_mid {ix : V → ℕ} (hi : Function.Injective ix) {a b z : V} (ha : z ≠ a) (hb : z ≠ b) :
    ∃ j ∈ ({0, 2, 4} : Finset (Fin 5)), sol_c ix a b z j = Sum.inl z := by
  have h1 : ix z ≠ ix a := fun h => ha (hi h)
  have h2 : ix z ≠ ix b := fun h => hb (hi h)
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · exact ⟨0, by decide, ite_eq_left h3⟩
  · rcases lt_or_gt_of_ne h2 with h4 | h4
    · exact ⟨2, by decide, ite_eq_left ⟨h3, h4⟩⟩
    · exact ⟨4, by decide, ite_eq_left h4⟩

theorem sol_two {F : SimpleGraph V} {a b z x y : V} (hz : ¬ F.Adj a z ∧ ¬ F.Adj b z ∨ z = a)
    (h : F.Adj x y) (hx : x = a ∨ x = b ∨ x = z) (hy : y = a ∨ y = b ∨ y = z) :
    x = a ∨ x = b := by
  rcases hx with hx | hx | hx
  · exact Or.inl hx
  · exact Or.inr hx
  · rcases hz with hz | hz
    · exfalso
      rw [hx] at h
      rcases hy with hy | hy | hy <;> rw [hy] at h
      · exact hz.1 h.symm
      · exact hz.2 h.symm
      · exact h.ne rfl
    · exact Or.inl (hx.trans hz)

end SolidFar

section SolidGraphs

variable {V : Type} [DecidableEq V] {F : SimpleGraph V}

theorem solid_cycle (hF : Solid F) : ¬ F.IsAcyclic := by
  intro h
  obtain ⟨⟨v⟩, hcov, -⟩ := hF
  obtain ⟨P, ⟨c1, c2, hP⟩, -⟩ := hcov v
  obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.1 (by omega : 1 < P.1.card)
  obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.1 (by omega : 1 < P.2.card)
  have p : ∀ w ∈ P.2, ∃ p : F.Path x x', p.1.support = [x, w, x'] := fun w hw => by
    have h1 := hP x hx w hw
    have h2 := (hP x' hx' w hw).symm
    exact ⟨⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp [h1.ne, h2.ne, hxx]⟩, rfl⟩
  obtain ⟨p1, h1⟩ := p y hy
  obtain ⟨p2, h2⟩ := p y' hy'
  rw [(h.subsingleton_path x x').elim p1 p2, h2] at h1
  simp at h1
  exact hyy h1.symm

theorem glued_bipartite {k : ℕ} {e : Fin k → V × V} (he : ∀ l, F.Adj (e l).1 (e l).2)
    (hb : F.IsBipartite) : (Glued F e).IsBipartite := by
  obtain ⟨C⟩ := hb
  have d1 : ∀ x : Fin 2, x + x = 0 := by decide
  have d2 : ∀ x y : Fin 2, x ≠ y → y + x = 1 := by decide
  have d3 : ∀ x y z : Fin 2, x ≠ y → x + z ≠ y + z := by decide
  obtain ⟨D, hD⟩ : ∃ D : GluedVertex e → Fin 2, ∀ l w, D (place e l w) = C w + C (e l).1 := by
    refine ⟨Sum.elim id fun p => C p.2.1 + C (e p.1).1, fun l w => ?_⟩
    unfold place
    split_ifs with h1 h2
    · rw [h1, d1]; rfl
    · rw [h2, d2 _ _ (C.valid (he l))]; rfl
    · rfl
  refine ⟨Coloring.mk D fun {x y} h => ?_⟩
  rcases ((fromRel_adj _ _ _).1 h).2 with ⟨l, a, b, hab, rfl, rfl⟩ | ⟨l, a, b, hab, rfl, rfl⟩
  · rw [hD, hD]; exact d3 _ _ _ (C.valid hab)
  · rw [hD, hD]; exact d3 _ _ _ (C.valid hab.symm)

theorem half_degree [Finite V] (hF : Solid F) {a b : V} (hab : F.Adj a b)
    (hn : (F.neighborSet a).ncard ≠ (F.neighborSet b).ncard) :
    FiniteHalf (Glued F ![(a, b), (b, a)]) F := by
  obtain ⟨d, hd⟩ : ∃ d : V → ℕ, d = fun v => (F.neighborSet v).ncard := ⟨_, rfl⟩
  have hda : ∀ (β : F ≃g F) v, d (β v) = d v := fun β v => by
    have h : F.neighborSet (β v) = β '' F.neighborSet v := by
      ext w
      constructor
      · intro h
        refine ⟨β.symm w, ?_, β.apply_symm_apply w⟩
        have h1 : F.Adj (β v) (β (β.symm w)) := by rw [β.apply_symm_apply]; exact h
        exact β.map_adj_iff.1 h1
      · rintro ⟨x, hx, rfl⟩
        exact β.map_adj_iff.2 hx
    rw [hd]
    dsimp only
    rw [h, Set.ncard_image_of_injective _ β.injective]
  have hn' : d a ≠ d b := by rw [hd]; exact hn
  let ord : LinearOrder V := LinearOrder.lift' (fun v => toLex (d v, (Finite.equivFin V v).1))
    fun v w h => (Finite.equivFin V).injective (Fin.ext (congrArg (fun p => (ofLex p).2) h))
  have hlt : ∀ v w, d v < d w → v < w := fun v w h => Prod.Lex.lt_iff.2 (Or.inl h)
  obtain ⟨T, hT⟩ : ∃ T : Set (Fin 2 → V), T = {c | F.Adj (c 0) (c 1) ∧ c 0 < c 1} := ⟨_, rfl⟩
  have hT1 : ∀ v w, F.Adj v w → v < w → ![v, w] ∈ T := fun v w h1 h2 => by
    rw [hT]; exact ⟨h1, h2⟩
  have hT2 : ∀ c ∈ T, F.Adj (c 0) (c 1) ∧ c 0 < c 1 := fun c hc => by rw [hT] at hc; exact hc
  refine sol_half hF (J := Fin 2) (Z := V) (o := 0) (o' := 1) (T := T) (ι := id) (by decide) ?_
    ?_ ?_ Function.injective_id ?_ (fun p _ _ => ⟨p, rfl⟩) ?_ _ ?_ ?_
  · rcases lt_or_gt_of_ne hab.ne with h | h
    · exact ⟨_, hT1 a b hab h⟩
    · exact ⟨_, hT1 b a hab.symm h⟩
  · intro c hc i j hij
    have h1 : i = 0 := by omega
    have h2 : j = 1 := by omega
    rw [h1, h2]
    exact (hT2 c hc).2
  · rintro c hc c' hc' ⟨x, hx⟩ ⟨y, hy⟩
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have h1 := (hT2 c hc).2
    have h2 := (hT2 c' hc').2
    have key : c 0 = c' 0 ∧ c 1 = c' 1 := by
      rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;> rw [← hx, ← hy] at h1
      · exact absurd h1 (lt_irrefl _)
      · exact ⟨hx.symm, hy.symm⟩
      · exact absurd h1 h2.asymm
      · exact absurd h1 (lt_irrefl _)
    funext i
    rcases two i with rfl | rfl
    · exact key.1
    · exact key.2
  · intro u v
    rw [CellGraph, fromRel_adj]
    constructor
    · rintro ⟨-, ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩⟩
      · change u = _ at h1
        change v = _ at h2
        rw [h1, h2]; exact (hT2 c hc).1
      · change v = _ at h1
        change u = _ at h2
        rw [h1, h2]; exact (hT2 c hc).1.symm
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases lt_or_gt_of_ne h.ne with h1 | h1
      · exact Or.inl ⟨_, hT1 u v h h1, rfl, rfl⟩
      · exact Or.inr ⟨_, hT1 v u h.symm h1, rfl, rfl⟩
  · intro c _ A hA _
    have h1 : A ⊆ Finset.univ.image c := fun x hx => by
      obtain ⟨i, hi⟩ := hA (Finset.mem_coe.2 hx)
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  · intro l
    fin_cases l
    · exact hab
    · exact hab.symm
  · intro W I f i α x y f0 a4 hx hy _
    have x0 : f (i 0) (α 0 a) = x := hx 0
    have y0 : f (i 0) (α 0 b) = y := hy 0
    have x1 : f (i 1) (α 1 b) = x := hx 1
    have y1 : f (i 1) (α 1 a) = y := hy 1
    have hxy : x ≠ y := fun h => hab.ne ((α 0).injective (f0 (i 0) (by
      change f (i 0) (α 0 a) = f (i 0) (α 0 b)
      rw [x0, y0, h])))
    have ad : ∀ l, F.Adj (α l a) (α l b) := fun l => (α l).map_adj_iff.2 hab
    rcases lt_or_gt_of_ne hn' with h | h
    · have lt : ∀ l, α l a < α l b := fun l => hlt _ _ (by rw [hda, hda]; exact h)
      have h1 := a4 (i 0) (i 1) _ (hT1 _ _ (ad 0) (lt 0)) _ (hT1 _ _ (ad 1) (lt 1)) (by
        change s(f (i 0) (α 0 a), f (i 0) (α 0 b)) = s(f (i 1) (α 1 a), f (i 1) (α 1 b))
        rw [x0, y0, x1, y1, Sym2.eq_swap])
      have h2 : f (i 0) (α 0 a) = f (i 1) (α 1 a) := congrFun h1 0
      rw [x0, y1] at h2
      exact hxy h2
    · have lt : ∀ l, α l b < α l a := fun l => hlt _ _ (by rw [hda, hda]; exact h)
      have h1 := a4 (i 0) (i 1) _ (hT1 _ _ (ad 0).symm (lt 0)) _ (hT1 _ _ (ad 1).symm (lt 1)) (by
        change s(f (i 0) (α 0 b), f (i 0) (α 0 a)) = s(f (i 1) (α 1 b), f (i 1) (α 1 a))
        rw [x0, y0, x1, y1, Sym2.eq_swap])
      have h2 : f (i 0) (α 0 b) = f (i 1) (α 1 b) := congrFun h1 0
      rw [y0, x1] at h2
      exact hxy h2.symm

theorem half_far [Finite V] (hF : Solid F) {u v z : V} (huv : F.Adj u v) (hu : ¬ F.Adj u z)
    (hv : ¬ F.Adj v z) : FiniteHalf (Glued F fun _ : Fin 4 => (u, v)) F := by
  classical
  obtain ⟨ix, hi, N, hN⟩ : ∃ ix : V → ℕ, Function.Injective ix ∧ ∃ N, ∀ v, ix v < N :=
    ⟨fun v => (Finite.equivFin V v).1, fun v w h => (Finite.equivFin V).injective (Fin.ext h),
      _, fun v => (Finite.equivFin V v).2⟩
  have hz : ∀ a b, ∃ w, ((∃ z, ¬ F.Adj a z ∧ ¬ F.Adj b z) → ¬ F.Adj a w ∧ ¬ F.Adj b w) ∧
      (¬ F.Adj a w ∧ ¬ F.Adj b w ∨ w = a) := fun a b => by
    by_cases h : ∃ z, ¬ F.Adj a z ∧ ¬ F.Adj b z
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw, Or.inl hw⟩
    · exact ⟨a, fun h1 => absurd h1 h, Or.inr rfl⟩
  choose zf hz1 hz2 using hz
  let ord : LinearOrder (V ⊕ (V × V) × Fin 3) :=
    LinearOrder.lift' (sol_key ix N) (sol_key_inj hi hN)
  obtain ⟨T, hT⟩ : ∃ T : Set (Fin 5 → V ⊕ (V × V) × Fin 3),
    T = {c | ∃ a b, F.Adj a b ∧ ix a < ix b ∧ c = sol_c ix a b (zf a b)} := ⟨_, rfl⟩
  have hT1 : ∀ a b, F.Adj a b → ix a < ix b → sol_c ix a b (zf a b) ∈ T := fun a b h1 h2 => by
    rw [hT]; exact ⟨a, b, h1, h2, rfl⟩
  have hT2 : ∀ c ∈ T, ∃ a b, F.Adj a b ∧ ix a < ix b ∧ c = sol_c ix a b (zf a b) :=
    fun c hc => by rw [hT] at hc; exact hc
  have hne : ∀ a b, F.Adj a b → ix a < ix b ∨ ix b < ix a := fun a b h =>
    lt_or_gt_of_ne fun h1 => h.ne (hi h1)
  refine sol_half hF (o := (1 : Fin 5)) (o' := 3) (T := T) (ι := Sum.inl) (by decide) ?_ ?_ ?_
    Sum.inl_injective ?_ ?_ ?_ _ (fun _ => huv) ?_
  · rcases hne u v huv with h | h
    · exact ⟨_, hT1 u v huv h⟩
    · exact ⟨_, hT1 v u huv.symm h⟩
  · intro c hc i j hij
    obtain ⟨a, b, -, h, rfl⟩ := hT2 c hc
    exact sol_c_lt hN _ h hij
  · rintro c hc c' hc' ⟨j, hj⟩ ⟨j', hj'⟩
    obtain ⟨a, b, hab, h, rfl⟩ := hT2 c hc
    obtain ⟨a', b', hab', h', rfl⟩ := hT2 c' hc'
    have h1 := sol_c_val (v := a) hj
    have h2 := sol_c_val (v := b) hj'
    have h3 := sol_two (hz2 a' b') hab h1 h2
    have h4 := sol_two (hz2 a' b') hab.symm h2 h1
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
    · exact absurd h (lt_irrefl _)
    · rfl
    · exact absurd h h'.asymm
    · exact absurd h (lt_irrefl _)
  · intro x y
    rw [CellGraph, fromRel_adj]
    constructor
    · rintro ⟨-, ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩⟩
      · obtain ⟨a, b, hab, -, rfl⟩ := hT2 c hc
        obtain rfl : x = a := Sum.inl.inj h1
        obtain rfl : y = b := Sum.inl.inj h2
        exact hab
      · obtain ⟨a, b, hab, -, rfl⟩ := hT2 c hc
        obtain rfl : y = a := Sum.inl.inj h1
        obtain rfl : x = b := Sum.inl.inj h2
        exact hab.symm
    · intro h
      refine ⟨fun h1 => h.ne (Sum.inl.inj h1), ?_⟩
      rcases hne x y h with h1 | h1
      · exact Or.inl ⟨_, hT1 x y h h1, rfl, rfl⟩
      · exact Or.inr ⟨_, hT1 y x h.symm h1, rfl, rfl⟩
  · intro p q h
    rcases ((fromRel_adj _ _ _).1 h).2 with ⟨c, hc, h1, -⟩ | ⟨c, hc, -, h1⟩
    · obtain ⟨a, b, -, -, rfl⟩ := hT2 c hc
      exact ⟨a, h1.symm⟩
    · obtain ⟨a, b, -, -, rfl⟩ := hT2 c hc
      exact ⟨b, h1.symm⟩
  · intro c hc A hA hA'
    obtain ⟨a, b, -, -, rfl⟩ := hT2 c hc
    have h1 : A ⊆ {Sum.inl a, Sum.inl b, Sum.inl (zf a b)} := fun x hx => by
      obtain ⟨w, rfl⟩ := hA' x hx
      obtain ⟨j, hj⟩ := hA (Finset.mem_coe.2 hx)
      rcases sol_c_val hj with rfl | rfl | h <;> simp [*]
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_three
    omega
  · intro W I f i α x y f0 a4 hx hy hxy
    have key : ∀ l, ∃ c ∈ T, (c 1 = Sum.inl (α l u) ∧ c 3 = Sum.inl (α l v) ∨
        c 1 = Sum.inl (α l v) ∧ c 3 = Sum.inl (α l u)) ∧
        ∃ j ∈ ({0, 2, 4} : Finset (Fin 5)), ∃ w, c j = Sum.inl (α l w) ∧ w ≠ u ∧ w ≠ v := by
      intro l
      have had : F.Adj (α l u) (α l v) := (α l).map_adj_iff.2 huv
      have hu' : ¬ F.Adj (α l u) (α l z) := fun h => hu ((α l).map_adj_iff.1 h)
      have hv' : ¬ F.Adj (α l v) (α l z) := fun h => hv ((α l).map_adj_iff.1 h)
      have gen : ∀ a b, F.Adj a b → ix a < ix b → ¬ F.Adj a (α l z) → ¬ F.Adj b (α l z) →
          ∃ j ∈ ({0, 2, 4} : Finset (Fin 5)), ∃ w, sol_c ix a b (zf a b) j = Sum.inl (α l w) ∧
            α l w ≠ a ∧ α l w ≠ b := fun a b h1 h2 h3 h4 => by
        obtain ⟨h5, h6⟩ := hz1 a b ⟨_, h3, h4⟩
        have h7 : zf a b ≠ a := fun h => h6 (by rw [h]; exact h1.symm)
        have h8 : zf a b ≠ b := fun h => h5 (by rw [h]; exact h1)
        obtain ⟨j, hj, h9⟩ := sol_c_mid hi h7 h8
        refine ⟨j, hj, (α l).symm (zf a b), ?_⟩
        rw [(α l).apply_symm_apply]
        exact ⟨h9, h7, h8⟩
      rcases hne _ _ had with h | h
      · obtain ⟨j, hj, w, h1, h2, h3⟩ := gen _ _ had h hu' hv'
        exact ⟨_, hT1 _ _ had h, Or.inl ⟨rfl, rfl⟩, j, hj, w, h1, fun h => h2 (by rw [h]),
          fun h => h3 (by rw [h])⟩
      · obtain ⟨j, hj, w, h1, h2, h3⟩ := gen _ _ had.symm h hv' hu'
        exact ⟨_, hT1 _ _ had.symm h, Or.inr ⟨rfl, rfl⟩, j, hj, w, h1, fun h => h3 (by rw [h]),
          fun h => h2 (by rw [h])⟩
    choose c hc h1 j hj w hw hwu hwv using key
    have hs : ∀ l, s(f (i l) (c l 1), f (i l) (c l 3)) = s(x, y) := fun l => by
      have h2 : f (i l) (Sum.inl (α l u)) = x := hx l
      have h3 : f (i l) (Sum.inl (α l v)) = y := hy l
      rcases h1 l with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h4, h5, h2, h3]
      · rw [h4, h5, h2, h3, Sym2.eq_swap]
    obtain ⟨l, -, l', -, hl, hjj⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin 4))) (t := ({0, 2, 4} : Finset (Fin 5))) (by decide)
      (f := j) (fun l _ => hj l)
    have h2 := congrFun (a4 (i l) (i l') (c l) (hc l) (c l') (hc l') ((hs l).trans (hs l').symm))
      (j l)
    simp only [Function.comp_apply] at h2
    rw [hw l, hjj, hw l'] at h2
    rcases hxy l l' hl _ _ h2 with h3 | h3
    · exact hwu l h3
    · exact hwv l h3

theorem equipartite_of [Finite V] (hF : Solid F)
    (h1 : ∀ a b, F.Adj a b → (F.neighborSet a).ncard = (F.neighborSet b).ncard)
    (h2 : ∀ u v z, F.Adj u v → F.Adj u z ∨ F.Adj v z) :
    ∃ r t, Nonempty (F ≃g completeEquipartiteGraph r t) := by
  have hc : F.IsCompleteMultipartite := ⟨fun a b c h3 h4 h5 => by
    rcases h2 a c b h5 with h | h
    · exact h3 h
    · exact h4 h.symm⟩
  obtain ⟨v₀⟩ := hF.1
  have hs : ∀ v, Nat.card {x // ¬ F.Adj v x} = Nat.card V - (F.neighborSet v).ncard := fun v => by
    rw [← Set.ncard_compl]
    rfl
  have hq : ∀ q : Quotient hc.setoid, Nat.card {x // hc.setoid.r q.out x} =
      Nat.card {x // ¬ F.Adj v₀ x} := fun q => by
    have h3 : Nat.card {x // hc.setoid.r q.out x} = Nat.card {x // ¬ F.Adj q.out x} := rfl
    rw [h3, hs, hs]
    by_cases h : F.Adj q.out v₀
    · rw [h1 _ _ h]
    · have h4 : F.neighborSet q.out = F.neighborSet v₀ := by
        ext x
        constructor
        · intro h5
          rcases h2 _ _ v₀ h5 with h6 | h6
          · exact absurd h6 h
          · exact h6.symm
        · intro h5
          rcases h2 _ _ q.out h5 with h6 | h6
          · exact absurd h6.symm h
          · exact h6.symm
      rw [h4]
  obtain ⟨ρ⟩ : Nonempty (∀ q : Quotient hc.setoid, {x // hc.setoid.r q.out x} ≃
      Fin (Nat.card {x // ¬ F.Adj v₀ x})) := ⟨fun q => Finite.equivFinOfCardEq (hq q)⟩
  refine ⟨_, _, ⟨hc.iso.trans ⟨((Equiv.sigmaCongrRight ρ).trans (Equiv.sigmaEquivProd _ _)).trans
    (Equiv.prodCongr (Finite.equivFin (Quotient hc.setoid)) (Equiv.refl _)), ?_⟩⟩⟩
  intro x y
  simp

end SolidGraphs

end Erdos596.CellRamsey.Tool

namespace Erdos596.CellRamsey

open SimpleGraph

universe u

theorem main_theorem {V : Type} [Finite V] [DecidableEq V] (F : SimpleGraph V) (hF : Solid F)
    (hB : ¬ ∃ r t, Nonempty (F ≃g completeEquipartiteGraph r t)) :
    ∃ (k : ℕ) (e : Fin k → V × V), 2 ≤ k ∧ k ≤ 4 ∧ (∀ l, F.Adj (e l).1 (e l).2) ∧
      FiniteHalf (Glued F e) F ∧ (F.IsBipartite → CountableHalf.{u} (Glued F e) F) := by
  have H : ∀ {k : ℕ} (e : Fin k → V × V), 2 ≤ k → k ≤ 4 → (∀ l, F.Adj (e l).1 (e l).2) →
      FiniteHalf (Glued F e) F →
      ∃ (k : ℕ) (e : Fin k → V × V), 2 ≤ k ∧ k ≤ 4 ∧ (∀ l, F.Adj (e l).1 (e l).2) ∧
        FiniteHalf (Glued F e) F ∧ (F.IsBipartite → CountableHalf.{u} (Glued F e) F) :=
    fun e h1 h2 h3 h4 => ⟨_, e, h1, h2, h3, h4,
      fun hb => Tool.countable_half (Tool.glued_bipartite h3 hb) (Tool.solid_cycle hF)⟩
  by_contra hcon
  refine hB (Tool.equipartite_of hF (fun a b hab => ?_) fun u v z huv => ?_)
  · by_contra hn
    refine hcon (H _ le_rfl (by norm_num) (fun l => ?_) (Tool.half_degree hF hab hn))
    fin_cases l
    · exact hab
    · exact hab.symm
  · by_contra hn
    rw [not_or] at hn
    exact hcon (H _ (by norm_num) le_rfl (fun _ => huv) (Tool.half_far hF huv hn.1 hn.2))

end Erdos596.CellRamsey
