import Mathlib

open SimpleGraph

namespace Erdos917.FourBelowFive

def IsCritical {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  G.chromaticNumber = k ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.chromaticNumber < k

noncomputable def f (k n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), IsCritical k G ∧ G.edgeSet.ncard = m}

lemma f_bdd (k n : ℕ) :
    BddAbove {m | ∃ G : SimpleGraph (Fin n), IsCritical k G ∧ G.edgeSet.ncard = m} := by
  refine ⟨(Set.univ : Set (Sym2 (Fin n))).ncard, ?_⟩
  rintro m ⟨G, -, rfl⟩
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

def Has (q n e : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧ ¬ G.Colorable q ∧
    (∀ x y, G.Adj x y → (G.deleteEdges {s(x, y)}).Colorable q) ∧ (∀ v, ∃ w, G.Adj v w) ∧
    e ≤ G.edgeSet.ncard

lemma colorable_succ {V : Type*} [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {x y : V}
    (h : (G.deleteEdges {s(x, y)}).Colorable q) : G.Colorable (q + 1) := by
  obtain ⟨φ⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if v = x then Fin.last q else (φ v).castSucc) ?_⟩
  intro u v huv
  by_cases hu : u = x <;> by_cases hv : v = x
  · exact absurd (hu.trans hv.symm) huv.ne
  · simp only [hu, hv, if_true, if_false]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [hu, hv, if_true, if_false]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [hu, hv, if_false]
    intro he
    refine φ.valid (v := u) (w := v) ?_ (Fin.castSucc_injective _ he)
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun h => hu h.1, fun h => hv h.2⟩

lemma has_le {q n e : ℕ} (hn : 0 < n) (h : Has q n e) : e ≤ f (q + 1) n := by
  classical
  obtain ⟨V, _, G, hV, h1, h2, h3, h4⟩ := h
  let ψ : Fin n ≃ V := (Fintype.equivFinOfCardEq hV).symm
  let G' : SimpleGraph (Fin n) := G.comap ψ
  have hadj : ∀ a b, G'.Adj a b ↔ G.Adj (ψ a) (ψ b) := fun a b => Iff.rfl
  let too : G' →g G := ⟨ψ, fun h => h⟩
  let fro : G →g G' := ⟨ψ.symm, by
    intro a b hab
    rw [hadj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hab⟩
  have hcrit : IsCritical (q + 1) G' := by
    constructor
    · have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := G') (n := q)).2
      rw [Nat.cast_add, Nat.cast_one]
      refine this ⟨?_, fun hc => h1 (hc.of_hom fro)⟩
      obtain ⟨w, hw⟩ := h3 (ψ ⟨0, hn⟩)
      exact (colorable_succ (h2 _ _ hw)).of_hom too
    · intro H hH
      have : ∃ a b, G'.Adj a b ∧ ¬ H.Adj a b := by
        by_contra! hall
        apply hH
        have hadj' : H.Adj = G'.Adj := by
          funext a b
          exact propext ⟨fun h => H.adj_sub h, hall a b⟩
        refine SimpleGraph.Subgraph.ext ?_ hadj'
        ext a
        simp only [SimpleGraph.Subgraph.verts_top, Set.mem_univ, iff_true]
        obtain ⟨w, hw⟩ := h3 (ψ a)
        have hw' : G'.Adj a (ψ.symm w) := by
          rw [hadj, Equiv.apply_symm_apply]; exact hw
        exact H.edge_vert (hall _ _ hw')
      obtain ⟨a, b, hab, hn'⟩ := this
      have hcol : H.coe.Colorable q := by
        refine (h2 _ _ hab).of_hom ⟨fun v => ψ v.1, ?_⟩
        intro u v huv
        have huv' : H.Adj u.1 v.1 := huv
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨H.adj_sub huv', ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, ψ.injective.eq_iff]
        rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
        · exact hn' (p1 ▸ p2 ▸ huv')
        · exact hn' (p1 ▸ p2 ▸ huv'.symm)
      calc H.coe.chromaticNumber ≤ (q : ℕ∞) := hcol.chromaticNumber_le
        _ < ((q + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self q
  refine h4.trans ?_
  have hcard : G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
    have hsub : G.edgeSet ⊆ Sym2.map ψ '' G'.edgeSet := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro hab
        refine ⟨s(ψ.symm a, ψ.symm b), ?_, by simp⟩
        rw [SimpleGraph.mem_edgeSet, hadj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hab
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  exact hcard.trans (le_csSup (f_bdd _ _) ⟨G', hcrit, rfl⟩)

lemma has_extract {q : ℕ} {X : Type} [Fintype X] (G : SimpleGraph X) (F : Finset (Sym2 X))
    (h1 : ¬ G.Colorable (q + 1))
    (h2 : ∀ f ∈ F, f ∈ G.edgeSet ∧ (G.deleteEdges {f}).Colorable (q + 1)) :
    ∃ n ≤ Fintype.card X, Has (q + 1) n F.card := by
  classical
  obtain ⟨H, hle, hH⟩ := exists_minimal_le_of_wellFoundedLT
    (fun K : SimpleGraph X => ¬ K.Colorable (q + 1)) G h1
  have hdel : ∀ x y, H.Adj x y → (H.deleteEdges {s(x, y)}).Colorable (q + 1) := by
    intro x y hxy
    by_contra hn
    have := hH.2 hn (SimpleGraph.deleteEdges_le _) hxy
    rw [SimpleGraph.deleteEdges_adj] at this
    exact this.2 rfl
  let S : Set X := {v | ∃ w, H.Adj v w}
  let K : SimpleGraph S := H.induce S
  have hK : ∀ a b : S, K.Adj a b ↔ H.Adj a b := fun a b => Iff.rfl
  refine ⟨Fintype.card S, Fintype.card_subtype_le _, S, inferInstance, K, rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    apply hH.1
    refine ⟨SimpleGraph.Coloring.mk (fun v => if hv : v ∈ S then φ ⟨v, hv⟩ else 0) ?_⟩
    intro u v huv
    have hu : u ∈ S := ⟨v, huv⟩
    have hv : v ∈ S := ⟨u, huv.symm⟩
    simp only [hu, hv, dif_pos]
    exact φ.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
  · intro x y hxy
    refine (hdel x y hxy).of_hom ⟨Subtype.val, ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv ⊢
    refine ⟨huv.1, fun h => huv.2 ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff] at h ⊢
    exact h
  · rintro ⟨v, w, hvw⟩
    exact ⟨⟨w, v, hvw.symm⟩, hvw⟩
  · have hsub : (F : Set (Sym2 X)) ⊆ Sym2.map Subtype.val '' K.edgeSet := by
      intro e he
      obtain ⟨heG, hcol⟩ := h2 e he
      have heH : e ∈ H.edgeSet := by
        by_contra hn
        apply hH.1
        refine hcol.mono_left ?_
        intro u v huv
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hle huv, fun h => hn ?_⟩
        rw [Set.mem_singleton_iff] at h
        rw [← h]
        exact huv
      revert heH
      induction e using Sym2.ind with
      | _ a b =>
        intro hab
        exact ⟨s(⟨a, b, hab⟩, ⟨b, a, H.adj_symm hab⟩), hab, rfl⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

lemma crit_from {V : Type*} {q : ℕ} {G : SimpleGraph V} (h : IsCritical (q + 1) G) :
    ¬ G.Colorable q ∧ ∀ x y, G.Adj x y → (G.deleteEdges {s(x, y)}).Colorable q := by
  constructor
  · intro hc
    have := hc.chromaticNumber_le
    rw [h.1] at this
    have h' : q + 1 ≤ q := by exact_mod_cast this
    omega
  · intro x y hxy
    let H : G.Subgraph := (⊤ : G.Subgraph).deleteEdges {s(x, y)}
    have hne : H ≠ ⊤ := by
      intro he
      have : H.Adj x y := by rw [he]; exact hxy
      simp only [H, SimpleGraph.Subgraph.deleteEdges_adj] at this
      exact this.2 rfl
    have hlt := h.2 H hne
    have hcol : H.coe.Colorable q := by
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
      rw [Nat.cast_add, Nat.cast_one] at hlt
      exact Order.le_of_lt_add_one hlt
    refine hcol.of_hom ⟨fun v => ⟨v, trivial⟩, ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    simp only [H, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteEdges_adj]
    exact ⟨huv.1, huv.2⟩

inductive WR {V : Type} {q : ℕ} (R : V → V → Prop) (L : V → Fin q → Prop) :
    Fin q ⊕ V → Fin q ⊕ V → Prop
  | tt (a b : Fin q) : a ≠ b → WR R L (.inl a) (.inl b)
  | tv (a : Fin q) (v : V) : ¬ L v a → WR R L (.inl a) (.inr v)
  | vv (u v : V) : R u v → WR R L (.inr u) (.inr v)

def wrapG {V : Type} {q : ℕ} (R : V → V → Prop) (L : V → Fin q → Prop) :
    SimpleGraph (Fin q ⊕ V) :=
  SimpleGraph.fromRel (WR R L)

lemma wrapG_adj {V : Type} {q : ℕ} {R : V → V → Prop} {L : V → Fin q → Prop} {x y : Fin q ⊕ V} :
    (wrapG R L).Adj x y ↔ x ≠ y ∧ (WR R L x y ∨ WR R L y x) := Iff.rfl

lemma wrap_to {V : Type} {q : ℕ} {R : V → V → Prop} {L : V → Fin q → Prop}
    (irr : ∀ v, ¬ R v v) (hc : (wrapG R L).Colorable q) :
    ∃ c : V → Fin q, (∀ v, L v (c v)) ∧ ∀ u v, R u v → c u ≠ c v := by
  obtain ⟨φ⟩ := hc
  have inj : Function.Injective (fun a : Fin q => φ (.inl a)) := by
    intro a b hab
    by_contra hne
    refine φ.valid (v := .inl a) (w := .inl b) ?_ hab
    rw [wrapG_adj]
    exact ⟨by simpa using hne, Or.inl (WR.tt a b hne)⟩
  have bij := Finite.injective_iff_bijective.1 inj
  let σ := Equiv.ofBijective _ bij
  have hσ : ∀ a, σ a = φ (.inl a) := fun a => rfl
  refine ⟨fun v => σ.symm (φ (.inr v)), fun v => ?_, fun u v huv h => ?_⟩
  · by_contra hv
    have := φ.valid (v := .inl (σ.symm (φ (.inr v)))) (w := .inr v) (by
      rw [wrapG_adj]
      exact ⟨by simp, Or.inl (WR.tv _ v hv)⟩)
    rw [← hσ, Equiv.apply_symm_apply] at this
    exact this rfl
  · have h' := σ.symm.injective h
    refine φ.valid (v := .inr u) (w := .inr v) ?_ h'
    rw [wrapG_adj]
    refine ⟨?_, Or.inl (WR.vv u v huv)⟩
    intro he
    rw [Sum.inr.injEq] at he
    exact irr v (he ▸ huv)

lemma wrap_from {V : Type} {q : ℕ} {R : V → V → Prop} {L : V → Fin q → Prop} (u₀ v₀ : V)
    (c : V → Fin q) (h1 : ∀ v, L v (c v))
    (h2 : ∀ u v, R u v → ¬ (u = u₀ ∧ v = v₀) → c u ≠ c v) :
    ((wrapG R L).deleteEdges {s(.inr u₀, .inr v₀)}).Colorable q := by
  have key : ∀ x y, WR R L x y → ¬ (x = .inr u₀ ∧ y = .inr v₀) →
      Sum.elim id c x ≠ Sum.elim id c y := by
    rintro _ _ (⟨a, b, h⟩ | ⟨a, v, h⟩ | ⟨u, v, h⟩) hn
    · simpa using h
    · intro he
      simp only [Sum.elim_inl, id, Sum.elim_inr] at he
      exact h (he ▸ h1 v)
    · exact h2 u v h (by simpa using hn)
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim id c) ?_⟩
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj, wrapG_adj] at hxy
  obtain ⟨⟨-, h | h⟩, hn⟩ := hxy
  · exact key x y h (fun ⟨a, b⟩ => hn (by simp [a, b]))
  · exact (key y x h (fun ⟨a, b⟩ => hn (by simp [a, b]))).symm

inductive GV (V J : Type) (d : J → ℕ) : Type
  | b (v : V) : GV V J d
  | y (j : J) (s : Fin (d j + 1)) : GV V J d
  | k (j : J) (s : Fin (d j)) : GV V J d
  | l (j : J) (s : Fin (d j)) : GV V J d
  | z (j : J) (s : Fin (d j)) : GV V J d

def other {h : ℕ} (c : Fin (h + 3)) : Fin (h + 3) := if c = 0 then 1 else 0

inductive GR {V J : Type} {d : J → ℕ} {h : ℕ} (R : V → V → Prop)
    (lit : ∀ j, Fin (d j) → V × Fin (h + 3)) : GV V J d → GV V J d → Prop
  | base (u v) : R u v → GR R lit (.b u) (.b v)
  | ku (j s) : GR R lit (.k j s) (.b (lit j s).1)
  | lk (j s) : GR R lit (.l j s) (.k j s)
  | zl (j s) : GR R lit (.z j s) (.l j s)
  | zy (j s) : GR R lit (.z j s) (.y j s.castSucc)
  | zy' (j s) : GR R lit (.z j s) (.y j s.succ)

def GLi {V J : Type} {d : J → ℕ} {h : ℕ} (L : V → Fin (h + 3) → Prop)
    (lit : ∀ j, Fin (d j) → V × Fin (h + 3)) : GV V J d → Fin (h + 3) → Prop
  | .b v, a => L v a
  | .y j s, a => (a = 0 ∨ a = 1) ∧ (s = 0 → a = 1) ∧ (s = Fin.last _ → a = 0)
  | .k j s, a => a = (lit j s).2 ∨ a = other (lit j s).2
  | .l j s, a => a = other (lit j s).2 ∨ a = 2
  | .z _ _, a => a = 0 ∨ a = 1 ∨ a = 2

lemma n01 {h : ℕ} : (0 : Fin (h + 3)) ≠ 1 := by simp [Fin.ext_iff]
lemma n02 {h : ℕ} : (0 : Fin (h + 3)) ≠ 2 := by
  have : 2 % (h + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, Fin.val_two, this]
lemma n12 {h : ℕ} : (1 : Fin (h + 3)) ≠ 2 := by
  have : 2 % (h + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Fin.ext_iff, Fin.val_two, this]

lemma other_ne {h : ℕ} (c : Fin (h + 3)) : other c ≠ c := by
  unfold other
  split_ifs with hc
  · rw [hc]; exact n01.symm
  · exact fun h => hc h.symm

lemma other_ne_two {h : ℕ} (c : Fin (h + 3)) : other c ≠ 2 := by
  unfold other
  split_ifs with hc
  · exact n12
  · exact n02

section
variable {V J : Type} {d : J → ℕ} {h : ℕ} {R : V → V → Prop} {L : V → Fin (h + 3) → Prop}
  {lit : ∀ j, Fin (d j) → V × Fin (h + 3)}

lemma gad_to {c : GV V J d → Fin (h + 3)} (h1 : ∀ v, GLi L lit v (c v))
    (h2 : ∀ u v, GR R lit u v → c u ≠ c v) (j : J) :
    ∃ s, c (.b (lit j s).1) ≠ (lit j s).2 := by
  by_contra! hall
  have key : ∀ s : Fin (d j + 1), c (.y j s) = 1 := by
    intro s
    induction s using Fin.induction with
    | zero => exact (h1 (.y j 0)).2.1 rfl
    | succ s ih =>
      have a1 : c (.k j s) = other (lit j s).2 := by
        rcases h1 (.k j s) with e | e
        · exact absurd (e.trans (hall s).symm) (h2 _ _ (GR.ku j s))
        · exact e
      have a2 : c (.l j s) = 2 := by
        rcases h1 (.l j s) with e | e
        · exact absurd (e.trans a1.symm) (h2 _ _ (GR.lk j s))
        · exact e
      have a3 : c (.z j s) = 0 := by
        rcases h1 (.z j s) with e | e | e
        · exact e
        · exact absurd (e.trans ih.symm) (h2 _ _ (GR.zy j s))
        · exact absurd (e.trans a2.symm) (h2 _ _ (GR.zl j s))
      rcases (h1 (.y j s.succ)).1 with e | e
      · exact absurd (a3.trans e.symm) (h2 _ _ (GR.zy' j s))
      · exact e
  have := (h1 (.y j (Fin.last _))).2.2 rfl
  rw [key] at this
  exact n01 this.symm

noncomputable def gext (c : V → Fin (h + 3)) (lit : ∀ j, Fin (d j) → V × Fin (h + 3))
    (s₀ : ∀ j, Fin (d j)) : GV V J d → Fin (h + 3)
  | .b v => c v
  | .y j s => if s.val ≤ (s₀ j).val then 1 else 0
  | .k j s => if c (lit j s).1 = (lit j s).2 then other (lit j s).2 else (lit j s).2
  | .l j s => if c (lit j s).1 = (lit j s).2 then 2 else other (lit j s).2
  | .z j s => if c (lit j s).1 = (lit j s).2 then (if s.val < (s₀ j).val then 0 else 1) else 2

lemma gad_from (c : V → Fin (h + 3)) (u₀ v₀ : V) (h1 : ∀ v, L v (c v))
    (h2 : ∀ u v, R u v → ¬ (u = u₀ ∧ v = v₀) → c u ≠ c v)
    (h3 : ∀ j, ∃ s, c (lit j s).1 ≠ (lit j s).2) :
    ∃ c' : GV V J d → Fin (h + 3), (∀ v, GLi L lit v (c' v)) ∧
      ∀ u v, GR R lit u v → ¬ (u = .b u₀ ∧ v = .b v₀) → c' u ≠ c' v := by
  choose s₀ hs₀ using h3
  refine ⟨gext c lit s₀, ?_, ?_⟩
  · rintro (v | ⟨j, s⟩ | ⟨j, s⟩ | ⟨j, s⟩ | ⟨j, s⟩)
    · exact h1 v
    · refine ⟨?_, ?_, ?_⟩
      · simp only [gext]; split_ifs <;> simp
      · rintro rfl; simp [gext]
      · rintro rfl
        have := (s₀ j).isLt
        simp only [gext, Fin.val_last]
        rw [if_neg (by omega)]
    · simp only [gext, GLi]; split_ifs <;> simp
    · simp only [gext, GLi]; split_ifs <;> simp
    · simp only [gext, GLi]; split_ifs <;> simp
  · rintro _ _ (⟨u, v, h⟩ | ⟨j, s⟩ | ⟨j, s⟩ | ⟨j, s⟩ | ⟨j, s⟩ | ⟨j, s⟩) hn
    · exact h2 u v h (by simpa using hn)
    · simp only [gext]
      split_ifs with e
      · rw [e]; exact other_ne _
      · exact fun h => e h.symm
    · simp only [gext]
      split_ifs with e
      · exact (other_ne_two _).symm
      · exact other_ne _
    · simp only [gext]
      split_ifs with e e'
      · exact n02
      · exact n12
      · exact (other_ne_two _).symm
    all_goals
      have hs : c (lit j s).1 = (lit j s).2 → s.val ≠ (s₀ j).val := by
        intro e he
        exact hs₀ j (by rw [← Fin.ext he]; exact e)
      simp only [gext, Fin.val_castSucc, Fin.val_succ]
      split_ifs with e e1 e2 e3 e4 <;>
        first
        | exact n01
        | exact n01.symm
        | exact n12.symm
        | exact n02.symm
        | (exfalso; have := hs e; omega)
end

def gvEquiv (V J : Type) (d : J → ℕ) :
    GV V J d ≃ V ⊕ (Σ j, Fin (d j + 1)) ⊕ (Σ j, Fin (d j)) ⊕ (Σ j, Fin (d j)) ⊕
      (Σ j, Fin (d j)) where
  toFun
    | .b v => .inl v
    | .y j s => .inr (.inl ⟨j, s⟩)
    | .k j s => .inr (.inr (.inl ⟨j, s⟩))
    | .l j s => .inr (.inr (.inr (.inl ⟨j, s⟩)))
    | .z j s => .inr (.inr (.inr (.inr ⟨j, s⟩)))
  invFun
    | .inl v => .b v
    | .inr (.inl ⟨j, s⟩) => .y j s
    | .inr (.inr (.inl ⟨j, s⟩)) => .k j s
    | .inr (.inr (.inr (.inl ⟨j, s⟩))) => .l j s
    | .inr (.inr (.inr (.inr ⟨j, s⟩))) => .z j s
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

theorem clauses (V J : Type) [Fintype V] [Fintype J] (d : J → ℕ) (h : ℕ) (R : V → V → Prop)
    (irr : ∀ v, ¬ R v v) (L : V → Fin (h + 3) → Prop)
    (lit : ∀ j, Fin (d j) → V × Fin (h + 3)) :
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X) (i : V → X), Function.Injective i ∧
      Fintype.card X = h + 3 + Fintype.card V + ∑ j, (4 * d j + 1) ∧
      (∀ u v, R u v → G.Adj (i u) (i v)) ∧
      (G.Colorable (h + 3) → ∃ c : V → Fin (h + 3), (∀ v, L v (c v)) ∧
        (∀ u v, R u v → c u ≠ c v) ∧ ∀ j, ∃ s, c (lit j s).1 ≠ (lit j s).2) ∧
      ∀ u₀ v₀, (∃ c : V → Fin (h + 3), (∀ v, L v (c v)) ∧
        (∀ u v, R u v → ¬ (u = u₀ ∧ v = v₀) → c u ≠ c v) ∧
        ∀ j, ∃ s, c (lit j s).1 ≠ (lit j s).2) →
        (G.deleteEdges {s(i u₀, i v₀)}).Colorable (h + 3) := by
  let _ : Fintype (GV V J d) := Fintype.ofEquiv _ (gvEquiv V J d).symm
  refine ⟨Fin (h + 3) ⊕ GV V J d, inferInstance, wrapG (GR R lit) (GLi L lit),
    fun v => .inr (.b v), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simpa using hab
  · rw [Fintype.card_sum, Fintype.card_congr (gvEquiv V J d)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · intro u v huv
    rw [wrapG_adj]
    refine ⟨?_, Or.inl (WR.vv _ _ (GR.base u v huv))⟩
    intro he
    simp only [Sum.inr.injEq, GV.b.injEq] at he
    exact irr v (he ▸ huv)
  · intro hc
    obtain ⟨c, h1, h2⟩ := wrap_to (by
      rintro v hv
      generalize hw : v = w at hv
      rw [← hw] at hv
      cases hv with
      | base u v h => cases hw; exact irr _ h) hc
    exact ⟨fun v => c (.b v), fun v => h1 (.b v), fun u v huv => h2 _ _ (GR.base u v huv),
      gad_to h1 h2⟩
  · rintro u₀ v₀ ⟨c, h1, h2, h3⟩
    obtain ⟨c', k1, k2⟩ := gad_from (lit := lit) c u₀ v₀ h1 h2 h3
    exact wrap_from _ _ c' k1 k2

abbrev Ctl (m : ℕ) (Γ : Type) : Type := Fin m ⊕ Fin m ⊕ Γ

inductive VX (T B P Γ : Type) (m : ℕ) : Type
  | q (e : T) : VX T B P Γ m
  | r (β : B) (x : Ctl m Γ) : VX T B P Γ m
  | w (β : B) (a a' : Fin m) : VX T B P Γ m
  | p (x : P) (a a' : Fin m) : VX T B P Γ m

def vxEquiv (T B P Γ : Type) (m : ℕ) :
    VX T B P Γ m ≃ T ⊕ (B × Ctl m Γ) ⊕ (B × Fin m × Fin m) ⊕ (P × Fin m × Fin m) where
  toFun
    | .q e => .inl e
    | .r β x => .inr (.inl (β, x))
    | .w β a a' => .inr (.inr (.inl (β, a, a')))
    | .p x a a' => .inr (.inr (.inr (x, a, a')))
  invFun
    | .inl e => .q e
    | .inr (.inl (β, x)) => .r β x
    | .inr (.inr (.inl (β, a, a'))) => .w β a a'
    | .inr (.inr (.inr (x, a, a'))) => .p x a a'
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl

section
variable {h m : ℕ} {T B P Γ : Type} {bl : P → B} {co : P → Fin (h + 3)} {E : P → P → Prop}
  {gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3)}

inductive RX (T : Type) (Γ : Type) (m : ℕ) (bl : P → B) (E : P → P → Prop) :
    VX T B P Γ m → VX T B P Γ m → Prop
  | wr (β a a') : RX T Γ m bl E (.w β a a') (.r β (.inl a))
  | ws (β a a') : RX T Γ m bl E (.w β a a') (.r β (.inr (.inl a')))
  | wg (β a a' g) : RX T Γ m bl E (.w β a a') (.r β (.inr (.inr g)))
  | pw (x a a') : RX T Γ m bl E (.p x a a') (.w (bl x) a a')
  | pp (x y a a' b b') : E x y → RX T Γ m bl E (.p x a a') (.p y b b')

def LX (co : P → Fin (h + 3)) : VX T B P Γ m → Fin (h + 3) → Prop
  | .q _, c => c = 0 ∨ c = 1
  | .r _ _, _ => True
  | .w _ _ _, _ => True
  | .p x _ _, c => c = 0 ∨ c = co x

def okc (gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3)) (i z : Fin (h + 3)) :
    Ctl m Γ → Fin (h + 3) → Prop
  | .inl _, c => c = 0 ∨ c = i
  | .inr (.inl _), c => c = z ∨ c = i
  | .inr (.inr g), c => c = gc i z g

def md [DecidableEq B] (β γ : B) (M N : Fin (h + 3) × Fin (h + 3) × Fin m × Fin m) (δ : B) :
    Option (Fin (h + 3) × Fin (h + 3) × Fin m × Fin m) :=
  if δ = β then some M else if δ = γ then some N else none

def cc (gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3)) :
    Option (Fin (h + 3) × Fin (h + 3) × Fin m × Fin m) → Ctl m Γ → Fin (h + 3)
  | none, _ => 1
  | some (i, _, a, _), .inl b => if b = a then 0 else i
  | some (i, z, _, a'), .inr (.inl b) => if b = a' then z else i
  | some (i, z, _, _), .inr (.inr g) => gc i z g

def cw : Option (Fin (h + 3) × Fin (h + 3) × Fin m × Fin m) → Fin m → Fin m → Fin (h + 3)
  | none, _, _ => 0
  | some (i, z, a, a'), b, b' => if b = a then (if b' = a' then i else z) else 0

lemma cw_eq {M : Option (Fin (h + 3) × Fin (h + 3) × Fin m × Fin m)} {b b' : Fin m}
    {k : Fin (h + 3)} (hk : k ≠ 0) (he : cw M b b' = k) :
    ∃ i z a a', M = some (i, z, a, a') ∧ (k = z ∨ (k = i ∧ b = a ∧ b' = a')) := by
  rcases M with _ | ⟨i, z, a, a'⟩
  · exact absurd he.symm hk
  · refine ⟨i, z, a, a', rfl, ?_⟩
    simp only [cw] at he
    split_ifs at he with h1 h2
    · exact Or.inr ⟨he.symm, h1, h2⟩
    · exact Or.inl he.symm
    · exact absurd he.symm hk

lemma cw_cc (hg : ∀ i z g, i ≠ 0 → z ≠ 0 → i ≠ z →
      gc i z g ≠ 0 ∧ gc i z g ≠ i ∧ gc i z g ≠ z)
    {M : Option (Fin (h + 3) × Fin (h + 3) × Fin m × Fin m)}
    (hM : ∀ i z a a', M = some (i, z, a, a') → i ≠ 0 ∧ z ≠ 0 ∧ i ≠ z) (b b' : Fin m) :
    cw M b b' ≠ cc gc M (.inl b) ∧ cw M b b' ≠ cc gc M (.inr (.inl b')) ∧
      ∀ g, cw M b b' ≠ cc gc M (.inr (.inr g)) := by
  rcases M with _ | ⟨i, z, a, a'⟩
  · exact ⟨n01, n01, fun _ => n01⟩
  · obtain ⟨h1, h2, h3⟩ := hM i z a a' rfl
    simp only [cw, cc]
    refine ⟨?_, ?_, fun g => ?_⟩
    · split_ifs <;> first | exact h1 | exact h2 | exact h1.symm
    · split_ifs <;> first | exact h3 | exact h3.symm | exact h2.symm | exact h1.symm
    · obtain ⟨k1, k2, k3⟩ := hg i z g h1 h2 h3
      split_ifs
      · exact k2.symm
      · exact k3.symm
      · exact k1.symm

lemma cc_ok (i z : Fin (h + 3)) (a a' : Fin m) (x : Ctl m Γ) :
    okc gc i z x (cc gc (some (i, z, a, a')) x) := by
  rcases x with b | b | g
  · simp only [okc, cc]; split_ifs <;> simp
  · simp only [okc, cc]; split_ifs <;> simp
  · rfl
end

section
variable {h m : ℕ} {B P Γ : Type} {bl : P → B} {co : P → Fin (h + 3)} {E : Finset (P × P)}
  {gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3)} {z₁ z₂ : P × P → Fin (h + 3)}

def sd (e : P × P) (σ : Bool) : P := if σ then e.1 else e.2

def zz (z₁ z₂ : P × P → Fin (h + 3)) (e : P × P) (σ : Bool) : Fin (h + 3) :=
  if σ then z₁ e else z₂ e

abbrev CJ (h m : ℕ) (Γ : Type) (E : Finset (P × P)) : Type :=
  Unit ⊕ (E × Bool × Ctl m Γ × Fin (h + 3)) ⊕ (E × Bool × Bool)

def dJ (h m : ℕ) (Γ : Type) (E : Finset (P × P)) : CJ h m Γ E → ℕ
  | .inl _ => E.card
  | .inr (.inl _) => 2
  | .inr (.inr _) => m + 1

def ctl (τ : Bool) (a : Fin m) : Ctl m Γ := if τ then .inl a else .inr (.inl a)

open Classical in
noncomputable def lJ (bl : P → B) (co : P → Fin (h + 3))
    (gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3)) (z₁ z₂ : P × P → Fin (h + 3)) :
    ∀ j : CJ h m Γ E, Fin (dJ h m Γ E j) → VX E B P Γ m × Fin (h + 3)
  | .inl _ => fun s => (.q (E.equivFin.symm s), 0)
  | .inr (.inl (e, σ, x, c)) =>
      if okc gc (co (sd e.1 σ)) (zz z₁ z₂ e.1 σ) x c then ![(.q e, 0), (.q e, 1)]
      else ![(.q e, 1), (.r (bl (sd e.1 σ)) x, c)]
  | .inr (.inr (e, σ, τ)) =>
      Fin.cons (.q e, 1) (fun a => (.r (bl (sd e.1 σ)) (ctl τ a), co (sd e.1 σ)))

lemma lJ_pos {e : E} {σ : Bool} {x : Ctl m Γ} {c : Fin (h + 3)}
    (hok : okc gc (co (sd e.1 σ)) (zz z₁ z₂ e.1 σ) x c) :
    lJ bl co gc z₁ z₂ (.inr (.inl (e, σ, x, c)) : CJ h m Γ E) =
      (![(.q e, 0), (.q e, 1)] : Fin 2 → VX E B P Γ m × Fin (h + 3)) := if_pos hok

lemma lJ_neg {e : E} {σ : Bool} {x : Ctl m Γ} {c : Fin (h + 3)}
    (hok : ¬ okc gc (co (sd e.1 σ)) (zz z₁ z₂ e.1 σ) x c) :
    lJ bl co gc z₁ z₂ (.inr (.inl (e, σ, x, c)) : CJ h m Γ E) =
      (![(.q e, 1), (.r (bl (sd e.1 σ)) x, c)] : Fin 2 → VX E B P Γ m × Fin (h + 3)) := if_neg hok

lemma side {c : VX E B P Γ m → Fin (h + 3)}
    (hg : ∀ i z k, i ≠ 0 → z ≠ 0 → i ≠ z → k ≠ 0 → k ≠ i → k ≠ z → ∃ g, gc i z g = k)
    (hco : ∀ x, co x ≠ 0)
    (h1 : ∀ v, LX co v (c v)) (h2 : ∀ u v, RX E Γ m bl (fun x y => (x, y) ∈ E) u v → c u ≠ c v)
    (h3 : ∀ j : CJ h m Γ E, ∃ s, c (lJ bl co gc z₁ z₂ j s).1 ≠ (lJ bl co gc z₁ z₂ j s).2)
    (e : E) (he : c (.q e) = 1) (σ : Bool) (hz : zz z₁ z₂ e.1 σ ≠ 0)
    (hz' : zz z₁ z₂ e.1 σ ≠ co (sd e.1 σ)) :
    ∃ a a', c (.p (sd e.1 σ) a a') = 0 := by
  have ok : ∀ x, okc gc (co (sd e.1 σ)) (zz z₁ z₂ e.1 σ) x (c (.r (bl (sd e.1 σ)) x)) := by
    intro x
    by_contra hn
    obtain ⟨s, hs⟩ := h3 (.inr (.inl (e, σ, x, c (.r (bl (sd e.1 σ)) x))))
    rw [lJ_neg hn] at hs
    change Fin 2 at s
    fin_cases s
    · exact hs he
    · exact hs rfl
  have ex : ∀ τ, ∃ a, c (.r (bl (sd e.1 σ)) (ctl τ a)) ≠ co (sd e.1 σ) := by
    intro τ
    obtain ⟨s, hs⟩ := h3 (.inr (.inr (e, σ, τ)))
    simp only [lJ] at hs
    change Fin (m + 1) at s
    induction s using Fin.cases with
    | zero => exact absurd he hs
    | succ a => exact ⟨a, hs⟩
  obtain ⟨a, ha⟩ := ex true
  obtain ⟨a', ha'⟩ := ex false
  have ka : c (.r (bl (sd e.1 σ)) (.inl a)) = 0 := (ok (.inl a)).resolve_right ha
  have ka' : c (.r (bl (sd e.1 σ)) (.inr (.inl a'))) = zz z₁ z₂ e.1 σ :=
    (ok (.inr (.inl a'))).resolve_right ha'
  have kw : c (.w (bl (sd e.1 σ)) a a') = co (sd e.1 σ) := by
    by_contra hne
    obtain ⟨g, hgk⟩ := hg (co (sd e.1 σ)) (zz z₁ z₂ e.1 σ) (c (.w (bl (sd e.1 σ)) a a'))
      (hco _) hz hz'.symm (fun h => h2 _ _ (RX.wr _ a a') (h.trans ka.symm)) hne
      (fun h => h2 _ _ (RX.ws _ a a') (h.trans ka'.symm))
    exact h2 _ _ (RX.wg _ a a' g) (hgk.symm.trans (ok (.inr (.inr g))).symm)
  refine ⟨a, a', (h1 (.p (sd e.1 σ) a a')).resolve_right fun h => ?_⟩
  exact h2 _ _ (RX.pw _ a a') (h.trans kw.symm)

open Classical in
noncomputable def big (bl : P → B) (co : P → Fin (h + 3))
    (gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3)) (z₁ z₂ : P × P → Fin (h + 3)) (e : E)
    (a a' b b' : Fin m) : VX E B P Γ m → Fin (h + 3)
  | .q e' => if e' = e then 1 else 0
  | .r β x => cc gc (md (bl e.1.1) (bl e.1.2) (co e.1.1, z₁ e.1, a, a') (co e.1.2, z₂ e.1, b, b') β) x
  | .w β d d' => cw (md (bl e.1.1) (bl e.1.2) (co e.1.1, z₁ e.1, a, a') (co e.1.2, z₂ e.1, b, b') β) d d'
  | .p x d d' => if cw (md (bl e.1.1) (bl e.1.2) (co e.1.1, z₁ e.1, a, a')
      (co e.1.2, z₂ e.1, b, b') (bl x)) d d' = co x then 0 else co x

lemma big_ok (hco : ∀ x, co x ≠ 0)
    (hg : ∀ i z g, i ≠ 0 → z ≠ 0 → i ≠ z → gc i z g ≠ 0 ∧ gc i z g ≠ i ∧ gc i z g ≠ z)
    (hE : ∀ e ∈ E, bl e.1 ≠ bl e.2 ∧ co e.1 ≠ co e.2)
    (hz₁ : ∀ e ∈ E, z₁ e ≠ 0 ∧ z₁ e ≠ co e.1) (hz₂ : ∀ e ∈ E, z₂ e ≠ 0 ∧ z₂ e ≠ co e.2)
    (s1 : ∀ e ∈ E, ∀ e' ∈ E, bl e'.1 = bl e.1 → (co e'.1 = z₁ e ∨ co e'.1 = co e.1) →
      bl e'.2 = bl e.2 → (co e'.2 = z₂ e ∨ co e'.2 = co e.2) → e' = e)
    (s2 : ∀ e ∈ E, ∀ e' ∈ E, bl e'.1 = bl e.2 → (co e'.1 = z₂ e ∨ co e'.1 = co e.2) →
      bl e'.2 = bl e.1 → (co e'.2 = z₁ e ∨ co e'.2 = co e.1) → False)
    (e : E) (a a' b b' : Fin m) :
    (∀ v, LX co v (big bl co gc z₁ z₂ e a a' b b' v)) ∧
    (∀ u v, RX E Γ m bl (fun x y => (x, y) ∈ E) u v →
      ¬ (u = .p e.1.1 a a' ∧ v = .p e.1.2 b b') →
      big bl co gc z₁ z₂ e a a' b b' u ≠ big bl co gc z₁ z₂ e a a' b b' v) ∧
    ∀ j : CJ h m Γ E, ∃ s, big bl co gc z₁ z₂ e a a' b b' (lJ bl co gc z₁ z₂ j s).1 ≠
      (lJ bl co gc z₁ z₂ j s).2 := by
  classical
  obtain ⟨e, heE⟩ := e
  have hM : ∀ β i z d d', md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b') β =
      some (i, z, d, d') → (β = bl e.1 ∧ i = co e.1 ∧ z = z₁ e ∧ d = a ∧ d' = a') ∨
        (β = bl e.2 ∧ i = co e.2 ∧ z = z₂ e ∧ d = b ∧ d' = b') := by
    intro β i z d d' hh
    unfold md at hh
    split_ifs at hh with q1 q2
    · simp only [Option.some.injEq, Prod.mk.injEq] at hh
      exact Or.inl ⟨q1, hh.1.symm, hh.2.1.symm, hh.2.2.1.symm, hh.2.2.2.symm⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hh
      exact Or.inr ⟨q2, hh.1.symm, hh.2.1.symm, hh.2.2.1.symm, hh.2.2.2.symm⟩
  have hM' : ∀ β i z d d', md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b') β =
      some (i, z, d, d') → i ≠ 0 ∧ z ≠ 0 ∧ i ≠ z := by
    intro β i z d d' hh
    rcases hM β i z d d' hh with ⟨-, rfl, rfl, -, -⟩ | ⟨-, rfl, rfl, -, -⟩
    · exact ⟨hco _, (hz₁ e heE).1, (hz₁ e heE).2.symm⟩
    · exact ⟨hco _, (hz₂ e heE).1, (hz₂ e heE).2.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (e' | ⟨β, x⟩ | ⟨β, d, d'⟩ | ⟨x, d, d'⟩)
    · simp only [LX, big]; split_ifs <;> simp
    · trivial
    · trivial
    · simp only [LX, big]; split_ifs <;> simp
  · rintro _ _ (⟨β, d, d'⟩ | ⟨β, d, d'⟩ | ⟨β, d, d', g⟩ | ⟨x, d, d'⟩ | ⟨x, y, d, d', f, f', hxy⟩) hn
    · exact (cw_cc hg (hM' β) d d').1
    · exact (cw_cc hg (hM' β) d d').2.1
    · exact (cw_cc hg (hM' β) d d').2.2 g
    · simp only [big]
      split_ifs with q
      · rw [q]; exact (hco x).symm
      · exact fun h => q h.symm
    · simp only [big]
      split_ifs with q1 q2
      · exfalso
        obtain ⟨i, z, u, u', hu, hk⟩ := cw_eq (hco x) q1
        obtain ⟨i', z', v, v', hv, hk'⟩ := cw_eq (hco y) q2
        rcases hM _ _ _ _ _ hu with ⟨w1, rfl, rfl, rfl, rfl⟩ | ⟨w1, rfl, rfl, rfl, rfl⟩ <;>
        rcases hM _ _ _ _ _ hv with ⟨w2, rfl, rfl, rfl, rfl⟩ | ⟨w2, rfl, rfl, rfl, rfl⟩
        · exact (hE _ hxy).1 (w1.trans w2.symm)
        · have := s1 e heE (x, y) hxy w1 (hk.imp_right And.left) w2 (hk'.imp_right And.left)
          subst this
          apply hn
          have k1 := hk.resolve_left (hz₁ _ heE).2.symm
          have k2 := hk'.resolve_left (hz₂ _ heE).2.symm
          exact ⟨by rw [k1.2.1, k1.2.2], by rw [k2.2.1, k2.2.2]⟩
        · exact s2 e heE (x, y) hxy w1 (hk.imp_right And.left) w2 (hk'.imp_right And.left)
        · exact (hE _ hxy).1 (w1.trans w2.symm)
      · exact (hco y).symm
      · exact hco x
      · exact (hE _ hxy).2
  · rintro (_ | ⟨e', σ, x, c⟩ | ⟨e', σ, τ⟩)
    · refine ⟨E.equivFin ⟨e, heE⟩, ?_⟩
      simp [lJ, big]
    · by_cases hok : okc gc (co (sd e'.1 σ)) (zz z₁ z₂ e'.1 σ) x c
      · rw [lJ_pos hok]
        by_cases hq : big bl co gc z₁ z₂ ⟨e, heE⟩ a a' b b' (.q e' : VX E B P Γ m) = 0
        · refine ⟨(1 : Fin 2), ?_⟩
          change big bl co gc z₁ z₂ ⟨e, heE⟩ a a' b b' (.q e' : VX E B P Γ m) ≠ 1
          rw [hq]; exact n01
        · exact ⟨(0 : Fin 2), hq⟩
      · rw [lJ_neg hok]
        by_cases hq : e' = ⟨e, heE⟩
        · subst hq
          refine ⟨(1 : Fin 2), ?_⟩
          change big bl co gc z₁ z₂ ⟨e, heE⟩ a a' b b' (.r (bl (sd e σ)) x : VX E B P Γ m) ≠ c
          rintro rfl
          apply hok
          cases σ
          · have : md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b') (bl e.2) =
                some (co e.2, z₂ e, b, b') := by
              simp [md, (hE e heE).1.symm]
            simp only [big, sd, zz, Bool.false_eq_true, if_false, this]
            exact cc_ok _ _ _ _ _
          · have : md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b') (bl e.1) =
                some (co e.1, z₁ e, a, a') := by
              simp [md]
            simp only [big, sd, zz, if_true, this]
            exact cc_ok _ _ _ _ _
        · refine ⟨(0 : Fin 2), ?_⟩
          change big bl co gc z₁ z₂ ⟨e, heE⟩ a a' b b' (.q e' : VX E B P Γ m) ≠ 1
          simp only [big, if_neg hq]
          exact n01
    · by_cases hq : e' = ⟨e, heE⟩
      · subst hq
        cases σ
        · have hm : md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b') (bl e.2) =
                some (co e.2, z₂ e, b, b') := by
              simp [md, (hE e heE).1.symm]
          cases τ
          · refine ⟨Fin.succ b', ?_⟩
            change cc gc (md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b')
              (bl e.2)) (.inr (.inl b')) ≠ co e.2
            rw [hm]
            simp only [cc, if_true]
            exact (hz₂ e heE).2
          · refine ⟨Fin.succ b, ?_⟩
            change cc gc (md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b')
              (bl e.2)) (.inl b) ≠ co e.2
            rw [hm]
            simp only [cc, if_true]
            exact (hco _).symm
        · have hm : md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b') (bl e.1) =
                some (co e.1, z₁ e, a, a') := by
              simp [md]
          cases τ
          · refine ⟨Fin.succ a', ?_⟩
            change cc gc (md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b')
              (bl e.1)) (.inr (.inl a')) ≠ co e.1
            rw [hm]
            simp only [cc, if_true]
            exact (hz₁ e heE).2
          · refine ⟨Fin.succ a, ?_⟩
            change cc gc (md (bl e.1) (bl e.2) (co e.1, z₁ e, a, a') (co e.2, z₂ e, b, b')
              (bl e.1)) (.inl a) ≠ co e.1
            rw [hm]
            simp only [cc, if_true]
            exact (hco _).symm
      · refine ⟨(0 : Fin (m + 1)), ?_⟩
        change big bl co gc z₁ z₂ ⟨e, heE⟩ a a' b b' (.q e' : VX E B P Γ m) ≠ 1
        simp only [big, if_neg hq]
        exact n01

theorem tres [Fintype B] [Fintype P] [Fintype Γ] (hco : ∀ x, co x ≠ 0)
    (hg : ∀ i z g, i ≠ 0 → z ≠ 0 → i ≠ z → gc i z g ≠ 0 ∧ gc i z g ≠ i ∧ gc i z g ≠ z)
    (hg' : ∀ i z k, i ≠ 0 → z ≠ 0 → i ≠ z → k ≠ 0 → k ≠ i → k ≠ z → ∃ g, gc i z g = k)
    (hE : ∀ e ∈ E, bl e.1 ≠ bl e.2 ∧ co e.1 ≠ co e.2)
    (hz₁ : ∀ e ∈ E, z₁ e ≠ 0 ∧ z₁ e ≠ co e.1) (hz₂ : ∀ e ∈ E, z₂ e ≠ 0 ∧ z₂ e ≠ co e.2)
    (s1 : ∀ e ∈ E, ∀ e' ∈ E, bl e'.1 = bl e.1 → (co e'.1 = z₁ e ∨ co e'.1 = co e.1) →
      bl e'.2 = bl e.2 → (co e'.2 = z₂ e ∨ co e'.2 = co e.2) → e' = e)
    (s2 : ∀ e ∈ E, ∀ e' ∈ E, bl e'.1 = bl e.2 → (co e'.1 = z₂ e ∨ co e'.1 = co e.2) →
      bl e'.2 = bl e.1 → (co e'.2 = z₁ e ∨ co e'.2 = co e.1) → False) :
    ∃ C : ℕ, ∀ m : ℕ, ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X) (F : Finset (Sym2 X)),
      ¬ G.Colorable (h + 3) ∧
      (∀ f ∈ F, f ∈ G.edgeSet ∧ (G.deleteEdges {f}).Colorable (h + 3)) ∧
      F.card = E.card * m ^ 4 ∧
      Fintype.card X ≤ (Fintype.card B + Fintype.card P) * m ^ 2 + C * (m + 1) := by
  classical
  let A₁ := 2 * Fintype.card B + 36 * E.card * (h + 3) + 16 * E.card
  let A₂ := (h + 3) + E.card + Fintype.card B * Fintype.card Γ + (4 * E.card + 1) +
    18 * E.card * Fintype.card Γ * (h + 3) + 20 * E.card
  refine ⟨A₁ + A₂, fun m => ?_⟩
  let _ : Fintype (VX E B P Γ m) := Fintype.ofEquiv _ (vxEquiv E B P Γ m).symm
  have irr : ∀ v, ¬ RX E Γ m bl (fun x y => (x, y) ∈ E) v v := by
    intro v hv
    generalize hw : v = w at hv
    rw [← hw] at hv
    cases hv with
    | pp x y a a' b b' hxy =>
      cases hw
      exact (hE _ hxy).1 rfl
    | _ => cases hw
  obtain ⟨X, fX, G, i, hi, hcard, hadj, hno, hdel⟩ := clauses (VX E B P Γ m) (CJ h m Γ E)
    (dJ h m Γ E) h (RX E Γ m bl (fun x y => (x, y) ∈ E)) irr (LX co) (lJ bl co gc z₁ z₂)
  let φ : (P × P) × (Fin m × Fin m) × (Fin m × Fin m) → Sym2 X := fun t =>
    s(i (.p t.1.1 t.2.1.1 t.2.1.2), i (.p t.1.2 t.2.2.1 t.2.2.2))
  have φinj : Set.InjOn φ ((E ×ˢ Finset.univ :
      Finset ((P × P) × (Fin m × Fin m) × (Fin m × Fin m))) : Set _) := by
    rintro ⟨⟨x, y⟩, ⟨a, a'⟩, ⟨b, b'⟩⟩ h1 ⟨⟨u, v⟩, ⟨d, d'⟩, ⟨f, f'⟩⟩ h2 h12
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ, Set.mem_univ,
      and_true] at h1 h2
    simp only [φ, Sym2.eq_iff, hi.eq_iff, VX.p.injEq] at h12
    rcases h12 with ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rfl
    · exact (s2 _ h1 _ h2 rfl (Or.inr rfl) rfl (Or.inr rfl)).elim
  refine ⟨X, fX, G, (E ×ˢ Finset.univ).image φ, ?_, ?_, ?_, ?_⟩
  · intro hc
    obtain ⟨c, h1, h2, h3⟩ := hno hc
    obtain ⟨s, hs⟩ := h3 (.inl ())
    simp only [lJ] at hs
    set e := E.equivFin.symm s with he
    have he1 : c (.q e) = 1 := (h1 (.q e)).resolve_left hs
    obtain ⟨a, a', ha⟩ := side hg' hco h1 h2 h3 e he1 true (hz₁ _ e.2).1 (hz₁ _ e.2).2
    obtain ⟨b, b', hb⟩ := side hg' hco h1 h2 h3 e he1 false (hz₂ _ e.2).1 (hz₂ _ e.2).2
    exact h2 _ _ (RX.pp e.1.1 e.1.2 a a' b b' e.2) (ha.trans hb.symm)
  · intro f hf
    obtain ⟨⟨e, ⟨a, a'⟩, ⟨b, b'⟩⟩, h1, rfl⟩ := Finset.mem_image.1 hf
    have he : e ∈ E := (Finset.mem_product.1 h1).1
    refine ⟨hadj _ _ (RX.pp e.1 e.2 a a' b b' he), ?_⟩
    exact hdel _ _ ⟨big bl co gc z₁ z₂ ⟨e, he⟩ a a' b b',
      big_ok hco hg hE hz₁ hz₂ s1 s2 ⟨e, he⟩ a a' b b'⟩
  · rw [Finset.card_image_of_injOn φinj, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · rw [hcard, Fintype.card_congr (vxEquiv E B P Γ m)]
    simp only [Fintype.sum_sum_type, dJ, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_bool,
      Fintype.card_unit, smul_eq_mul]
    have : A₁ * m + A₂ ≤ (A₁ + A₂) * (m + 1) := by nlinarith [Nat.zero_le (A₂ * m), Nat.zero_le A₁]
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_left this _)
    simp only [A₁, A₂]
    ring
end

def od {r : ℕ} (s s' : Fin r) : Fin 3 := if s < s' then 0 else if s = s' then 1 else 2

def rv (o : Fin 3) : Fin 3 := 2 - o

lemma od_rv {r : ℕ} (s s' : Fin r) : od s' s = rv (od s s') := by
  unfold od
  rcases lt_trichotomy s s' with h | h | h
  · simp [h, h.not_gt, h.ne', rv]
  · subst h; simp [rv]
  · simp [h, h.not_gt, h.ne', rv]

lemma od_self {r : ℕ} (s : Fin r) : od s s = 1 := by simp [od]

section
variable {h b t : ℕ} (tb : Fin t → Fin b) (tc : Fin t → Fin (h + 3)) (fu : Fin b)
  (mi : Fin b → Fin (h + 3))

def er (x y : Fin t) (o : Fin 3) : Prop :=
  tc x < tc y ∧ (tb x = tb y → if tb x = fu ∧ tc x = 1 then o = 2 else o ≠ 1)

instance erDec (x y : Fin t) (o : Fin 3) : Decidable (er tb tc fu x y o) := by
  unfold er; infer_instance

def y1 (x y : Fin t) (o : Fin 3) : Fin (h + 3) :=
  if tb x ≠ fu then mi (tb x) else if tb y ≠ fu then tc y else if tc x = 1 then tc y
  else if o = 0 then 1 else tc y

def y2 (x y : Fin t) (o : Fin 3) : Fin (h + 3) :=
  if tb y ≠ fu then mi (tb y) else if tb x ≠ fu then tc x else if tc x = 1 then 1
  else if o = 0 then tc x else 1

def g3 (x y : Fin t) (o : Fin 3) (u v : Fin t) : Prop :=
  tb u = tb x → (tc u = y1 tb tc fu mi x y o ∨ tc u = tc x) → tb v = tb y →
    (tc v = y2 tb tc fu mi x y o ∨ tc v = tc y) → er tb tc fu u v o → u = x ∧ v = y

instance g3Dec (x y : Fin t) (o : Fin 3) (u v : Fin t) : Decidable (g3 tb tc fu mi x y o u v) := by
  unfold g3; infer_instance

theorem pat {Γ : Type} [Fintype Γ] (gc : Fin (h + 3) → Fin (h + 3) → Γ → Fin (h + 3))
    (hg : ∀ i z g, i ≠ 0 → z ≠ 0 → i ≠ z → gc i z g ≠ 0 ∧ gc i z g ≠ i ∧ gc i z g ≠ z)
    (hg' : ∀ i z k, i ≠ 0 → z ≠ 0 → i ≠ z → k ≠ 0 → k ≠ i → k ≠ z → ∃ g, gc i z g = k)
    (H1 : ∀ x, tc x ≠ 0)
    (H2 : ∀ x y o, er tb tc fu x y o → y1 tb tc fu mi x y o ≠ 0 ∧ y1 tb tc fu mi x y o ≠ tc x ∧
      y2 tb tc fu mi x y o ≠ 0 ∧ y2 tb tc fu mi x y o ≠ tc y)
    (H3 : ∀ x y o, er tb tc fu x y o → ∀ u v, g3 tb tc fu mi x y o u v)
    (H4 : ∀ x y o, er tb tc fu x y o → ∀ u, tb u = tb y →
      (tc u = y2 tb tc fu mi x y o ∨ tc u = tc y) → ∀ v, tb v = tb x →
      (tc v = y1 tb tc fu mi x y o ∨ tc v = tc x) → er tb tc fu u v (rv o) → False)
    (H5 : ∀ x y, er tb tc fu x y 1 → tb x ≠ tb y)
    (A : ℕ) (hA : (Finset.univ.filter (fun p : Fin t × Fin t × Fin 3 =>
      p.2.2 ≠ 1 ∧ er tb tc fu p.1 p.2.1 p.2.2)).card = A) (r : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X) (F : Finset (Sym2 X)),
      ¬ G.Colorable (h + 3) ∧
      (∀ f ∈ F, f ∈ G.edgeSet ∧ (G.deleteEdges {f}).Colorable (h + 3)) ∧
      A * (r * (r - 1)) * m ^ 4 ≤ 2 * F.card ∧
      Fintype.card X ≤ (b + t) * r * m ^ 2 + C * (m + 1) := by
  classical
  let E : Finset ((Fin t × Fin r) × (Fin t × Fin r)) :=
    Finset.univ.filter (fun e => er tb tc fu e.1.1 e.2.1 (od e.1.2 e.2.2))
  have hmem : ∀ e, e ∈ E ↔ er tb tc fu e.1.1 e.2.1 (od e.1.2 e.2.2) := by
    intro e; simp [E]
  obtain ⟨C, hC⟩ := tres (h := h) (B := Fin b × Fin r) (P := Fin t × Fin r) (Γ := Γ)
    (bl := fun x => (tb x.1, x.2)) (co := fun x => tc x.1) (E := E) (gc := gc)
    (z₁ := fun e => y1 tb tc fu mi e.1.1 e.2.1 (od e.1.2 e.2.2))
    (z₂ := fun e => y2 tb tc fu mi e.1.1 e.2.1 (od e.1.2 e.2.2))
    (fun x => H1 x.1) hg hg'
    (by
      rintro ⟨⟨x, s⟩, ⟨y, s'⟩⟩ he
      rw [hmem] at he
      refine ⟨fun hh => ?_, he.1.ne⟩
      simp only [Prod.mk.injEq] at hh
      obtain ⟨h1, rfl⟩ := hh
      simp only [od_self] at he
      exact H5 x y he h1)
    (fun e he => ⟨(H2 _ _ _ ((hmem e).1 he)).1, (H2 _ _ _ ((hmem e).1 he)).2.1⟩)
    (fun e he => ⟨(H2 _ _ _ ((hmem e).1 he)).2.2.1, (H2 _ _ _ ((hmem e).1 he)).2.2.2⟩)
    (by
      rintro ⟨⟨x, s⟩, ⟨y, s'⟩⟩ he ⟨⟨u, σ⟩, ⟨v, σ'⟩⟩ he' h1 h2 h3 h4
      rw [hmem] at he he'
      simp only [Prod.mk.injEq] at h1 h3
      obtain ⟨h1, rfl⟩ := h1
      obtain ⟨h3, rfl⟩ := h3
      obtain ⟨rfl, rfl⟩ := H3 _ _ _ he u v h1 h2 h3 h4 he'
      rfl)
    (by
      rintro ⟨⟨x, s⟩, ⟨y, s'⟩⟩ he ⟨⟨u, σ⟩, ⟨v, σ'⟩⟩ he' h1 h2 h3 h4
      rw [hmem] at he he'
      simp only [Prod.mk.injEq] at h1 h3
      obtain ⟨h1, rfl⟩ := h1
      obtain ⟨h3, rfl⟩ := h3
      simp only at he he'
      rw [od_rv] at he'
      exact H4 _ _ _ he u h1 h2 v h3 h4 he')
  have hcount : A * (r * (r - 1)) ≤ 2 * E.card := by
    let S := Finset.univ.filter (fun p : Fin t × Fin t × Fin 3 =>
      p.2.2 ≠ 1 ∧ er tb tc fu p.1 p.2.1 p.2.2)
    let T := (Σ s' : Fin r, Fin s'.val)
    have hT : Fintype.card T * 2 = r * (r - 1) := by
      simp only [T, Fintype.card_sigma, Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun i => i) r]
      exact Finset.sum_range_id_mul_two r
    let lo : T → Fin r := fun u => ⟨u.2.val, u.2.isLt.trans u.1.isLt⟩
    have hlo : ∀ u, lo u < u.1 := fun u => u.2.isLt
    let ψ : (Fin t × Fin t × Fin 3) × T → (Fin t × Fin r) × (Fin t × Fin r) := fun p =>
      if p.1.2.2 = 0 then ((p.1.1, lo p.2), (p.1.2.1, p.2.1))
      else ((p.1.1, p.2.1), (p.1.2.1, lo p.2))
    have hle : (S ×ˢ (Finset.univ : Finset T)).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · rintro ⟨⟨x, y, o⟩, u⟩ hp
        simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true] at hp
        rw [Finset.mem_coe, hmem]
        simp only [ψ]
        split_ifs with ho
        · subst ho
          simp only [od, if_pos (hlo u)]
          exact hp.2
        · have : o = 2 := by
            revert hp ho
            fin_cases o <;> simp
          subst this
          simp only [od, if_neg (hlo u).not_gt, if_neg (hlo u).ne']
          exact hp.2
      · rintro ⟨⟨x, y, o⟩, ⟨a, c⟩⟩ hp ⟨⟨x', y', o'⟩, ⟨a', c'⟩⟩ hp' heq
        simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true] at hp hp'
        have c1 := hlo ⟨a, c⟩
        have c2 := hlo ⟨a', c'⟩
        simp only [ψ] at heq
        have oo : ∀ o : Fin 3, o ≠ 1 → o ≠ 0 → o = 2 := by decide
        split_ifs at heq with q1 q2 q2
        · simp only [Prod.mk.injEq, lo, Fin.mk.injEq] at heq
          obtain ⟨⟨rfl, k1⟩, rfl, rfl⟩ := heq
          obtain rfl := Fin.ext k1
          rw [q1, q2]
        · exfalso
          simp only [Prod.mk.injEq] at heq
          have e1 := congrArg Fin.val heq.1.2
          have e2 := congrArg Fin.val heq.2.2
          have c1' : (lo ⟨a, c⟩).val < a.val := c1
          have c2' : (lo ⟨a', c'⟩).val < a'.val := c2
          omega
        · exfalso
          simp only [Prod.mk.injEq] at heq
          have e1 := congrArg Fin.val heq.1.2
          have e2 := congrArg Fin.val heq.2.2
          have c1' : (lo ⟨a, c⟩).val < a.val := c1
          have c2' : (lo ⟨a', c'⟩).val < a'.val := c2
          omega
        · simp only [Prod.mk.injEq, lo, Fin.mk.injEq] at heq
          obtain ⟨⟨rfl, rfl⟩, rfl, k1⟩ := heq
          obtain rfl := Fin.ext k1
          rw [oo o hp.1 q1, oo o' hp'.1 q2]
    rw [Finset.card_product, Finset.card_univ] at hle
    have hS : S.card = A := hA
    rw [hS] at hle
    calc A * (r * (r - 1)) = 2 * (A * Fintype.card T) := by rw [← hT]; ring
      _ ≤ 2 * E.card := by omega
  refine ⟨C, fun m => ?_⟩
  obtain ⟨X, fX, G, F, k1, k2, k3, k4⟩ := hC m
  refine ⟨X, fX, G, F, k1, k2, ?_, ?_⟩
  · calc A * (r * (r - 1)) * m ^ 4 ≤ 2 * E.card * m ^ 4 := Nat.mul_le_mul_right _ hcount
      _ = 2 * F.card := by rw [k3]; ring
  · refine k4.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
end

theorem pat4 (r : ℕ) : ∃ C : ℕ, ∀ m : ℕ, ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X)
    (F : Finset (Sym2 X)), ¬ G.Colorable 3 ∧
      (∀ f ∈ F, f ∈ G.edgeSet ∧ (G.deleteEdges {f}).Colorable 3) ∧
      7 * (r * (r - 1)) * m ^ 4 ≤ 2 * F.card ∧ Fintype.card X ≤ 7 * r * m ^ 2 + C * (m + 1) :=
  pat (h := 0) (b := 3) (t := 4) ![0, 1, 2, 2] ![1, 2, 1, 2] 2 ![2, 1, 1] (Γ := Fin 0)
    (fun _ _ _ => 1) (fun _ _ g => g.elim0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 7
    (by decide +kernel) r

theorem pat5 (r : ℕ) : ∃ C : ℕ, ∀ m : ℕ, ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X)
    (F : Finset (Sym2 X)), ¬ G.Colorable 4 ∧
      (∀ f ∈ F, f ∈ G.edgeSet ∧ (G.deleteEdges {f}).Colorable 4) ∧
      52 * (r * (r - 1)) * m ^ 4 ≤ 2 * F.card ∧ Fintype.card X ≤ 13 * r * m ^ 2 + C * (m + 1) :=
  pat (h := 1) (b := 4) (t := 9) ![0, 0, 1, 1, 2, 2, 3, 3, 3] ![1, 2, 1, 3, 2, 3, 1, 2, 3] 3
    ![3, 2, 1, 1] (Γ := Fin 1)
    (fun i z _ => 2 - i - z) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 52
    (by decide +kernel) r

def mu {V : Type} {t : ℕ} (x y : V) (i : Fin (t + 2)) : V ⊕ Fin t :=
  Fin.cases (.inl x) (fun j => Fin.cases (.inl y) (fun k => .inr k) j) i

def glue {V : Type} {t q : ℕ} (φ : V → Fin q) (χ : Fin (t + 2) → Fin q) : V ⊕ Fin t → Fin q
  | .inl v => φ v
  | .inr i => χ i.succ.succ

lemma glue_mu {V : Type} {t q : ℕ} {φ : V → Fin q} {χ : Fin (t + 2) → Fin q} {x y : V}
    (h0 : χ 0 = φ x) (h1 : χ 1 = φ y) (i : Fin (t + 2)) : glue φ χ (mu x y i) = χ i := by
  induction i using Fin.cases with
  | zero => exact h0.symm
  | succ j =>
    induction j using Fin.cases with
    | zero => exact h1.symm
    | succ k => rfl

inductive NR {V : Type} {t : ℕ} (G : SimpleGraph V) (x y : V)
    (L : List (Fin (t + 2) × Fin (t + 2))) : V ⊕ Fin t → V ⊕ Fin t → Prop
  | old (u v : V) : G.Adj u v → s(u, v) ≠ s(x, y) → NR G x y L (.inl u) (.inl v)
  | new (e : Fin (t + 2) × Fin (t + 2)) : e ∈ L → NR G x y L (mu x y e.1) (mu x y e.2)

lemma perm {q : ℕ} (c d c' d' : Fin q) (h : c = d ↔ c' = d') :
    ∃ σ : Equiv.Perm (Fin q), σ c = c' ∧ σ d = d' := by
  by_cases hcd : c = d
  · subst hcd
    exact ⟨Equiv.swap c c', by simp, by rw [← h.1 rfl]; simp⟩
  · have hcd' : c' ≠ d' := fun e => hcd (h.2 e)
    refine ⟨(Equiv.swap c c').trans (Equiv.swap (Equiv.swap c c' d) d'), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne ?_ hcd'
      intro he
      have : Equiv.swap c c' c = Equiv.swap c c' d := by rw [Equiv.swap_apply_left]; exact he
      exact hcd ((Equiv.swap c c').injective this)
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem hajos {q t n e : ℕ} (L : List (Fin (t + 2) × Fin (t + 2)))
    (g1 : ∀ χ : Fin (t + 2) → Fin (q + 2), χ 0 = χ 1 → ∃ e ∈ L, χ e.1 = χ e.2)
    (g2 : ∃ χ : Fin (t + 2) → Fin (q + 2), χ 0 = 0 ∧ χ 1 = 1 ∧ ∀ e ∈ L, χ e.1 ≠ χ e.2)
    (g3 : ∀ e ∈ L, ∃ χ : Fin (t + 2) → Fin (q + 2), χ 0 = 0 ∧ χ 1 = 0 ∧
      ∀ e' ∈ L, e' ≠ e → χ e'.1 ≠ χ e'.2)
    (g4 : ∀ e ∈ L, e.1 ≠ e.2 ∧ ¬ (e.1.val < 2 ∧ e.2.val < 2))
    (g5 : ∀ i, ∃ e ∈ L, e.1 = i ∨ e.2 = i) (hn : 0 < n) (h : Has (q + 2) n e) :
    Has (q + 2) (n + t) e := by
  classical
  obtain ⟨V, _, G, hV, h1, h2, h3, h4⟩ := h
  have : Nonempty V := Fintype.card_pos_iff.1 (hV ▸ hn)
  obtain ⟨x⟩ := this
  obtain ⟨y, hxy⟩ := h3 x
  let N : SimpleGraph (V ⊕ Fin t) := SimpleGraph.fromRel (NR G x y L)
  have hN : ∀ a b, N.Adj a b ↔ a ≠ b ∧ (NR G x y L a b ∨ NR G x y L b a) := fun a b => Iff.rfl
  have muinj : ∀ i j : Fin (t + 2), i ≠ j → mu x y i ≠ mu x y j := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun h => absurd rfl h
      | succ j =>
        induction j using Fin.cases with
        | zero => intro _ he; exact hxy.ne (Sum.inl.inj he)
        | succ k => intro _ he; exact absurd he Sum.inl_ne_inr
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => intro _ he; exact hxy.ne (Sum.inl.inj he).symm
        | succ j =>
          induction j using Fin.cases with
          | zero => exact fun h => absurd rfl h
          | succ k => intro _ he; exact absurd he Sum.inl_ne_inr
      | succ k =>
        induction j using Fin.cases with
        | zero => intro _ he; exact absurd he Sum.inr_ne_inl
        | succ j =>
          induction j using Fin.cases with
          | zero => intro _ he; exact absurd he Sum.inr_ne_inl
          | succ l => intro hne he; exact hne (congrArg (fun k : Fin t => k.succ.succ) (Sum.inr.inj he))
  have oldN : ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → N.Adj (.inl u) (.inl v) := fun u v huv hne =>
    (hN _ _).2 ⟨fun h => huv.ne (Sum.inl.inj h), Or.inl (NR.old u v huv hne)⟩
  have newN : ∀ e ∈ L, N.Adj (mu x y e.1) (mu x y e.2) := fun e he =>
    (hN _ _).2 ⟨muinj _ _ (g4 e he).1, Or.inl (NR.new e he)⟩
  have col : ∀ (φ : V → Fin (q + 2)) (χ : Fin (t + 2) → Fin (q + 2)) (a b : V ⊕ Fin t),
      χ 0 = φ x → χ 1 = φ y →
      (∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → s(Sum.inl u, Sum.inl v) ≠ s(a, b) → φ u ≠ φ v) →
      (∀ e ∈ L, s(mu x y e.1, mu x y e.2) ≠ s(a, b) → χ e.1 ≠ χ e.2) →
      (N.deleteEdges {s(a, b)}).Colorable (q + 2) := by
    intro φ χ a b k0 k1 k2 k3
    have key : ∀ u v, NR G x y L u v → s(u, v) ≠ s(a, b) → glue φ χ u ≠ glue φ χ v := by
      rintro _ _ (⟨u, v, huv, hne⟩ | ⟨e, he⟩) hd
      · exact k2 u v huv hne hd
      · rw [glue_mu k0 k1, glue_mu k0 k1]
        exact k3 e he hd
    refine ⟨SimpleGraph.Coloring.mk (glue φ χ) ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj, hN] at huv
    obtain ⟨⟨-, h | h⟩, hd⟩ := huv
    · exact key u v h hd
    · exact (key v u h (by rw [Sym2.eq_swap]; exact hd)).symm
  have eqxy : ∀ φ : (G.deleteEdges {s(x, y)}).Coloring (Fin (q + 2)), φ x = φ y := by
    intro φ
    by_contra hne
    apply h1
    refine ⟨SimpleGraph.Coloring.mk φ ?_⟩
    intro u v huv
    by_cases hd : s(u, v) = s(x, y)
    · rw [Sym2.eq_iff] at hd
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact fun h => hne h.symm
    · exact φ.valid ((SimpleGraph.deleteEdges_adj).2 ⟨huv, hd⟩)
  refine ⟨V ⊕ Fin t, inferInstance, N, by simp [hV], ?_, ?_, ?_, ?_⟩
  · rintro ⟨φ⟩
    have hxy' : φ (.inl x) = φ (.inl y) := by
      refine eqxy (SimpleGraph.Coloring.mk (fun v => φ (.inl v)) ?_)
      intro u v huv
      rw [SimpleGraph.deleteEdges_adj] at huv
      exact φ.valid (oldN u v huv.1 huv.2)
    obtain ⟨e, he, hee⟩ := g1 (fun i => φ (mu x y i)) hxy'
    exact φ.valid (newN e he) hee
  · intro a b hab
    have main : ∀ a b, NR G x y L a b → (N.deleteEdges {s(a, b)}).Colorable (q + 2) := by
      rintro _ _ (⟨u, v, huv, hne⟩ | ⟨e, he⟩)
      · obtain ⟨φ⟩ := h2 u v huv
        have hd : φ x ≠ φ y := φ.valid ((SimpleGraph.deleteEdges_adj).2 ⟨hxy, fun h => hne h.symm⟩)
        obtain ⟨χ, k0, k1, k2⟩ := g2
        obtain ⟨σ, s0, s1⟩ := perm 0 1 (φ x) (φ y)
          ⟨fun h => absurd h (by simp [Fin.ext_iff]), fun h => absurd h hd⟩
        refine col φ (fun i => σ (χ i)) _ _ (by simp only [k0, s0]) (by simp only [k1, s1]) ?_ ?_
        · intro u' v' huv' _ hd'
          refine φ.valid ((SimpleGraph.deleteEdges_adj).2 ⟨huv', fun h => hd' ?_⟩)
          rw [Set.mem_singleton_iff] at h
          exact congrArg (Sym2.map Sum.inl) h
        · intro e he _ h
          exact k2 e he (σ.injective h)
      · obtain ⟨φ⟩ := h2 x y hxy
        have hd := eqxy φ
        obtain ⟨χ, k0, k1, k2⟩ := g3 e he
        obtain ⟨σ, s0, s1⟩ := perm 0 0 (φ x) (φ y) ⟨fun _ => hd, fun _ => rfl⟩
        refine col φ (fun i => σ (χ i)) _ _ (by simp only [k0, s0]) (by simp only [k1, s1]) ?_ ?_
        · intro u' v' huv' hne' _
          exact φ.valid ((SimpleGraph.deleteEdges_adj).2 ⟨huv', hne'⟩)
        · intro e' he' hne' h
          refine k2 e' he' (fun h => hne' (by rw [h])) (σ.injective h)
    rcases ((hN _ _).1 hab).2 with h | h
    · exact main _ _ h
    · rw [Sym2.eq_swap]; exact main _ _ h
  · have inc : ∀ i, ∃ w, N.Adj (mu x y i) w := by
      intro i
      obtain ⟨e, he, rfl | rfl⟩ := g5 i
      · exact ⟨_, newN e he⟩
      · exact ⟨_, (newN e he).symm⟩
    rintro (v | i)
    · obtain ⟨w, hw⟩ := h3 v
      by_cases hd : s(v, w) = s(x, y)
      · rw [Sym2.eq_iff] at hd
        rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact inc 0
        · exact inc 1
      · exact ⟨_, oldN v w hw hd⟩
    · exact inc i.succ.succ
  · refine h4.trans ?_
    obtain ⟨e0, he0, -⟩ := g5 0
    have hne0 : ∀ e : Sym2 V, Sym2.map Sum.inl e ≠ s(mu x y e0.1, mu x y e0.2) := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro h
        apply (g4 e0 he0).2
        have small : ∀ (i : Fin (t + 2)) (v : V), Sum.inl v = mu x y i → i.val < 2 := by
          intro i v
          induction i using Fin.cases with
          | zero => intro _; simp
          | succ j =>
            induction j using Fin.cases with
            | zero => intro _; simp
            | succ k => intro h; exact absurd h Sum.inl_ne_inr
        rw [Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact ⟨small _ _ p1, small _ _ p2⟩
        · exact ⟨small _ _ p2, small _ _ p1⟩
    refine Set.ncard_le_ncard_of_injOn
      (fun e => if e = s(x, y) then s(mu x y e0.1, mu x y e0.2) else Sym2.map Sum.inl e)
      ?_ ?_ (Set.toFinite _)
    · intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro hab
        by_cases hd : s(a, b) = s(x, y)
        · simp only [hd, if_true]
          exact newN e0 he0
        · simp only [hd, if_false]
          exact oldN a b hab hd
    · intro e _ e' _ hee
      simp only at hee
      split_ifs at hee with p1 p2 p2
      · rw [p1, p2]
      · exact absurd hee.symm (hne0 _)
      · exact absurd hee (hne0 _)
      · exact Sym2.map.injective Sum.inl_injective hee

lemma add3 {n e : ℕ} (hn : 0 < n) (h : Has 3 n e) : Has 3 (n + 3) e :=
  hajos (q := 1) (t := 3) [(2, 3), (2, 4), (3, 4), (0, 2), (0, 3), (1, 4)]
    (by decide +kernel) ⟨![0, 1, 1, 2, 0], by decide +kernel⟩
    (by
      have : ∀ e ∈ [(2, 3), (2, 4), (3, 4), (0, 2), (0, 3), ((1, 4) : Fin 5 × Fin 5)],
          ∃ χ ∈ [![0, 0, 1, 1, 2], ![0, 0, 1, 2, 1], ![0, 0, 1, 2, 2], ![0, 0, 0, 1, 2],
            ![0, 0, 1, 0, 2], (![0, 0, 1, 2, 0] : Fin 5 → Fin 3)], χ 0 = 0 ∧ χ 1 = 0 ∧
          ∀ e' ∈ [(2, 3), (2, 4), (3, 4), (0, 2), (0, 3), ((1, 4) : Fin 5 × Fin 5)],
            e' ≠ e → χ e'.1 ≠ χ e'.2 := by decide +kernel
      intro e he
      obtain ⟨χ, -, h⟩ := this e he
      exact ⟨χ, h⟩)
    (by decide +kernel) (by decide +kernel) hn h

lemma add5 {n e : ℕ} (hn : 0 < n) (h : Has 3 n e) : Has 3 (n + 5) e :=
  hajos (q := 1) (t := 5) [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 3), (0, 4), (0, 5), (0, 6),
      (1, 2)]
    (by
      intro χ h0
      have key : ∀ x a : Fin 3, a ≠ x → ∀ b, b ≠ x → b ≠ a → ∀ c, c ≠ x → c ≠ b → ∀ d, d ≠ x →
          d ≠ c → ∀ e, e ≠ x → e ≠ d → e ≠ a → False := by decide +kernel
      by_contra! H
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := H
      exact key (χ 0) (χ 2) (h0 ▸ p10.symm) (χ 3) p6.symm p1.symm (χ 4) p7.symm p2.symm (χ 5)
        p8.symm p3.symm (χ 6) p9.symm p4.symm p5)
    ⟨![0, 1, 0, 1, 2, 1, 2], by decide +kernel⟩
    (by
      have : ∀ e ∈ [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 3), (0, 4), (0, 5), (0, 6),
            ((1, 2) : Fin 7 × Fin 7)],
          ∃ χ ∈ [![0, 0, 1, 1, 2, 1, 2], ![0, 0, 1, 2, 2, 1, 2], ![0, 0, 1, 2, 1, 1, 2],
            ![0, 0, 1, 2, 1, 2, 2], ![0, 0, 1, 2, 1, 2, 1], ![0, 0, 1, 0, 2, 1, 2],
            ![0, 0, 1, 2, 0, 1, 2], ![0, 0, 1, 2, 1, 0, 2], ![0, 0, 1, 2, 1, 2, 0],
            (![0, 0, 0, 1, 2, 1, 2] : Fin 7 → Fin 3)], χ 0 = 0 ∧ χ 1 = 0 ∧
          ∀ e' ∈ [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 3), (0, 4), (0, 5), (0, 6),
            ((1, 2) : Fin 7 × Fin 7)], e' ≠ e → χ e'.1 ≠ χ e'.2 := by decide +kernel
      intro e he
      obtain ⟨χ, -, h⟩ := this e he
      exact ⟨χ, h⟩)
    (by decide +kernel) (by decide +kernel) hn h

lemma add4 {n e : ℕ} (hn : 0 < n) (h : Has 4 n e) : Has 4 (n + 4) e :=
  hajos (q := 2) (t := 4) [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (0, 2), (0, 3), (0, 4),
      (1, 5)]
    (by
      intro χ h0
      have key : ∀ x a b c d : Fin 4, a ≠ x → b ≠ x ∧ b ≠ a → c ≠ x ∧ c ≠ a ∧ c ≠ b →
          d ≠ x ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c → False := by decide +kernel
      by_contra! H
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := H
      exact key (χ 0) (χ 2) (χ 3) (χ 4) (χ 5) p7.symm ⟨p8.symm, p1.symm⟩
        ⟨p9.symm, p2.symm, p4.symm⟩ ⟨h0 ▸ p10.symm, p3.symm, p5.symm, p6.symm⟩)
    ⟨![0, 1, 1, 2, 3, 0], by decide +kernel⟩
    (by
      have : ∀ e ∈ [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (0, 2), (0, 3), (0, 4),
            ((1, 5) : Fin 6 × Fin 6)],
          ∃ χ ∈ [![0, 0, 1, 1, 2, 3], ![0, 0, 1, 2, 1, 3], ![0, 0, 1, 2, 3, 1],
            ![0, 0, 1, 2, 2, 3], ![0, 0, 1, 2, 3, 2], ![0, 0, 1, 2, 3, 3], ![0, 0, 0, 1, 2, 3],
            ![0, 0, 1, 0, 2, 3], ![0, 0, 1, 2, 0, 3], (![0, 0, 1, 2, 3, 0] : Fin 6 → Fin 4)],
          χ 0 = 0 ∧ χ 1 = 0 ∧
          ∀ e' ∈ [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (0, 2), (0, 3), (0, 4),
            ((1, 5) : Fin 6 × Fin 6)], e' ≠ e → χ e'.1 ≠ χ e'.2 := by decide +kernel
      intro e he
      obtain ⟨χ, -, h⟩ := this e he
      exact ⟨χ, h⟩)
    (by decide +kernel) (by decide +kernel) hn h

lemma add7 {n e : ℕ} (hn : 0 < n) (h : Has 4 n e) : Has 4 (n + 7) e :=
  hajos (q := 2) (t := 7) [(2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7), (0, 2), (0, 3), (1, 5),
      (1, 6), (4, 7), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (0, 8)]
    (by
      intro χ h0
      have key : ∀ x o a b c : Fin 4, o ≠ x → a ≠ x ∧ a ≠ o → b ≠ x ∧ b ≠ o ∧ b ≠ a →
          c ≠ o ∧ c ≠ a ∧ c ≠ b → c = x := by decide +kernel
      by_contra! H
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩ := H
      have k1 := key (χ 0) (χ 8) (χ 2) (χ 3) (χ 4) p18.symm ⟨p7.symm, p12.symm⟩
        ⟨p8.symm, p13.symm, p1.symm⟩ ⟨p14.symm, p2.symm, p3.symm⟩
      have k2 := key (χ 0) (χ 8) (χ 5) (χ 6) (χ 7) p18.symm ⟨h0 ▸ p9.symm, p15.symm⟩
        ⟨h0 ▸ p10.symm, p16.symm, p4.symm⟩ ⟨p17.symm, p5.symm, p6.symm⟩
      exact p11 (k1.trans k2.symm))
    ⟨![0, 1, 1, 2, 0, 0, 2, 1, 3], by decide +kernel⟩
    (by
      have : ∀ e ∈ [(2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7), (0, 2), (0, 3), (1, 5),
            (1, 6), (4, 7), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7),
            ((0, 8) : Fin 9 × Fin 9)],
          ∃ χ ∈ [![0, 0, 1, 1, 2, 1, 2, 0, 3], ![0, 0, 1, 2, 1, 1, 2, 0, 3],
            ![0, 0, 1, 2, 2, 1, 2, 0, 3], ![0, 0, 1, 2, 0, 1, 1, 2, 3],
            ![0, 0, 1, 2, 0, 1, 2, 1, 3], ![0, 0, 1, 2, 0, 1, 2, 2, 3],
            ![0, 0, 0, 1, 2, 1, 2, 0, 3], ![0, 0, 1, 0, 2, 1, 2, 0, 3],
            ![0, 0, 1, 2, 0, 0, 1, 2, 3], ![0, 0, 1, 2, 0, 1, 0, 2, 3],
            ![0, 0, 1, 2, 0, 1, 2, 0, 3], ![0, 0, 1, 2, 3, 2, 3, 0, 1],
            ![0, 0, 1, 2, 3, 1, 3, 0, 2], ![0, 0, 1, 2, 3, 1, 2, 0, 3],
            ![0, 0, 1, 2, 0, 3, 1, 2, 3], ![0, 0, 1, 2, 0, 1, 3, 2, 3],
            ![0, 0, 1, 2, 0, 1, 2, 3, 3], (![0, 0, 1, 2, 3, 1, 3, 2, 0] : Fin 9 → Fin 4)],
          χ 0 = 0 ∧ χ 1 = 0 ∧
          ∀ e' ∈ [(2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7), (0, 2), (0, 3), (1, 5),
            (1, 6), (4, 7), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7),
            ((0, 8) : Fin 9 × Fin 9)], e' ≠ e → χ e'.1 ≠ χ e'.2 := by decide +kernel
      intro e he
      obtain ⟨χ, -, h⟩ := this e he
      exact ⟨χ, h⟩)
    (by decide +kernel) (by decide +kernel) hn h

lemma has_iter {q s e : ℕ} (step : ∀ n, 0 < n → Has q n e → Has q (n + s) e) (a n : ℕ)
    (hn : 0 < n) (h : Has q n e) : Has q (n + s * a) e := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have := step _ (by omega) ih
    rwa [show n + s * (a + 1) = n + s * a + s by ring]

lemma pad4 {n n' e : ℕ} (hn : 0 < n) (hle : n + 18 ≤ n') (h : Has 3 n e) : Has 3 n' e := by
  have h1 := has_iter (fun n hn => add5 hn) (2 * (n' - n) % 3) n hn h
  have h2 := has_iter (fun n hn => add3 hn) ((n' - n - 5 * (2 * (n' - n) % 3)) / 3) _
    (by omega) h1
  rwa [show n + 5 * (2 * (n' - n) % 3) + 3 * ((n' - n - 5 * (2 * (n' - n) % 3)) / 3) = n' by
    omega] at h2

lemma pad5 {n n' e : ℕ} (hn : 0 < n) (hle : n + 18 ≤ n') (h : Has 4 n e) : Has 4 n' e := by
  have h1 := has_iter (fun n hn => add7 hn) (3 * (n' - n) % 4) n hn h
  have h2 := has_iter (fun n hn => add4 hn) ((n' - n - 7 * (3 * (n' - n) % 4)) / 4) _
    (by omega) h1
  rwa [show n + 7 * (3 * (n' - n) % 4) + 4 * ((n' - n - 7 * (3 * (n' - n) % 4)) / 4) = n' by
    omega] at h2

lemma has_pos {q n e : ℕ} (h : Has q n e) : 0 < n := by
  obtain ⟨V, _, G, hV, h1, -⟩ := h
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    rw [h0, Fintype.card_eq_zero_iff] at hV
    exact h1 ⟨SimpleGraph.Coloring.mk (fun v => (hV.false v).elim) (fun {v} => (hV.false v).elim)⟩
  · exact h0

lemma density {a N ε ρ s x F : ℝ} (ha : 0 ≤ a) (hN : 1 ≤ N) (hε : 0 < ε) (hρ : 1 ≤ ρ)
    (hs : 1 ≤ s) (hx : 0 ≤ x) (h1 : 3 * a ≤ ε * ρ) (h2 : 4 * a ≤ ε * s)
    (h3 : x ≤ N * ρ * s ^ 2) (hr : 0 ≤ ρ ^ 2 - 3 * ρ + 2)
    (h4 : a * (ρ ^ 2 - 3 * ρ + 2) * (s - 1) ^ 4 ≤ 2 * F) :
    (a / (2 * N ^ 2) - ε) * x ^ 2 ≤ F := by
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have hN0 : 0 < N := by linarith
  have e1 : s ^ 4 - 4 * s ^ 3 ≤ (s - 1) ^ 4 := by nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  have e2 : a * (ρ ^ 2 - 3 * ρ + 2) * (s ^ 4 - 4 * s ^ 3) ≤ 2 * F :=
    (mul_le_mul_of_nonneg_left e1 (mul_nonneg ha hr)).trans h4
  have e3 : a * (ρ ^ 2 * s ^ 4 - 3 * ρ * s ^ 4 - 4 * ρ ^ 2 * s ^ 3) ≤ 2 * F := by
    refine le_trans ?_ e2
    rw [mul_assoc a]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have : 0 ≤ (3 * ρ - 2) * s ^ 3 := mul_nonneg (by linarith) hs3
    nlinarith
  have e4 : 3 * a * (ρ * s ^ 4) ≤ ε * ρ * (ρ * s ^ 4) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have e5 : 4 * a * (ρ ^ 2 * s ^ 3) ≤ ε * s * (ρ ^ 2 * s ^ 3) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e6 : (a - 2 * ε) * (ρ ^ 2 * s ^ 4) ≤ 2 * F := by nlinarith
  have hF : 0 ≤ F := by
    have : 0 ≤ a * (ρ ^ 2 - 3 * ρ + 2) * (s - 1) ^ 4 :=
      mul_nonneg (mul_nonneg ha hr) (by positivity)
    linarith
  rcases le_or_gt (a / (2 * N ^ 2) - ε) 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg x)).trans hF
  · have e7 : x ^ 2 ≤ (N * ρ * s ^ 2) ^ 2 := by gcongr
    refine (mul_le_mul_of_nonneg_left e7 hc.le).trans ?_
    have e8 : (a / (2 * N ^ 2) - ε) * (N * ρ * s ^ 2) ^ 2 =
        (a / 2 - ε * N ^ 2) * (ρ ^ 2 * s ^ 4) := by
      field_simp
    rw [e8]
    have e9 : ε * 1 ≤ ε * N ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    have e10 : (a / 2 - ε * N ^ 2) * (ρ ^ 2 * s ^ 4) ≤ (a / 2 - ε) * (ρ ^ 2 * s ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

theorem low {q A N : ℕ} (hN : 0 < N)
    (pad : ∀ n n' e, 0 < n → n + 18 ≤ n' → Has (q + 1) n e → Has (q + 1) n' e)
    (P : ∀ r : ℕ, ∃ C : ℕ, ∀ m : ℕ, ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X)
      (F : Finset (Sym2 X)), ¬ G.Colorable (q + 1) ∧
        (∀ f ∈ F, f ∈ G.edgeSet ∧ (G.deleteEdges {f}).Colorable (q + 1)) ∧
        A * (r * (r - 1)) * m ^ 4 ≤ 2 * F.card ∧ Fintype.card X ≤ N * r * m ^ 2 + C * (m + 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((A : ℝ) / (2 * (N : ℝ) ^ 2) - ε) * (n : ℝ) ^ 2 ≤ (f (q + 2) n : ℝ) := by
  let r := ⌈3 * (A : ℝ) / ε⌉₊
  have hr : 3 * (A : ℝ) ≤ ε * r := by
    have := Nat.le_ceil (3 * (A : ℝ) / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨C, hC⟩ := P r
  let M := 2 * C + 19 + ⌈4 * (A : ℝ) / ε⌉₊
  refine ⟨N * (r + 1) * M ^ 2, fun n hn => ?_⟩
  have hNr : 0 < N * (r + 1) := by positivity
  let m := Nat.sqrt (n / (N * (r + 1)))
  have hMm : M ≤ m := by
    rw [Nat.le_sqrt', Nat.le_div_iff_mul_le hNr]
    linarith
  have hm1 : N * (r + 1) * m ^ 2 ≤ n := by
    have := Nat.sqrt_le' (n / (N * (r + 1)))
    calc N * (r + 1) * m ^ 2 ≤ N * (r + 1) * (n / (N * (r + 1))) := Nat.mul_le_mul_left _ this
      _ ≤ n := Nat.mul_div_le _ _
  have hm2 : n ≤ N * (r + 1) * (m + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' (n / (N * (r + 1)))
    rw [Nat.div_lt_iff_lt_mul hNr] at this
    have h' : n < (m + 1) ^ 2 * (N * (r + 1)) := this
    linarith
  obtain ⟨X, fX, G, F, k1, k2, k3, k4⟩ := hC m
  obtain ⟨n₁, hn₁, hh⟩ := has_extract G F k1 k2
  have hm3 : 2 * C + 19 ≤ m := by omega
  have hroom : n₁ + 18 ≤ n := by
    have a1 : C * (m + 1) + 18 ≤ m ^ 2 := by nlinarith
    have a2 : m ^ 2 ≤ N * m ^ 2 := Nat.le_mul_of_pos_left _ hN
    calc n₁ + 18 ≤ N * r * m ^ 2 + (C * (m + 1) + 18) := by omega
      _ ≤ N * r * m ^ 2 + N * m ^ 2 := by omega
      _ = N * (r + 1) * m ^ 2 := by ring
      _ ≤ n := hm1
  have hfin : F.card ≤ f (q + 2) n :=
    has_le (by omega) (pad n₁ n F.card (has_pos hh) hroom hh)
  have hfin' : (F.card : ℝ) ≤ (f (q + 2) n : ℝ) := by exact_mod_cast hfin
  refine le_trans ?_ hfin'
  have hrr : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub h0, Nat.cast_one]
  have hrr0 : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) := by rw [← hrr]; positivity
  refine density (ρ := (r : ℝ) + 1) (s := (m : ℝ) + 1) (Nat.cast_nonneg A)
    (by exact_mod_cast hN) hε (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (Nat.cast_nonneg n) ?_ ?_ ?_ ?_ ?_
  · nlinarith
  · have h5 : ⌈4 * (A : ℝ) / ε⌉₊ ≤ m := by omega
    have h6 : 4 * (A : ℝ) / ε ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast h5)
    rw [div_le_iff₀ hε] at h6
    nlinarith
  · exact_mod_cast hm2
  · nlinarith
  · have h7 : (A : ℝ) * ((r * (r - 1) : ℕ) : ℝ) * (m : ℝ) ^ 4 ≤ 2 * (F.card : ℝ) := by
      exact_mod_cast k3
    rw [hrr] at h7
    calc (A : ℝ) * (((r : ℝ) + 1) ^ 2 - 3 * ((r : ℝ) + 1) + 2) * ((m : ℝ) + 1 - 1) ^ 4
        = (A : ℝ) * ((r : ℝ) * ((r : ℝ) - 1)) * (m : ℝ) ^ 4 := by ring
      _ ≤ _ := h7

theorem low4 (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (1 / 14 - ε) * (n : ℝ) ^ 2 ≤ (f 4 n : ℝ) := by
  obtain ⟨n₀, h⟩ := low (q := 2) (A := 7) (N := 7) (by norm_num)
    (fun n n' e h1 h2 h3 => pad4 h1 h2 h3) pat4 ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  have := h n hn
  norm_num at this ⊢
  exact this

theorem low5 (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (2 / 13 - ε) * (n : ℝ) ^ 2 ≤ (f 5 n : ℝ) := by
  obtain ⟨n₀, h⟩ := low (q := 3) (A := 52) (N := 13) (by norm_num)
    (fun n n' e h1 h2 h3 => pad5 h1 h2 h3) pat5 ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  have := h n hn
  norm_num at this ⊢
  exact this

section
open Finset

section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma uno (δ : ℝ) (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), n₀ ≤ Fintype.card V → ∀ l : V, ∃ C : V → Finset V,
      (∀ v, G.Adj v l → ∀ x y, G.Adj v x → G.Adj v y → x ∉ C v → y ∉ C v →
        ∃ s, s ≠ v ∧ G.Adj s x ∧ G.Adj s y ∧ G.Adj s l) ∧
      (∑ v, ((C v).card : ℝ)) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let κ := triangleRemovalBound (δ / 9)
  have hκ : 0 < κ := triangleRemovalBound_pos (by positivity)
  refine ⟨⌈1 / κ⌉₊ + 1, fun V _ _ G hn l => ?_⟩
  set n := Fintype.card V with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hκn : 1 < κ * (n : ℝ) := by
    have h1 : 1 / κ ≤ (⌈1 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / κ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    have h3 : 1 / κ < n := by linarith
    rw [div_lt_iff₀ hκ] at h3
    linarith
  let t : Finset (V × V × V) := univ.filter (fun p => (G.Adj l p.2.2 ∧ G.Adj p.2.2 p.1 ∧
    G.Adj p.2.2 p.2.1) ∧ ∀ s, G.Adj l s → G.Adj s p.1 → G.Adj s p.2.1 → s = p.2.2)
  have ht : ∀ x y s, (x, y, s) ∈ t ↔ (G.Adj l s ∧ G.Adj s x ∧ G.Adj s y) ∧
      ∀ s', G.Adj l s' → G.Adj s' x → G.Adj s' y → s' = s := by
    intro x y s; simp [t]
  have hna : TripartiteFromTriangles.NoAccidental t := by
    constructor
    intro a a' b b' c c' h1 h2 h3
    rw [ht] at h1 h2 h3
    exact Or.inr (Or.inr (h3.2 c h1.1.1 h2.1.2.1 h1.1.2.2))
  let J := TripartiteFromTriangles.graph t
  have hcard : #(J.cliqueFinset 3) ≤ n ^ 2 := by
    rw [TripartiteFromTriangles.card_triangles]
    calc #t ≤ #(univ : Finset (V × V)) := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1)) (fun _ _ => by simp) ?_
          rintro ⟨x, y, s⟩ h1 ⟨x', y', s'⟩ h2 h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [Finset.mem_coe, ht] at h1 h2
          rw [h2.2 s h1.1.1 h1.1.2.1 h1.1.2.2]
      _ = n ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
  have h3n : Fintype.card (V ⊕ V ⊕ V) = 3 * n := by
    simp only [Fintype.card_sum]; omega
  obtain ⟨J', hle, _, hdiff, hfree⟩ := triangle_removal (G := J) (ε := δ / 9) (by
    rw [h3n]
    have h1 : (#(J.cliqueFinset 3) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hcard
    refine h1.trans_lt ?_
    push_cast
    have h2 : 0 < (n : ℝ) ^ 2 := by positivity
    calc (n : ℝ) ^ 2 < κ * n * (n : ℝ) ^ 2 := by nlinarith
      _ ≤ κ * (3 * (n : ℝ)) ^ 3 := by
        have : 0 ≤ κ * (n : ℝ) ^ 3 := by positivity
        nlinarith)
  let R := J.edgeFinset \ J'.edgeFinset
  have hR : (#R : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have h1 : #R = #J.edgeFinset - #J'.edgeFinset :=
      Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hle)
    have h2 : #J'.edgeFinset ≤ #J.edgeFinset :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    rw [h1, Nat.cast_sub h2]
    refine hdiff.le.trans (le_of_eq ?_)
    rw [h3n]
    push_cast
    ring
  have hmR : ∀ a b, s(a, b) ∈ R ↔ J.Adj a b ∧ ¬ J'.Adj a b := by
    intro a b
    simp only [R, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  let C : V → Finset V := fun v => univ.filter (fun z =>
    s(Sum3.in₀ z, Sum3.in₂ v) ∈ R ∨ s(Sum3.in₁ z, Sum3.in₂ v) ∈ R ∨
      ∃ y, (z, y, v) ∈ t ∧ s(Sum3.in₀ z, Sum3.in₁ y) ∈ R)
  have hC : ∀ v z, z ∈ C v ↔ (s(Sum3.in₀ z, Sum3.in₂ v) ∈ R ∨ s(Sum3.in₁ z, Sum3.in₂ v) ∈ R ∨
      ∃ y, (z, y, v) ∈ t ∧ s(Sum3.in₀ z, Sum3.in₁ y) ∈ R) := by
    intro v z; simp [C]
  refine ⟨C, ?_, ?_⟩
  · intro v hvl x y hvx hvy hx hy
    by_contra! hno
    have hmem : (x, y, v) ∈ t := by
      rw [ht]
      refine ⟨⟨hvl.symm, hvx, hvy⟩, fun s h1 h2 h3 => ?_⟩
      by_contra hs
      exact hno s hs h2 h3 h1.symm
    have e01 : J.Adj (Sum3.in₀ x) (Sum3.in₁ y) :=
      TripartiteFromTriangles.Graph.in₀₁_iff.2 ⟨v, hmem⟩
    have e02 : J.Adj (Sum3.in₀ x) (Sum3.in₂ v) :=
      TripartiteFromTriangles.Graph.in₀₂_iff.2 ⟨y, hmem⟩
    have e12 : J.Adj (Sum3.in₁ y) (Sum3.in₂ v) :=
      TripartiteFromTriangles.Graph.in₁₂_iff.2 ⟨x, hmem⟩
    rw [hC, not_or, not_or] at hx hy
    have f02 : J'.Adj (Sum3.in₀ x) (Sum3.in₂ v) := by
      by_contra h
      exact hx.1 ((hmR _ _).2 ⟨e02, h⟩)
    have f12 : J'.Adj (Sum3.in₁ y) (Sum3.in₂ v) := by
      by_contra h
      exact hy.2.1 ((hmR _ _).2 ⟨e12, h⟩)
    have f01 : J'.Adj (Sum3.in₀ x) (Sum3.in₁ y) := by
      by_contra h
      exact hx.2.2 ⟨y, hmem, (hmR _ _).2 ⟨e01, h⟩⟩
    exact hfree {Sum3.in₀ x, Sum3.in₁ y, Sum3.in₂ v}
      (SimpleGraph.is3Clique_triple_iff.2 ⟨f01, f02, f12⟩)
  · refine le_trans ?_ hR
    rw [← Nat.cast_sum, Nat.cast_le, ← Finset.card_sigma]
    let ch : V → V → V := fun v z =>
      if h : ∃ y, (z, y, v) ∈ t ∧ s(Sum3.in₀ z, Sum3.in₁ y) ∈ R then h.choose else z
    have hch : ∀ v z, (∃ y, (z, y, v) ∈ t ∧ s(Sum3.in₀ z, Sum3.in₁ y) ∈ R) →
        (z, ch v z, v) ∈ t ∧ s(Sum3.in₀ z, Sum3.in₁ (ch v z)) ∈ R := by
      intro v z h
      simp only [ch, dif_pos h]
      exact h.choose_spec
    refine Finset.card_le_card_of_injOn (fun p : (_ : V) × V =>
      if s(Sum3.in₀ p.2, Sum3.in₂ p.1) ∈ R then s(Sum3.in₀ p.2, Sum3.in₂ p.1)
      else if s(Sum3.in₁ p.2, Sum3.in₂ p.1) ∈ R then s(Sum3.in₁ p.2, Sum3.in₂ p.1)
      else s(Sum3.in₀ p.2, Sum3.in₁ (ch p.1 p.2))) ?_ ?_
    · rintro ⟨v, z⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      have h := (hC v z).1 hp.2
      simp only
      split_ifs with q1 q2
      · exact q1
      · exact q2
      · exact (hch v z ((h.resolve_left q1).resolve_left q2)).2
    · rintro ⟨v, z⟩ hp ⟨v', z'⟩ hp' heq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp hp'
      have h := (hC v z).1 hp.2
      have h' := (hC v' z').1 hp'.2
      simp only at heq
      split_ifs at heq with q1 q2 q3 q4 q5 q6 q7 q8
      all_goals
        simp only [Sym2.eq_iff, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, and_false, false_and, or_false, false_or, and_self] at heq
      all_goals try exact heq.elim
      · obtain ⟨rfl, rfl⟩ := heq; rfl
      · obtain ⟨rfl, rfl⟩ := heq; rfl
      · have k1 := (hch v z ((h.resolve_left ‹_›).resolve_left ‹_›)).1
        have k2 := (hch v' z' ((h'.resolve_left ‹_›).resolve_left ‹_›)).1
        obtain ⟨rfl, he⟩ := heq
        rw [← he, ht] at k2
        rw [ht] at k1
        obtain rfl := k2.2 v k1.1.1 k1.1.2.1 k1.1.2.2
        rfl

lemma three : ∀ a b s y : Fin 3, a ≠ b → s ≠ a → s ≠ b → y ≠ s → y ≠ a → y = b := by decide

lemma dos {G : SimpleGraph V} (h1 : ¬ G.Colorable 3)
    (h2 : ∀ x y, G.Adj x y → (G.deleteEdges {s(x, y)}).Colorable 3) {v l : V} (hvl : G.Adj v l)
    (A : Finset V) (hA : ∀ x ∈ A, G.Adj v x) (hl : l ∉ A) (hc : 3 ≤ #A)
    (hcov : ∀ x ∈ A, ∀ y ∈ A, ∃ s, s ≠ v ∧ G.Adj s x ∧ G.Adj s y ∧ G.Adj s l) :
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      ∀ [DecidableRel G.Adj], #(univ.filter (fun u => 2 ≤ #(A.filter (G.Adj u)))) + 2 * #A ≤
        Fintype.card V := by
  classical
  have hv : v ∉ A := fun h => (hA v h).ne rfl
  have two : ∀ x ∈ A, ∃ φ : V → Fin 3, (∀ a b, G.Adj a b → s(a, b) ≠ s(v, x) → φ a ≠ φ b) ∧
      φ x = φ v ∧ φ v ≠ φ l ∧ ∀ y ∈ A, y ≠ x → φ y = φ l := by
    intro x hx
    obtain ⟨φ⟩ := h2 v x (hA x hx)
    have hφ : ∀ a b, G.Adj a b → s(a, b) ≠ s(v, x) → φ a ≠ φ b := fun a b hab hne =>
      φ.valid ((SimpleGraph.deleteEdges_adj).2 ⟨hab, hne⟩)
    have hxl : x ≠ l := fun h => hl (h ▸ hx)
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    have e1 : φ x = φ v := by
      by_contra hne
      apply h1
      refine ⟨SimpleGraph.Coloring.mk φ ?_⟩
      intro a b hab
      by_cases hd : s(a, b) = s(v, x)
      · rw [Sym2.eq_iff] at hd
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h => hne h.symm
        · exact hne
      · exact hφ a b hab hd
    have e2 : φ v ≠ φ l := hφ v l hvl (by
      rw [Ne, Sym2.eq_iff]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hxl h.symm
      · exact hxv h.symm)
    refine ⟨φ, hφ, e1, e2, fun y hy hyx => ?_⟩
    obtain ⟨s, hs, sx, sy, sl⟩ := hcov x hx y hy
    have hyv : y ≠ v := fun h => hv (h ▸ hy)
    refine three (φ v) (φ l) (φ s) (φ y) e2 ?_ ?_ ?_ ?_
    · rw [← e1]
      refine hφ s x sx ?_
      rw [Ne, Sym2.eq_iff]
      rintro (⟨h, -⟩ | ⟨h, h'⟩)
      · exact hs h
      · exact hxv h'
    · refine hφ s l sl ?_
      rw [Ne, Sym2.eq_iff]
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hs h
      · exact hvl.ne h.symm
    · refine hφ y s sy.symm ?_
      rw [Ne, Sym2.eq_iff]
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hyv h
      · exact hyx h
    · refine hφ y v (hA y hy).symm ?_
      rw [Ne, Sym2.eq_iff]
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hyv h
      · exact hyx h
  have ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro y hy y' hy' hyy
    have : ∃ x ∈ A, x ≠ y ∧ x ≠ y' := by
      by_contra! hno
      have hsub : A ⊆ {y, y'} := by
        intro x hx
        by_cases h : x = y
        · simp [h]
        · simp [hno x hx h]
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨x, hx, hxy, hxy'⟩ := this
    obtain ⟨φ, hφ, -, -, h⟩ := two x hx
    refine hφ y y' hyy ?_ ((h y hy hxy.symm).trans (h y' hy' hxy'.symm).symm)
    rw [Ne, Sym2.eq_iff]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hxy' h.symm
    · exact hxy h.symm
  refine ⟨ind, ?_⟩
  intro inst
  have wit : ∀ x ∈ A, ∃ w, G.Adj w x ∧ ∀ y ∈ A, G.Adj w y → y = x := by
    intro x hx
    obtain ⟨φ, hφ, e1, e2, e3⟩ := two x hx
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    have hex : ∃ w, G.Adj w x ∧ w ≠ v ∧ φ w = φ l := by
      by_contra! hno
      apply h1
      refine ⟨SimpleGraph.Coloring.mk (fun u => if u = x then φ l else φ u) ?_⟩
      have aux : ∀ u, G.Adj u x → φ u ≠ φ l := by
        intro u hu
        by_cases huv : u = v
        · rw [huv]; exact e2
        · exact hno u hu huv
      intro a b hab
      by_cases ha : a = x <;> by_cases hb : b = x
      · exact absurd (ha.trans hb.symm) hab.ne
      · simp only [ha, hb, if_true, if_false]
        exact (aux b (ha ▸ hab.symm)).symm
      · simp only [ha, hb, if_true, if_false]
        exact aux a (hb ▸ hab)
      · simp only [ha, hb, if_false]
        refine hφ a b hab ?_
        rw [Ne, Sym2.eq_iff]
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hb h
        · exact ha h
    obtain ⟨w, hwx, hwv, hw⟩ := hex
    refine ⟨w, hwx, fun y hy hwy => ?_⟩
    by_contra hyx
    refine hφ w y hwy ?_ (hw.trans (e3 y hy hyx).symm)
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hwv h
    · exact hv (h ▸ hy)
  choose! w hw hw' using wit
  let Z := univ.filter (fun u => 2 ≤ #(A.filter (G.Adj u)))
  have hZ : ∀ u, u ∈ Z ↔ 2 ≤ #(A.filter (G.Adj u)) := by intro u; simp [Z]
  have winj : Set.InjOn w (A : Set V) := by
    intro x hx y hy hxy
    exact hw' y hy x hx (hxy ▸ hw x hx)
  have d1 : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [hZ] at hu
    have : A.filter (G.Adj u) = ∅ := Finset.filter_eq_empty_iff.2 (fun y hy => ind u hu' y hy)
    rw [this, Finset.card_empty] at hu
    omega
  have d2 : Disjoint (Z ∪ A) (A.image w) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu'
    rcases Finset.mem_union.1 hu with h | h
    · rw [hZ] at h
      have : A.filter (G.Adj (w x)) ⊆ {x} := by
        intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_singleton]
        exact hw' x hx y hy.1 hy.2
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      omega
    · exact ind _ h x hx (hw x hx)
  have hfin : #((Z ∪ A) ∪ A.image w) ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    Finset.card_image_of_injOn winj] at hfin
  have : #Z + 2 * #A ≤ Fintype.card V := by omega
  exact this

lemma mantel (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ a b c, H.Adj a b → H.Adj a c → ¬ H.Adj b c) (W : Finset V) :
    4 * #(H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)) ≤ #W ^ 2 := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · have : H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ (∅ : Finset V)) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 ?_
      intro e _ h
      induction e using Sym2.ind with
      | _ a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Finset.notMem_empty _)
    rw [this]; simp
  · obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image W (fun x => #(W.filter (H.Adj x))) hW
    set P := W.filter (H.Adj u) with hP
    have hsub : H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) ⊆
        (W \ P).biUnion (fun x => (W.filter (H.Adj x)).image (fun y => s(x, y))) := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        obtain ⟨hab, hW'⟩ := he
        have ha := hW' a (Sym2.mem_mk_left a b)
        have hb := hW' b (Sym2.mem_mk_right a b)
        rw [Finset.mem_biUnion]
        by_cases haP : a ∈ P
        · have hbP : b ∉ P := by
            intro hbP
            rw [hP, Finset.mem_filter] at haP hbP
            exact hH u a b haP.2 hbP.2 hab
          exact ⟨b, Finset.mem_sdiff.2 ⟨hb, hbP⟩, Finset.mem_image.2
            ⟨a, Finset.mem_filter.2 ⟨ha, hab.symm⟩, Sym2.eq_swap⟩⟩
        · exact ⟨a, Finset.mem_sdiff.2 ⟨ha, haP⟩, Finset.mem_image.2
            ⟨b, Finset.mem_filter.2 ⟨hb, hab⟩, rfl⟩⟩
    have h1 : #(H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)) ≤ #(W \ P) * #P := by
      refine (Finset.card_le_card hsub).trans ?_
      refine Finset.card_biUnion_le_card_mul _ _ _ ?_
      intro x hx
      exact Finset.card_image_le.trans (hmax x (Finset.mem_sdiff.1 hx).1)
    have h2 : #(W \ P) + #P = #W := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [← h2]
    nlinarith [sq_nonneg ((#(W \ P) : ℤ) - #P)]

lemma num {n Δ z E : ℝ} (h0 : 0 ≤ Δ) (hz : 0 ≤ z) (h1 : z + 2 * Δ ≤ n) (h2 : 2 * E ≤ n * Δ)
    (h3 : E ≤ z * Δ + n + (n - Δ - z) ^ 2 / 4) : E ≤ n ^ 2 / 7 + n := by
  have hn : 0 ≤ n := by linarith
  rcases le_or_gt (7 * Δ) (2 * n) with h | h
  · nlinarith
  · have e1 : z * z ≤ z * (n - 2 * Δ) := mul_le_mul_of_nonneg_left (by linarith) hz
    have e2 : z * (Δ - n / 4) ≤ (n - 2 * Δ) * (Δ - n / 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [sq_nonneg (Δ - 2 * n / 7)]

lemma cuatro {G : SimpleGraph V} [DecidableRel G.Adj] (A : V → Finset V)
    (hA : ∀ v, ∀ x ∈ A v, G.Adj v x) (hind : ∀ v, ∀ x ∈ A v, ∀ y ∈ A v, ¬ G.Adj x y)
    (hZ : ∀ v, #(univ.filter (fun u => 2 ≤ #((A v).filter (G.Adj u)))) + 2 * #(A v) ≤
      Fintype.card V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v → u ∈ A v ∧ v ∈ A u) :
    (#H.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 7 + Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : H.edgeFinset = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro e
      induction e using Sym2.ind with
      | _ a b => exact (hV.false a).elim
    rw [this]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have tri : ∀ a b c, H.Adj a b → H.Adj a c → ¬ H.Adj b c := by
    intro a b c hab hac hbc
    exact hind a b (hH _ _ hab).2 c (hH _ _ hac).2 (hA _ _ (hH _ _ hbc).2)
  obtain ⟨v, -, hmax⟩ := Finset.exists_max_image univ (fun x => H.degree x) univ_nonempty
  set D := H.neighborFinset v with hD
  have hDA : D ⊆ A v := by
    intro x hx
    rw [hD, SimpleGraph.mem_neighborFinset] at hx
    exact (hH _ _ hx).2
  let Z := univ.filter (fun u => 2 ≤ #((A v).filter (G.Adj u)))
  have hZm : ∀ u, u ∈ Z ↔ 2 ≤ #((A v).filter (G.Adj u)) := by intro u; simp [Z]
  have hZ' : #Z + 2 * #(A v) ≤ Fintype.card V := hZ v
  have hdeg : ∀ x, #(H.neighborFinset x) ≤ #D := fun x => hmax x (mem_univ x)
  have b1 : 2 * #H.edgeFinset ≤ Fintype.card V * #D := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ x, H.degree x ≤ ∑ _x : V, #D := Finset.sum_le_sum (fun x _ => hdeg x)
      _ = Fintype.card V * #D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have dDZ : Disjoint D Z := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [hZm] at hu'
    have : (A v).filter (G.Adj u) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun y hy => hind v u (hDA hu) y hy)
    rw [this, Finset.card_empty] at hu'
    omega
  let W := univ \ (D ∪ Z)
  have hW : #W + (#D + #Z) = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint dDZ, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  let E1 := Z.biUnion (fun z => (H.neighborFinset z).image (fun y => s(z, y)))
  let E2 := (univ \ Z).biUnion (fun u => (D.filter (H.Adj u)).image (fun d => s(u, d)))
  let E3 := H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)
  have hsub : H.edgeFinset ⊆ (E1 ∪ E2) ∪ E3 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      have hab : H.Adj a b := by
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Finset.mem_union, Finset.mem_union]
      by_cases ha : a ∈ Z
      · exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2
          ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).2 hab, rfl⟩⟩))
      by_cases hb : b ∈ Z
      · exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2
          ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).2 hab.symm, Sym2.eq_swap⟩⟩))
      by_cases haD : a ∈ D
      · exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨b, Finset.mem_sdiff.2 ⟨mem_univ _, hb⟩,
          Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨haD, hab.symm⟩, Sym2.eq_swap⟩⟩))
      by_cases hbD : b ∈ D
      · exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨a, Finset.mem_sdiff.2 ⟨mem_univ _, ha⟩,
          Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbD, hab⟩, rfl⟩⟩))
      · refine Or.inr (Finset.mem_filter.2 ⟨he, ?_⟩)
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_sdiff.2 ⟨mem_univ _, by
            rw [Finset.mem_union, not_or]; exact ⟨haD, ha⟩⟩
        · exact Finset.mem_sdiff.2 ⟨mem_univ _, by
            rw [Finset.mem_union, not_or]; exact ⟨hbD, hb⟩⟩
  have c1 : #E1 ≤ #Z * #D := by
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro z _
    exact Finset.card_image_le.trans (hdeg z)
  have c2 : #E2 ≤ Fintype.card V := by
    have : #E2 ≤ #(univ \ Z) * 1 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ ?_
      intro u hu
      refine Finset.card_image_le.trans ?_
      have h1 : ¬ 2 ≤ #((A v).filter (G.Adj u)) := by
        rw [← hZm]; exact (Finset.mem_sdiff.1 hu).2
      have h2 : D.filter (H.Adj u) ⊆ (A v).filter (G.Adj u) := by
        intro d hd
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨hDA hd.1, hA _ _ (hH _ _ hd.2).2⟩
      have := Finset.card_le_card h2
      omega
    rw [mul_one] at this
    exact this.trans (Finset.card_le_univ _)
  have c3 : 4 * #E3 ≤ #W ^ 2 := mantel H tri W
  have c4 : #H.edgeFinset ≤ #E1 + #E2 + #E3 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have c5 : #D ≤ #(A v) := Finset.card_le_card hDA
  refine num (Δ := (#D : ℝ)) (z := (#Z : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_ ?_
  · exact_mod_cast (by omega : #Z + 2 * #D ≤ Fintype.card V)
  · exact_mod_cast b1
  · have r1 : (#E1 : ℝ) ≤ #Z * #D := by exact_mod_cast c1
    have r2 : (#E2 : ℝ) ≤ Fintype.card V := by exact_mod_cast c2
    have r3 : 4 * (#E3 : ℝ) ≤ (#W : ℝ) ^ 2 := by exact_mod_cast c3
    have r4 : (#H.edgeFinset : ℝ) ≤ #E1 + #E2 + #E3 := by exact_mod_cast c4
    have r5 : (#W : ℝ) + (#D + #Z) = Fintype.card V := by exact_mod_cast hW
    have r6 : (Fintype.card V : ℝ) - #D - #Z = #W := by linarith
    rw [r6]
    linarith
end

theorem upper (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ G : SimpleGraph (Fin n), IsCritical 4 G →
      (G.edgeSet.ncard : ℝ) ≤ (1 / 7 + ε) * (n : ℝ) ^ 2 := by
  classical
  set η := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n₁, hn₁⟩ := uno (3 * η ^ 3) (by positivity)
  refine ⟨n₁ + ⌈4 / η⌉₊ + 1, fun n hn G hG => ?_⟩
  obtain ⟨h1, h2⟩ := crit_from (q := 3) hG
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hηn : 4 ≤ η * n := by
    have a1 : 4 / η ≤ (⌈4 / η⌉₊ : ℝ) := Nat.le_ceil _
    have a2 : (⌈4 / η⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 / η⌉₊ ≤ n)
    have a3 := a1.trans a2
    rw [div_le_iff₀ hη0] at a3
    linarith
  have hstep := hn₁ (Fin n) G (by rw [Fintype.card_fin]; omega)
  choose C hC1 hC2 using hstep
  rw [Fintype.card_fin] at hC2
  let B := univ.filter (fun v => 3 * η * n ≤ G.degree v ∧ ∀ l, G.Adj v l → η * n < #(C l v))
  have hBm : ∀ v, v ∈ B ↔ 3 * η * n ≤ G.degree v ∧ ∀ l, G.Adj v l → η * n < #(C l v) := by
    intro v; simp [B]
  have hB : (#B : ℝ) ≤ η * n := by
    have s1 : (#B : ℝ) * (3 * η * n * (η * n)) ≤
        ∑ v ∈ B, ∑ l ∈ G.neighborFinset v, (#(C l v) : ℝ) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ ?_
      intro v hv
      rw [hBm] at hv
      calc 3 * η * n * (η * n) ≤ (#(G.neighborFinset v) : ℝ) * (η * n) :=
            mul_le_mul_of_nonneg_right hv.1 (by positivity)
        _ ≤ ∑ l ∈ G.neighborFinset v, (#(C l v) : ℝ) := by
            rw [← nsmul_eq_mul]
            refine Finset.card_nsmul_le_sum _ _ _ ?_
            intro l hl
            exact (hv.2 l ((SimpleGraph.mem_neighborFinset _ _ _).1 hl)).le
    have s2 : ∑ v ∈ B, ∑ l ∈ G.neighborFinset v, (#(C l v) : ℝ) ≤ ∑ v, ∑ l, (#(C l v) : ℝ) := by
      refine (Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have s3 : ∑ v, ∑ l, (#(C l v) : ℝ) ≤ n * (3 * η ^ 3 * (n : ℝ) ^ 2) := by
      rw [Finset.sum_comm]
      calc ∑ l, ∑ v, (#(C l v) : ℝ) ≤ ∑ _l : Fin n, 3 * η ^ 3 * (n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun l _ => hC2 l)
        _ = n * (3 * η ^ 3 * (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s4 : (#B : ℝ) * (3 * η ^ 2 * (n : ℝ) ^ 2) ≤ η * n * (3 * η ^ 2 * (n : ℝ) ^ 2) := by
      calc (#B : ℝ) * (3 * η ^ 2 * (n : ℝ) ^ 2) = (#B : ℝ) * (3 * η * n * (η * n)) := by ring
        _ ≤ n * (3 * η ^ 3 * (n : ℝ) ^ 2) := s1.trans (s2.trans s3)
        _ = η * n * (3 * η ^ 2 * (n : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_right s4 (by positivity)
  have hA : ∀ v, ∃ A : Finset (Fin n), (∀ x ∈ A, G.Adj v x) ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      #(univ.filter (fun u => 2 ≤ #(A.filter (G.Adj u)))) + 2 * #A ≤ Fintype.card (Fin n) ∧
      (v ∉ B → (#(G.neighborFinset v \ A) : ℝ) ≤ 3 * η * n + 1) := by
    intro v
    by_cases hv : 3 * η * n ≤ G.degree v ∧ v ∉ B
    · obtain ⟨hd, hvB⟩ := hv
      have : ∃ l, G.Adj v l ∧ (#(C l v) : ℝ) ≤ η * n := by
        by_contra! hno
        exact hvB ((hBm v).2 ⟨hd, hno⟩)
      obtain ⟨l, hvl, hCl⟩ := this
      let A := G.neighborFinset v \ insert l (C l v)
      have hAm : ∀ x, x ∈ A ↔ G.Adj v x ∧ x ≠ l ∧ x ∉ C l v := by
        intro x
        simp only [A, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert, not_or]
      have hins : (#(insert l (C l v)) : ℝ) ≤ η * n + 1 := by
        have : (#(insert l (C l v)) : ℝ) ≤ #(C l v) + 1 := by
          exact_mod_cast Finset.card_insert_le _ _
        linarith
      have hsd : (#(G.neighborFinset v \ A) : ℝ) ≤ η * n + 1 := by
        refine le_trans ?_ hins
        have : G.neighborFinset v \ A ⊆ insert l (C l v) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          by_contra hx'
          exact hx.2 (Finset.mem_sdiff.2 ⟨hx.1, hx'⟩)
        exact_mod_cast Finset.card_le_card this
      have hA3 : 3 ≤ #A := by
        have e1 : #(G.neighborFinset v) ≤ #(insert l (C l v)) + #A := by
          have := Finset.le_card_sdiff (insert l (C l v)) (G.neighborFinset v)
          simp only [A]
          omega
        have e2 : (G.degree v : ℝ) ≤ #(insert l (C l v)) + #A := by exact_mod_cast e1
        have e3 : (3 : ℝ) ≤ #A := by linarith
        exact_mod_cast e3
      obtain ⟨k1, k2⟩ := dos h1 h2 hvl A (fun x hx => ((hAm x).1 hx).1)
        (fun h => ((hAm l).1 h).2.1 rfl) hA3
        (fun x hx y hy => hC1 l v hvl x y ((hAm x).1 hx).1 ((hAm y).1 hy).1
          ((hAm x).1 hx).2.2 ((hAm y).1 hy).2.2)
      refine ⟨A, fun x hx => ((hAm x).1 hx).1, k1, k2, fun _ => ?_⟩
      have : 0 ≤ 2 * (η * n) := by positivity
      linarith
    · refine ⟨∅, by simp, by simp, by simp, fun hvB => ?_⟩
      have hd : (G.degree v : ℝ) < 3 * η * n := by
        by_contra! h
        exact hv ⟨h, hvB⟩
      rw [Finset.sdiff_empty]
      have : (#(G.neighborFinset v) : ℝ) = G.degree v := rfl
      linarith
  choose A hA1 hA2 hA3 hA4 using hA
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ∈ A v ∧ v ∈ A u
      symm := ⟨fun u v h => ⟨h.2, h.1⟩⟩
      loopless := ⟨fun u h => (hA1 u u h.1).ne rfl⟩ }
  have hmain := cuatro A hA1 hA2 hA3 H (fun u v h => h)
  rw [Fintype.card_fin] at hmain
  let S : Fin n → Finset (Sym2 (Fin n)) := fun v =>
    (G.neighborFinset v \ A v).image (fun u => s(v, u))
  have hsub : G.edgeFinset ⊆ H.edgeFinset ∪ univ.biUnion S := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      have hab : G.Adj a b := by
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Finset.mem_union]
      by_cases ha : b ∈ A a
      · by_cases hb : a ∈ A b
        · left
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact ⟨hb, ha⟩
        · exact Or.inr (Finset.mem_biUnion.2 ⟨b, mem_univ _, Finset.mem_image.2
            ⟨a, Finset.mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hab.symm, hb⟩,
              Sym2.eq_swap⟩⟩)
      · exact Or.inr (Finset.mem_biUnion.2 ⟨a, mem_univ _, Finset.mem_image.2
          ⟨b, Finset.mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hab, ha⟩, rfl⟩⟩)
  have hSv : ∀ v, (#(S v) : ℝ) ≤ (3 * η * n + 1) + (if v ∈ B then (n : ℝ) else 0) := by
    intro v
    have e1 : (#(S v) : ℝ) ≤ #(G.neighborFinset v \ A v) := by exact_mod_cast Finset.card_image_le
    by_cases hv : v ∈ B
    · rw [if_pos hv]
      have e2 : (#(G.neighborFinset v \ A v) : ℝ) ≤ n := by
        have := Finset.card_le_univ (G.neighborFinset v \ A v)
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have : 0 ≤ 3 * η * n := by positivity
      linarith
    · rw [if_neg hv]
      have := hA4 v hv
      linarith
  have hsum : ∑ v, (#(S v) : ℝ) ≤ n * (3 * η * n + 1) + #B * n := by
    refine (Finset.sum_le_sum (fun v _ => hSv v)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hcard : (#G.edgeFinset : ℝ) ≤ #H.edgeFinset + ∑ v, (#(S v) : ℝ) := by
    have : #G.edgeFinset ≤ #H.edgeFinset + ∑ v, #(S v) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast this
  have hnc : G.edgeSet.ncard = #G.edgeFinset := Set.ncard_eq_toFinset_card' _
  rw [hnc]
  have hBn : (#B : ℝ) * n ≤ η * n * n := mul_le_mul_of_nonneg_right hB hn0.le
  have hlin : 4 * (n : ℝ) ≤ η * n * n := mul_le_mul_of_nonneg_right hηn hn0.le
  have hε' : ε = 10 * η := by rw [hη]; ring
  rw [hε']
  nlinarith

end

theorem four_below_five :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / 14 - ε) * (n : ℝ) ^ 2 ≤ f 4 n ∧
      (f 4 n : ℝ) ≤ (1 / 7 + ε) * (n : ℝ) ^ 2 ∧
      (2 / 13 - ε) * (n : ℝ) ^ 2 ≤ f 5 n) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f 4 n < f 5 n := by
  have hup : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (f 4 n : ℝ) ≤ (1 / 7 + ε) * (n : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := upper ε hε
    refine ⟨N, fun n hn => ?_⟩
    rcases Set.eq_empty_or_nonempty
      {m | ∃ G : SimpleGraph (Fin n), IsCritical 4 G ∧ G.edgeSet.ncard = m} with h | h
    · have h0 : f 4 n = 0 := by rw [f, h, csSup_empty]; rfl
      rw [h0, Nat.cast_zero]
      positivity
    · obtain ⟨G, hG, hm⟩ := Nat.sSup_mem h (f_bdd 4 n)
      have h1 : f 4 n = G.edgeSet.ncard := hm.symm
      rw [h1]
      exact hN n hn G hG
  constructor
  · intro ε hε
    obtain ⟨N₁, h₁⟩ := low4 ε hε
    obtain ⟨N₂, h₂⟩ := hup ε hε
    obtain ⟨N₃, h₃⟩ := low5 ε hε
    exact ⟨N₁ + N₂ + N₃, fun n hn =>
      ⟨h₁ n (by omega), h₂ n (by omega), h₃ n (by omega)⟩⟩
  · obtain ⟨N₂, h₂⟩ := hup (1 / 364) (by norm_num)
    obtain ⟨N₃, h₃⟩ := low5 (1 / 364) (by norm_num)
    refine ⟨N₂ + N₃ + 1, fun n hn => ?_⟩
    have a := h₂ n (by omega)
    have b := h₃ n (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have d : (f 4 n : ℝ) < (f 5 n : ℝ) := by nlinarith
    exact_mod_cast d

end Erdos917.FourBelowFive
