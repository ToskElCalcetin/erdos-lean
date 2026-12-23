import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Erdos580.SmallColourClass

universe u v

def IsColourClass {W : Type v} (T : SimpleGraph W) (A : Finset W) : Prop :=
  ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)

structure PlantedTree (A B : Type v) where
  top : A
  par : B → A
  up : A → Option B
  ha : A → ℕ
  hb : B → ℕ
  up_top : ∀ α, up α = none ↔ α = top
  par_lt : ∀ v, ha (par v) < hb v
  up_lt : ∀ α v, up α = some v → hb v < ha α
  child : ∀ v, ∃ α, up α = some v

section Core

open scoped Classical
open Finset

variable {V : Type u} {A B : Type v} [Fintype V] [Fintype A] [Fintype B]

noncomputable def kids (t : PlantedTree A B) (v : B) : Finset A :=
  univ.filter (fun α => t.up α = some v)

noncomputable def lk (t : PlantedTree A B) (v : B) : Finset A :=
  (kids t v).filter (fun α => ∀ w, t.par w ≠ α)

noncomputable def conn (t : PlantedTree A B) : Finset A := univ.image t.par

noncomputable def cov (t : PlantedTree A B) (P : Finset B) : Finset A :=
  univ.filter (fun α => ∀ v, t.up α = some v → v ∈ P)

def Clo (t : PlantedTree A B) (P : Finset B) : Prop := ∀ v ∈ P, t.par v ∈ cov t P

def LeafBalanced (t : PlantedTree A B) : Prop :=
  (∀ v, (lk t v).card = 0) ∨
    ∃ b, (∀ v, t.par v = t.top ↔ v = b) ∧ ∀ v, (lk t v).card ≤ (lk t b).card + 1

noncomputable def nb (G : SimpleGraph V) (E : Finset V) (x : V) : Finset V :=
  E.filter (fun y => G.Adj x y)

noncomputable def ms (G : SimpleGraph V) (E : Finset V) (x : V) : Finset V :=
  E.filter (fun y => ¬ G.Adj x y)

structure PE (t : PlantedTree A B) (G : SimpleGraph V) (L : Finset V) (K : Finset A)
    (P : Finset B) (f : A → V) (g : B → V) : Prop where
  injA : ∀ α ∈ K, ∀ β ∈ K, f α = f β → α = β
  injB : ∀ v ∈ P, ∀ w ∈ P, g v = g w → v = w
  ne : ∀ α ∈ K, ∀ v ∈ P, f α ≠ g v
  memL : ∀ α ∈ K, f α ∈ L
  par : ∀ v ∈ P, G.Adj (f (t.par v)) (g v)
  up : ∀ α ∈ K, ∀ v ∈ P, t.up α = some v → G.Adj (f α) (g v)

def Embeds (t : PlantedTree A B) (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∃ f g, PE t G L univ univ f g

theorem mem_nb {G : SimpleGraph V} {E : Finset V} {x y : V} :
    y ∈ nb G E x ↔ y ∈ E ∧ G.Adj x y := by simp [nb]

theorem mem_ms {G : SimpleGraph V} {E : Finset V} {x y : V} :
    y ∈ ms G E x ↔ y ∈ E ∧ ¬ G.Adj x y := by simp [ms]

theorem mem_kids {t : PlantedTree A B} {v : B} {α : A} : α ∈ kids t v ↔ t.up α = some v := by
  simp [kids]

theorem mem_lk {t : PlantedTree A B} {v : B} {α : A} :
    α ∈ lk t v ↔ t.up α = some v ∧ ∀ w, t.par w ≠ α := by
  simp [lk, mem_kids]

theorem mem_conn {t : PlantedTree A B} {α : A} : α ∈ conn t ↔ ∃ w, t.par w = α := by
  simp [conn]

theorem mem_cov {t : PlantedTree A B} {P : Finset B} {α : A} :
    α ∈ cov t P ↔ ∀ v, t.up α = some v → v ∈ P := by
  simp [cov]

theorem top_mem_cov (t : PlantedTree A B) (P : Finset B) : t.top ∈ cov t P := by
  rw [mem_cov]
  intro v hv
  rw [(t.up_top _).2 rfl] at hv
  cases hv

theorem cov_univ (t : PlantedTree A B) : cov t univ = univ := by
  ext α; simp [mem_cov]

theorem cov_empty (t : PlantedTree A B) : cov t ∅ = {t.top} := by
  ext α
  rw [mem_cov, mem_singleton, ← t.up_top]
  constructor
  · intro h
    cases h2 : t.up α with
    | none => rfl
    | some v => exact absurd (h v h2) (notMem_empty _)
  · intro h v hv
    rw [h] at hv
    cases hv

theorem cov_insert (t : PlantedTree A B) (P : Finset B) (v : B) :
    cov t (insert v P) = cov t P ∪ kids t v := by
  ext α
  rw [mem_union, mem_cov, mem_cov, mem_kids]
  cases h2 : t.up α with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, mem_insert]
    constructor
    · intro h
      rcases h w rfl with h | h
      · exact Or.inr h
      · exact Or.inl (fun v hv => hv ▸ h)
    · rintro (h | h) x hx
      · exact Or.inr (h x hx)
      · exact Or.inl (hx.symm.trans h)

theorem cov_mono (t : PlantedTree A B) {P Q : Finset B} (h : P ⊆ Q) : cov t P ⊆ cov t Q := by
  intro α hα
  rw [mem_cov] at hα ⊢
  exact fun v hv => h (hα v hv)

theorem clo_insert {t : PlantedTree A B} {P : Finset B} {v : B} (h : Clo t P)
    (hv : t.par v ∈ cov t P) : Clo t (insert v P) := by
  intro w hw
  apply cov_mono t (subset_insert v P)
  rcases mem_insert.1 hw with rfl | hw
  · exact hv
  · exact h w hw

theorem clo_empty (t : PlantedTree A B) : Clo t ∅ := fun v hv => absurd hv (notMem_empty v)

theorem clo_univ (t : PlantedTree A B) : Clo t univ := fun v _ => by rw [cov_univ]; exact mem_univ _

theorem clo_induction (t : PlantedTree A B) (p : Finset B → Prop) {P₀ S : Finset B}
    (h0S : P₀ ⊆ S) (hP₀ : Clo t P₀) (hS : Clo t S) (h0 : p P₀)
    (step : ∀ P v, P₀ ⊆ P → P ⊆ S → Clo t P → v ∈ S → v ∉ P → t.par v ∈ cov t P → p P →
      p (insert v P)) : p S := by
  have key : ∀ k, ∀ P, (S \ P).card = k → P₀ ⊆ P → P ⊆ S → Clo t P → p P → p S := by
    intro k
    induction k with
    | zero =>
      intro P hk h1 h2 h3 h4
      have h5 : S ⊆ P := by
        rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hk
        exact hk
      exact (Subset.antisymm h2 h5) ▸ h4
    | succ k ih =>
      intro P hk h1 h2 h3 h4
      have hne : (S \ P).Nonempty := by rw [← card_pos]; omega
      obtain ⟨v, hv, hmin⟩ := exists_min_image (S \ P) t.hb hne
      rw [mem_sdiff] at hv
      have hpar : t.par v ∈ cov t P := by
        rw [mem_cov]
        intro w hw
        by_contra hwP
        have hwS : w ∈ S := (mem_cov.1 (hS v hv.1)) w hw
        have h7 := hmin w (mem_sdiff.2 ⟨hwS, hwP⟩)
        have h5 := t.up_lt _ _ hw
        have h6 := t.par_lt v
        omega
      refine ih (insert v P) ?_ (h1.trans (subset_insert _ _)) (insert_subset hv.1 h2)
        (clo_insert h3 hpar) (step P v h1 h2 h3 hv.1 hv.2 hpar h4)
      have h8 : S \ insert v P = (S \ P).erase v := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [h8, card_erase_of_mem (mem_sdiff.2 hv), hk]
      rfl
  exact key _ P₀ rfl (Subset.refl _) h0S hP₀ h0

theorem disj_cov_kids {t : PlantedTree A B} {P : Finset B} {v : B} (hv : v ∉ P) :
    Disjoint (cov t P) (kids t v) := by
  rw [disjoint_left]
  intro α h1 h2
  exact hv (mem_cov.1 h1 v (mem_kids.1 h2))

theorem card_cov_add {t : PlantedTree A B} {P S : Finset B} {v : B} (hv : v ∉ P) (hvS : v ∈ S)
    (hPS : P ⊆ S) : (cov t P).card + (kids t v).card ≤ (cov t S).card := by
  rw [← card_union_of_disjoint (disj_cov_kids hv), ← cov_insert]
  exact card_le_card (cov_mono t (insert_subset hvS hPS))

theorem sum_kids (t : PlantedTree A B) : ∑ v, (kids t v).card + 1 = Fintype.card A := by
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset A)) (t := (univ : Finset (Option B)))
    (f := t.up) (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at h1
  have h2 : (univ.filter (fun α => t.up α = none)).card = 1 := by
    rw [card_eq_one]
    refine ⟨t.top, ?_⟩
    ext α
    simp [t.up_top]
  rw [h2, card_univ] at h1
  rw [h1, add_comm]
  rfl

theorem kids_pos (t : PlantedTree A B) (v : B) : 1 ≤ (kids t v).card := by
  obtain ⟨α, hα⟩ := t.child v
  exact card_pos.2 ⟨α, mem_kids.2 hα⟩

theorem card_B_lt (t : PlantedTree A B) : Fintype.card B + 1 ≤ Fintype.card A := by
  rw [← sum_kids t]
  have h : ∑ _v : B, 1 ≤ ∑ v, (kids t v).card := sum_le_sum (fun v _ => kids_pos t v)
  simp at h
  omega

theorem hall_on {ι : Type v} (s : Finset ι) (f₀ : ι → V) (K : ι → Finset V)
    (h : ∀ J ⊆ s, J.card ≤ (J.biUnion K).card) :
    ∃ φ : ι → V, (∀ i ∈ s, φ i ∈ K i) ∧ (∀ i ∈ s, ∀ j ∈ s, φ i = φ j → i = j) ∧
      ∀ i, i ∉ s → φ i = f₀ i := by
  have h1 := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : {x // x ∈ s} => K i.1)).1 (by
      intro J
      have h2 := h (J.map (Function.Embedding.subtype _)) (by
        intro x hx
        rw [mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2)
      rw [card_map] at h2
      refine h2.trans (card_le_card ?_)
      intro x hx
      rw [mem_biUnion] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      rw [mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, hz, hxy⟩)
  obtain ⟨F, hF1, hF2⟩ := h1
  refine ⟨fun i => if hi : i ∈ s then F ⟨i, hi⟩ else f₀ i, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_eq_left]
    exact hF2 ⟨i, hi⟩
  · intro i hi j hj hij
    simp only [hi, hj, dite_eq_left] at hij
    exact congrArg Subtype.val (hF1 hij)
  · intro i hi
    simp only [hi, dite_eq_right, not_false_eq_true]

theorem sdr {ι : Type v} (s : Finset ι) (f₀ : ι → V) (K : ι → Finset V)
    (h : ∀ i ∈ s, s.card ≤ (K i).card) :
    ∃ φ : ι → V, (∀ i ∈ s, φ i ∈ K i) ∧ (∀ i ∈ s, ∀ j ∈ s, φ i = φ j → i = j) ∧
      ∀ i, i ∉ s → φ i = f₀ i := by
  apply hall_on
  intro J hJ
  rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  · exact ((card_le_card hJ).trans (h j (hJ hj))).trans
      (card_le_card (subset_biUnion_of_mem K hj))

theorem PE.extend {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {K : Finset A}
    {P : Finset B} {f : A → V} {g : B → V} (h : PE t G L K P f g)
    (hP : ∀ w ∈ P, t.par w ∈ K) {v : B} (hv : v ∉ P) (hK : ∀ α ∈ K, t.up α ≠ some v)
    (hp : t.par v ∈ K) {c : Finset A} (hc : ∀ α ∈ c, t.up α = some v) {y : V}
    (hy1 : G.Adj (f (t.par v)) y) (hy2 : ∀ α ∈ K, f α ≠ y) (hy3 : ∀ w ∈ P, g w ≠ y)
    {Z : Finset V} (hZL : Z ⊆ L) (hZ1 : ∀ z ∈ Z, G.Adj z y) (hZ2 : ∀ α ∈ K, f α ∉ Z)
    (hZ3 : ∀ w ∈ P, g w ∉ Z) (hcard : c.card ≤ Z.card) :
    ∃ f' g', PE t G L (K ∪ c) (insert v P) f' g' ∧ (∀ α ∈ K, f' α = f α) ∧
      (∀ w ∈ P, g' w = g w) ∧ g' v = y ∧ ∀ α ∈ c, f' α ∈ Z := by
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := sdr c f (fun _ => Z) (fun _ _ => hcard)
  have hKc : ∀ α ∈ K, α ∉ c := fun α h1 h2 => hK α h1 (hc α h2)
  have e1 : ∀ α ∈ K, φ α = f α := fun α h1 => hφ3 α (hKc α h1)
  have e2 : ∀ w ∈ P, (fun w => if w = v then y else g w) w = g w := by
    intro w hw
    have : w ≠ v := fun h => hv (h ▸ hw)
    simp [this]
  have e3 : (fun w => if w = v then y else g w) v = y := by simp
  generalize (fun w => if w = v then y else g w) = g' at e2 e3
  refine ⟨φ, g', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2, e3, hφ1⟩
  · intro α hα β hβ hab
    rcases mem_union.1 hα with hα | hα <;> rcases mem_union.1 hβ with hβ | hβ
    · rw [e1 α hα, e1 β hβ] at hab
      exact h.injA α hα β hβ hab
    · exact absurd (hφ1 β hβ) (by rw [← hab, e1 α hα]; exact hZ2 α hα)
    · exact absurd (hφ1 α hα) (by rw [hab, e1 β hβ]; exact hZ2 β hβ)
    · exact hφ2 α hα β hβ hab
  · intro w hw x hx hab
    rcases mem_insert.1 hw with hw' | hw' <;> rcases mem_insert.1 hx with hx' | hx'
    · rw [hw', hx']
    · rw [hw', e3, e2 x hx'] at hab
      exact absurd hab.symm (hy3 x hx')
    · rw [hx', e3, e2 w hw'] at hab
      exact absurd hab (hy3 w hw')
    · rw [e2 w hw', e2 x hx'] at hab
      exact h.injB w hw' x hx' hab
  · intro α hα w hw
    rcases mem_union.1 hα with hα | hα <;> rcases mem_insert.1 hw with rfl | hw
    · rw [e1 α hα, e3]
      exact hy2 α hα
    · rw [e1 α hα, e2 w hw]
      exact h.ne α hα w hw
    · rw [e3]
      exact (hZ1 _ (hφ1 α hα)).ne
    · rw [e2 w hw]
      exact fun hab => hZ3 w hw (hab ▸ hφ1 α hα)
  · intro α hα
    rcases mem_union.1 hα with hα | hα
    · rw [e1 α hα]
      exact h.memL α hα
    · exact hZL (hφ1 α hα)
  · intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · rw [e3, e1 _ hp]
      exact hy1
    · rw [e2 w hw, e1 _ (hP w hw)]
      exact h.par w hw
  · intro α hα w hw hu
    rcases mem_union.1 hα with hα | hα <;> rcases mem_insert.1 hw with rfl | hw
    · exact absurd hu (hK α hα)
    · rw [e1 α hα, e2 w hw]
      exact h.up α hα w hw hu
    · rw [e3]
      exact hZ1 _ (hφ1 α hα)
    · rw [hc α hα] at hu
      exact absurd hw (by rw [← Option.some.inj hu]; exact hv)

theorem sum_nb_comm (G : SimpleGraph V) (S E : Finset V) (w : V → ℝ) :
    ∑ y ∈ E, ∑ x ∈ nb G S y, w x = ∑ x ∈ S, w x * ((nb G E x).card : ℝ) := by
  simp only [nb, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext y
  simp [G.adj_comm]

theorem dc_nb (G : SimpleGraph V) (S E : Finset V) :
    ∑ x ∈ S, ((nb G E x).card : ℝ) = ∑ y ∈ E, ((nb G S y).card : ℝ) := by
  have h := sum_nb_comm G S E (fun _ => 1)
  simp at h
  exact h.symm

theorem nb_add_ms (G : SimpleGraph V) (E : Finset V) (x : V) :
    ((nb G E x).card : ℝ) + ((ms G E x).card : ℝ) = E.card := by
  have h := card_filter_add_card_filter_not (s := E) (fun y => G.Adj x y)
  exact_mod_cast h

theorem dc_ms (G : SimpleGraph V) (S E : Finset V) :
    ∑ x ∈ S, ((ms G E x).card : ℝ) = ∑ y ∈ E, ((ms G S y).card : ℝ) := by
  have h1 : ∀ x ∈ S, ((ms G E x).card : ℝ) = E.card - (nb G E x).card := fun x _ => by
    linarith [nb_add_ms G E x]
  have h2 : ∀ y ∈ E, ((ms G S y).card : ℝ) = S.card - (nb G S y).card := fun x _ => by
    linarith [nb_add_ms G S x]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_sub_distrib, sum_sub_distrib, dc_nb]
  simp [mul_comm]

theorem nb_mono (G : SimpleGraph V) {E F : Finset V} (h : E ⊆ F) (x : V) : nb G E x ⊆ nb G F x :=
  filter_subset_filter _ h

theorem nb_subset (G : SimpleGraph V) (E : Finset V) (x : V) : nb G E x ⊆ E := filter_subset _ _

theorem free_card (Z Q : Finset V) : (Z.card : ℝ) - Q.card ≤ ((Z \ Q).card : ℝ) := by
  have h := le_card_sdiff Q Z
  have h2 : Z.card ≤ (Z \ Q).card + Q.card := by omega
  have h3 : (Z.card : ℝ) ≤ (Z \ Q).card + Q.card := by exact_mod_cast h2
  linarith

noncomputable def nbh (t : PlantedTree A B) (v : B) : Finset A := insert (t.par v) (kids t v)

theorem mem_nbh {t : PlantedTree A B} {v : B} {α : A} :
    α ∈ nbh t v ↔ α = t.par v ∨ t.up α = some v := by
  simp [nbh, mem_kids]

theorem nbh_sub_cov {t : PlantedTree A B} {P : Finset B} (hP : Clo t P) {v : B} (hv : v ∈ P) :
    nbh t v ⊆ cov t P := by
  intro α hα
  rcases mem_nbh.1 hα with h | h
  · rw [h]
    exact hP v hv
  · rw [mem_cov]
    intro w hw
    rw [h] at hw
    exact Option.some.inj hw ▸ hv

theorem colouring (t : PlantedTree A B) : ∃ col : A → Fin 80, ∀ v, (kids t v).card < 80 →
    ∀ α ∈ nbh t v, ∀ β ∈ nbh t v, col α = col β → α = β := by
  have key := clo_induction t (fun P => ∃ col : A → Fin 80, ∀ v ∈ P, (kids t v).card < 80 →
    ∀ α ∈ nbh t v, ∀ β ∈ nbh t v, col α = col β → α = β) (empty_subset univ) (clo_empty t)
    (clo_univ t) ⟨fun _ => 0, fun v hv => absurd hv (notMem_empty v)⟩ ?_
  · obtain ⟨col, h⟩ := key
    exact ⟨col, fun v => h v (mem_univ v)⟩
  · rintro P v - - hclo - hv hpar ⟨col, h⟩
    by_cases hk : (kids t v).card < 80
    · obtain ⟨φ, h1, h2, h3⟩ := sdr (kids t v) col (fun _ => univ.erase (col (t.par v))) (by
        intro _ _
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega)
      have h4 : ∀ α ∈ cov t P, φ α = col α := fun α hα =>
        h3 α (fun hh => disjoint_left.1 (disj_cov_kids hv) hα hh)
      refine ⟨φ, fun w hw hwk α hα β hβ hab => ?_⟩
      rcases mem_insert.1 hw with hw | hw
      · rw [hw] at hα hβ
        rcases mem_insert.1 hα with hα | hα <;> rcases mem_insert.1 hβ with hβ | hβ
        · rw [hα, hβ]
        · have q := h1 β hβ
          rw [← hab, hα, h4 _ hpar] at q
          exact absurd rfl (mem_erase.1 q).1
        · have q := h1 α hα
          rw [hab, hβ, h4 _ hpar] at q
          exact absurd rfl (mem_erase.1 q).1
        · exact h2 α hα β hβ hab
      · have q := nbh_sub_cov hclo hw
        rw [h4 α (q hα), h4 β (q hβ)] at hab
        exact h w hw hwk α hα β hβ hab
    · refine ⟨col, fun w hw hwk => ?_⟩
      rcases mem_insert.1 hw with hw | hw
      · rw [hw] at hwk
        exact absurd hwk hk
      · exact h w hw hwk

noncomputable def wide (t : PlantedTree A B) (P : Finset B) : Finset B :=
  P.filter (fun v => 80 ≤ (kids t v).card)

noncomputable def wA (t : PlantedTree A B) (P : Finset B) : Finset A := (wide t P).biUnion (nbh t)

theorem mem_wide {t : PlantedTree A B} {P : Finset B} {v : B} :
    v ∈ wide t P ↔ v ∈ P ∧ 80 ≤ (kids t v).card := by simp [wide]

theorem wA_sub_cov {t : PlantedTree A B} {P : Finset B} (hP : Clo t P) : wA t P ⊆ cov t P := by
  intro α hα
  obtain ⟨v, hv, hα⟩ := mem_biUnion.1 hα
  exact nbh_sub_cov hP (mem_wide.1 hv).1 hα

theorem wA_mono (t : PlantedTree A B) {P Q : Finset B} (h : P ⊆ Q) : wA t P ⊆ wA t Q :=
  biUnion_subset_biUnion_of_subset_left _ (filter_subset_filter _ h)

theorem card_wide (t : PlantedTree A B) :
    80 * (wide t univ).card + 1 ≤ Fintype.card A ∧
      (wA t univ).card + Fintype.card B + 1 ≤ Fintype.card A + 2 * (wide t univ).card := by
  have h1 := sum_kids t
  have h2 := sum_sdiff (f := fun v => (kids t v).card) (subset_univ (wide t univ))
  have h3 : (wide t univ).card * 80 ≤ ∑ v ∈ wide t univ, (kids t v).card := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun v hv => (mem_wide.1 hv).2)
  have h4 : (univ \ wide t univ).card * 1 ≤ ∑ v ∈ univ \ wide t univ, (kids t v).card := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun v _ => kids_pos t v)
  have h5 : (wA t univ).card ≤ ∑ v ∈ wide t univ, ((kids t v).card + 1) :=
    card_biUnion_le.trans (sum_le_sum (fun v _ => card_insert_le _ _))
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h5
  have h6 := card_sdiff_add_card_eq_card (subset_univ (wide t univ))
  rw [card_univ] at h6
  constructor <;> omega

theorem few_missing {G : SimpleGraph V} {S₁ E : Finset V} {c m k : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ S₁, ((ms G E x).card : ℝ) ≤ m) (hk : (S₁.card : ℝ) * m ≤ k * c) :
    ((E.filter (fun y => c < ((ms G S₁ y).card : ℝ))).card : ℝ) ≤ k := by
  have h1 : ((E.filter (fun y => c < ((ms G S₁ y).card : ℝ))).card : ℝ) * c ≤
      ∑ y ∈ E.filter (fun y => c < ((ms G S₁ y).card : ℝ)), ((ms G S₁ y).card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun y hy => (mem_filter.1 hy).2.le)
  have h2 : ∑ y ∈ E.filter (fun y => c < ((ms G S₁ y).card : ℝ)), ((ms G S₁ y).card : ℝ) ≤
      ∑ y ∈ E, ((ms G S₁ y).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have h3 := dc_ms G S₁ E
  have h4 : ∑ x ∈ S₁, ((ms G E x).card : ℝ) ≤ S₁.card * m := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ h
  exact le_of_mul_le_mul_right (by linarith) hc

theorem place_wide {t : PlantedTree A B} {G : SimpleGraph V} {L S₁ E : Finset V} {a n μ : ℝ}
    (ha : a = Fintype.card A) (hbig : 2 ^ 147 ≤ a) (hC : 2 ^ 150 * a ≤ n)
    (hLc : L.card + 1 = 2 * Fintype.card A) (hSL : S₁ ⊆ L)
    (h5b : ∀ x ∈ S₁, ((ms G E x).card : ℝ) ≤ μ * n) (hμ : μ ≤ 1 / 2048) (hE : n / 3 ≤ E.card)
    (hSa : (S₁.card : ℝ) ≤ a) (hS₁ : (1 - 1 / 2 ^ 34) * a ≤ S₁.card)
    (hwA : ((wA t univ).card : ℝ) ≤ a - a / 40 - 1) :
    ∃ f h, PE t G L (wA t univ) (wide t univ) f h ∧ (∀ α ∈ wA t univ, f α ∈ S₁) ∧
      ∀ v ∈ wide t univ, h v ∉ L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hn0 : 0 < n := by linarith
  have hμn : μ * n ≤ 1 / 2048 * n := mul_le_mul_of_nonneg_right hμ hn0.le
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have hBr : (Fintype.card B : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast card_B_lt t
  have hS0 : (0 : ℝ) < S₁.card := by linarith
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (by exact_mod_cast hS0 : 0 < S₁.card)
  refine clo_induction t (fun P => ∃ f h, PE t G L (wA t P) (wide t P) f h ∧
    (∀ α ∈ wA t P, f α ∈ S₁) ∧ ∀ v ∈ wide t P, h v ∉ L) (empty_subset univ) (clo_empty t)
    (clo_univ t) ?_ ?_
  · have h1 : wide t ∅ = ∅ := by simp [wide]
    have h2 : wA t ∅ = ∅ := by simp [wA, h1]
    rw [h1, h2]
    exact ⟨fun _ => x₀, fun _ => x₀, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩,
      by simp, by simp⟩
  · rintro P v - - hclo - hv hpar ⟨f, h, h1, h2, h3⟩
    by_cases hk : 80 ≤ (kids t v).card
    swap
    · have e1 : wide t (insert v P) = wide t P := by
        rw [wide, filter_insert, ite_eq_right hk, wide]
      have e2 : wA t (insert v P) = wA t P := by rw [wA, e1, wA]
      rw [e1, e2]
      exact ⟨f, h, h1, h2, h3⟩
    have e1 : wide t (insert v P) = insert v (wide t P) := by
      rw [wide, filter_insert, ite_eq_left hk, wide]
    have e2 : wA t (insert v P) = insert (t.par v) (wA t P) ∪ kids t v := by
      rw [wA, e1, biUnion_insert, wA, nbh]
      ext α
      simp only [mem_union, mem_insert]
      tauto
    have hvw : v ∉ wide t P := fun hh => hv (mem_wide.1 hh).1
    have hKv : ∀ α ∈ insert (t.par v) (wA t P), t.up α ≠ some v := by
      intro α hα hu
      have : α ∈ cov t P := by
        rcases mem_insert.1 hα with hα | hα
        · rw [hα]
          exact hpar
        · exact wA_sub_cov hclo hα
      exact hv (mem_cov.1 this v hu)
    have hcK : (insert (t.par v) (wA t P)).card + (kids t v).card ≤ (wA t univ).card := by
      rw [← card_union_of_disjoint]
      · rw [← e2]
        exact card_le_card (wA_mono t (subset_univ _))
      · rw [disjoint_left]
        exact fun α hα hα' => hKv α hα (mem_kids.1 hα')
    have hcKr : ((insert (t.par v) (wA t P)).card : ℝ) + (kids t v).card ≤ (wA t univ).card := by
      exact_mod_cast hcK
    obtain ⟨f₁, k1, k2⟩ : ∃ f₁, PE t G L (insert (t.par v) (wA t P)) (wide t P) f₁ h ∧
        ∀ α ∈ insert (t.par v) (wA t P), f₁ α ∈ S₁ := by
      by_cases hp : t.par v ∈ wA t P
      · rw [insert_eq_of_mem hp]
        exact ⟨f, h1, h2⟩
      · have c1 : ((wA t P).image f).card < S₁.card := by
          have c2 : ((wA t P).image f).card ≤ (wA t univ).card :=
            card_image_le.trans (card_le_card (wA_mono t (subset_univ _)))
          have c3 : (((wA t P).image f).card : ℝ) ≤ (wA t univ).card := by exact_mod_cast c2
          have c4 : (((wA t P).image f).card : ℝ) < S₁.card := by linarith
          exact_mod_cast c4
        obtain ⟨z, hz1, hz2⟩ := exists_mem_notMem_of_card_lt_card c1
        have d1 : Function.update f (t.par v) z (t.par v) = z := Function.update_self ..
        have d2 : ∀ α ∈ wA t P, Function.update f (t.par v) z α = f α := by
          intro α hα
          have hne : α ≠ t.par v := by
            intro hh
            rw [hh] at hα
            exact hp hα
          exact Function.update_of_ne hne _ _
        have hz3 : ∀ α ∈ wA t P, f α ≠ z := fun α hα hh => hz2 (hh ▸ mem_image_of_mem f hα)
        refine ⟨Function.update f (t.par v) z, ⟨?_, h1.injB, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro α hα β hβ hab
          rcases mem_insert.1 hα with hα | hα <;> rcases mem_insert.1 hβ with hβ | hβ
          · rw [hα, hβ]
          · rw [hα, d1, d2 β hβ] at hab
            exact absurd hab.symm (hz3 β hβ)
          · rw [hβ, d1, d2 α hα] at hab
            exact absurd hab (hz3 α hα)
          · rw [d2 α hα, d2 β hβ] at hab
            exact h1.injA α hα β hβ hab
        · intro α hα w hw
          rcases mem_insert.1 hα with hα | hα
          · rw [hα, d1]
            exact fun hh => h3 w hw (hh ▸ hSL hz1)
          · rw [d2 α hα]
            exact h1.ne α hα w hw
        · intro α hα
          rcases mem_insert.1 hα with hα | hα
          · rw [hα, d1]
            exact hSL hz1
          · rw [d2 α hα]
            exact h1.memL α hα
        · intro w hw
          rw [d2 _ (mem_biUnion.2 ⟨w, hw, mem_nbh.2 (Or.inl rfl)⟩)]
          exact h1.par w hw
        · intro α _ w hw hu
          have hα' : α ∈ wA t P := mem_biUnion.2 ⟨w, hw, mem_nbh.2 (Or.inr hu)⟩
          rw [d2 α hα']
          exact h1.up α hα' w hw hu
        · intro α hα
          rcases mem_insert.1 hα with hα | hα
          · rw [hα, d1]
            exact hz1
          · rw [d2 α hα]
            exact h2 α hα
    have hpK : t.par v ∈ insert (t.par v) (wA t P) := mem_insert_self _ _
    have hx := k2 _ hpK
    have hμ0 : 0 ≤ μ * n := le_trans (Nat.cast_nonneg _) (h5b _ hx)
    have hbad := few_missing (G := G) (S₁ := S₁) (E := E) (c := a / 80) (m := μ * n)
      (k := 80 * (μ * n)) (by linarith) h5b (by
        have := mul_le_mul_of_nonneg_right hSa hμ0
        linarith)
    set bad := E.filter (fun y => a / 80 < ((ms G S₁ y).card : ℝ)) with hbd
    have hlt : (bad ∪ (L ∪ (wide t P).image h)).card < (nb G E (f₁ (t.par v))).card := by
      have c1 : (bad ∪ (L ∪ (wide t P).image h)).card ≤ bad.card + (L.card + Fintype.card B) :=
        (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_image_le.trans (card_le_univ _)) _)) _)
      have c2 : ((bad ∪ (L ∪ (wide t P).image h)).card : ℝ) ≤
          bad.card + (L.card + Fintype.card B) := by exact_mod_cast c1
      have c3 := nb_add_ms G E (f₁ (t.par v))
      have c4 := h5b _ hx
      have c5 : ((bad ∪ (L ∪ (wide t P).image h)).card : ℝ) <
          (nb G E (f₁ (t.par v))).card := by linarith
      exact_mod_cast c5
    obtain ⟨y, hy1, hy2⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hy2
    obtain ⟨hyb, hyL, hyP⟩ := hy2
    have hyb' : ((ms G S₁ y).card : ℝ) ≤ a / 80 := by
      by_contra hh
      push Not at hh
      exact hyb (mem_filter.2 ⟨(mem_nb.1 hy1).1, hh⟩)
    obtain ⟨f', h', g1, g2, g3, g4, g5⟩ := k1.extend
      (fun w hw => mem_insert_of_mem (mem_biUnion.2 ⟨w, hw, mem_nbh.2 (Or.inl rfl)⟩)) hvw hKv hpK
      (c := kids t v) (fun α hα => mem_kids.1 hα) (y := y) (mem_nb.1 hy1).2
      (fun α hα hh => hyL (hh ▸ k1.memL α hα)) hyP
      (Z := nb G S₁ y \ (insert (t.par v) (wA t P)).image f₁)
      (fun z hz => hSL (mem_nb.1 (mem_sdiff.1 hz).1).1)
      (fun z hz => (mem_nb.1 (mem_sdiff.1 hz).1).2.symm)
      (fun α hα hz => (mem_sdiff.1 hz).2 (mem_image_of_mem f₁ hα))
      (fun w hw hz => h3 w hw (hSL (mem_nb.1 (mem_sdiff.1 hz).1).1))
      (by
        have c1 := free_card (nb G S₁ y) ((insert (t.par v) (wA t P)).image f₁)
        have c2 : (((insert (t.par v) (wA t P)).image f₁).card : ℝ) ≤
          (insert (t.par v) (wA t P)).card := by exact_mod_cast card_image_le
        have c3 := nb_add_ms G S₁ y
        have c4 : ((kids t v).card : ℝ) ≤
          ((nb G S₁ y \ (insert (t.par v) (wA t P)).image f₁).card : ℝ) := by linarith
        exact_mod_cast c4)
    rw [e1, e2]
    refine ⟨f', h', g1, ?_, ?_⟩
    · intro α hα
      rcases mem_union.1 hα with hα | hα
      · rw [g2 α hα]
        exact k2 α hα
      · exact (mem_nb.1 (mem_sdiff.1 (g5 α hα)).1).1
    · intro w hw
      rcases mem_insert.1 hw with hw | hw
      · rw [hw, g4]
        exact hyL
      · rw [g3 w hw]
        exact h3 w hw

theorem cluster_many {t : PlantedTree A B} {G : SimpleGraph V} {L S S' E : Finset V}
    {a n g μ : ℝ} (ha : a = Fintype.card A) (hbig : 2 ^ 147 ≤ a)
    (hC : 2 ^ 150 * a ≤ n) (hLc : L.card + 1 = 2 * Fintype.card A) (hS'S : S' ⊆ S) (hSL : S ⊆ L)
    (h5a : ∀ x ∈ S, g * n ≤ (nb G E x).card)
    (h5b : ∀ x ∈ S', ((ms G E x).card : ℝ) ≤ μ * n) (h5c : μ ≤ g ^ 2 / 128)
    (hg0 : 1 / 2 ^ 13 ≤ g) (hg1 : g ≤ 1 / 4) (hE : n / 3 ≤ E.card)
    (hS' : (1 - 1 / 2 ^ 34) * a ≤ S'.card) (hSa : Fintype.card A ≤ S.card)
    (hb : a ≤ 20 * (Fintype.card B : ℝ)) : Embeds t G L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hn0 : 0 < n := by linarith
  have hgn : 1 / 2 ^ 13 * n ≤ g * n := mul_le_mul_of_nonneg_right hg0 hn0.le
  have hg2 : g ^ 2 ≤ 1 / 4 * g := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hg1 (by linarith [show (0 : ℝ) < 1 / 2 ^ 13 by positivity])
  have hμn : μ * n ≤ 1 / 512 * (g * n) := by
    have := mul_le_mul_of_nonneg_right (h5c.trans (by linarith : g ^ 2 / 128 ≤ 1 / 512 * g)) hn0.le
    linarith
  have hgn1 : g * n ≤ 1 / 4 * n := mul_le_mul_of_nonneg_right hg1 hn0.le
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have hBr : (Fintype.card B : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast card_B_lt t
  obtain ⟨w1, w2⟩ := card_wide t
  have w1r : 80 * ((wide t univ).card : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast w1
  have w2r : ((wA t univ).card : ℝ) + Fintype.card B + 1 ≤ a + 2 * (wide t univ).card := by
    rw [ha]
    exact_mod_cast w2
  have hwA : ((wA t univ).card : ℝ) ≤ a - a / 40 - 1 := by linarith
  obtain ⟨S₀, S₁, s1, s2, s3, s4, s5⟩ : ∃ S₀ S₁ : Finset V, S₁ ⊆ S₀ ∧ S₀ ⊆ S ∧ S₁ ⊆ S' ∧
      S₀.card = Fintype.card A ∧ (1 - 1 / 2 ^ 34) * a ≤ S₁.card := by
    by_cases h : Fintype.card A ≤ S'.card
    · obtain ⟨S₀, q1, q2⟩ := exists_subset_card_eq h
      refine ⟨S₀, S₀, Subset.refl _, q1.trans hS'S, q1, q2, ?_⟩
      rw [q2, ← ha]
      linarith
    · push Not at h
      obtain ⟨S₀, q1, q2, q3⟩ := exists_subsuperset_card_eq hS'S h.le hSa
      exact ⟨S₀, S', q1, q2, Subset.refl _, q3, hS'⟩
  have s4r : (S₀.card : ℝ) = a := by rw [s4, ha]
  have s1r : (S₁.card : ℝ) ≤ a := by
    rw [← s4r]
    exact_mod_cast card_le_card s1
  obtain ⟨f, h, h1, h2, h3⟩ := place_wide (t := t) (G := G) (L := L) (S₁ := S₁) (E := E)
    (a := a) (n := n) (μ := μ) ha hbig hC hLc (s1.trans (s2.trans hSL)) (fun x hx => h5b x (s3 hx))
    (by linarith) hE s1r s5 hwA
  obtain ⟨col, hcol⟩ := colouring t
  have hco : ((univ \ wA t univ).card : ℝ) + (wA t univ).card = a := by
    have q := card_sdiff_add_card_eq_card (subset_univ (wA t univ))
    rw [card_univ] at q
    rw [ha]
    exact_mod_cast q
  obtain ⟨c, hc⟩ : ∃ c, a / 3200 ≤ (((univ \ wA t univ).filter (fun α => col α = c)).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have q1 := card_eq_sum_card_fiberwise (s := univ \ wA t univ) (t := (univ : Finset (Fin 80)))
      (f := col) (fun _ _ => mem_univ _)
    have q2 : ((univ \ wA t univ).card : ℝ) =
      ∑ c : Fin 80, (((univ \ wA t univ).filter (fun α => col α = c)).card : ℝ) := by
      exact_mod_cast q1
    have q3 := sum_le_sum (s := (univ : Finset (Fin 80))) (fun c _ => (hcon c).le)
    rw [← q2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at q3
    push_cast at q3
    linarith
  set I := (univ \ wA t univ).filter (fun α => col α = c) with hI
  have hImf : (((wA t univ).image f).card : ℝ) ≤ (wA t univ).card := by exact_mod_cast card_image_le
  obtain ⟨φ, p1, p2, p3⟩ := hall_on (univ \ wA t univ) f
    (fun α => if α ∈ I then S₀ \ (wA t univ).image f else S₁ \ (wA t univ).image f) (by
      intro J hJ
      rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · simp
      by_cases hA : ∃ α ∈ J, α ∈ I
      · obtain ⟨α, hα, hαI⟩ := hA
        have q1 := card_le_card (subset_biUnion_of_mem
          (fun α => if α ∈ I then S₀ \ (wA t univ).image f else S₁ \ (wA t univ).image f) hα)
        simp only [hαI, ite_true] at q1
        have q2 := free_card S₀ ((wA t univ).image f)
        have q3 : (J.card : ℝ) ≤ (univ \ wA t univ).card := by exact_mod_cast card_le_card hJ
        have q4 : (J.card : ℝ) ≤ ((S₀ \ (wA t univ).image f).card : ℝ) := by linarith
        exact le_trans (by exact_mod_cast q4) q1
      · push Not at hA
        have q1 := card_le_card (subset_biUnion_of_mem
          (fun α => if α ∈ I then S₀ \ (wA t univ).image f else S₁ \ (wA t univ).image f) hj)
        simp only [hA j hj, ite_false] at q1
        have q2 := free_card S₁ ((wA t univ).image f)
        have q3 : (J ∪ I).card ≤ (univ \ wA t univ).card :=
          card_le_card (union_subset hJ (filter_subset _ _))
        rw [card_union_of_disjoint (disjoint_left.2 hA)] at q3
        have q5 : (J.card : ℝ) + I.card ≤ (univ \ wA t univ).card := by exact_mod_cast q3
        have q4 : (J.card : ℝ) ≤ ((S₁ \ (wA t univ).image f).card : ℝ) := by linarith
        exact le_trans (by exact_mod_cast q4) q1)
  have hφf : ∀ α ∈ wA t univ, φ α = f α := fun α hα => p3 α (fun hh => (mem_sdiff.1 hh).2 hα)
  have hφn : ∀ α, α ∉ wA t univ → φ α ∈ S₀ ∧ φ α ∉ (wA t univ).image f := by
    intro α hα
    have q := p1 α (mem_sdiff.2 ⟨mem_univ _, hα⟩)
    split_ifs at q
    · exact mem_sdiff.1 q
    · exact ⟨s1 (mem_sdiff.1 q).1, (mem_sdiff.1 q).2⟩
  have hφ0 : ∀ α, φ α ∈ S₀ := by
    intro α
    by_cases hα : α ∈ wA t univ
    · rw [hφf α hα]
      exact s1 (h2 α hα)
    · exact (hφn α hα).1
  have hφI : ∀ α, α ∉ I → φ α ∈ S₁ := by
    intro α hαI
    by_cases hα : α ∈ wA t univ
    · rw [hφf α hα]
      exact h2 α hα
    · have q := p1 α (mem_sdiff.2 ⟨mem_univ _, hα⟩)
      simp only [hαI, ite_false] at q
      exact (mem_sdiff.1 q).1
  have hinj : ∀ α β, φ α = φ β → α = β := by
    intro α β hab
    by_cases c1 : α ∈ wA t univ <;> by_cases c2 : β ∈ wA t univ
    · rw [hφf α c1, hφf β c2] at hab
      exact h1.injA α c1 β c2 hab
    · exact absurd (mem_image_of_mem f c1) (by rw [← hφf α c1, hab]; exact (hφn β c2).2)
    · exact absurd (mem_image_of_mem f c2) (by rw [← hφf β c2, ← hab]; exact (hφn α c1).2)
    · exact p2 α (mem_sdiff.2 ⟨mem_univ _, c1⟩) β (mem_sdiff.2 ⟨mem_univ _, c2⟩) hab
  have hcommon : ∀ v, v ∉ wide t univ →
      4 * a ≤ ((E.filter (fun y => ∀ α ∈ nbh t v, G.Adj (φ α) y)).card : ℝ) := by
    intro v hv
    have hk : (kids t v).card < 80 := by
      by_contra hh
      exact hv (mem_wide.2 ⟨mem_univ _, by omega⟩)
    set Co := E.filter (fun y => ∀ α ∈ nbh t v, G.Adj (φ α) y) with hCo
    set X := ((nbh t v).filter (fun α => α ∉ I)).biUnion (fun α => ms G E (φ α)) with hX
    have hx1 : (X.card : ℝ) ≤ 80 * (μ * n) := by
      have q1 : (X.card : ℝ) ≤ ∑ α ∈ (nbh t v).filter (fun α => α ∉ I),
        ((ms G E (φ α)).card : ℝ) := by exact_mod_cast card_biUnion_le
      have q2 : ∑ α ∈ (nbh t v).filter (fun α => α ∉ I), ((ms G E (φ α)).card : ℝ) ≤
          ((nbh t v).filter (fun α => α ∉ I)).card * (μ * n) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ (fun α hα => h5b _ (s3 (hφI α (mem_filter.1 hα).2)))
      have q3 : ((nbh t v).filter (fun α => α ∉ I)).card ≤ 80 :=
        (card_filter_le _ _).trans ((card_insert_le _ _).trans hk)
      have q4 : (((nbh t v).filter (fun α => α ∉ I)).card : ℝ) ≤ 80 := by exact_mod_cast q3
      have hμ0 : 0 ≤ μ * n := by
        have : 0 < S₁.card := by
          have : (0 : ℝ) < S₁.card := by linarith
          exact_mod_cast this
        obtain ⟨x, hx⟩ := card_pos.1 this
        exact le_trans (Nat.cast_nonneg _) (h5b x (s3 hx))
      exact q1.trans (q2.trans (mul_le_mul_of_nonneg_right q4 hμ0))
    by_cases hA : ∃ α ∈ nbh t v, α ∈ I
    · obtain ⟨α₀, hα₀, hαI⟩ := hA
      have q1 : nb G E (φ α₀) ⊆ Co ∪ X := by
        intro y hy
        rw [mem_nb] at hy
        rw [mem_union]
        by_cases hyX : y ∈ X
        · exact Or.inr hyX
        · refine Or.inl (mem_filter.2 ⟨hy.1, fun α hα => ?_⟩)
          by_cases hαi : α ∈ I
          · have : α = α₀ := hcol v hk α hα α₀ hα₀
              ((mem_filter.1 hαi).2.trans (mem_filter.1 hαI).2.symm)
            rw [this]
            exact hy.2
          · by_contra hna
            exact hyX (mem_biUnion.2 ⟨α, mem_filter.2 ⟨hα, hαi⟩, mem_ms.2 ⟨hy.1, hna⟩⟩)
      have q2 : ((nb G E (φ α₀)).card : ℝ) ≤ Co.card + X.card := by
        exact_mod_cast (card_le_card q1).trans (card_union_le _ _)
      have q3 := h5a _ (s2 (hφ0 α₀))
      linarith
    · push Not at hA
      have q1 : E ⊆ Co ∪ X := by
        intro y hy
        rw [mem_union]
        by_cases hyX : y ∈ X
        · exact Or.inr hyX
        · refine Or.inl (mem_filter.2 ⟨hy, fun α hα => ?_⟩)
          by_contra hna
          exact hyX (mem_biUnion.2 ⟨α, mem_filter.2 ⟨hα, hA α hα⟩, mem_ms.2 ⟨hy, hna⟩⟩)
      have q2 : (E.card : ℝ) ≤ Co.card + X.card := by
        exact_mod_cast (card_le_card q1).trans (card_union_le _ _)
      linarith
  obtain ⟨ψ, r1, r2, r3⟩ := sdr (univ \ wide t univ) h
    (fun v => E.filter (fun y => ∀ α ∈ nbh t v, G.Adj (φ α) y) \ (L ∪ (wide t univ).image h)) (by
      intro v hv
      have q1 := hcommon v (mem_sdiff.1 hv).2
      have q2 := free_card (E.filter (fun y => ∀ α ∈ nbh t v, G.Adj (φ α) y))
        (L ∪ (wide t univ).image h)
      have q3 : (L ∪ (wide t univ).image h).card ≤ L.card + (wide t univ).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      have q4 : ((L ∪ (wide t univ).image h).card : ℝ) ≤ L.card + (wide t univ).card := by
        exact_mod_cast q3
      have q5 : ((univ \ wide t univ).card : ℝ) ≤ Fintype.card B := by
        exact_mod_cast card_le_univ _
      have q6 : ((univ \ wide t univ).card : ℝ) ≤ ((E.filter (fun y => ∀ α ∈ nbh t v,
        G.Adj (φ α) y) \ (L ∪ (wide t univ).image h)).card : ℝ) := by linarith
      exact_mod_cast q6)
  have hψh : ∀ v ∈ wide t univ, ψ v = h v := fun v hv => r3 v (fun hh => (mem_sdiff.1 hh).2 hv)
  have hψn : ∀ v, v ∉ wide t univ → (∀ α ∈ nbh t v, G.Adj (φ α) (ψ v)) ∧ ψ v ∉ L ∧
      ψ v ∉ (wide t univ).image h := by
    intro v hv
    have q := r1 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)
    rw [mem_sdiff, mem_union, not_or] at q
    exact ⟨(mem_filter.1 q.1).2, q.2⟩
  have hψL : ∀ v, ψ v ∉ L := by
    intro v
    by_cases hv : v ∈ wide t univ
    · rw [hψh v hv]
      exact h3 v hv
    · exact (hψn v hv).2.1
  have hadj : ∀ v, ∀ α ∈ nbh t v, G.Adj (φ α) (ψ v) := by
    intro v α hα
    by_cases hv : v ∈ wide t univ
    · have hαw : α ∈ wA t univ := mem_biUnion.2 ⟨v, hv, hα⟩
      rw [hψh v hv, hφf α hαw]
      rcases mem_nbh.1 hα with hα' | hα'
      · rw [hα']
        exact h1.par v hv
      · exact h1.up α hαw v hv hα'
    · exact (hψn v hv).1 α hα
  refine ⟨φ, ψ, ⟨fun α _ β _ => hinj α β, ?_, ?_, fun α _ => hSL (s2 (hφ0 α)),
    fun v _ => hadj v _ (mem_nbh.2 (Or.inl rfl)),
    fun α _ v _ hu => hadj v α (mem_nbh.2 (Or.inr hu))⟩⟩
  · intro v _ w _ hab
    by_cases c1 : v ∈ wide t univ <;> by_cases c2 : w ∈ wide t univ
    · rw [hψh v c1, hψh w c2] at hab
      exact h1.injB v c1 w c2 hab
    · exact absurd (mem_image_of_mem h c1) (by rw [← hψh v c1, hab]; exact (hψn w c2).2.2)
    · exact absurd (mem_image_of_mem h c2) (by rw [← hψh w c2, ← hab]; exact (hψn v c1).2.2)
    · exact r2 v (mem_sdiff.2 ⟨mem_univ _, c1⟩) w (mem_sdiff.2 ⟨mem_univ _, c2⟩) hab
  · intro α _ v _ hab
    exact hψL v (hab ▸ hSL (s2 (hφ0 α)))

theorem pick {G : SimpleGraph V} {S S' E Q : Finset V} {a n g μ : ℝ}
    (hn : n = Fintype.card V) (ha : 0 < a) (hn0 : 0 < n) (hS'S : S' ⊆ S)
    (hS'c : (S'.card : ℝ) ≤ 2 * a) (h5a : ∀ x ∈ S, g * n ≤ (nb G E x).card)
    (h5b : ∀ x ∈ S', ((ms G E x).card : ℝ) ≤ μ * n) (h5c : μ ≤ g ^ 2 / 128) (hg0 : 0 < g)
    (hg1 : g ≤ 1) (hsm : 3 * a ≤ g * n / 16) (hQ : (Q.card : ℝ) ≤ 3 * a) {x : V} (hx : x ∈ S')
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ y ∈ E, G.Adj x y ∧ y ∉ Q ∧ ((ms G S' y).card : ℝ) ≤ g / 16 * a ∧
      g / 2 * ∑ x ∈ S, w x ≤ ∑ x ∈ nb G S y, w x := by
  set bad := E.filter (fun y => g / 16 * a < ((ms G S' y).card : ℝ)) with hbd
  have hμ0 : 0 ≤ μ * n := le_trans (Nat.cast_nonneg _) (h5b x hx)
  have hμ1 : μ * n ≤ g ^ 2 / 128 * n := mul_le_mul_of_nonneg_right h5c hn0.le
  have hbad : (bad.card : ℝ) ≤ g * n / 4 := by
    have h1 : (bad.card : ℝ) * (g / 16 * a) ≤ ∑ y ∈ bad, ((ms G S' y).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun y hy => (mem_filter.1 hy).2.le)
    have h2 : ∑ y ∈ bad, ((ms G S' y).card : ℝ) ≤ ∑ y ∈ E, ((ms G S' y).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h3 := dc_ms G S' E
    have h4 : ∑ x ∈ S', ((ms G E x).card : ℝ) ≤ S'.card * (μ * n) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ h5b
    have h5 : (S'.card : ℝ) * (μ * n) ≤ 2 * a * (μ * n) := mul_le_mul_of_nonneg_right hS'c hμ0
    have h6 : 2 * a * (μ * n) ≤ 2 * a * (g ^ 2 / 128 * n) :=
      mul_le_mul_of_nonneg_left hμ1 (by linarith)
    have h7 : (bad.card : ℝ) * (g / 16 * a) ≤ g * n / 4 * (g / 16 * a) := by
      have : g * n / 4 * (g / 16 * a) = 2 * a * (g ^ 2 / 128 * n) := by ring
      linarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  set Γ := E.filter (fun y => G.Adj x y ∧ y ∉ Q ∧ y ∉ bad) with hΓd
  have hg2 : g ^ 2 / 128 * n ≤ g * n / 128 := by
    have : g ^ 2 ≤ g := by nlinarith
    nlinarith
  have hΓ : ∀ x' ∈ S, g * n / 2 ≤ ((nb G Γ x').card : ℝ) := by
    intro x' hx'
    have h1 : nb G E x' ⊆ nb G Γ x' ∪ (ms G E x ∪ (Q ∪ bad)) := by
      intro y hy
      rw [mem_nb] at hy
      rw [mem_union, mem_union, mem_union, mem_nb, mem_ms, hΓd, mem_filter]
      by_cases c1 : G.Adj x y
      · by_cases c2 : y ∈ Q
        · exact Or.inr (Or.inr (Or.inl c2))
        · by_cases c3 : y ∈ bad
          · exact Or.inr (Or.inr (Or.inr c3))
          · exact Or.inl ⟨⟨hy.1, c1, c2, c3⟩, hy.2⟩
      · exact Or.inr (Or.inl ⟨hy.1, c1⟩)
    have h2 : (nb G E x').card ≤ (nb G Γ x').card + ((ms G E x).card + (Q.card + bad.card)) :=
      (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
    have h3 : ((nb G E x').card : ℝ) ≤
        (nb G Γ x').card + ((ms G E x).card + (Q.card + bad.card)) := by exact_mod_cast h2
    have h4 := h5a x' hx'
    have h5 := h5b x hx
    have h6 : 0 < g * n := mul_pos hg0 hn0
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : ∀ y ∈ Γ, ∑ x ∈ nb G S y, w x < g / 2 * ∑ x ∈ S, w x := by
    intro y hy
    rw [hΓd, mem_filter] at hy
    refine hcon y hy.1 hy.2.1 hy.2.2.1 ?_
    by_contra h
    push Not at h
    exact hy.2.2.2 (mem_filter.2 ⟨hy.1, h⟩)
  have hne : Γ.Nonempty := by
    have h1 := hΓ x (hS'S hx)
    have h6 : 0 < g * n := mul_pos hg0 hn0
    have h2 : (0 : ℝ) < (nb G Γ x).card := by linarith
    have h3 : 0 < (nb G Γ x).card := by exact_mod_cast h2
    obtain ⟨y, hy⟩ := card_pos.1 h3
    exact ⟨y, (mem_nb.1 hy).1⟩
  have h1 := sum_lt_sum_of_nonempty hne hlt
  rw [sum_const, nsmul_eq_mul, sum_nb_comm] at h1
  have hW : 0 ≤ ∑ x ∈ S, w x := sum_nonneg (fun x _ => hw x)
  have h2 : (∑ x ∈ S, w x) * (g * n / 2) ≤ ∑ x ∈ S, w x * ((nb G Γ x).card : ℝ) := by
    rw [sum_mul]
    exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hΓ x hx) (hw x))
  have h3 : (Γ.card : ℝ) ≤ n := by
    rw [hn]
    exact_mod_cast card_le_univ Γ
  have h4 : (Γ.card : ℝ) * (g / 2 * ∑ x ∈ S, w x) ≤ n * (g / 2 * ∑ x ∈ S, w x) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : n * (g / 2 * ∑ x ∈ S, w x) = (∑ x ∈ S, w x) * (g * n / 2) := by ring
  linarith

theorem exp_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp (-t) ≤ 1 - t / 2 := by
  have h := Real.add_one_le_exp t
  have h2 : (Real.exp t)⁻¹ ≤ (t + 1)⁻¹ := inv_anti₀ (by linarith) h
  have h3 : (t + 1)⁻¹ ≤ 1 - t / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [Real.exp_neg]
  linarith

theorem weight_step (G : SimpleGraph V) (S : Finset V) (y : V) (s : V → ℝ) {t c : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (h : c * ∑ x ∈ S, Real.exp (-s x) ≤ ∑ x ∈ nb G S y, Real.exp (-s x)) :
    ∑ x ∈ S, Real.exp (-((if G.Adj y x then t else 0) + s x)) ≤
      Real.exp (-(c * t / 2)) * ∑ x ∈ S, Real.exp (-s x) := by
  have h2 : ∑ x ∈ S, Real.exp (-((if G.Adj y x then t else 0) + s x)) ≤
      ∑ x ∈ S, (Real.exp (-s x) - t / 2 * (if G.Adj y x then Real.exp (-s x) else 0)) := by
    refine sum_le_sum (fun x _ => ?_)
    split_ifs with hx
    · rw [neg_add, Real.exp_add]
      have h3 := mul_le_mul_of_nonneg_right (exp_half h0 h1) (Real.exp_pos (-s x)).le
      linarith
    · simp
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter] at h2
  have h3 : ∑ x ∈ nb G S y, Real.exp (-s x) = ∑ x ∈ S.filter (fun x => G.Adj y x),
      Real.exp (-s x) := rfl
  rw [← h3] at h2
  have h4 : t / 2 * (c * ∑ x ∈ S, Real.exp (-s x)) ≤ t / 2 * ∑ x ∈ nb G S y, Real.exp (-s x) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have h5 := Real.add_one_le_exp (-(c * t / 2))
  have h6 : 0 ≤ ∑ x ∈ S, Real.exp (-s x) := sum_nonneg (fun x _ => (Real.exp_pos _).le)
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 : (-(c * t / 2) + 1) * ∑ x ∈ S, Real.exp (-s x) =
    ∑ x ∈ S, Real.exp (-s x) - t / 2 * (c * ∑ x ∈ S, Real.exp (-s x)) := by ring
  linarith

theorem skeleton {t : PlantedTree A B} {G : SimpleGraph V} {L S S' E : Finset V} {a n g μ : ℝ}
    (hn : n = Fintype.card V) (ha : 0 < a) (hn0 : 0 < n) (hS'S : S' ⊆ S) (hSL : S ⊆ L)
    (hS'c : (S'.card : ℝ) ≤ 2 * a) (h5a : ∀ x ∈ S, g * n ≤ (nb G E x).card)
    (h5b : ∀ x ∈ S', ((ms G E x).card : ℝ) ≤ μ * n) (h5c : μ ≤ g ^ 2 / 128) (hg0 : 0 < g)
    (hg1 : g ≤ 1) (hsm : 3 * a ≤ g * n / 16)
    (hQ : (L.card : ℝ) + 1 + Fintype.card B ≤ 3 * a) {y₁ : V} {P₀ : Finset B} (hP₀ : Clo t P₀)
    {lam : B → ℝ} (hl0 : ∀ v, 0 ≤ lam v) (hl1 : ∀ v, lam v ≤ 1)
    (hroom : ((conn t).card : ℝ) + 1 + g / 16 * a ≤ S'.card)
    (h0 : ∃ f h, PE t G L (cov t P₀ ∩ conn t) P₀ f h ∧
      (∀ α ∈ cov t P₀ ∩ conn t, f α ∈ S' ∧ f α ≠ y₁) ∧ ∀ w ∈ P₀, h w = y₁) :
    ∃ f h, PE t G L (conn t) univ f h ∧ (∀ α ∈ conn t, f α ∈ S' ∧ f α ≠ y₁) ∧
      (∀ w ∈ P₀, h w = y₁) ∧
      (∀ w, w ∉ P₀ → h w ∉ L ∧ h w ≠ y₁ ∧ ((ms G S' (h w)).card : ℝ) ≤ g / 16 * a) ∧
      ∑ x ∈ S, Real.exp (-(∑ v ∈ univ \ P₀, if G.Adj (h v) x then lam v else 0)) ≤
        Real.exp (-(g / 4 * ∑ v ∈ univ \ P₀, lam v)) * S.card := by
  have key := clo_induction t (fun P => ∃ f h, PE t G L (cov t P ∩ conn t) P f h ∧
      (∀ α ∈ cov t P ∩ conn t, f α ∈ S' ∧ f α ≠ y₁) ∧ (∀ w ∈ P₀, h w = y₁) ∧
      (∀ w ∈ P, w ∉ P₀ → h w ∉ L ∧ h w ≠ y₁ ∧ ((ms G S' (h w)).card : ℝ) ≤ g / 16 * a) ∧
      ∑ x ∈ S, Real.exp (-(∑ v ∈ P \ P₀, if G.Adj (h v) x then lam v else 0)) ≤
        Real.exp (-(g / 4 * ∑ v ∈ P \ P₀, lam v)) * S.card)
    (subset_univ P₀) hP₀ (clo_univ t) ?_ ?_
  · obtain ⟨f, h, h1, h2, h3, h4, h5⟩ := key
    rw [cov_univ, univ_inter] at h1 h2
    exact ⟨f, h, h1, h2, h3, fun w hw => h4 w (mem_univ _) hw, h5⟩
  · obtain ⟨f, h, h1, h2, h3⟩ := h0
    exact ⟨f, h, h1, h2, h3, fun w hw hw' => absurd hw hw', by simp⟩
  · rintro P v hP hPS hclo - hv hpar ⟨f, h, h1, h2, h3, h4, h5⟩
    have hconn : ∀ w, t.par w ∈ conn t := fun w => mem_conn.2 ⟨w, rfl⟩
    have hpK : t.par v ∈ cov t P ∩ conn t := mem_inter.2 ⟨hpar, hconn v⟩
    set K := cov t P ∩ conn t with hK
    have hQc : ((L ∪ insert y₁ (P.image h)).card : ℝ) ≤ 3 * a := by
      have e1 : (L ∪ insert y₁ (P.image h)).card ≤ L.card + (Fintype.card B + 1) :=
        (card_union_le _ _).trans (Nat.add_le_add_left ((card_insert_le _ _).trans
          (Nat.add_le_add_right (card_image_le.trans (card_le_univ P)) 1)) _)
      have e2 : ((L ∪ insert y₁ (P.image h)).card : ℝ) ≤ L.card + (Fintype.card B + 1) := by
        exact_mod_cast e1
      linarith
    obtain ⟨y, hyE, hyA, hyQ, hyg, hyw⟩ := pick hn ha hn0 hS'S hS'c h5a h5b h5c hg0 hg1 hsm hQc
      (h2 _ hpK).1
      (fun x => Real.exp (-(∑ v ∈ P \ P₀, if G.Adj (h v) x then lam v else 0)))
      (fun x => (Real.exp_pos _).le)
    simp only [mem_union, mem_insert, mem_image, not_or, not_exists, not_and] at hyQ
    obtain ⟨hyL, hy1, hyP⟩ := hyQ
    have hdis : Disjoint K (kids t v ∩ conn t) :=
      (disj_cov_kids hv).mono inter_subset_left inter_subset_left
    have hKc : cov t (insert v P) ∩ conn t = K ∪ (kids t v ∩ conn t) := by
      rw [cov_insert, union_inter_distrib_right]
    have hcc : K.card + (kids t v ∩ conn t).card ≤ (conn t).card := by
      rw [← card_union_of_disjoint hdis, ← hKc]
      exact card_le_card inter_subset_right
    obtain ⟨f', h', g1, g2, g3, g4, g5⟩ := h1.extend
      (fun w hw => mem_inter.2 ⟨hclo w hw, hconn w⟩) hv
      (fun α hα hu => hv (mem_cov.1 (mem_inter.1 hα).1 v hu)) hpK
      (c := kids t v ∩ conn t) (fun α hα => mem_kids.1 (mem_inter.1 hα).1) (y := y) hyA
      (fun α hα hh => hyL (hh ▸ h1.memL α hα)) (fun w hw => hyP w hw)
      (Z := nb G S' y \ insert y₁ (K.image f))
      (fun z hz => hSL (hS'S (mem_nb.1 (mem_sdiff.1 hz).1).1))
      (fun z hz => (mem_nb.1 (mem_sdiff.1 hz).1).2.symm)
      (fun α hα hz => (mem_sdiff.1 hz).2 (mem_insert_of_mem (mem_image_of_mem f hα)))
      (fun w hw hz => by
        by_cases hw0 : w ∈ P₀
        · exact (mem_sdiff.1 hz).2 (by rw [h3 w hw0]; exact mem_insert_self _ _)
        · exact (h4 w hw hw0).1 (hSL (hS'S (mem_nb.1 (mem_sdiff.1 hz).1).1)))
      (by
        have e1 := free_card (nb G S' y) (insert y₁ (K.image f))
        have e2 : (insert y₁ (K.image f)).card ≤ K.card + 1 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
        have e3 : ((insert y₁ (K.image f)).card : ℝ) ≤ K.card + 1 := by exact_mod_cast e2
        have e4 := nb_add_ms G S' y
        have e5 : (K.card : ℝ) + (kids t v ∩ conn t).card ≤ (conn t).card := by
          exact_mod_cast hcc
        have e6 : ((kids t v ∩ conn t).card : ℝ) ≤
          ((nb G S' y \ insert y₁ (K.image f)).card : ℝ) := by linarith
        exact_mod_cast e6)
    have hvP₀ : v ∉ P₀ := fun hh => hv (hP hh)
    have hins : insert v P \ P₀ = insert v (P \ P₀) := by
      ext x
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hx'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hx'⟩
      · rintro (rfl | hx)
        · exact ⟨Or.inl rfl, hvP₀⟩
        · exact ⟨Or.inr hx.1, hx.2⟩
    have hvn : v ∉ P \ P₀ := fun hh => hv (mem_sdiff.1 hh).1
    refine ⟨f', h', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hKc]
      exact g1
    · rw [hKc]
      intro α hα
      rcases mem_union.1 hα with hα | hα
      · rw [g2 α hα]
        exact h2 α hα
      · have e1 := g5 α hα
        rw [mem_sdiff, mem_nb, mem_insert, not_or] at e1
        exact ⟨e1.1.1, e1.2.1⟩
    · intro w hw
      rw [g3 w (hP hw)]
      exact h3 w hw
    · intro w hw hw0
      rcases mem_insert.1 hw with hw | hw
      · rw [hw, g4]
        exact ⟨hyL, hy1, hyg⟩
      · rw [g3 w hw]
        exact h4 w hw hw0
    · rw [hins]
      simp only [sum_insert hvn, g4]
      have e1 : ∀ x, ∑ w ∈ P \ P₀, (if G.Adj (h' w) x then lam w else 0) =
          ∑ w ∈ P \ P₀, (if G.Adj (h w) x then lam w else 0) := fun x =>
        sum_congr rfl (fun w hw => by rw [g3 w (mem_sdiff.1 hw).1])
      simp only [e1]
      have e2 := weight_step G S y
        (fun x => ∑ w ∈ P \ P₀, (if G.Adj (h w) x then lam w else 0)) (hl0 v) (hl1 v) hyw
      refine e2.trans ?_
      have e3 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(g / 2 * lam v / 2))).le
      refine e3.trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem sum_lk (t : PlantedTree A B) (htop : t.top ∈ conn t) :
    ∑ v, (lk t v).card = (univ \ conn t).card := by
  rw [← card_biUnion]
  · congr 1
    ext α
    simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_lk]
    constructor
    · rintro ⟨v, _, h⟩ hα
      obtain ⟨w, hw⟩ := mem_conn.1 hα
      exact h w hw
    · intro h
      cases h2 : t.up α with
      | none => exact absurd ((t.up_top α).1 h2 ▸ htop) h
      | some v => exact ⟨v, rfl, fun w hw => h (mem_conn.2 ⟨w, hw⟩)⟩
  · intro v _ w _ hvw
    rw [Function.onFun, disjoint_left]
    intro α h1 h2
    exact hvw (Option.some.inj ((mem_lk.1 h1).1.symm.trans (mem_lk.1 h2).1))

noncomputable def load (t : PlantedTree A B) (G : SimpleGraph V) (h : B → V) (P₀ : Finset B)
    (M : ℝ) (x : V) : ℝ :=
  ∑ v ∈ univ \ P₀, if G.Adj (h v) x then ((lk t v).card : ℝ) / M else 0

theorem few_poor {S : Finset V} {ld : V → ℝ} {a g M Λ : ℝ} (hbig : 2 ^ 147 ≤ a)
    (hg0 : 1 / 2 ^ 13 ≤ g) (hg1 : g ≤ 1 / 4) (hM0 : 0 < M) (hM : M ≤ 4 * (1 / 2 ^ 72) * a)
    (hSc : (S.card : ℝ) ≤ 2 * a) (hΛ : a / M * (19 / 20) - 1 ≤ Λ)
    (h5 : ∑ x ∈ S, Real.exp (-ld x) ≤ Real.exp (-(g / 4 * Λ)) * S.card) :
    ((S.filter (fun x => ld x ≤ g * a / (8 * M))).card : ℝ) ≤ M / 8 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hgpos : 0 < g := lt_of_lt_of_le (by positivity) hg0
  have e1 : ((S.filter (fun x => ld x ≤ g * a / (8 * M))).card : ℝ) *
      Real.exp (-(g * a / (8 * M))) ≤ ∑ x ∈ S, Real.exp (-ld x) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun x => Real.exp (-ld x)) _ (fun x hx => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le))
    exact Real.exp_le_exp.2 (neg_le_neg (mem_filter.1 hx).2)
  have hc0 : (0 : ℝ) ≤ ((S.filter (fun x => ld x ≤ g * a / (8 * M))).card : ℝ) :=
    Nat.cast_nonneg _
  generalize ((S.filter (fun x => ld x ≤ g * a / (8 * M))).card : ℝ) = p at e1 hc0 ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = g * (a / M) := ⟨_, rfl⟩
  have hzM : z * M = g * a := by
    rw [hz, mul_assoc, div_mul_cancel₀ _ hM0.ne']
  have haM : 2 ^ 70 ≤ a / M := by
    rw [le_div_iff₀ hM0]
    linarith
  have hz1 : 1 / 2 ^ 13 * (a / M) ≤ z := by
    rw [hz]
    exact mul_le_mul_of_nonneg_right hg0 (by positivity)
  have hz2 : 0 < z := by linarith
  have e3 : g / 4 * (a / M * (19 / 20) - 1) ≤ g / 4 * Λ :=
    mul_le_mul_of_nonneg_left hΛ (by linarith)
  have e4 : g * a / (8 * M) = z / 8 := by
    rw [hz]
    field_simp
  have e5 : g / 4 * (a / M * (19 / 20) - 1) = z * (19 / 80) - g / 4 := by
    rw [hz]
    ring
  have e6 : p * Real.exp (-(z / 8)) ≤ Real.exp (-(z / 8 + z / 10)) * (2 * a) := by
    rw [e4] at e1
    refine (e1.trans h5).trans ?_
    refine mul_le_mul (Real.exp_le_exp.2 (neg_le_neg ?_)) hSc (Nat.cast_nonneg _)
      (Real.exp_pos _).le
    rw [e5] at e3
    linarith
  have e7 : p ≤ Real.exp (-(z / 10)) * (2 * a) := by
    rw [neg_add, Real.exp_add, mul_assoc, mul_comm] at e6
    exact le_of_mul_le_mul_left e6 (Real.exp_pos _)
  have e8 : p * Real.exp (z / 10) ≤ 2 * a := by
    have q1 := mul_le_mul_of_nonneg_right e7 (Real.exp_pos (z / 10)).le
    have q2 : Real.exp (-(z / 10)) * (2 * a) * Real.exp (z / 10) = 2 * a := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    linarith
  have e9 := Real.quadratic_le_exp_of_nonneg (x := z / 10) (by positivity)
  have e11 : z ^ 2 / 200 ≤ Real.exp (z / 10) := by
    have : (z / 10) ^ 2 / 2 = z ^ 2 / 200 := by ring
    linarith
  have e10 : p * (z ^ 2 / 200) ≤ 2 * a := (mul_le_mul_of_nonneg_left e11 hc0).trans e8
  by_contra hcon
  push Not at hcon
  have q1 : M / 8 * (z ^ 2 / 200) < p * (z ^ 2 / 200) :=
    mul_lt_mul_of_pos_right hcon (by positivity)
  have q2 : M / 8 * (z ^ 2 / 200) = g * z * a / 1600 := by
    have : M / 8 * (z ^ 2 / 200) = z * (z * M) / 1600 := by ring
    rw [this, hzM]
    ring
  have q3 : g * z * a < 3200 * a := by linarith
  have q4 : g * z < 3200 := lt_of_mul_lt_mul_right q3 ha0.le
  have q5 : 1 / 2 ^ 13 * z ≤ g * z := mul_le_mul_of_nonneg_right hg0 hz2.le
  linarith

theorem few_lam {t : PlantedTree A B} {a M : ℝ} {bs : B} (hM0 : 0 < M)
    (hmax : ((lk t bs).card : ℝ) ≤ M) {P₀ : Finset B} (hP₀ : P₀ ⊆ {bs})
    (hs : a * (19 / 20) ≤ ∑ v, ((lk t v).card : ℝ)) :
    a / M * (19 / 20) - 1 ≤ ∑ v ∈ univ \ P₀, ((lk t v).card : ℝ) / M := by
  have q1 : ∑ v ∈ univ \ P₀, ((lk t v).card : ℝ) / M + ∑ v ∈ P₀, ((lk t v).card : ℝ) / M =
    ∑ v, ((lk t v).card : ℝ) / M := sum_sdiff (subset_univ P₀)
  have q2 : ∑ v ∈ P₀, ((lk t v).card : ℝ) / M ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hP₀ (fun _ _ _ => by positivity)).trans ?_
    rw [sum_singleton]
    exact (div_le_one hM0).2 hmax
  have q3 : a / M * (19 / 20) ≤ ∑ v, ((lk t v).card : ℝ) / M := by
    rw [← sum_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hs hM0.le
  linarith

theorem few_load {t : PlantedTree A B} {G : SimpleGraph V} {h : B → V} {P₀ X : Finset B}
    {M c : ℝ} {x : V} (hM0 : 0 < M) (hX : ∀ v ∈ X, ¬ G.Adj (h v) x)
    (hc : ∑ v, ((lk t v).card : ℝ) - ∑ v ∈ X, ((lk t v).card : ℝ) ≤ c / 8) :
    load t G h P₀ M x ≤ c / (8 * M) := by
  have s1 : load t G h P₀ M x ≤ ∑ v, if G.Adj (h v) x then ((lk t v).card : ℝ) / M else 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by
      split_ifs
      · positivity
      · exact le_refl _)
  refine s1.trans ?_
  rw [← sum_sdiff (subset_univ X)]
  have s2 : ∑ v ∈ X, (if G.Adj (h v) x then ((lk t v).card : ℝ) / M else 0) = 0 :=
    sum_eq_zero (fun v hv => by simp [hX v hv])
  rw [s2, add_zero]
  have r2 : ∑ v ∈ univ \ X, (if G.Adj (h v) x then ((lk t v).card : ℝ) / M else 0) ≤
      ∑ v ∈ univ \ X, ((lk t v).card : ℝ) / M := by
    refine sum_le_sum (fun v _ => ?_)
    split_ifs
    · exact le_refl _
    · positivity
  have r3 := sum_sdiff (f := fun v => ((lk t v).card : ℝ)) (subset_univ X)
  rw [← sum_div] at r2
  refine r2.trans ?_
  rw [div_le_div_iff₀ hM0 (by positivity)]
  have r4 : (∑ v ∈ univ \ X, ((lk t v).card : ℝ)) * 8 ≤ c := by linarith
  have r5 := mul_le_mul_of_nonneg_right r4 hM0.le
  linarith

theorem few_hall {t : PlantedTree A B} {G : SimpleGraph V} {L S S' : Finset V} {a g M : ℝ}
    {bs : B} (hbig : 2 ^ 147 ≤ a) (hS'S : S' ⊆ S) (hSL : S ⊆ L) (hg0 : 1 / 2 ^ 13 ≤ g)
    (hg1 : g ≤ 1 / 4) (hS' : (1 - 1 / 2 ^ 34) * a ≤ S'.card) (ha : a = Fintype.card A)
    (hm : ((conn t).card : ℝ) ≤ a / 20)
    (hnc : ((univ \ conn t).card : ℝ) + (conn t).card = a)
    (hslr : ∑ v, ((lk t v).card : ℝ) = (univ \ conn t).card)
    (hMd : M = (lk t bs).card + 1) (hM0 : 0 < M) (hM19 : 19 ≤ M) {y₁ : V} {P₀ : Finset B}
    (hcase : (P₀ = ∅ ∧ a + M / 2 ≤ S.card) ∨
      (P₀ = {bs} ∧ a - 1 - M / 2 ≤ S.card ∧ Fintype.card A ≤ (nb G L y₁).card))
    {f : A → V} {h : B → V} (h3 : ∀ w ∈ P₀, h w = y₁)
    (h4 : ∀ w, w ∉ P₀ → ((ms G S' (h w)).card : ℝ) ≤ g / 16 * a)
    (hpc : ((S.filter (fun x => load t G h P₀ M x ≤ g * a / (8 * M))).card : ℝ) ≤ M / 8)
    {Z : Finset V} (hZ : Z = L \ insert y₁ ((conn t).image f)) {u : A → B}
    (hus : ∀ α ∈ univ \ conn t, t.up α = some (u α)) {J : Finset A} (hJ : J ⊆ univ \ conn t) :
    J.card ≤ (J.biUnion (fun α => nb G Z (h (u α)))).card := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨α₀, hα₀⟩
  · simp
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hga : 1 / 2 ^ 13 * a ≤ g * a := mul_le_mul_of_nonneg_right hg0 ha0.le
  have hga1 : g * a ≤ 1 / 4 * a := mul_le_mul_of_nonneg_right hg1 ha0.le
  have hJJ : J.card ≤ ∑ v ∈ J.image u, (lk t v).card := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro α hα
    refine mem_biUnion.2 ⟨u α, mem_image_of_mem u hα, mem_lk.2 ⟨hus α (hJ hα), ?_⟩⟩
    intro w hw
    exact (mem_sdiff.1 (hJ hα)).2 (mem_conn.2 ⟨w, hw⟩)
  have hsub : ∀ α ∈ J, nb G Z (h (u α)) ⊆ J.biUnion (fun α => nb G Z (h (u α))) :=
    fun α hα => subset_biUnion_of_mem (fun α => nb G Z (h (u α))) hα
  generalize J.biUnion (fun α => nb G Z (h (u α))) = U at hsub ⊢
  by_cases hA : ∃ α ∈ J, u α ∈ P₀
  · obtain ⟨α, hα, hα0⟩ := hA
    have q1 := h3 _ hα0
    rcases hcase with hc | hc
    · rw [hc.1] at hα0
      exact absurd hα0 (notMem_empty _)
    have q2 : nb G L y₁ \ (conn t).image f ⊆ nb G Z (h (u α)) := by
      intro x hx
      rw [mem_sdiff, mem_nb] at hx
      rw [q1, mem_nb, hZ, mem_sdiff, mem_insert, not_or]
      exact ⟨⟨hx.1.1, hx.1.2.ne', hx.2⟩, hx.1.2⟩
    have q3 := le_card_sdiff ((conn t).image f) (nb G L y₁)
    have q4 : ((conn t).image f).card ≤ (conn t).card := card_image_le
    have q5 := card_le_card (q2.trans (hsub α hα))
    have q6 := card_le_card hJ
    have q7 := card_sdiff_add_card_eq_card (subset_univ (conn t))
    rw [card_univ] at q7
    have q8 := hc.2.2
    omega
  · push Not at hA
    by_contra hcon
    push Not at hcon
    have hconr : (U.card : ℝ) + 1 ≤ J.card := by exact_mod_cast hcon
    have hIc : ((insert y₁ ((conn t).image f)).card : ℝ) ≤ (conn t).card + 1 := by
      have : (insert y₁ ((conn t).image f)).card ≤ (conn t).card + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
      exact_mod_cast this
    have q1 := h4 _ (hA α₀ hα₀)
    have q2 := nb_add_ms G S' (h (u α₀))
    have q3 : nb G S' (h (u α₀)) \ insert y₁ ((conn t).image f) ⊆ U := by
      refine subset_trans ?_ (hsub α₀ hα₀)
      intro x hx
      rw [mem_sdiff, mem_nb] at hx
      rw [mem_nb, hZ, mem_sdiff]
      exact ⟨⟨hSL (hS'S hx.1.1), hx.2⟩, hx.1.2⟩
    have q4 := free_card (nb G S' (h (u α₀))) (insert y₁ ((conn t).image f))
    have q5 : ((nb G S' (h (u α₀)) \ insert y₁ ((conn t).image f)).card : ℝ) ≤ U.card := by
      exact_mod_cast card_le_card q3
    have hJr : (J.card : ℝ) ≤ ∑ v ∈ J.image u, ((lk t v).card : ℝ) := by exact_mod_cast hJJ
    have hc8 : ∑ v, ((lk t v).card : ℝ) - ∑ v ∈ J.image u, ((lk t v).card : ℝ) ≤ g * a / 8 := by
      linarith
    have q6 : (S \ insert y₁ ((conn t).image f)) \ U ⊆
        S.filter (fun x => load t G h P₀ M x ≤ g * a / (8 * M)) := by
      intro x hx
      rw [mem_sdiff, mem_sdiff] at hx
      rw [mem_filter]
      refine ⟨hx.1.1, few_load (X := J.image u) hM0 ?_ hc8⟩
      intro v hv hadj
      obtain ⟨α, hα, rfl⟩ := mem_image.1 hv
      refine hx.2 (hsub α hα (mem_nb.2 ⟨?_, hadj⟩))
      rw [hZ, mem_sdiff]
      exact ⟨hSL hx.1.1, hx.1.2⟩
    have q7 := free_card S (insert y₁ ((conn t).image f))
    have q8 := free_card (S \ insert y₁ ((conn t).image f)) U
    have q9 : (((S \ insert y₁ ((conn t).image f)) \ U).card : ℝ) ≤
        (S.filter (fun x => load t G h P₀ M x ≤ g * a / (8 * M))).card := by
      exact_mod_cast card_le_card q6
    rcases hcase with hc | hc
    · have r1 : (J.card : ℝ) ≤ (univ \ conn t).card := by exact_mod_cast card_le_card hJ
      have r2 := hc.2
      linarith
    · have r1 : ∑ v ∈ J.image u, ((lk t v).card : ℝ) + (lk t bs).card ≤
          ∑ v, ((lk t v).card : ℝ) := by
        have s1 : bs ∉ J.image u := by
          intro hh
          obtain ⟨α, hα, hαu⟩ := mem_image.1 hh
          exact hA α hα (by rw [hαu, hc.1]; exact mem_singleton_self _)
        rw [add_comm, ← sum_insert (f := fun v => ((lk t v).card : ℝ)) s1]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      have r2 := hc.2.1
      rw [hslr] at r1
      linarith

theorem few_join {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {y₁ : V}
    {P₀ : Finset B} {f φ : A → V} {h : B → V} (h1 : PE t G L (conn t) univ f h)
    (h3 : ∀ w ∈ P₀, h w = y₁) (h4 : ∀ w, w ∉ P₀ → h w ∉ L) {Z : Finset V}
    (hZ : Z = L \ insert y₁ ((conn t).image f)) {u : A → B}
    (hus : ∀ α ∈ univ \ conn t, t.up α = some (u α))
    (p1 : ∀ α ∈ univ \ conn t, φ α ∈ nb G Z (h (u α)))
    (p2 : ∀ α ∈ univ \ conn t, ∀ β ∈ univ \ conn t, φ α = φ β → α = β)
    (p3 : ∀ α, α ∉ univ \ conn t → φ α = f α) : Embeds t G L := by
  have hφZ : ∀ α, α ∉ conn t → φ α ∈ L ∧ φ α ∉ insert y₁ ((conn t).image f) := by
    intro α hα
    have q := (mem_nb.1 (p1 α (mem_sdiff.2 ⟨mem_univ _, hα⟩))).1
    rw [hZ, mem_sdiff] at q
    exact q
  have hφf : ∀ α ∈ conn t, φ α = f α := fun α hα => p3 α (fun hh => (mem_sdiff.1 hh).2 hα)
  have hZf : ∀ α ∈ conn t, f α ∈ insert y₁ ((conn t).image f) := fun α hα =>
    mem_insert_of_mem (mem_image_of_mem f hα)
  refine ⟨φ, h, ⟨?_, h1.injB, ?_, ?_, ?_, ?_⟩⟩
  · intro α _ β _ hab
    by_cases c1 : α ∈ conn t <;> by_cases c2 : β ∈ conn t
    · rw [hφf α c1, hφf β c2] at hab
      exact h1.injA α c1 β c2 hab
    · exact absurd (hZf α c1) (by rw [← hφf α c1, hab]; exact (hφZ β c2).2)
    · exact absurd (hZf β c2) (by rw [← hφf β c2, ← hab]; exact (hφZ α c1).2)
    · exact p2 α (mem_sdiff.2 ⟨mem_univ _, c1⟩) β (mem_sdiff.2 ⟨mem_univ _, c2⟩) hab
  · intro α _ v _ hab
    by_cases c1 : α ∈ conn t
    · rw [hφf α c1] at hab
      exact h1.ne α c1 v (mem_univ _) hab
    · have q1 := hφZ α c1
      rw [hab] at q1
      by_cases c2 : v ∈ P₀
      · rw [h3 v c2] at q1
        exact q1.2 (mem_insert_self _ _)
      · exact h4 v c2 q1.1
  · intro α _
    by_cases c1 : α ∈ conn t
    · rw [hφf α c1]
      exact h1.memL α c1
    · exact (hφZ α c1).1
  · intro v _
    rw [hφf _ (mem_conn.2 ⟨v, rfl⟩)]
    exact h1.par v (mem_univ _)
  · intro α _ v _ huv
    by_cases c1 : α ∈ conn t
    · rw [hφf α c1]
      exact h1.up α c1 v (mem_univ _) huv
    · have hα := mem_sdiff.2 ⟨mem_univ α, c1⟩
      have q1 := p1 α hα
      have q2 : u α = v := Option.some.inj ((hus α hα).symm.trans huv)
      rw [q2] at q1
      exact (mem_nb.1 q1).2.symm

theorem few_aux {t : PlantedTree A B} {G : SimpleGraph V} {L S S' E : Finset V} {a n g μ M : ℝ}
    {bs : B} (ha : a = Fintype.card A) (hn : n = Fintype.card V) (hbig : 2 ^ 147 ≤ a)
    (hC : 2 ^ 150 * a ≤ n) (hLc : L.card + 1 = 2 * Fintype.card A) (hS'S : S' ⊆ S) (hSL : S ⊆ L)
    (h5a : ∀ x ∈ S, g * n ≤ (nb G E x).card)
    (h5b : ∀ x ∈ S', ((ms G E x).card : ℝ) ≤ μ * n) (h5c : μ ≤ g ^ 2 / 128)
    (hg0 : 1 / 2 ^ 13 ≤ g) (hg1 : g ≤ 1 / 4) (hS' : (1 - 1 / 2 ^ 34) * a ≤ S'.card)
    (hb : 20 * (Fintype.card B : ℝ) < a) (hbs : t.par bs = t.top)
    (hMd : M = (lk t bs).card + 1) (hmax : ∀ v, ((lk t v).card : ℝ) ≤ M)
    (hM : M ≤ 4 * (1 / 2 ^ 72) * a) {y₁ : V} {P₀ : Finset B} (hP₀ : Clo t P₀)
    (hcase : (P₀ = ∅ ∧ a + M / 2 ≤ S.card) ∨
      (P₀ = {bs} ∧ a - 1 - M / 2 ≤ S.card ∧ Fintype.card A ≤ (nb G L y₁).card))
    (h0 : ∃ f h, PE t G L (cov t P₀ ∩ conn t) P₀ f h ∧
      (∀ α ∈ cov t P₀ ∩ conn t, f α ∈ S' ∧ f α ≠ y₁) ∧ ∀ w ∈ P₀, h w = y₁) :
    Embeds t G L := by
  have htop : t.top ∈ conn t := mem_conn.2 ⟨bs, hbs⟩
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hn0 : 0 < n := by linarith
  have hgpos : 0 < g := lt_of_lt_of_le (by positivity) hg0
  have hM0 : 0 < M := by
    rw [hMd]
    positivity
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have hSc : (S.card : ℝ) ≤ 2 * a := by
    have : (S.card : ℝ) ≤ L.card := by exact_mod_cast card_le_card hSL
    linarith
  have hS'c : (S'.card : ℝ) ≤ 2 * a := by
    have : (S'.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hS'S
    linarith
  have hgn : 1 / 2 ^ 13 * n ≤ g * n := mul_le_mul_of_nonneg_right hg0 hn0.le
  have hga1 : g * a ≤ 1 / 4 * a := mul_le_mul_of_nonneg_right hg1 ha0.le
  have hm : ((conn t).card : ℝ) ≤ Fintype.card B := by
    have : (conn t).card ≤ Fintype.card B := card_image_le.trans (card_le_univ _)
    exact_mod_cast this
  have hnc : ((univ \ conn t).card : ℝ) + (conn t).card = a := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (conn t))
    rw [card_univ] at h1
    rw [ha]
    exact_mod_cast h1
  have hslr : ∑ v, ((lk t v).card : ℝ) = (univ \ conn t).card := by exact_mod_cast sum_lk t htop
  have hM19 : 19 ≤ M := by
    have h1 : ∑ v, ((lk t v).card : ℝ) ≤ ∑ _v : B, M := sum_le_sum (fun v _ => hmax v)
    rw [sum_const, nsmul_eq_mul, card_univ] at h1
    have h2 : (Fintype.card B : ℝ) * M ≤ a / 20 * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM0.le
    by_contra h3
    push Not at h3
    have h4 : a / 20 * M < a / 20 * 19 := mul_lt_mul_of_pos_left h3 (by linarith)
    linarith
  obtain ⟨f, h, h1, h2, h3, h4, h5⟩ := skeleton (t := t) (L := L) (S := S) (S' := S') (E := E)
    (a := a) (n := n) (g := g) (μ := μ) (y₁ := y₁) (P₀ := P₀)
    (lam := fun v => ((lk t v).card : ℝ) / M) hn ha0 hn0 hS'S hSL hS'c h5a h5b h5c hgpos
    (by linarith) (by linarith) (by linarith) hP₀ (fun v => by positivity)
    (fun v => (div_le_one hM0).2 (hmax v)) (by linarith) h0
  have hP₀s : P₀ ⊆ {bs} := by
    rcases hcase with hc | hc
    · rw [hc.1]; exact empty_subset _
    · rw [hc.1]
  have hpc := few_poor (S := S) (ld := load t G h P₀ M) hbig hg0 hg1 hM0 hM hSc
    (few_lam (a := a) hM0 (hmax bs) hP₀s (by linarith)) h5
  obtain ⟨u, hu⟩ : ∃ u : A → B, u = fun α => (t.up α).getD bs := ⟨_, rfl⟩
  have hus : ∀ α ∈ univ \ conn t, t.up α = some (u α) := by
    intro α hα
    cases h6 : t.up α with
    | none => exact absurd ((t.up_top α).1 h6 ▸ htop) (mem_sdiff.1 hα).2
    | some v => simp [hu, h6]
  obtain ⟨φ, p1, p2, p3⟩ := hall_on (univ \ conn t) f
    (fun α => nb G (L \ insert y₁ ((conn t).image f)) (h (u α)))
    (fun J hJ => few_hall hbig hS'S hSL hg0 hg1 hS' ha (by linarith) hnc hslr hMd hM0 hM19 hcase
      h3 (fun w hw => (h4 w hw).2.2) hpc rfl hus hJ)
  exact few_join h1 h3 (fun w hw => (h4 w hw).1) rfl hus p1 p2 p3

theorem cluster_few {t : PlantedTree A B} {G : SimpleGraph V} {L S S' E : Finset V}
    {a n g μ M : ℝ} {bs : B} (ha : a = Fintype.card A) (hn : n = Fintype.card V)
    (hbig : 2 ^ 147 ≤ a) (hC : 2 ^ 150 * a ≤ n) (hLc : L.card + 1 = 2 * Fintype.card A)
    (hS'S : S' ⊆ S) (hSL : S ⊆ L) (h5a : ∀ x ∈ S, g * n ≤ (nb G E x).card)
    (h5b : ∀ x ∈ S', ((ms G E x).card : ℝ) ≤ μ * n) (h5c : μ ≤ g ^ 2 / 128)
    (hg0 : 1 / 2 ^ 13 ≤ g) (hg1 : g ≤ 1 / 4) (hS' : (1 - 1 / 2 ^ 34) * a ≤ S'.card)
    (hb : 20 * (Fintype.card B : ℝ) < a) (hbs : t.par bs = t.top)
    (hMd : M = (lk t bs).card + 1) (hmax : ∀ v, ((lk t v).card : ℝ) ≤ M)
    (hM : M ≤ 4 * (1 / 2 ^ 72) * a)
    (hcase : a + M / 2 ≤ S.card ∨ (a - 1 - M / 2 ≤ S.card ∧
      ∃ y₁, Fintype.card A ≤ (nb G L y₁).card ∧ a / 3 ≤ (nb G S' y₁).card)) :
    Embeds t G L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hm : ((conn t).card : ℝ) ≤ Fintype.card B := by
    have : (conn t).card ≤ Fintype.card B := card_image_le.trans (card_le_univ _)
    exact_mod_cast this
  rcases hcase with hc | ⟨hc, y₁, hy1, hy2⟩
  · have h1 : (1 : ℝ) < S'.card := by linarith
    have h2 : 1 < S'.card := by exact_mod_cast h1
    obtain ⟨x₀, hx0, y₁, hy1, hne⟩ := one_lt_card.1 h2
    refine few_aux ha hn hbig hC hLc hS'S hSL h5a h5b h5c hg0 hg1 hS' hb hbs hMd hmax hM
      (y₁ := y₁) (clo_empty t) (Or.inl ⟨rfl, hc⟩) ⟨fun _ => x₀, fun _ => x₀, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        fun _ _ => ⟨hx0, hne⟩, fun w hw => absurd hw (notMem_empty w)⟩
    · intro α hα β hβ _
      rw [cov_empty, mem_inter, mem_singleton] at hα hβ
      rw [hα.1, hβ.1]
    · exact fun w hw => absurd hw (notMem_empty w)
    · exact fun _ _ w hw => absurd hw (notMem_empty w)
    · exact fun _ _ => hSL (hS'S hx0)
    · exact fun w hw => absurd hw (notMem_empty w)
    · exact fun _ _ w hw => absurd hw (notMem_empty w)
  · have hcl : Clo t {bs} := by
      intro w hw
      rw [mem_singleton.1 hw, hbs]
      exact top_mem_cov t _
    obtain ⟨φ, p1, p2, _⟩ := sdr (cov t {bs} ∩ conn t) (fun _ => y₁) (fun _ => nb G S' y₁) (by
      intro _ _
      have h1 : ((cov t {bs} ∩ conn t).card : ℝ) ≤ (conn t).card := by
        exact_mod_cast card_le_card inter_subset_right
      have h2 : ((cov t {bs} ∩ conn t).card : ℝ) ≤ (nb G S' y₁).card := by linarith
      exact_mod_cast h2)
    refine few_aux ha hn hbig hC hLc hS'S hSL h5a h5b h5c hg0 hg1 hS' hb hbs hMd hmax hM
      (y₁ := y₁) hcl (Or.inr ⟨rfl, hc, hy1⟩) ⟨φ, fun _ => y₁, ⟨p2, ?_, ?_, ?_, ?_, ?_⟩,
        fun α hα => ⟨(mem_nb.1 (p1 α hα)).1, (mem_nb.1 (p1 α hα)).2.ne'⟩, fun _ _ => rfl⟩
    · intro v hv w hw _
      rw [mem_singleton.1 hv, mem_singleton.1 hw]
    · exact fun α hα _ _ => (mem_nb.1 (p1 α hα)).2.ne'
    · exact fun α hα => hSL (hS'S (mem_nb.1 (p1 α hα)).1)
    · intro w hw
      exact (mem_nb.1 (p1 _ (mem_inter.2 ⟨hcl w hw, mem_conn.2 ⟨w, rfl⟩⟩))).2.symm
    · exact fun α hα _ _ _ => (mem_nb.1 (p1 α hα)).2.symm

theorem trim (G : SimpleGraph V) (L₀ Y₀ : Finset V) (p r : ℝ) :
    ∃ X ⊆ L₀, ∃ Y ⊆ Y₀, (∀ y ∈ Y, p ≤ (nb G X y).card) ∧ (∀ x ∈ X, r ≤ (nb G Y x).card) ∧
      ∑ x ∈ L₀, ((nb G Y₀ x).card : ℝ) - p * Y₀.card - r * L₀.card ≤
        ∑ x ∈ X, ((nb G Y x).card : ℝ) - p * Y.card - r * X.card := by
  obtain ⟨⟨X, Y⟩, hXY, hmax⟩ := exists_max_image (L₀.powerset ×ˢ Y₀.powerset)
    (fun Z => ∑ x ∈ Z.1, ((nb G Z.2 x).card : ℝ) - p * Z.2.card - r * Z.1.card)
    ⟨(L₀, Y₀), mem_product.2 ⟨mem_powerset_self _, mem_powerset_self _⟩⟩
  rw [mem_product, mem_powerset, mem_powerset] at hXY
  refine ⟨X, hXY.1, Y, hXY.2, ?_, ?_, hmax (L₀, Y₀)
    (mem_product.2 ⟨mem_powerset_self _, mem_powerset_self _⟩)⟩
  · intro y hy
    have h1 := hmax (X, Y.erase y) (mem_product.2 ⟨mem_powerset.2 hXY.1,
      mem_powerset.2 ((erase_subset _ _).trans hXY.2)⟩)
    simp only at h1
    rw [dc_nb G X (Y.erase y), dc_nb G X Y, ← add_sum_erase Y _ hy] at h1
    have h2 : ((Y.erase y).card : ℝ) + 1 = Y.card := by exact_mod_cast card_erase_add_one hy
    rw [← h2] at h1
    linarith
  · intro x hx
    have h1 := hmax (X.erase x, Y) (mem_product.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hXY.1),
      mem_powerset.2 hXY.2⟩)
    simp only at h1
    rw [← add_sum_erase X _ hx] at h1
    have h2 : ((X.erase x).card : ℝ) + 1 = X.card := by exact_mod_cast card_erase_add_one hx
    rw [← h2] at h1
    linarith

theorem start {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {x₀ : V} (hx : x₀ ∈ L) :
    PE t G L (cov t ∅) ∅ (fun _ => x₀) (fun _ => x₀) := by
  refine ⟨?_, by simp, by simp, fun _ _ => hx, by simp, by simp⟩
  intro α hα β hβ _
  rw [cov_empty, mem_singleton] at hα hβ
  rw [hα, hβ]

theorem grow_pair {t : PlantedTree A B} {G : SimpleGraph V} {L X Y : Finset V} {D : Finset A}
    (hD : ∀ v, t.par v ∉ D) {P₀ S : Finset B} (h0S : P₀ ⊆ S) (hP₀ : Clo t P₀) (hS : Clo t S)
    {f₀ : A → V} {g₀ : B → V} (h0 : PE t G L (cov t P₀ \ D) P₀ f₀ g₀)
    (hfX : ∀ α ∈ cov t P₀ \ D, f₀ α ∈ X) (hgX : ∀ w ∈ P₀, g₀ w ∉ X) (hXL : X ⊆ L)
    (hXY : Disjoint X Y) (hX : ∀ x ∈ X, Fintype.card B ≤ (nb G Y x).card)
    (hY : ∀ y ∈ Y, (cov t S \ D).card ≤ (nb G X y).card) :
    ∃ f g, PE t G L (cov t S \ D) S f g ∧ (∀ α ∈ cov t S \ D, f α ∈ X) ∧
      (∀ w ∈ S, w ∉ P₀ → g w ∈ Y) ∧ ∀ w ∈ P₀, g w = g₀ w := by
  refine clo_induction t (fun P => ∃ f g, PE t G L (cov t P \ D) P f g ∧
    (∀ α ∈ cov t P \ D, f α ∈ X) ∧ (∀ w ∈ P, w ∉ P₀ → g w ∈ Y) ∧ ∀ w ∈ P₀, g w = g₀ w)
    h0S hP₀ hS ⟨f₀, g₀, h0, hfX, fun w hw hw' => absurd hw hw', fun _ _ => rfl⟩ ?_
  rintro P v hP hPS hclo hvS hv hpar ⟨f, g, h1, h2, h3, h4⟩
  have hpK : ∀ w, t.par w ∈ cov t P → t.par w ∈ cov t P \ D := fun w hw =>
    mem_sdiff.2 ⟨hw, hD w⟩
  have hx := h2 _ (hpK v hpar)
  have hlt : (P.image g).card < (nb G Y (f (t.par v))).card := by
    refine lt_of_lt_of_le ?_ (hX _ hx)
    refine lt_of_le_of_lt card_image_le ?_
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _, fun hh => hv (hh (mem_univ v))⟩
  obtain ⟨y, hy1, hy2⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_nb] at hy1
  have hyL : y ∉ X := fun hh => disjoint_left.1 hXY hh hy1.1
  have hdis : Disjoint (cov t P \ D) (kids t v \ D) :=
    (disj_cov_kids hv).mono sdiff_subset sdiff_subset
  have hKc : cov t (insert v P) \ D = cov t P \ D ∪ kids t v \ D := by
    rw [cov_insert, union_sdiff_distrib]
  have hcc : (cov t P \ D).card + (kids t v \ D).card ≤ (cov t S \ D).card := by
    rw [← card_union_of_disjoint hdis, ← hKc]
    exact card_le_card (sdiff_subset_sdiff (cov_mono t (insert_subset hvS hPS)) (Subset.refl _))
  obtain ⟨f', g', e1, e2, e3, e4, e5⟩ := h1.extend (fun w hw => hpK w (hclo w hw)) hv
    (fun α hα hu => hv (mem_cov.1 (mem_sdiff.1 hα).1 v hu)) (hpK v hpar)
    (c := kids t v \ D) (fun α hα => mem_kids.1 (mem_sdiff.1 hα).1) (y := y) hy1.2
    (fun α hα hh => hyL (hh ▸ h2 α hα)) (fun w hw hh => hy2 (hh ▸ mem_image_of_mem g hw))
    (Z := nb G X y \ (cov t P \ D).image f)
    (fun z hz => hXL (mem_nb.1 (mem_sdiff.1 hz).1).1)
    (fun z hz => (mem_nb.1 (mem_sdiff.1 hz).1).2.symm)
    (fun α hα hz => (mem_sdiff.1 hz).2 (mem_image_of_mem f hα))
    (fun w hw hz => by
      have hzX := (mem_nb.1 (mem_sdiff.1 hz).1).1
      by_cases hw0 : w ∈ P₀
      · rw [h4 w hw0] at hzX
        exact hgX w hw0 hzX
      · exact disjoint_left.1 hXY hzX (h3 w hw hw0))
    (by
      have q1 := le_card_sdiff ((cov t P \ D).image f) (nb G X y)
      have q2 : ((cov t P \ D).image f).card ≤ (cov t P \ D).card := card_image_le
      have q3 := hY y hy1.1
      omega)
  refine ⟨f', g', ?_, ?_, ?_, ?_⟩
  · rw [hKc]
    exact e1
  · rw [hKc]
    intro α hα
    rcases mem_union.1 hα with hα | hα
    · rw [e2 α hα]
      exact h2 α hα
    · exact (mem_nb.1 (mem_sdiff.1 (e5 α hα)).1).1
  · intro w hw hw0
    rcases mem_insert.1 hw with hw | hw
    · rw [hw, e4]
      exact hy1.1
    · rw [e3 w hw]
      exact h3 w hw hw0
  · intro w hw
    rw [e3 w (hP hw)]
    exact h4 w hw

theorem small_case {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {a n : ℝ}
    (ha : a = Fintype.card A) (hn : n = Fintype.card V) (hLc : L.card + 1 = 2 * Fintype.card A)
    (hdeg : ∀ x ∈ L, (n - 3) / 2 ≤ (nb G univ x).card) (h : 32 * a ^ 2 ≤ n) : Embeds t G L := by
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have ha1 : 1 ≤ a := by
    have := card_B_lt t
    have h2 : 1 ≤ Fintype.card A := by omega
    rw [ha]
    exact_mod_cast h2
  have hB : (Fintype.card B : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast card_B_lt t
  obtain ⟨X, hXL, Y, hYL, hY, hX, hφ⟩ := trim G L (univ \ L) (a - 3 / 4) (a - 7 / 4)
  have hc1 : ((univ \ L).card : ℝ) + L.card = n := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ L)
    rw [card_univ] at h1
    rw [hn]
    exact_mod_cast h1
  have hc2 : ∀ x ∈ L, (n + 1) / 2 - 2 * a ≤ ((nb G (univ \ L) x).card : ℝ) := by
    intro x hx
    have h1 : nb G univ x ⊆ nb G (univ \ L) x ∪ L.erase x := by
      intro y hy
      rw [mem_nb] at hy
      rw [mem_union, mem_nb, mem_sdiff, mem_erase]
      by_cases hyL : y ∈ L
      · exact Or.inr ⟨hy.2.ne', hyL⟩
      · exact Or.inl ⟨⟨mem_univ _, hyL⟩, hy.2⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_erase_add_one hx
    have h4 : ((nb G univ x).card : ℝ) + 1 ≤ (nb G (univ \ L) x).card + L.card := by
      exact_mod_cast (by omega : (nb G univ x).card + 1 ≤ (nb G (univ \ L) x).card + L.card)
    have h5 := hdeg x hx
    linarith
  have hc3 : (L.card : ℝ) * ((n + 1) / 2 - 2 * a) ≤ ∑ x ∈ L, ((nb G (univ \ L) x).card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hc2
  have hL2 : (L.card : ℝ) = 2 * a - 1 := by linarith
  have hY2 : ((univ \ L).card : ℝ) = n - 2 * a + 1 := by linarith
  have hpos : 0 < ∑ x ∈ L, ((nb G (univ \ L) x).card : ℝ) - (a - 3 / 4) * (univ \ L).card -
      (a - 7 / 4) * L.card := by
    rw [hL2] at hc3 ⊢
    rw [hY2]
    nlinarith
  have hXne : X.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    rw [hh] at hφ
    simp only [sum_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, zero_sub] at hφ
    have : 0 ≤ (a - 3 / 4) * (Y.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨x₀, hx₀⟩ := hXne
  have hs := start (t := t) (G := G) (hXL hx₀)
  obtain ⟨f, g, h1, -, -, -⟩ := grow_pair (t := t) (G := G) (L := L) (X := X) (Y := Y) (D := ∅)
    (fun v => notMem_empty _) (empty_subset univ) (clo_empty t) (clo_univ t)
    (f₀ := fun _ => x₀) (g₀ := fun _ => x₀) (by rw [sdiff_empty]; exact hs)
    (fun _ _ => hx₀) (fun w hw => absurd hw (notMem_empty w)) hXL
    (disjoint_left.2 (fun x hx hx' => (mem_sdiff.1 (hYL hx')).2 (hXL hx)))
    (by
      intro x hx
      have q1 := hX x hx
      have q2 : (Fintype.card B : ℝ) < (nb G Y x).card + 1 := by linarith
      have q3 : Fintype.card B < (nb G Y x).card + 1 := by exact_mod_cast q2
      omega)
    (by
      intro y hy
      have q1 := hY y hy
      rw [sdiff_empty, cov_univ, card_univ]
      have q2 : (Fintype.card A : ℝ) < (nb G X y).card + 1 := by
        rw [← ha]
        linarith
      have q3 : Fintype.card A < (nb G X y).card + 1 := by exact_mod_cast q2
      omega)
  rw [sdiff_empty, cov_univ] at h1
  exact ⟨f, g, h1⟩

theorem heavy_exists {G : SimpleGraph V} {L : Finset V} {a n : ℝ} (hn : n = Fintype.card V)
    (hLr : (L.card : ℝ) + 1 = 2 * a) (ha0 : 0 < a) (hC : 7 * a ≤ n)
    (hdeg : ∀ x ∈ L, (n - 3) / 2 ≤ (nb G univ x).card) : ∃ y, a - 1 < (nb G L y).card := by
  by_contra hcon
  push Not at hcon
  have h1 := dc_nb G L univ
  have h2 : ∑ y : V, ((nb G L y).card : ℝ) ≤ ∑ _y : V, (a - 1) := sum_le_sum (fun y _ => hcon y)
  rw [sum_const, nsmul_eq_mul, card_univ, ← hn] at h2
  have h3 : (L.card : ℝ) * ((n - 3) / 2) ≤ ∑ x ∈ L, ((nb G univ x).card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hdeg
  have hL2 : (L.card : ℝ) = 2 * a - 1 := by linarith
  rw [hL2] at h3
  nlinarith

theorem trimmed {G : SimpleGraph V} {L : Finset V} {m : ℕ} {a n : ℝ} (ha : a = m)
    (hn : n = Fintype.card V)
    (hLr : (L.card : ℝ) + 1 = 2 * a) (hbig : 2 ^ 147 ≤ a) (hC : 2 ^ 150 * a ≤ n)
    (hdeg : ∀ x ∈ L, (n - 3) / 2 ≤ (nb G univ x).card) :
    ∃ X ⊆ L, ∃ Y : Finset V, X.Nonempty ∧ (∀ y ∈ Y, (1 - 1 / 2 ^ 72) * a ≤ (nb G X y).card) ∧
      (∀ x ∈ X, 1 / 2 ^ 144 * n ≤ (nb G Y x).card) ∧
      ∃ y₁, m ≤ (nb G L y₁).card ∧ (1 - 3 * (1 / 2 ^ 72)) * a ≤ (nb G X y₁).card := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hn0 : 0 < n := by linarith
  have han : 2 ^ 147 * n ≤ a * n := mul_le_mul_of_nonneg_right hbig hn0.le
  obtain ⟨X, hXL, Y, -, hY, hX, hφ⟩ := trim G L univ ((1 - 1 / 2 ^ 72) * a) (1 / 2 ^ 144 * n)
  have hL2 : (L.card : ℝ) = 2 * a - 1 := by linarith
  have h3 : (L.card : ℝ) * ((n - 3) / 2) ≤ ∑ x ∈ L, ((nb G univ x).card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hdeg
  rw [hL2, card_univ, ← hn] at hφ
  rw [hL2] at h3
  have hφ2 : 1 / 2 ^ 72 * (a * n) - n / 2 - 3 * a - 2 / 2 ^ 144 * (a * n) ≤
      ∑ x ∈ X, ((nb G Y x).card : ℝ) - (1 - 1 / 2 ^ 72) * a * Y.card -
        1 / 2 ^ 144 * n * X.card := by
    refine le_trans ?_ hφ
    linarith
  have hYn : (Y.card : ℝ) ≤ n := by
    rw [hn]
    exact_mod_cast card_le_univ Y
  have hXne : X.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    rw [hh] at hφ2
    simp only [sum_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, zero_sub] at hφ2
    have : 0 ≤ (1 - 1 / 2 ^ 72) * a * (Y.card : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) ha0.le) (Nat.cast_nonneg _)
    linarith
  refine ⟨X, hXL, Y, hXne, hY, hX, ?_⟩
  have hint : ∀ k : ℕ, a - 1 < k → m ≤ k := by
    intro k hk
    rw [ha] at hk
    have : (m : ℝ) < k + 1 := by linarith
    have h2 : m < k + 1 := by exact_mod_cast this
    omega
  obtain ⟨y₀, hy₀⟩ := heavy_exists hn hLr ha0 (by linarith) hdeg
  by_cases hh : ∃ y ∈ Y, a - 1 < (nb G L y).card
  · obtain ⟨y, hy, hy1⟩ := hh
    exact ⟨y, hint _ hy1, by linarith [hY y hy]⟩
  push Not at hh
  have hx0 : 0 ≤ 1 / 2 ^ 144 * n * (X.card : ℝ) := by positivity
  have g1 : ∑ x ∈ X, ((nb G Y x).card : ℝ) ≤ Y.card * a := by
    rw [dc_nb, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ (fun y hy => ?_)
    have q1 : ((nb G X y).card : ℝ) ≤ (nb G L y).card := by
      exact_mod_cast card_le_card (nb_mono G hXL y)
    linarith [hh y hy]
  have g2 : (1 - 3 * (1 / 2 ^ 72)) * n ≤ Y.card := by
    by_contra hc
    push Not at hc
    have q1 : a * Y.card ≤ a * ((1 - 3 * (1 / 2 ^ 72)) * n) :=
      mul_le_mul_of_nonneg_left hc.le ha0.le
    linarith
  have hU : ((L \ X).card : ℝ) ≤ 3 * (1 / 2 ^ 72) * a := by
    have q1 : ((L \ X).card : ℝ) * ((n - 3) / 2) ≤ ∑ x ∈ L \ X, ((nb G univ x).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun x hx => hdeg x (mem_sdiff.1 hx).1)
    rw [dc_nb, ← sum_sdiff (subset_univ Y)] at q1
    have q2 : ∑ y ∈ univ \ Y, ((nb G (L \ X) y).card : ℝ) ≤
        (univ \ Y).card * ((L \ X).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun y _ => by exact_mod_cast card_le_card (nb_subset G _ y))
    have q3 : ∑ y ∈ Y, ((nb G (L \ X) y).card : ℝ) ≤ Y.card * (1 / 2 ^ 72 * a) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ (fun y hy => ?_)
      have r1 : nb G (L \ X) y ⊆ nb G L y \ nb G X y := by
        intro x hx
        rw [mem_nb, mem_sdiff] at hx
        rw [mem_sdiff, mem_nb, mem_nb]
        exact ⟨⟨hx.1.1, hx.2⟩, fun hh => hx.1.2 hh.1⟩
      have r2 := card_sdiff_add_card_eq_card (nb_mono G hXL y)
      have r3 := card_le_card r1
      have r4 : ((nb G (L \ X) y).card : ℝ) + (nb G X y).card ≤ (nb G L y).card := by
        exact_mod_cast (by omega : (nb G (L \ X) y).card + (nb G X y).card ≤ (nb G L y).card)
      linarith [hh y hy, hY y hy]
    have q4 : ((univ \ Y).card : ℝ) + Y.card = n := by
      have h1 := card_sdiff_add_card_eq_card (subset_univ Y)
      rw [card_univ] at h1
      rw [hn]
      exact_mod_cast h1
    have q5 : ((univ \ Y).card : ℝ) ≤ 3 * (1 / 2 ^ 72) * n := by linarith
    have hU0 : (0 : ℝ) ≤ (L \ X).card := Nat.cast_nonneg _
    have q6 := mul_le_mul_of_nonneg_right q5 hU0
    have q7 : (Y.card : ℝ) * (1 / 2 ^ 72 * a) ≤ n * (1 / 2 ^ 72 * a) :=
      mul_le_mul_of_nonneg_right hYn (by positivity)
    have q8 : ((L \ X).card : ℝ) * (n / 3) ≤ 3 * (1 / 2 ^ 72) * a * (n / 3) := by
      have r1 : ((L \ X).card : ℝ) * (n / 3) ≤
          (L \ X).card * ((n - 3) / 2 - 3 * (1 / 2 ^ 72) * n) :=
        mul_le_mul_of_nonneg_left (by linarith) hU0
      linarith
    exact le_of_mul_le_mul_right q8 (by linarith)
  refine ⟨y₀, hint _ hy₀, ?_⟩
  have r1 : nb G L y₀ ⊆ nb G X y₀ ∪ L \ X := by
    intro x hx
    rw [mem_nb] at hx
    rw [mem_union, mem_nb, mem_sdiff]
    by_cases hxX : x ∈ X
    · exact Or.inl ⟨hxX, hx.2⟩
    · exact Or.inr ⟨hx.1, hxX⟩
  have r2 : ((nb G L y₀).card : ℝ) ≤ (nb G X y₀).card + (L \ X).card := by
    exact_mod_cast (card_le_card r1).trans (card_union_le _ _)
  have r3 : a ≤ (nb G L y₀).card := by
    rw [ha]
    exact_mod_cast hint _ hy₀
  linarith

theorem join {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {K : Finset A}
    {f φ : A → V} {h : B → V} (h1 : PE t G L K univ f h) (hK : ∀ v, t.par v ∈ K)
    (p3 : ∀ α ∈ K, φ α = f α) (p2 : ∀ α, α ∉ K → ∀ β, β ∉ K → φ α = φ β → α = β)
    (p1 : ∀ α, α ∉ K → φ α ∈ L ∧ φ α ∉ K.image f ∧ (∀ v, φ α ≠ h v) ∧
      ∀ v, t.up α = some v → G.Adj (φ α) (h v)) : Embeds t G L := by
  refine ⟨φ, h, ⟨?_, h1.injB, ?_, ?_, ?_, ?_⟩⟩
  · intro α _ β _ hab
    by_cases c1 : α ∈ K <;> by_cases c2 : β ∈ K
    · rw [p3 α c1, p3 β c2] at hab
      exact h1.injA α c1 β c2 hab
    · exact absurd (mem_image_of_mem f c1) (by rw [← p3 α c1, hab]; exact (p1 β c2).2.1)
    · exact absurd (mem_image_of_mem f c2) (by rw [← p3 β c2, ← hab]; exact (p1 α c1).2.1)
    · exact p2 α c1 β c2 hab
  · intro α _ v _ hab
    by_cases c1 : α ∈ K
    · rw [p3 α c1] at hab
      exact h1.ne α c1 v (mem_univ _) hab
    · exact (p1 α c1).2.2.1 v hab
  · intro α _
    by_cases c1 : α ∈ K
    · rw [p3 α c1]
      exact h1.memL α c1
    · exact (p1 α c1).1
  · intro v _
    rw [p3 _ (hK v)]
    exact h1.par v (mem_univ _)
  · intro α _ v _ huv
    by_cases c1 : α ∈ K
    · rw [p3 α c1]
      exact h1.up α c1 v (mem_univ _) huv
    · exact (p1 α c1).2.2.2 v huv

theorem heavy_leaf {t : PlantedTree A B} {G : SimpleGraph V} {L X Y : Finset V} {a n : ℝ} {bs : B}
    (ha : a = Fintype.card A) (hbig : 2 ^ 147 ≤ a) (hC : 2 ^ 150 * a ≤ n)
    (hLc : L.card + 1 = 2 * Fintype.card A) (hXL : X ⊆ L)
    (hY : ∀ y ∈ Y, (1 - 1 / 2 ^ 72) * a ≤ (nb G X y).card)
    (hX : ∀ x ∈ X, 1 / 2 ^ 144 * n ≤ (nb G Y x).card) {y₁ : V}
    (hy1 : Fintype.card A ≤ (nb G L y₁).card)
    (hy2 : (1 - 3 * (1 / 2 ^ 72)) * a ≤ (nb G X y₁).card) (hbs : t.par bs = t.top)
    (hM : 4 * (1 / 2 ^ 72) * a < (lk t bs).card + 1) : Embeds t G L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have hBr : (Fintype.card B : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast card_B_lt t
  have hD : ∀ v, t.par v ∉ lk t bs := fun v hv => (mem_lk.1 hv).2 v rfl
  have hDc : (univ \ lk t bs).card + (lk t bs).card = Fintype.card A := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have hDr : ((univ \ lk t bs).card : ℝ) + (lk t bs).card = a := by
    rw [ha]
    exact_mod_cast hDc
  have hcl : Clo t {bs} := by
    intro w hw
    rw [mem_singleton.1 hw, hbs]
    exact top_mem_cov t _
  have hX1 : ∀ y, ((nb G X y).card : ℝ) ≤ (nb G (X.erase y₁) y).card + 1 := by
    intro y
    have q1 : nb G X y ⊆ insert y₁ (nb G (X.erase y₁) y) := by
      intro x hx
      rw [mem_nb] at hx
      rw [mem_insert, mem_nb, mem_erase]
      by_cases h : x = y₁
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hx.1⟩, hx.2⟩
    exact_mod_cast (card_le_card q1).trans (card_insert_le _ _)
  obtain ⟨φ, p1, p2, _⟩ := sdr (cov t {bs} \ lk t bs) (fun _ => y₁)
    (fun _ => nb G (X.erase y₁) y₁) (by
      intro _ _
      have q1 : ((cov t {bs} \ lk t bs).card : ℝ) ≤ (univ \ lk t bs).card := by
        exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
      have q2 := hX1 y₁
      have q3 : ((cov t {bs} \ lk t bs).card : ℝ) ≤ (nb G (X.erase y₁) y₁).card := by linarith
      exact_mod_cast q3)
  have hstart : PE t G L (cov t {bs} \ lk t bs) {bs} φ (fun _ => y₁) := by
    refine ⟨p2, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv w hw _
      rw [mem_singleton.1 hv, mem_singleton.1 hw]
    · exact fun α hα _ _ => (mem_nb.1 (p1 α hα)).2.ne'
    · exact fun α hα => hXL (mem_of_mem_erase (mem_nb.1 (p1 α hα)).1)
    · intro w hw
      exact (mem_nb.1 (p1 _ (mem_sdiff.2 ⟨hcl w hw, hD w⟩))).2.symm
    · exact fun α hα _ _ _ => (mem_nb.1 (p1 α hα)).2.symm
  obtain ⟨f, g, h1, h2, h3, h4⟩ := grow_pair (t := t) (G := G) (L := L) (X := X.erase y₁)
    (Y := Y \ insert y₁ L) (D := lk t bs) hD (subset_univ {bs}) hcl (clo_univ t) hstart
    (fun α hα => (mem_nb.1 (p1 α hα)).1) (fun _ _ => notMem_erase _ _)
    ((erase_subset _ _).trans hXL)
    (disjoint_left.2 (fun x hx hx' => (mem_sdiff.1 hx').2
      (mem_insert_of_mem (hXL (mem_of_mem_erase hx)))))
    (by
      intro x hx
      have q1 := hX x (mem_of_mem_erase hx)
      have q2 : nb G Y x ⊆ nb G (Y \ insert y₁ L) x ∪ insert y₁ L := by
        intro y hy
        rw [mem_nb] at hy
        rw [mem_union, mem_nb, mem_sdiff]
        by_cases h : y ∈ insert y₁ L
        · exact Or.inr h
        · exact Or.inl ⟨⟨hy.1, h⟩, hy.2⟩
      have q3 : (nb G Y x).card ≤ (nb G (Y \ insert y₁ L) x).card + (L.card + 1) :=
        (card_le_card q2).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_insert_le _ _) _))
      have q4 : ((nb G Y x).card : ℝ) ≤ (nb G (Y \ insert y₁ L) x).card + (L.card + 1) := by
        exact_mod_cast q3
      have q5 : (Fintype.card B : ℝ) ≤ (nb G (Y \ insert y₁ L) x).card := by linarith
      exact_mod_cast q5)
    (by
      intro y hy
      have q1 := hY y (mem_sdiff.1 hy).1
      have q2 := hX1 y
      rw [cov_univ]
      have q3 : ((univ \ lk t bs).card : ℝ) ≤ (nb G (X.erase y₁) y).card := by linarith
      exact_mod_cast q3)
  rw [cov_univ] at h1 h2
  have hgb : ∀ v, v ≠ bs → g v ∉ L := by
    intro v hv hh
    have := h3 v (mem_univ _) (fun hh => hv (mem_singleton.1 hh))
    exact (mem_sdiff.1 this).2 (mem_insert_of_mem hh)
  have hgy : g bs = y₁ := h4 bs (mem_singleton_self _)
  obtain ⟨ψ, r1, r2, r3⟩ := sdr (lk t bs) f
    (fun _ => nb G L y₁ \ (univ \ lk t bs).image f) (by
      intro _ _
      have q1 := le_card_sdiff ((univ \ lk t bs).image f) (nb G L y₁)
      have q2 : ((univ \ lk t bs).image f).card ≤ (univ \ lk t bs).card := card_image_le
      omega)
  have hin : ∀ α, α ∉ univ \ lk t bs → α ∈ lk t bs := by
    intro α hα
    by_contra hh
    exact hα (mem_sdiff.2 ⟨mem_univ _, hh⟩)
  refine join h1 (fun v => mem_sdiff.2 ⟨mem_univ _, hD v⟩)
    (fun α hα => r3 α (mem_sdiff.1 hα).2) (fun α hα β hβ => r2 α (hin α hα) β (hin β hβ)) ?_
  intro α hα
  have q1 := r1 α (hin α hα)
  rw [mem_sdiff, mem_nb] at q1
  refine ⟨q1.1.1, q1.2, ?_, ?_⟩
  · intro v hv
    by_cases hvb : v = bs
    · rw [hvb, hgy] at hv
      exact q1.1.2.ne' hv
    · exact hgb v hvb (hv ▸ q1.1.1)
  · intro v hv
    have : v = bs := Option.some.inj (hv.symm.trans (mem_lk.1 (hin α hα)).1)
    rw [this, hgy]
    exact q1.1.2.symm

theorem many_good {G : SimpleGraph V} {L : Finset V} {a n : ℝ} (hn : n = Fintype.card V)
    (hLr : (L.card : ℝ) + 1 = 2 * a) (hbig : 2 ^ 147 ≤ a) (hC : 2 ^ 150 * a ≤ n) {u : V}
    (hF : ((L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤ 1 / 2 ^ 34 * n)).card : ℝ) <
      (1 - 1 / 2 ^ 34) * a) {W : Finset V} (hW : W ⊆ L) (hWa : a ≤ W.card) :
    3 * a ≤ (((nb G (univ \ L) u).filter
      (fun y => 1 / 2 ^ 69 * a ≤ ((nb G W y).card : ℝ))).card : ℝ) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hn0 : 0 < n := by linarith
  set F := L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤ 1 / 2 ^ 34 * n) with hFd
  set T := (nb G univ u).filter (fun y => 1 / 2 ^ 69 * a ≤ ((nb G W y).card : ℝ)) with hT
  have q1 : 1 / 2 ^ 34 * a ≤ ((W \ F).card : ℝ) := by linarith [free_card W F]
  have q2 : ((W \ F).card : ℝ) * (1 / 2 ^ 34 * n) ≤
      ∑ w ∈ W \ F, ((nb G (nb G univ u) w).card : ℝ) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ (fun w hw => ?_)
    by_contra hh
    push Not at hh
    exact (mem_sdiff.1 hw).2 (mem_filter.2 ⟨hW (mem_sdiff.1 hw).1, hh.le⟩)
  have q3 : ∑ w ∈ W \ F, ((nb G (nb G univ u) w).card : ℝ) ≤
      ∑ w ∈ W, ((nb G (nb G univ u) w).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  rw [dc_nb G W] at q3
  have hWL : (W.card : ℝ) ≤ 2 * a := by
    have : (W.card : ℝ) ≤ L.card := by exact_mod_cast card_le_card hW
    linarith
  have q4 : ∑ y ∈ nb G univ u, ((nb G W y).card : ℝ) ≤
      ∑ y ∈ nb G univ u, (1 / 2 ^ 69 * a +
        if 1 / 2 ^ 69 * a ≤ ((nb G W y).card : ℝ) then 2 * a else 0) := by
    refine sum_le_sum (fun y _ => ?_)
    have r1 : ((nb G W y).card : ℝ) ≤ W.card := by exact_mod_cast card_le_card (nb_subset G W y)
    split_ifs with h
    · have : 0 ≤ 1 / 2 ^ 69 * a := by positivity
      linarith
    · push Not at h
      linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at q4
  have q5 : ((nb G univ u).card : ℝ) * (1 / 2 ^ 69 * a) ≤ n * (1 / 2 ^ 69 * a) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hn]
    exact_mod_cast card_le_univ _
  have q6 : 1 / 2 ^ 34 * a * (1 / 2 ^ 34 * n) ≤ ((W \ F).card : ℝ) * (1 / 2 ^ 34 * n) :=
    mul_le_mul_of_nonneg_right q1 (by positivity)
  have q7 : 5 * a * (2 * a) ≤ (T.card : ℝ) * (2 * a) := by
    have r1 : 2 ^ 150 * a * a ≤ n * a := mul_le_mul_of_nonneg_right hC ha0.le
    have r2 : 0 ≤ a * a := mul_nonneg ha0.le ha0.le
    have r3 : ∑ y ∈ nb G univ u, ((nb G W y).card : ℝ) ≤
      (nb G univ u).card * (1 / 2 ^ 69 * a) + T.card * (2 * a) := q4
    linarith
  have q8 : 5 * a ≤ (T.card : ℝ) := le_of_mul_le_mul_right q7 (by linarith)
  have q9 : T ⊆ (nb G (univ \ L) u).filter
      (fun y => 1 / 2 ^ 69 * a ≤ ((nb G W y).card : ℝ)) ∪ L := by
    intro y hy
    rw [hT, mem_filter, mem_nb] at hy
    rw [mem_union, mem_filter, mem_nb, mem_sdiff]
    by_cases h : y ∈ L
    · exact Or.inr h
    · exact Or.inl ⟨⟨⟨mem_univ _, h⟩, hy.1.2⟩, hy.2⟩
  have q10 : (T.card : ℝ) ≤ ((nb G (univ \ L) u).filter
      (fun y => 1 / 2 ^ 69 * a ≤ ((nb G W y).card : ℝ))).card + L.card := by
    exact_mod_cast (card_le_card q9).trans (card_union_le _ _)
  linarith

theorem grow_small {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {a n : ℝ}
    (ha : a = Fintype.card A) (hn : n = Fintype.card V) (hbig : 2 ^ 147 ≤ a)
    (hC : 2 ^ 150 * a ≤ n) (hLc : L.card + 1 = 2 * Fintype.card A)
    (hF : ∀ u ∈ L, ((L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤
      1 / 2 ^ 34 * n)).card : ℝ) < (1 - 1 / 2 ^ 34) * a) {S : Finset B} (hS : Clo t S)
    (hsm : ∀ v, v ∉ S → ((kids t v).card : ℝ) ≤ 1 / 2 ^ 69 * a)
    (h0 : ∃ f g, PE t G L (cov t S) S f g ∧ ∀ w ∈ S, g w ∉ L) : Embeds t G L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have hBr : (Fintype.card B : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast card_B_lt t
  have key := clo_induction t (fun P => ∃ f g, PE t G L (cov t P) P f g ∧ ∀ w ∈ P, g w ∉ L)
    (subset_univ S) hS (clo_univ t) h0 ?_
  · obtain ⟨f, g, h1, -⟩ := key
    rw [cov_univ] at h1
    exact ⟨f, g, h1⟩
  rintro P v hP - hclo - hv hpar ⟨f, g, h1, h2⟩
  have hvk := hsm v (fun hh => hv (hP hh))
  have hcc := card_cov_add (t := t) hv (mem_univ v) (subset_univ P)
  rw [cov_univ, card_univ] at hcc
  have hk := kids_pos t v
  have hu := h1.memL _ hpar
  have hW : a ≤ ((L \ (cov t P).image f).card : ℝ) := by
    have q1 := le_card_sdiff ((cov t P).image f) L
    have q2 : ((cov t P).image f).card ≤ (cov t P).card := card_image_le
    rw [ha]
    exact_mod_cast (by omega : Fintype.card A ≤ (L \ (cov t P).image f).card)
  have hg := many_good hn hLr hbig hC (hF _ hu) sdiff_subset hW
  have hlt : (P.image g).card < ((nb G (univ \ L) (f (t.par v))).filter (fun y => 1 / 2 ^ 69 * a ≤
      ((nb G (L \ (cov t P).image f) y).card : ℝ))).card := by
    have q1 : (P.image g).card ≤ Fintype.card B := card_image_le.trans (card_le_univ _)
    have q2 : ((P.image g).card : ℝ) ≤ Fintype.card B := by exact_mod_cast q1
    have q3 : ((P.image g).card : ℝ) < ((nb G (univ \ L) (f (t.par v))).filter
      (fun y => 1 / 2 ^ 69 * a ≤ ((nb G (L \ (cov t P).image f) y).card : ℝ))).card := by linarith
    exact_mod_cast q3
  obtain ⟨y, hy1, hy2⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_filter, mem_nb, mem_sdiff] at hy1
  obtain ⟨⟨⟨-, hyL⟩, hya⟩, hyk⟩ := hy1
  obtain ⟨f', g', e1, e2, e3, e4, e5⟩ := h1.extend hclo hv
    (fun α hα hu => hv (mem_cov.1 hα v hu)) hpar (c := kids t v) (fun α hα => mem_kids.1 hα)
    (y := y) hya (fun α hα hh => hyL (hh ▸ h1.memL α hα))
    (fun w hw hh => hy2 (hh ▸ mem_image_of_mem g hw))
    (Z := nb G (L \ (cov t P).image f) y)
    (fun z hz => (mem_sdiff.1 (mem_nb.1 hz).1).1) (fun z hz => (mem_nb.1 hz).2.symm)
    (fun α hα hz => (mem_sdiff.1 (mem_nb.1 hz).1).2 (mem_image_of_mem f hα))
    (fun w hw hz => h2 w hw (mem_sdiff.1 (mem_nb.1 hz).1).1)
    (by exact_mod_cast hvk.trans hyk)
  refine ⟨f', g', ?_, ?_⟩
  · rw [cov_insert]
    exact e1
  · intro w hw
    rcases mem_insert.1 hw with hw | hw
    · rw [hw, e4]
      exact hyL
    · rw [e3 w hw]
      exact h2 w hw

theorem dense_case {t : PlantedTree A B} {G : SimpleGraph V} {L X Y : Finset V} {a n : ℝ}
    (ha : a = Fintype.card A) (hn : n = Fintype.card V) (hbig : 2 ^ 147 ≤ a)
    (hC : 2 ^ 150 * a ≤ n) (hLc : L.card + 1 = 2 * Fintype.card A) (hXL : X ⊆ L)
    (hXne : X.Nonempty) (hY : ∀ y ∈ Y, (1 - 1 / 2 ^ 72) * a ≤ (nb G X y).card)
    (hX : ∀ x ∈ X, 1 / 2 ^ 144 * n ≤ (nb G Y x).card)
    (hlk : ∀ v, ((lk t v).card : ℝ) ≤ 4 * (1 / 2 ^ 72) * a)
    (hF : ∀ u ∈ L, ((L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤
      1 / 2 ^ 34 * n)).card : ℝ) < (1 - 1 / 2 ^ 34) * a) : Embeds t G L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  have hBr : (Fintype.card B : ℝ) + 1 ≤ a := by
    rw [ha]
    exact_mod_cast card_B_lt t
  obtain ⟨x₀, hx₀⟩ := hXne
  set big := (univ : Finset B).filter (fun v => 1 / 2 ^ 69 * a < ((kids t v).card : ℝ)) with hbd
  set S := (univ : Finset B).filter (fun v => ∀ P, Clo t P → big ⊆ P → v ∈ P) with hS
  have hbS : big ⊆ S := fun v hv => mem_filter.2 ⟨mem_univ _, fun P _ hP => hP hv⟩
  have hScl : Clo t S := by
    intro v hv
    rw [mem_cov]
    intro w hw
    refine mem_filter.2 ⟨mem_univ _, fun P hP hbP => ?_⟩
    exact mem_cov.1 (hP v ((mem_filter.1 hv).2 P hP hbP)) w hw
  have hsm : ∀ v, v ∉ S → ((kids t v).card : ℝ) ≤ 1 / 2 ^ 69 * a := by
    intro v hv
    by_contra hh
    push Not at hh
    exact hv (hbS (mem_filter.2 ⟨mem_univ _, hh⟩))
  by_cases hcS : ((cov t S).card : ℝ) ≤ (1 - 1 / 2 ^ 72) * a
  · refine grow_small ha hn hbig hC hLc hF hScl hsm ?_
    have hs := start (t := t) (G := G) (hXL hx₀)
    obtain ⟨f, g, h1, -, h3, -⟩ := grow_pair (t := t) (G := G) (L := L) (X := X) (Y := Y \ L)
      (D := ∅) (fun v => notMem_empty _) (empty_subset S) (clo_empty t) hScl
      (f₀ := fun _ => x₀) (g₀ := fun _ => x₀) (by rw [sdiff_empty]; exact hs)
      (fun _ _ => hx₀) (fun w hw => absurd hw (notMem_empty w)) hXL
      (disjoint_left.2 (fun x hx hx' => (mem_sdiff.1 hx').2 (hXL hx)))
      (by
        intro x hx
        have q1 := hX x hx
        have q2 : nb G Y x ⊆ nb G (Y \ L) x ∪ L := by
          intro y hy
          rw [mem_nb] at hy
          rw [mem_union, mem_nb, mem_sdiff]
          by_cases h : y ∈ L
          · exact Or.inr h
          · exact Or.inl ⟨⟨hy.1, h⟩, hy.2⟩
        have q3 : ((nb G Y x).card : ℝ) ≤ (nb G (Y \ L) x).card + L.card := by
          exact_mod_cast (card_le_card q2).trans (card_union_le _ _)
        have q4 : (Fintype.card B : ℝ) ≤ (nb G (Y \ L) x).card := by linarith
        exact_mod_cast q4)
      (by
        intro y hy
        have q1 := hY y (mem_sdiff.1 hy).1
        rw [sdiff_empty]
        exact_mod_cast hcS.trans q1)
    rw [sdiff_empty] at h1
    exact ⟨f, g, h1, fun w hw => (mem_sdiff.1 (h3 w hw (notMem_empty w))).2⟩
  · push Not at hcS
    exfalso
    have hbne : big.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty] at hh
      have h1 : S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        exact notMem_empty v ((mem_filter.1 hv).2 ∅ (clo_empty t) (by rw [hh]))
      rw [h1, cov_empty, card_singleton, Nat.cast_one] at hcS
      linarith
    obtain ⟨b₀, hb₀, hbmax⟩ := exists_max_image big t.hb hbne
    have hPcl : Clo t (univ.filter (fun w => t.hb w ≤ t.hb b₀)) := by
      intro v hv
      rw [mem_cov]
      intro w hw
      have h1 := t.up_lt _ _ hw
      have h2 := t.par_lt v
      have h3 := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have hdeep : ∀ v, t.hb b₀ < t.hb v → v ∉ S := by
      intro v hv hh
      have h1 := (mem_filter.1 hh).2 _ hPcl
        (fun w hw => mem_filter.2 ⟨mem_univ _, hbmax w hw⟩)
      have h2 := (mem_filter.1 h1).2
      omega
    have hsub : kids t b₀ \ lk t b₀ ⊆ (univ \ cov t S).image (fun α' => match t.up α' with
        | some v => t.par v
        | none => t.top) := by
      intro α hα
      rw [mem_sdiff, mem_kids, mem_lk] at hα
      have h1 : ∃ v, t.par v = α := by
        by_contra hh
        push Not at hh
        exact hα.2 ⟨hα.1, hh⟩
      obtain ⟨v, hv⟩ := h1
      obtain ⟨α', hα'⟩ := t.child v
      refine mem_image.2 ⟨α', mem_sdiff.2 ⟨mem_univ _, fun hh => ?_⟩, ?_⟩
      · refine hdeep v ?_ (mem_cov.1 hh v hα')
        have h2 := t.up_lt _ _ hα.1
        have h3 := t.par_lt v
        rw [hv] at h3
        omega
      · simp only [hα', hv]
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 : (kids t b₀ \ lk t b₀).card + (lk t b₀).card = (kids t b₀).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have h3 : (kids t b₀).card ≤ (univ \ cov t S).card + (lk t b₀).card := by omega
    have h4 : ((kids t b₀).card : ℝ) ≤ (univ \ cov t S).card + (lk t b₀).card := by
      exact_mod_cast h3
    have h5 : ((univ \ cov t S).card : ℝ) + (cov t S).card = a := by
      have q := card_sdiff_add_card_eq_card (subset_univ (cov t S))
      rw [card_univ] at q
      rw [ha]
      exact_mod_cast q
    have h6 := (mem_filter.1 hb₀).2
    have h7 := hlk b₀
    linarith

theorem split_deg (G : SimpleGraph V) (u x : V) :
    ((nb G univ x).card : ℝ) = (nb G (ms G univ u) x).card + (nb G (nb G univ u) x).card := by
  have h1 : nb G univ x = nb G (ms G univ u) x ∪ nb G (nb G univ u) x := by
    ext y
    simp only [mem_union, mem_nb, mem_ms, mem_univ, true_and]
    tauto
  have h2 : Disjoint (nb G (ms G univ u) x) (nb G (nb G univ u) x) := by
    rw [disjoint_left]
    intro y hy hy'
    exact (mem_ms.1 (mem_nb.1 hy).1).2 (mem_nb.1 (mem_nb.1 hy').1).2
  rw [h1, card_union_of_disjoint h2]
  push_cast
  ring

theorem two_clusters {t : PlantedTree A B} {G : SimpleGraph V} {L : Finset V} {a n : ℝ}
    (ha : a = Fintype.card A) (hn : n = Fintype.card V) (hbig : 2 ^ 147 ≤ a)
    (hC : 2 ^ 150 * a ≤ n) (hLc : L.card + 1 = 2 * Fintype.card A)
    (hdeg : ∀ x ∈ L, (n - 3) / 2 ≤ (nb G univ x).card) {u : V} (hu : u ∈ L)
    (hF : (1 - 1 / 2 ^ 34) * a ≤ ((L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤
      1 / 2 ^ 34 * n)).card : ℝ))
    (hbs : 20 * (Fintype.card B : ℝ) < a → ∃ bs, t.par bs = t.top ∧
      (∀ v, ((lk t v).card : ℝ) ≤ (lk t bs).card + 1) ∧
        ((lk t bs).card : ℝ) + 1 ≤ 4 * (1 / 2 ^ 72) * a)
    {y₁ : V} (hy1 : Fintype.card A ≤ (nb G L y₁).card) : Embeds t G L := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hbig
  have hn0 : 0 < n := by linarith
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  set F := L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤ 1 / 2 ^ 34 * n) with hFd
  set D := ms G univ u with hD
  set N := nb G univ u with hN
  set L₁ := L.filter (fun x => 1 / 2 ^ 13 * n ≤ ((nb G D x).card : ℝ)) with hL1
  set L₂ := L.filter (fun x => ¬ 1 / 2 ^ 13 * n ≤ ((nb G D x).card : ℝ)) with hL2
  have c1 : (N.card : ℝ) + D.card = n := by
    have := nb_add_ms G univ u
    rw [card_univ, ← hn] at this
    exact this
  have c2 := hdeg u hu
  have c0 : L₁.card + L₂.card = L.card := card_filter_add_card_filter_not (s := L) _
  have c3 : (L₁.card : ℝ) + L₂.card = L.card := by rw [← c0, Nat.cast_add]
  have c4 : ∀ x, ((nb G univ x).card : ℝ) = (nb G D x).card + (nb G N x).card :=
    fun x => split_deg G u x
  have hF1 : F ⊆ L₁ := by
    intro w hw
    rw [hFd, mem_filter] at hw
    refine mem_filter.2 ⟨hw.1, ?_⟩
    linarith [hdeg w hw.1, c4 w]
  have hFm : ∀ x ∈ F, ((ms G D x).card : ℝ) ≤ 2 / 2 ^ 34 * n := by
    intro w hw
    rw [hFd, mem_filter] at hw
    linarith [hdeg w hw.1, c4 w, nb_add_ms G D w]
  have hFne : F.Nonempty := by
    have h1 : (0 : ℝ) < F.card := by linarith
    exact card_pos.1 (by exact_mod_cast h1)
  have hDc : n / 3 ≤ D.card := by
    obtain ⟨w, hw⟩ := hFne
    rw [hFd, mem_filter] at hw
    have h1 : ((nb G D w).card : ℝ) ≤ D.card := by exact_mod_cast card_le_card (nb_subset G D w)
    linarith [hdeg w hw.1, c4 w]
  have hNc : (N.card : ℝ) ≤ (n + 3) / 2 + 1 / 2 ^ 34 * n := by
    obtain ⟨w, hw⟩ := hFne
    rw [hFd, mem_filter] at hw
    have h1 : ((nb G D w).card : ℝ) ≤ D.card := by exact_mod_cast card_le_card (nb_subset G D w)
    linarith [hdeg w hw.1, c4 w]
  have hL2a : ∀ x ∈ L₂, 1 / 4 * n ≤ ((nb G N x).card : ℝ) := by
    intro x hx
    rw [hL2, mem_filter] at hx
    have h1 := not_le.1 hx.2
    linarith [hdeg x hx.1, c4 x]
  have hL2m : ∀ x ∈ L₂, ((ms G N x).card : ℝ) ≤ 2 / 2 ^ 13 * n := by
    intro x hx
    rw [hL2, mem_filter] at hx
    have h1 := not_le.1 hx.2
    linarith [hdeg x hx.1, c4 x, nb_add_ms G N x]
  have hL1a : ∀ x ∈ L₁, 1 / 2 ^ 13 * n ≤ ((nb G D x).card : ℝ) := fun x hx =>
    (mem_filter.1 hx).2
  have hL1L : L₁ ⊆ L := filter_subset _ _
  have hL2L : L₂ ⊆ L := filter_subset _ _
  by_cases hb : a ≤ 20 * (Fintype.card B : ℝ)
  · by_cases h1 : Fintype.card A ≤ L₁.card
    · exact cluster_many ha hbig hC hLc hF1 hL1L hL1a hFm (by norm_num) (by norm_num)
        (by norm_num) hDc hF h1 hb
    · have h2 : Fintype.card A ≤ L₂.card := by omega
      have h3 : a ≤ L₂.card := by
        rw [ha]
        exact_mod_cast h2
      exact cluster_many ha hbig hC hLc (Subset.refl _) hL2L hL2a hL2m (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith) h2 hb
  · push Not at hb
    obtain ⟨bs, b1, b2, b3⟩ := hbs hb
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (lk t bs).card + 1 := ⟨_, rfl⟩
    rw [← hM] at b3
    have b2' : ∀ v, ((lk t v).card : ℝ) ≤ M := fun v => by
      rw [hM]
      exact b2 v
    by_cases h1 : a + M / 2 ≤ L₁.card
    · exact cluster_few ha hn hbig hC hLc hF1 hL1L hL1a hFm (by norm_num) (by norm_num)
        (by norm_num) hF hb b1 hM b2' b3 (Or.inl h1)
    by_cases h2 : a + M / 2 ≤ L₂.card
    · have hM0 : 0 ≤ M := by
        rw [hM]
        positivity
      exact cluster_few ha hn hbig hC hLc (Subset.refl _) hL2L hL2a hL2m (by norm_num) (by norm_num)
        (by norm_num) (by linarith) hb b1 hM b2' b3 (Or.inl h2)
    push Not at h1 h2
    have e1 : nb G L y₁ ⊆ nb G L₁ y₁ ∪ nb G L₂ y₁ := by
      intro x hx
      rw [mem_nb] at hx
      rw [mem_union, mem_nb, mem_nb]
      by_cases hx1 : x ∈ L₁
      · exact Or.inl ⟨hx1, hx.2⟩
      · refine Or.inr ⟨mem_filter.2 ⟨hx.1, fun hh => hx1 (mem_filter.2 ⟨hx.1, hh⟩)⟩, hx.2⟩
    have e2 : ((nb G L y₁).card : ℝ) ≤ (nb G L₁ y₁).card + (nb G L₂ y₁).card := by
      exact_mod_cast (card_le_card e1).trans (card_union_le _ _)
    have e3 : a ≤ (nb G L y₁).card := by
      rw [ha]
      exact_mod_cast hy1
    by_cases h3 : a / 2 ≤ (nb G L₁ y₁).card
    · refine cluster_few ha hn hbig hC hLc hF1 hL1L hL1a hFm (by norm_num) (by norm_num)
        (by norm_num) hF hb b1 hM b2' b3 (Or.inr ⟨by linarith, y₁, hy1, ?_⟩)
      have e4 : nb G L₁ y₁ ⊆ nb G F y₁ ∪ L₁ \ F := by
        intro x hx
        rw [mem_nb] at hx
        rw [mem_union, mem_nb, mem_sdiff]
        by_cases hx1 : x ∈ F
        · exact Or.inl ⟨hx1, hx.2⟩
        · exact Or.inr ⟨hx.1, hx1⟩
      have e5 : ((nb G L₁ y₁).card : ℝ) ≤ (nb G F y₁).card + (L₁ \ F).card := by
        exact_mod_cast (card_le_card e4).trans (card_union_le _ _)
      have e6 : ((L₁ \ F).card : ℝ) + F.card = L₁.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hF1
      linarith
    · exact cluster_few ha hn hbig hC hLc (Subset.refl _) hL2L hL2a hL2m (by norm_num) (by norm_num)
        (by norm_num) (by linarith) hb b1 hM b2' b3
        (Or.inr ⟨by linarith, y₁, hy1, by linarith⟩)

theorem core {t : PlantedTree A B} (hbal : LeafBalanced t) {G : SimpleGraph V} {L : Finset V}
    (hLc : L.card + 1 = 2 * Fintype.card A) (hC : 2 ^ 152 * Fintype.card A ≤ Fintype.card V)
    (hdeg : ∀ x ∈ L, Fintype.card V / 2 ≤ (nb G univ x).card + 1) : Embeds t G L := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Fintype.card A := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  have hCr : 2 ^ 152 * a ≤ n := by
    rw [ha, hn]
    exact_mod_cast hC
  have hdr : ∀ x ∈ L, (n - 3) / 2 ≤ (nb G univ x).card := by
    intro x hx
    have h1 := hdeg x hx
    have h2 : Fintype.card V ≤ 2 * (nb G univ x).card + 3 := by omega
    have h3 : n ≤ 2 * (nb G univ x).card + 3 := by
      rw [hn]
      exact_mod_cast h2
    linarith
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact Nat.cast_nonneg _
  by_cases hbig : a ≤ 2 ^ 147
  · refine small_case ha hn hLc hdr ?_
    have := mul_le_mul_of_nonneg_right hbig ha0
    linarith
  have hbig' : 2 ^ 147 ≤ a := (not_le.1 hbig).le
  have hC' : 2 ^ 150 * a ≤ n := by linarith
  have hLr : (L.card : ℝ) + 1 = 2 * a := by
    rw [ha]
    exact_mod_cast hLc
  obtain ⟨X, hXL, Y, hXne, hY, hX, y₁, hy1, hy2⟩ := trimmed ha hn hLr hbig' hC' hdr
  have hmain : (∀ v, ((lk t v).card : ℝ) ≤ 4 * (1 / 2 ^ 72) * a) →
      (20 * (Fintype.card B : ℝ) < a → ∃ bs, t.par bs = t.top ∧
        (∀ v, ((lk t v).card : ℝ) ≤ (lk t bs).card + 1) ∧
          ((lk t bs).card : ℝ) + 1 ≤ 4 * (1 / 2 ^ 72) * a) → Embeds t G L := by
    intro h1 h2
    by_cases hF : ∀ u ∈ L, ((L.filter (fun w => ((nb G (nb G univ u) w).card : ℝ) ≤
      1 / 2 ^ 34 * n)).card : ℝ) < (1 - 1 / 2 ^ 34) * a
    · exact dense_case ha hn hbig' hC' hLc hXL hXne hY hX h1 hF
    · push Not at hF
      obtain ⟨u, hu, hFu⟩ := hF
      exact two_clusters ha hn hbig' hC' hLc hdr hu hFu h2 hy1
  rcases hbal with h0 | ⟨bs, hb1, hb2⟩
  · refine hmain (fun v => ?_) (fun hb => ?_)
    · rw [h0 v, Nat.cast_zero]
      positivity
    · exfalso
      have h1 : (univ : Finset A) ⊆ insert t.top (conn t) := by
        intro α _
        by_contra hh
        rw [mem_insert, not_or] at hh
        cases h2 : t.up α with
        | none => exact hh.1 ((t.up_top α).1 h2)
        | some v =>
          have h3 : α ∈ lk t v := mem_lk.2 ⟨h2, fun w hw => hh.2 (mem_conn.2 ⟨w, hw⟩)⟩
          rw [card_eq_zero.1 (h0 v)] at h3
          exact notMem_empty _ h3
      have h2 : Fintype.card A ≤ Fintype.card B + 1 := by
        rw [← card_univ (α := A)]
        exact (card_le_card h1).trans ((card_insert_le _ _).trans
          (Nat.add_le_add_right (card_image_le.trans (card_le_univ _)) 1))
      have h3 : a ≤ Fintype.card B + 1 := by
        rw [ha]
        exact_mod_cast h2
      linarith
  · have hbs : t.par bs = t.top := (hb1 bs).2 rfl
    by_cases hM : 4 * (1 / 2 ^ 72) * a < ((lk t bs).card : ℝ) + 1
    · exact heavy_leaf ha hbig' hC' hLc hXL hY hX hy1 hy2 hbs hM
    · push Not at hM
      have hb2' : ∀ v, ((lk t v).card : ℝ) ≤ (lk t bs).card + 1 := fun v => by
        exact_mod_cast hb2 v
      exact hmain (fun v => (hb2' v).trans hM) (fun _ => ⟨bs, hbs, hb2', hM⟩)

end Core

section Reduction

open scoped Classical
open Finset

noncomputable def red_B {W : Type v} [Fintype W] (T : SimpleGraph W) (A : Finset W) : Finset W :=
  univ.filter (fun v => v ∉ A ∧ ∃ u w, u ≠ w ∧ T.Adj v u ∧ T.Adj v w)

theorem red_mem {W : Type v} [Fintype W] {T : SimpleGraph W} {A : Finset W} {v : W} :
    v ∈ red_B T A ↔ v ∉ A ∧ ∃ u w, u ≠ w ∧ T.Adj v u ∧ T.Adj v w := by
  simp [red_B]

theorem red_unique {W : Type v} {T : SimpleGraph W} (hT : T.IsTree) {r x y z : W}
    (hy : T.Adj x y) (hz : T.Adj x z) (hy1 : T.dist r x = T.dist r y + 1)
    (hz1 : T.dist r x = T.dist r z + 1) : y = z := by
  obtain ⟨q, hq, hq'⟩ := (hT.connected r x).exists_path_of_dist
  have key : ∀ w, T.Adj x w → T.dist r x = T.dist r w + 1 → w = q.penultimate := by
    intro w hw hw1
    obtain ⟨q1, hq1, hq1'⟩ := (hT.connected r w).exists_path_of_dist
    refine hT.isAcyclic.eq_penultimate_of_adj_end hq hw ?_
    refine hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hq1 hw ?_
    intro hx
    have h := congrArg SimpleGraph.Walk.length (hT.isAcyclic.path_concat hq hq1 hw hx)
    rw [SimpleGraph.Walk.length_concat] at h
    omega
  rw [key y hy hy1, key z hz hz1]

theorem red_root {W : Type v} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    ∃ p : W → W, (∀ x, x ≠ r → T.Adj x (p x) ∧ T.dist r (p x) < T.dist r x) ∧
      ∀ x y, T.Adj x y → (x ≠ r ∧ p x = y) ∨ (y ≠ r ∧ p y = x) := by
  have h1 : ∀ x, ∃ y, x ≠ r → T.Adj x y ∧ T.dist r x = T.dist r y + 1 := by
    intro x
    by_cases hx : x = r
    · exact ⟨x, fun h => absurd hx h⟩
    · obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x r
      cases q with
      | nil => exact absurd rfl hx
      | @cons _ y _ h q' =>
        refine ⟨y, fun _ => ⟨h, ?_⟩⟩
        have h2 := SimpleGraph.dist_le q'
        have h3 := hT.dist_eq_dist_add_one_of_adj r h
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hq
        rw [SimpleGraph.dist_comm] at h2
        omega
  choose p hp using h1
  have key : ∀ x y, T.Adj x y → T.dist r x = T.dist r y + 1 → x ≠ r ∧ p x = y := by
    intro x y h h2
    have hx : x ≠ r := by
      rintro rfl
      rw [SimpleGraph.dist_self] at h2
      omega
    exact ⟨hx, red_unique hT (hp x hx).1 h (hp x hx).2 h2⟩
  refine ⟨p, fun x hx => ⟨(hp x hx).1, by have := (hp x hx).2; omega⟩, fun x y h => ?_⟩
  rcases hT.dist_eq_dist_add_one_of_adj r h with h2 | h2
  · exact Or.inl (key x y h h2)
  · exact Or.inr (key y x h.symm h2)

theorem red_plant {W : Type v} [Fintype W] {T : SimpleGraph W} {A : Finset W} (hT : T.IsTree)
    (hA : IsColourClass T A) {r : W} (hr : r ∈ A) :
    ∃ t : PlantedTree {x // x ∈ A} {x // x ∈ red_B T A}, t.top = ⟨r, hr⟩ ∧
      ∀ v α, T.Adj α.1 v.1 ↔ (t.par v = α ∨ t.up α = some v) := by
  obtain ⟨p, hp1, hp2⟩ := red_root hT r
  have h1 : ∀ v : {x // x ∈ red_B T A}, v.1 ≠ r := by
    intro v h
    exact (red_mem.1 v.2).1 (by rw [h]; exact hr)
  have h2 : ∀ v : {x // x ∈ red_B T A}, p v.1 ∈ A := by
    intro v
    by_contra h
    exact (red_mem.1 v.2).1 ((hA _ _ (hp1 v.1 (h1 v)).1).2 h)
  have h3 : ∀ α : {x // x ∈ A}, α.1 ≠ r → p α.1 ∈ red_B T A := by
    intro α h
    have h4 := hp1 α.1 h
    have h5 : p α.1 ∉ A := (hA _ _ h4.1).1 α.2
    have h6 : p α.1 ≠ r := fun e => h5 (by rw [e]; exact hr)
    have h7 := hp1 _ h6
    refine red_mem.2 ⟨h5, α.1, p (p α.1), ?_, h4.1.symm, h7.1⟩
    intro e
    have h8 := h7.2
    rw [← e] at h8
    omega
  obtain ⟨up, hup0, hup⟩ : ∃ up : {x // x ∈ A} → Option {x // x ∈ red_B T A},
      (∀ α, up α = none ↔ α.1 = r) ∧ ∀ α v, up α = some v ↔ α.1 ≠ r ∧ p α.1 = v.1 := by
    refine ⟨fun α => if h : α.1 = r then none else some ⟨p α.1, h3 α h⟩, fun α => ?_,
      fun α v => ?_⟩
    · by_cases h : α.1 = r <;> simp [h]
    · by_cases h : α.1 = r <;> simp [h, Subtype.ext_iff]
  have hch : ∀ (v : {x // x ∈ red_B T A}) (u : W), T.Adj v.1 u → u ≠ p v.1 →
      ∃ α, up α = some v := by
    intro v u hu hne
    have hu1 : u ∈ A := by
      by_contra h
      exact (red_mem.1 v.2).1 ((hA _ _ hu).2 h)
    rcases hp2 _ _ hu with h | h
    · exact absurd h.2.symm hne
    · exact ⟨⟨u, hu1⟩, (hup _ _).2 h⟩
  refine ⟨{ top := ⟨r, hr⟩
            par := fun v => ⟨p v.1, h2 v⟩
            up := up
            ha := fun α => T.dist r α.1
            hb := fun v => T.dist r v.1
            up_top := fun α => (hup0 α).trans (by rw [Subtype.ext_iff])
            par_lt := fun v => (hp1 v.1 (h1 v)).2
            up_lt := fun α v h => ?_
            child := fun v => ?_ }, rfl, fun v α => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h4, h5⟩ := (hup α v).1 h
    rw [← h5]
    exact (hp1 _ h4).2
  · obtain ⟨-, u, w, huw, hu, hw⟩ := red_mem.1 v.2
    by_cases h : u = p v.1
    · exact hch v w hw (fun e => huw (h.trans e.symm))
    · exact hch v u hu h
  · rcases hp2 _ _ h with h | h
    · exact Or.inr ((hup α v).2 h)
    · exact Or.inl (Subtype.ext h.2)
  · rcases h with h | h
    · rw [← h]
      exact (hp1 v.1 (h1 v)).1.symm
    · obtain ⟨h4, h5⟩ := (hup α v).1 h
      rw [← h5]
      exact (hp1 _ h4).1

theorem red_balanced {W : Type v} [Fintype W] {T : SimpleGraph W} {A : Finset W} (hT : T.IsTree)
    (hA : IsColourClass T A) (hne : A.Nonempty) :
    ∃ t : PlantedTree {x // x ∈ A} {x // x ∈ red_B T A}, LeafBalanced t ∧
      ∀ v α, T.Adj α.1 v.1 ↔ (t.par v = α ∨ t.up α = some v) := by
  obtain ⟨ls, hls⟩ : ∃ ls : {x // x ∈ red_B T A} → Finset {x // x ∈ A}, ∀ v α, α ∈ ls v ↔
      T.Adj α.1 v.1 ∧ ∀ w : {x // x ∈ red_B T A}, T.Adj α.1 w.1 → w = v :=
    ⟨fun v => univ.filter (fun α => T.Adj α.1 v.1 ∧
      ∀ w : {x // x ∈ red_B T A}, T.Adj α.1 w.1 → w = v),
      fun v α => by rw [mem_filter, and_iff_right (mem_univ α)]⟩
  have hsub : ∀ t : PlantedTree {x // x ∈ A} {x // x ∈ red_B T A},
      (∀ v α, T.Adj α.1 v.1 ↔ (t.par v = α ∨ t.up α = some v)) → ∀ v, lk t v ⊆ ls v := by
    intro t ht v α hα
    rw [mem_lk] at hα
    refine (hls v α).2 ⟨(ht v α).2 (Or.inr hα.1), fun w hw => ?_⟩
    rcases (ht w α).1 hw with h | h
    · exact absurd h (hα.2 w)
    · exact Option.some.inj (h.symm.trans hα.1)
  by_cases h0 : ∀ v, (ls v).card = 0
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨t, _, ht⟩ := red_plant hT hA hr
    refine ⟨t, Or.inl (fun v => ?_), ht⟩
    have h1 := card_le_card (hsub t ht v)
    rw [h0 v] at h1
    omega
  · rw [not_forall] at h0
    obtain ⟨v0, hv0⟩ := h0
    obtain ⟨b, -, hb⟩ := exists_max_image univ (fun v => (ls v).card) ⟨v0, mem_univ v0⟩
    have hpos : 0 < (ls b).card := lt_of_lt_of_le (Nat.pos_of_ne_zero hv0) (hb v0 (mem_univ _))
    obtain ⟨r, hr⟩ := card_pos.1 hpos
    obtain ⟨hr1, hr2⟩ := (hls b r).1 hr
    obtain ⟨t, htop, ht⟩ := red_plant hT hA r.2
    have htop : t.top = r := htop
    have hpar : t.par b = t.top := by
      rcases (ht b r).1 hr1 with h | h
      · rw [h, htop]
      · rw [(t.up_top r).2 htop.symm] at h
        cases h
    refine ⟨t, Or.inr ⟨b, fun v => ⟨fun h => ?_, fun h => h ▸ hpar⟩, fun v => ?_⟩, ht⟩
    · exact hr2 v ((ht v r).2 (Or.inl (h.trans htop)))
    · have h1 : ls b ⊆ insert r (lk t b) := by
        intro α hα
        rw [mem_insert]
        by_cases h : α = r
        · exact Or.inl h
        · right
          obtain ⟨h2, h3⟩ := (hls b α).1 hα
          have h4 : ∀ w, t.par w ≠ α := by
            intro w hw
            have h5 := h3 w ((ht w α).2 (Or.inl hw))
            rw [h5, hpar, htop] at hw
            exact h hw.symm
          rcases (ht b α).1 h2 with h5 | h5
          · exact absurd h5 (h4 b)
          · exact mem_lk.2 ⟨h5, h4⟩
      have h2 := (card_le_card h1).trans (card_insert_le _ _)
      have h3 := card_le_card (hsub t ht v)
      have h4 : (ls v).card ≤ (ls b).card := hb v (mem_univ v)
      omega

theorem red_extend {V : Type u} {W : Type v} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {T : SimpleGraph W} {A S : Finset W} {L : Finset V}
    (hW : 2 * Fintype.card W ≤ Fintype.card V) (hAS : A ⊆ S)
    (hL : ∀ x ∈ L, Fintype.card V / 2 ≤ G.degree x + 1)
    (hS : ∀ x, x ∉ S → ∃ p ∈ A, ∀ y, T.Adj x y → y = p) {φ : W → V}
    (h1 : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → G.Adj (φ x) (φ y)) (h3 : ∀ x ∈ A, φ x ∈ L) :
    ∃ f : T.Copy G, ∀ x ∈ A, f x ∈ L := by
  have key : ∀ R : Finset W, ∃ ψ : W → V, (∀ x ∈ S ∪ R, ∀ y ∈ S ∪ R, ψ x = ψ y → x = y) ∧
      (∀ x ∈ S ∪ R, ∀ y ∈ S ∪ R, T.Adj x y → G.Adj (ψ x) (ψ y)) ∧ ∀ x ∈ A, ψ x ∈ L := by
    intro R
    induction R using Finset.induction_on with
    | empty => rw [union_empty]; exact ⟨φ, h1, h2, h3⟩
    | insert x R _ ih =>
      obtain ⟨ψ, k1, k2, k3⟩ := ih
      rw [union_insert]
      by_cases hx : x ∈ S ∪ R
      · rw [insert_eq_of_mem hx]
        exact ⟨ψ, k1, k2, k3⟩
      · have hxS : x ∉ S := fun h => hx (mem_union_left _ h)
        have hAQ : A ⊆ S ∪ R := hAS.trans subset_union_left
        generalize S ∪ R = Q at k1 k2 hx hAQ
        obtain ⟨p, hpA, hp⟩ := hS x hxS
        have hcard : ((Q.image ψ).erase (ψ p)).card < (G.neighborFinset (ψ p)).card := by
          have e1 := hL _ (k3 p hpA)
          have e2 : (Q.image ψ).card ≤ Q.card := card_image_le
          have e3 : Q.card < Fintype.card W := card_lt_univ_of_notMem hx
          have e4 := card_erase_of_mem (mem_image_of_mem ψ (hAQ hpA))
          have e5 : 0 < (Q.image ψ).card := card_pos.2 ⟨_, mem_image_of_mem ψ (hAQ hpA)⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          omega
        obtain ⟨y, hy1, hy2⟩ := exists_mem_notMem_of_card_lt_card hcard
        rw [SimpleGraph.mem_neighborFinset] at hy1
        have hy3 : ∀ z ∈ Q, ψ z ≠ y := by
          intro z hz e
          exact hy2 (mem_erase.2 ⟨hy1.ne', mem_image.2 ⟨z, hz, e⟩⟩)
        have u1 : ∀ z ∈ Q, Function.update ψ x y z = ψ z := by
          intro z hz
          exact Function.update_of_ne (fun e : z = x => hx (by rw [← e]; exact hz)) _ _
        have u2 : Function.update ψ x y x = y := Function.update_self _ _ _
        generalize Function.update ψ x y = ψ' at u1 u2
        refine ⟨ψ', fun a ha c hc e => ?_, fun a ha c hc e => ?_, fun a ha => ?_⟩
        · rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hc with hc' | hc'
          · rw [ha', hc']
          · rw [ha', u2, u1 c hc'] at e
            exact absurd e.symm (hy3 c hc')
          · rw [hc', u2, u1 a ha'] at e
            exact absurd e (hy3 a ha')
          · rw [u1 a ha', u1 c hc'] at e
            exact k1 a ha' c hc' e
        · rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hc with hc' | hc'
          · rw [ha', hc'] at e
            exact absurd e (T.loopless.irrefl x)
          · rw [ha'] at e ⊢
            have e1 := hp c e
            rw [u2, u1 c hc', e1]
            exact hy1.symm
          · rw [hc'] at e ⊢
            have e1 := hp a e.symm
            rw [u2, u1 a ha', e1]
            exact hy1
          · rw [u1 a ha', u1 c hc']
            exact k2 a ha' c hc' e
        · rw [u1 a (hAQ ha)]
          exact k3 a ha
  obtain ⟨ψ, k1, k2, k3⟩ := key univ
  have hu : ∀ x, x ∈ S ∪ univ := fun x => mem_union_right _ (mem_univ x)
  exact ⟨⟨⟨ψ, fun {a c} h => k2 a (hu a) c (hu c) h⟩, fun a c h => k1 a (hu a) c (hu c) h⟩, k3⟩

theorem reduction {V : Type u} {W : Type v} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (T : SimpleGraph W) (A : Finset W) (L : Finset V) (hT : T.IsTree) (hA : IsColourClass T A)
    (hW : 2 * Fintype.card W ≤ Fintype.card V) (hne : A.Nonempty)
    (hL : ∀ x ∈ L, Fintype.card V / 2 ≤ G.degree x + 1)
    (core : ∀ (A' B' : Type v) [Fintype A'] [Fintype B'] (t : PlantedTree A' B'),
      Fintype.card A' = A.card → LeafBalanced t → Embeds t G L) :
    ∃ f : T.Copy G, ∀ x ∈ A, f x ∈ L := by
  obtain ⟨t, hbal, ht⟩ := red_balanced hT hA hne
  obtain ⟨f, g, h⟩ := core {x // x ∈ A} {x // x ∈ red_B T A} t (Fintype.card_coe A) hbal
  obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : W → V, (∀ α : {x // x ∈ A}, φ α.1 = f α) ∧
      ∀ v : {x // x ∈ red_B T A}, φ v.1 = g v := by
    refine ⟨fun x => if hx : x ∈ A then f ⟨x, hx⟩ else
      if hx : x ∈ red_B T A then g ⟨x, hx⟩ else f t.top, fun α => ?_, fun v => ?_⟩
    · exact dite_eq_left α.2
    · exact (dite_eq_right (red_mem.1 v.2).1).trans (dite_eq_left v.2)
  have hadj : ∀ x y, x ∈ A → y ∈ red_B T A → T.Adj x y → G.Adj (φ x) (φ y) := by
    intro x y hx hy hxy
    rw [hφ1 ⟨x, hx⟩, hφ2 ⟨y, hy⟩]
    rcases (ht ⟨y, hy⟩ ⟨x, hx⟩).1 hxy with h1 | h1
    · rw [← h1]
      exact h.par _ (mem_univ _)
    · exact h.up _ (mem_univ _) _ (mem_univ _) h1
  refine red_extend (S := A ∪ red_B T A) (φ := φ) hW subset_union_left hL ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_union, not_or, red_mem] at hx
    obtain ⟨r, hr⟩ := hne
    obtain ⟨p, hp1, -⟩ := red_root hT r
    have h1 := (hp1 x (fun e => hx.1 (by rw [e]; exact hr))).1
    refine ⟨p x, ?_, fun y hy => ?_⟩
    · by_contra h2
      exact hx.1 ((hA _ _ h1).2 h2)
    · by_contra h2
      exact hx.2 ⟨hx.1, y, p x, h2, hy, h1⟩
  · intro x hx y hy e
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · rw [hφ1 ⟨x, hx⟩, hφ1 ⟨y, hy⟩] at e
      exact congrArg Subtype.val (h.injA _ (mem_univ _) _ (mem_univ _) e)
    · rw [hφ1 ⟨x, hx⟩, hφ2 ⟨y, hy⟩] at e
      exact absurd e (h.ne _ (mem_univ _) _ (mem_univ _))
    · rw [hφ2 ⟨x, hx⟩, hφ1 ⟨y, hy⟩] at e
      exact absurd e.symm (h.ne _ (mem_univ _) _ (mem_univ _))
    · rw [hφ2 ⟨x, hx⟩, hφ2 ⟨y, hy⟩] at e
      exact congrArg Subtype.val (h.injB _ (mem_univ _) _ (mem_univ _) e)
  · intro x hx y hy e
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact absurd hy ((hA _ _ e).1 hx)
    · exact hadj x y hx hy e
    · exact (hadj y x hy hx e.symm).symm
    · exact absurd ((hA _ _ e).2 (red_mem.1 hy).1) (red_mem.1 hx).1
  · intro x hx
    rw [hφ1 ⟨x, hx⟩]
    exact h.memL _ (mem_univ _)

end Reduction

def lower_graph (k q : ℕ) : SimpleGraph (Fin 2 × Fin q) where
  Adj x y := x ≠ y ∧
    ((x.1 = y.1 ∧ (x.2.val < k ∨ y.2.val < k)) ∨ (x.2 = y.2 ∧ x.2.val < k))
  symm := ⟨by
    rintro x y ⟨hne, h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨h.1.symm, h.1 ▸ h.2⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem lower_degree {V : Type v} {k q : ℕ} (hk : k < q) (e : V ≃ Fin 2 × Fin q) (x : V)
    [Fintype (((lower_graph k q).comap e).neighborSet x)] :
    q ≤ ((lower_graph k q).comap e).degree x ↔ (e x).2.val < k := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  constructor
  · intro h
    by_contra hx
    have hsub : ((lower_graph k q).comap e).neighborFinset x ⊆
        (Finset.univ.filter (fun j : Fin q => j.val < k)).image
          (fun j => e.symm ((e x).1, j)) := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨-, h | h⟩ := hy
      · refine Finset.mem_image.2 ⟨(e y).2, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.resolve_left hx⟩
        · rw [Equiv.symm_apply_eq, h.1]
      · exact absurd h.2 hx
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Fin.card_filter_val_lt] at h1
    omega
  · intro hx
    have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin q)))
      (t := ((lower_graph k q).comap e).neighborFinset x)
      (fun j => e.symm (if j = (e x).2 then ((e x).1 + 1, j) else ((e x).1, j))) ?_ ?_
    · simpa using h1
    · intro j _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
        Equiv.apply_symm_apply]
      split_ifs with hj
      · refine ⟨fun h => ?_, Or.inr ⟨hj.symm, hx⟩⟩
        have h2 := congrArg (fun z => (Prod.fst z).val) h
        simp only at h2
        omega
      · exact ⟨fun h => hj (congrArg Prod.snd h).symm, Or.inl ⟨rfl, Or.inl hx⟩⟩
    · intro i _ j _ hij
      have h2 := congrArg Prod.snd (e.symm.injective hij)
      split_ifs at h2 <;> exact h2

theorem lower_no_spider {W : Type v} {T : SimpleGraph W} {a k q : ℕ} (hk : k < a)
    (c : W) (α β : Fin a → W) (hcα : ∀ i, α i ≠ c) (hcβ : ∀ i, β i ≠ c)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hαβ : ∀ i j, α i ≠ β j)
    (h1 : ∀ i, T.Adj c (α i)) (h2 : ∀ i, T.Adj (α i) (β i)) :
    ¬ T.IsContained (lower_graph k q) := by
  rintro ⟨f⟩
  have ext : ∀ u w : W, (f u).1 = (f w).1 → (f u).2.val = (f w).2.val → u = w :=
    fun u w h h' => f.injective (Prod.ext h (Fin.ext h'))
  have key : ∀ i, ∃ j : Fin k,
      ((f (α i)).1 = (f c).1 ∧ (f (α i)).2.val = j) ∨
      ((f (β i)).1 = (f c).1 ∧ (f (β i)).2.val = j) ∨
      ((f (α i)).2 = (f c).2 ∧ (f c).2.val = j) := by
    intro i
    obtain ⟨-, h | h⟩ := f.toHom.map_adj (h1 i)
    · by_cases hi : (f (α i)).2.val < k
      · exact ⟨⟨_, hi⟩, Or.inl ⟨h.1.symm, rfl⟩⟩
      · obtain ⟨-, h' | h'⟩ := f.toHom.map_adj (h2 i)
        · exact ⟨⟨_, h'.2.resolve_left hi⟩, Or.inr (Or.inl ⟨h'.1.symm.trans h.1.symm, rfl⟩)⟩
        · exact absurd h'.2 hi
    · exact ⟨⟨_, h.2⟩, Or.inr (Or.inr ⟨h.1.symm, rfl⟩)⟩
  choose g hg using key
  have hinj : Function.Injective g := by
    intro i j hij
    have hi := hg i
    have hj := hg j
    rw [← hij] at hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
    · exact hα (ext _ _ (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm))
    · exact absurd (ext _ _ (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)) (hαβ i j)
    · exact absurd (ext _ _ hi.1 (hi.2.trans hj.2.symm)) (hcα i)
    · exact absurd (ext _ _ (hj.1.trans hi.1.symm) (hj.2.trans hi.2.symm)) (hαβ j i)
    · exact hβ (ext _ _ (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm))
    · exact absurd (ext _ _ hi.1 (hi.2.trans hj.2.symm)) (hcβ i)
    · exact absurd (ext _ _ hj.1 (hj.2.trans hi.2.symm)) (hcα j)
    · exact absurd (ext _ _ hj.1 (hj.2.trans hi.2.symm)) (hcβ j)
    · have e1 : (f (α i)).1 ≠ (f c).1 := fun h => hcα i (ext _ _ h (congrArg Fin.val hi.1))
      have e2 : (f (α j)).1 ≠ (f c).1 := fun h => hcα j (ext _ _ h (congrArg Fin.val hj.1))
      exact hα (ext _ _ (by omega) (congrArg Fin.val (hi.1.trans hj.1.symm)))
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at this
  omega

def lower_par (a n : ℕ) : ℕ :=
  if n ≤ a then 0 else if n ≤ 2 * a then n - a else 1

def lower_tree (a q : ℕ) : SimpleGraph (Fin q) where
  Adj x y := x ≠ y ∧
    ((x.val ≠ 0 ∧ lower_par a x = y) ∨ (y.val ≠ 0 ∧ lower_par a y = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem lower_par_lt {a n : ℕ} (ha : 1 ≤ a) (hn : n ≠ 0) : lower_par a n < n := by
  unfold lower_par
  split_ifs <;> omega

theorem lower_tree_isTree {a q : ℕ} (ha : 1 ≤ a) (hq : 0 < q) : (lower_tree a q).IsTree := by
  classical
  have hc : (lower_tree a q).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have h : ∀ n (hn : n < q), (lower_tree a q).Reachable ⟨0, hq⟩ ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases h0 : n = 0
        · subst h0
          rfl
        · have hlt := lower_par_lt ha h0
          refine (ih _ hlt (hlt.trans hn)).trans (SimpleGraph.Adj.reachable ?_)
          exact ⟨fun h => hlt.ne (congrArg Fin.val h), Or.inr ⟨h0, rfl⟩⟩
    exact ⟨⟨0, hq⟩, fun w => h w.val w.isLt⟩
  refine SimpleGraph.isTree_iff_connected_and_card.2
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hp : ∀ x : Fin q, lower_par a x < q := by
    intro x
    by_cases h0 : x.val = 0
    · simpa [h0, lower_par] using hq
    · exact (lower_par_lt ha h0).trans x.isLt
  have hsub : (lower_tree a q).edgeSet ⊆
      (((Finset.univ.erase (⟨0, hq⟩ : Fin q)).image
        (fun x => s(x, (⟨lower_par a x, hp x⟩ : Fin q))) : Finset (Sym2 (Fin q))) :
          Set (Sym2 (Fin q))) := by
    intro z
    induction z using Sym2.ind with
    | _ x y =>
      rintro ⟨-, h | h⟩
      · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, ?_, ?_⟩)
        · exact Finset.mem_erase.2 ⟨fun h' => h.1 (congrArg Fin.val h'), Finset.mem_univ _⟩
        · rw [show (⟨lower_par a x, hp x⟩ : Fin q) = y from Fin.ext h.2]
      · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, ?_, ?_⟩)
        · exact Finset.mem_erase.2 ⟨fun h' => h.1 (congrArg Fin.val h'), Finset.mem_univ _⟩
        · rw [show (⟨lower_par a y, hp y⟩ : Fin q) = x from Fin.ext h.2, Sym2.eq_swap]
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := h1.trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

open scoped Classical in
theorem lower_example (a q : ℕ) (ha : 2 ≤ a) (hq : 2 * a + 1 ≤ q) :
    ∃ (G : SimpleGraph (Fin (2 * q))) (T : SimpleGraph (Fin q)) (A : Finset (Fin q)),
      T.IsTree ∧ IsColourClass T A ∧ A.card = a ∧
      (Finset.univ.filter (fun x => q ≤ G.degree x)).card = 2 * a - 2 ∧
      ¬ T.IsContained G := by
  refine ⟨(lower_graph (a - 1) q).comap finProdFinEquiv.symm, lower_tree a q,
    Finset.Icc ⟨1, by omega⟩ ⟨a, by omega⟩, lower_tree_isTree (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨-, h⟩
    simp only [Finset.mem_Icc, Fin.le_def]
    unfold lower_par at h
    split_ifs at h <;> omega
  · simp
  · trans (((Finset.univ : Finset (Fin 2)) ×ˢ
      Finset.univ.filter (fun j : Fin q => j.val < a - 1)).map finProdFinEquiv.toEmbedding).card
    · congr 1
      ext x
      rw [Finset.mem_filter, lower_degree (by omega), Finset.mem_map_equiv, Finset.mem_product]
      simp
    · rw [Finset.card_map, Finset.card_product, Fin.card_filter_val_lt, Finset.card_univ,
        Fintype.card_fin]
      omega
  · intro h
    refine lower_no_spider (T := lower_tree a q) (a := a) (k := a - 1) (q := q) (by omega)
      ⟨0, by omega⟩ (fun i => ⟨i.val + 1, by omega⟩) (fun i => ⟨a + i.val + 1, by omega⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (h.trans ⟨(SimpleGraph.Iso.comap finProdFinEquiv.symm (lower_graph (a - 1) q)).toCopy⟩)
    · intro i h'
      simp at h'
    · intro i h'
      simp at h'
    · intro i j h'
      simp only [Fin.mk.injEq] at h'
      omega
    · intro i j h'
      simp only [Fin.mk.injEq] at h'
      omega
    · intro i j h'
      simp only [Fin.mk.injEq] at h'
      omega
    · intro i
      refine ⟨fun h' => ?_, Or.inr ⟨?_, ?_⟩⟩
      · simp at h'
      · simp
      · simp only [lower_par]
        split_ifs <;> omega
    · intro i
      refine ⟨fun h' => ?_, Or.inr ⟨?_, ?_⟩⟩
      · simp only [Fin.mk.injEq] at h'
        omega
      · simp
      · simp only [lower_par]
        split_ifs <;> omega

open scoped Classical in
theorem card_nb_univ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V) :
    (nb G Finset.univ x).card = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [mem_nb]

theorem empty_side {V : Type u} {W : Type v} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (T : SimpleGraph W) (L : Finset V) (hT : T.IsTree) (hA : IsColourClass T ∅)
    (hW : 2 * Fintype.card W ≤ Fintype.card V) :
    ∃ f : T.Copy G, ∀ x ∈ (∅ : Finset W), f x ∈ L := by
  have hno : ∀ x y, ¬ T.Adj x y := by
    intro x y h
    have := hA x y h
    simp at this
  have hsub : ∀ x y : W, x = y := by
    intro x y
    obtain ⟨p⟩ := hT.1.preconnected x y
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hno _ _)
  have hne : Nonempty W := hT.1.nonempty
  have hV : 0 < Fintype.card V := by
    have := Fintype.card_pos (α := W)
    omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.1 hV
  exact ⟨⟨⟨fun _ => v0, fun h => absurd h (hno _ _)⟩, fun x y _ => hsub x y⟩, by simp⟩

open scoped Classical in
theorem exact_number_of_large_vertices :
    (∃ C : ℕ, ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W]
      (G : SimpleGraph V) (T : SimpleGraph W) (A : Finset W) (L : Finset V),
      T.IsTree → IsColourClass T A →
      2 * Fintype.card W ≤ Fintype.card V →
      C * A.card ≤ Fintype.card V →
      2 * A.card ≤ L.card + 1 →
      (∀ x ∈ L, Fintype.card V / 2 ≤ G.degree x + 1) →
      ∃ f : T.Copy G, ∀ x ∈ A, f x ∈ L) ∧
    (∀ a q : ℕ, 2 ≤ a → 2 * a + 1 ≤ q →
      ∃ (G : SimpleGraph (Fin (2 * q))) (T : SimpleGraph (Fin q)) (A : Finset (Fin q)),
        T.IsTree ∧ IsColourClass T A ∧ A.card = a ∧
        (Finset.univ.filter (fun x => q ≤ G.degree x)).card = 2 * a - 2 ∧
        ¬ T.IsContained G) := by
  refine ⟨⟨2 ^ 152, ?_⟩, lower_example⟩
  intro V W _ _ G T A L hT hA hW hC hL hdeg
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0] at hA ⊢
    exact empty_side G T L hT hA hW
  · have hpos := hne.card_pos
    obtain ⟨L', hL', hc⟩ := Finset.exists_subset_card_eq
      (by clear hC; omega : 2 * A.card - 1 ≤ L.card)
    obtain ⟨f, hf⟩ := reduction G T A L' hT hA hW hne (fun x hx => hdeg x (hL' hx))
      (fun A' B' _ _ t hcard hbal => core hbal (by rw [hcard]; clear hC; omega)
        (by rw [hcard]; exact hC) (fun x hx => by
          rw [card_nb_univ]
          exact hdeg x (hL' hx)))
    exact ⟨f, fun x hx => hL' (hf x hx)⟩

end Erdos580.SmallColourClass
