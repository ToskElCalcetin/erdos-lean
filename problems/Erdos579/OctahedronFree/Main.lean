import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators

open Finset SimpleGraph Filter
open scoped Classical

namespace Erdos579.OctahedronFree

section

abbrev octahedron : SimpleGraph (Σ _ : Fin 3, Fin 2) :=
  completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

abbrev Cube (h : ℕ) : Type := Fin h → Bool

noncomputable def agree {h : ℕ} (x y : Cube h) : ℕ := #{j | x j = y j}

def Cap {h : ℕ} (x c : Cube h) : Prop := √(h : ℝ) < 2 * (2 * (agree x c : ℝ) - h)

def Near (ε : ℝ) {h : ℕ} (c d : Cube h) : Prop := ε * (agree c d : ℝ) ^ 2 ≤ h

noncomputable def zeros {V : Type} [Fintype V] (y : V → Fin 4) : Finset V := {v | y v = 0}

noncomputable def mask {V : Type} [Fintype V] {h : ℕ} (c : V → Cube h) (w : Cube h × (V → Fin 4)) : Finset V :=
  {v | w.2 v = 0 ∧ Cap w.1 (c v)}

def Compat {V : Type} (Γ : SimpleGraph V) (I J : Finset V) : Prop :=
  ∀ i ∈ I ∩ J, ∀ j ∈ I ∩ J, i ≠ j → ∀ l ∈ I ∪ J, ¬ (Γ.Adj l i ∧ Γ.Adj l j)

def NoTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c

def NoSquare {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b u v, a ≠ b → u ≠ v → G.Adj a u → G.Adj a v → G.Adj b u → ¬ G.Adj b v

noncomputable def mean {V : Type} (q : ℝ) (U : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ J ∈ U.powerset, q ^ #J * (1 - q) ^ (#U - #J) * f J

noncomputable def ind {V : Type} (F : Finset V → Prop) (J : Finset V) : ℝ := if F J then 1 else 0

noncomputable def infl {V : Type} [Fintype V] (q : ℝ) (v : V) (F : Finset V → Prop) : ℝ :=
  mean q univ (fun J => ind F (insert v J) - ind F (J.erase v))

def Sparse : Prop :=
  ∀ (P : Type) [Fintype P] [Nonempty P] (rel : P → P → Prop) (η : ℝ), 0 < η →
    (∀ a b, rel a b → rel b a) →
    (∀ S : Finset P, η * Fintype.card P ≤ (#S : ℝ) → ∃ a ∈ S, ∃ b ∈ S, rel a b) →
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ G : SimpleGraph (P × Fin t),
        (∀ u v, G.Adj u v → rel u.1 v.1) ∧ NoTriangle G ∧ NoSquare G ∧
          ∀ S : Finset (P × Fin t), G.IsIndepSet S → (#S : ℝ) ≤ 4 * η * Fintype.card P * t

def CubeNear : Prop :=
  ∀ (h : ℕ) (ε : ℝ), 0 < ε → ∀ S : Finset (Cube h), ε * 2 ^ h ≤ (#S : ℝ) →
    ∃ c ∈ S, ∃ d ∈ S, Near ε c d

def CubeCap : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ c : Cube h, 3 / 32 * 2 ^ h ≤ (#{x : Cube h | Cap x c} : ℝ)

def CubeEdge : Prop :=
  ∀ (h : ℕ) (ε : ℝ), 0 < ε → ∀ c d : Cube h, Near ε c d →
    (#{x : Cube h | Cap x c ∧ Cap x d} : ℝ) ≤ Real.exp (-(√(ε * h) / 8)) * 2 ^ h

def TwoInfl : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ (V : Type) [Fintype V] (f g : Finset V → Prop) (q : ℝ), Monotone f → Monotone g →
      1 / 4 ≤ q → q ≤ 3 / 4 → ∑ v, infl q v f + ∑ v, infl q v g ≤ 4 →
      ε ≤ mean q univ (fun J => ind f J * ind g J) - mean q univ (ind f) * mean q univ (ind g) →
        ∃ v, τ ≤ infl q v f ∧ τ ≤ infl q v g

def Pair : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (V : Type) [Fintype V] (f g : Finset V → Prop), Monotone f → Monotone g →
      ε ≤ mean (1 / 4) univ (ind f) → ε ≤ mean (1 / 4) univ (ind g) →
      (∀ I J, f I → g J → ¬ Disjoint I J) →
        ∃ v, (∃ j ≤ R, τ ≤ infl (1 / 4 + j / (2 * R)) v f) ∧
          ∃ j ≤ R, τ ≤ infl (1 / 4 + j / (2 * R)) v g

def Kernel : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ s : ℕ, 1 ≤ s →
    ∀ (V : Type) [Fintype V] (A : Fin (C * s ^ C) → Finset V → Prop),
      (∀ a, ε * 4 ^ Fintype.card V ≤ (#{y : V → Fin 4 | A a (zeros y)} : ℝ)) →
        ∃ T : Finset (Fin (C * s ^ C)), #T = s ∧ ∃ K : Finset V, #K ≤ C ∧
          ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ I J, A a I ∧ A b J ∧ I ∩ J ⊆ K

def Profiles : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 1 ≤ h ∧
    ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (c : V → Cube h), NoSquare Γ →
      (∀ u v, Γ.Adj u v → Near ε (c u) (c v)) →
      ∀ S : Finset (Cube h × (V → Fin 4)),
        ε * Fintype.card (Cube h × (V → Fin 4)) ≤ (#S : ℝ) →
          ∃ w ∈ S, ∃ z ∈ S, Compat Γ (mask c w) (mask c z)

end

section

theorem mean_empty {V : Type} (q : ℝ) (f : Finset V → ℝ) : mean q ∅ f = f ∅ := by
  simp [mean]

theorem mean_insert {V : Type} (q : ℝ) {U : Finset V} {v : V} (hv : v ∉ U) (f : Finset V → ℝ) :
    mean q (insert v U) f =
      q * mean q U (fun J => f (insert v J)) + (1 - q) * mean q U f := by
  unfold mean
  rw [sum_powerset_insert hv, add_comm, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun J hJ => ?_
    have h1 : v ∉ J := fun h => hv (mem_powerset.1 hJ h)
    rw [card_insert_of_notMem hv, card_insert_of_notMem h1, Nat.add_sub_add_right]
    ring
  · refine sum_congr rfl fun J hJ => ?_
    have h1 := card_le_card (mem_powerset.1 hJ)
    rw [card_insert_of_notMem hv, Nat.sub_add_comm h1]
    ring

theorem mean_add {V : Type} (q : ℝ) (U : Finset V) (f g : Finset V → ℝ) :
    mean q U (fun J => f J + g J) = mean q U f + mean q U g := by
  simp only [mean, ← sum_add_distrib, mul_add]

theorem mean_sub {V : Type} (q : ℝ) (U : Finset V) (f g : Finset V → ℝ) :
    mean q U (fun J => f J - g J) = mean q U f - mean q U g := by
  simp only [mean, ← sum_sub_distrib, mul_sub]

theorem mean_smul {V : Type} (q a : ℝ) (U : Finset V) (f : Finset V → ℝ) :
    mean q U (fun J => a * f J) = a * mean q U f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mean_const {V : Type} (q a : ℝ) (U : Finset V) : mean q U (fun _ => a) = a := by
  induction U using Finset.induction_on with
  | empty => exact mean_empty q _
  | insert v U hv ih => rw [mean_insert q hv, ih]; ring

theorem mean_mono {V : Type} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {U : Finset V} {f g : Finset V → ℝ}
    (h : ∀ J ⊆ U, f J ≤ g J) : mean q U f ≤ mean q U g :=
  sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (h J (mem_powerset.1 hJ))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))

theorem mean_congr {V : Type} (q : ℝ) {U : Finset V} {f g : Finset V → ℝ}
    (h : ∀ J ⊆ U, f J = g J) : mean q U f = mean q U g :=
  sum_congr rfl fun J hJ => by rw [h J (mem_powerset.1 hJ)]

end

section

theorem ra_fix {X : Type} [Fintype X] {K r : ℕ} (e : Fin r → X) (j : Fin r → Fin K)
    (hj : Function.Injective j) :
    #{φ : Fin K → X | ∀ i, φ (j i) = e i} * Fintype.card X ^ r ≤ Fintype.card X ^ K := by
  have h1 : Fintype.card X ^ r = #(univ : Finset (Fin r → X)) := by simp
  have h2 : Fintype.card X ^ K = #(univ : Finset (Fin K → X)) := by simp
  rw [h1, h2, ← card_product]
  refine card_le_card_of_injOn (fun p => Function.extend j p.2 p.1) (fun _ _ => mem_univ _) ?_
  rintro ⟨f, x⟩ hf ⟨g, y⟩ hg h
  have hf := (mem_filter.1 (mem_product.1 hf).1).2
  have hg := (mem_filter.1 (mem_product.1 hg).1).2
  have h3 : ∀ k, Function.extend j x f k = Function.extend j y g k := congrFun h
  have h4 : x = y := funext fun i => by simpa [hj.extend_apply] using h3 (j i)
  have h5 : f = g := funext fun k => by
    by_cases hk : ∃ i, j i = k
    · obtain ⟨i, rfl⟩ := hk
      exact (hf i).trans (hg i).symm
    · simpa [Function.extend_apply' _ _ _ hk] using h3 k
  rw [h4, h5]

theorem ra_hit {X : Type} [Fintype X] {K r : ℕ} (e : Fin r → X) (he : Function.Injective e) :
    #{φ : Fin K → X | ∀ i, ∃ j, φ j = e i} * Fintype.card X ^ r ≤
      K ^ r * Fintype.card X ^ K := by
  have h1 : ({φ : Fin K → X | ∀ i, ∃ j, φ j = e i} : Finset (Fin K → X)) ⊆
      ({j : Fin r → Fin K | Function.Injective j} : Finset (Fin r → Fin K)).biUnion
        fun j => {φ : Fin K → X | ∀ i, φ (j i) = e i} := by
    intro φ h
    choose j hj using (mem_filter.1 h).2
    exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, fun a b hab => he (by
      rw [← hj a, ← hj b, hab])⟩, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ fun j hj => ra_fix e j (mem_filter.1 hj).2).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
  simp

noncomputable def ra_bad {X Y : Type} [Fintype Y] {K r : ℕ} (e : Y → Fin r → X)
    (φ : Fin K → X) : Finset Y :=
  {y | Function.Injective (e y) ∧ ∀ i, ∃ j, φ j = e y i}

theorem ra_mem {X Y : Type} [Fintype Y] {K r : ℕ} {e : Y → Fin r → X} {φ : Fin K → X} {y : Y}
    (h1 : Function.Injective (e y)) (h2 : ∀ i, ∃ j, φ j = e y i) : y ∈ ra_bad e φ :=
  mem_filter.2 ⟨mem_univ _, h1, h2⟩

theorem ra_many {X Y : Type} [Fintype X] [Fintype Y] {K r : ℕ} (e : Y → Fin r → X) :
    (∑ φ : Fin K → X, #(ra_bad e φ)) * Fintype.card X ^ r ≤
      Fintype.card Y * (K ^ r * Fintype.card X ^ K) := by
  have h1 : ∑ φ : Fin K → X, #(ra_bad e φ) =
      ∑ y : Y, #{φ : Fin K → X | Function.Injective (e y) ∧ ∀ i, ∃ j, φ j = e y i} := by
    simp only [ra_bad, card_filter]
    exact sum_comm
  rw [h1, sum_mul]
  refine (sum_le_card_nsmul _ _ _ fun y _ => ?_).trans (le_of_eq (by rw [card_univ, smul_eq_mul]))
  by_cases he : Function.Injective (e y)
  · simpa only [he, true_and] using ra_hit (e y) he
  · simp [he]

theorem ra_miss {X : Type} [Fintype X] {K : ℕ} (B : Finset X) (β : ℝ)
    (hB : β * Fintype.card X ≤ (#B : ℝ)) (T : Finset (Fin K → X))
    (hT : ∀ φ ∈ T, ∀ j, φ j ∉ B) :
    (#T : ℝ) ≤ Real.exp (-β) ^ K * (Fintype.card X : ℝ) ^ K := by
  have h1 : T ⊆ Fintype.piFinset fun _ => Bᶜ := fun φ h =>
    Fintype.mem_piFinset.2 fun j => mem_compl.2 (hT φ h j)
  have h2 : (#Bᶜ : ℝ) = Fintype.card X - #B := by
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
  refine (Nat.cast_le.2 (card_le_card h1)).trans ?_
  rw [Fintype.card_piFinset_const, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have h3 := Real.one_sub_le_exp_neg β
  have h4 : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  rw [h2]
  nlinarith

theorem ra_fib {W : Type} (T : Finset (W × W)) :
    #T ≤ 2 * #(T.image fun p => s(p.1, p.2)) := by
  refine card_le_mul_card_image _ _ fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    refine (card_le_card (t := {(x, y), (y, x)}) fun p hp => ?_).trans card_le_two
    have h := (mem_filter.1 hp).2
    rw [Sym2.eq_iff] at h
    rw [mem_insert, mem_singleton]
    exact h.imp (fun h => Prod.ext h.1 h.2) fun h => Prod.ext h.1 h.2

theorem ra_pairs {W : Type} (A B : Finset W) (m : ℝ) (hm : 2 ≤ m) (hA : m ≤ #A) (hB : m ≤ #B)
    (T : Finset (Sym2 W)) (hT : ∀ u ∈ A, ∀ v ∈ B, u ≠ v → s(u, v) ∈ T) :
    m ^ 2 / 4 ≤ (#T : ℝ) := by
  have h1 : #((A ×ˢ B).filter fun p => p.1 = p.2) ≤ #A := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
    · exact (mem_product.1 (mem_filter.1 hp).1).1
    · have hp := (mem_filter.1 hp).2
      have hq := (mem_filter.1 hq).2
      exact Prod.ext h (hp.symm.trans (h.trans hq))
  have h2 := card_filter_add_card_filter_not (s := A ×ˢ B) fun p => p.1 = p.2
  rw [card_product] at h2
  have h3 := ra_fib ((A ×ˢ B).filter fun p => p.1 ≠ p.2)
  have h5 : #(((A ×ˢ B).filter fun p => p.1 ≠ p.2).image fun p => s(p.1, p.2)) ≤ #T := by
    refine card_le_card fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨hp, hne⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact hT _ h1 _ h2 hne
  have h4 : (#A : ℝ) * #B ≤ #A + 2 * #T := by
    exact_mod_cast (show #A * #B ≤ #A + 2 * #T by
      rw [← h2]
      exact add_le_add h1 (h3.trans (Nat.mul_le_mul_left 2 h5)))
  nlinarith [mul_le_mul hA (sub_le_sub_right hB 1) (by linarith) (by linarith)]

theorem ra_card {W : Type} [Fintype W] :
    (Fintype.card (Sym2 W) : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 ∧
      (Fintype.card W : ℝ) ^ 2 ≤ 2 * Fintype.card (Sym2 W) := by
  constructor
  · have h := Fintype.card_le_of_surjective (fun p : W × W => s(p.1, p.2)) fun e => by
      induction e using Sym2.ind with
      | _ x y => exact ⟨(x, y), rfl⟩
    rw [Fintype.card_prod] at h
    rw [sq]
    exact_mod_cast h
  · have h := (ra_fib (univ : Finset (W × W))).trans (Nat.mul_le_mul_left 2 (card_le_univ _))
    rw [card_univ, Fintype.card_prod] at h
    rw [sq]
    exact_mod_cast h

def ra_tri {W : Type} (y : W × W × W) : Fin 3 → Sym2 W :=
  ![s(y.1, y.2.1), s(y.2.1, y.2.2), s(y.1, y.2.2)]

def ra_cua {W : Type} (y : W × W × W × W) : Fin 4 → Sym2 W :=
  ![s(y.1, y.2.2.1), s(y.1, y.2.2.2), s(y.2.1, y.2.2.1), s(y.2.1, y.2.2.2)]

theorem ra_tri_inj {W : Type} {a b c : W} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    Function.Injective (ra_tri (a, b, c)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h (by simp [ra_tri, h1, h1.symm, h2, h2.symm, h3, h3.symm])

theorem ra_cua_inj {W : Type} {a b u v : W} (h1 : a ≠ b) (h2 : u ≠ v) (h3 : a ≠ u) (h4 : a ≠ v)
    (h5 : b ≠ u) (h6 : b ≠ v) : Function.Injective (ra_cua (a, b, u, v)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [ra_cua]

theorem ra_mean {W Y : Type} [Fintype W] [Nonempty W] [Fintype Y] {k r : ℕ}
    (e : Y → Fin r → Sym2 W) (hY : Fintype.card Y = Fintype.card W ^ r) :
    ∑ φ : Fin (k * Fintype.card W) → Sym2 W, (#(ra_bad e φ) : ℝ) ≤
      (2 * k) ^ r * (Fintype.card (Sym2 W) : ℝ) ^ (k * Fintype.card W) := by
  have h1 : (∑ φ : Fin (k * Fintype.card W) → Sym2 W, #(ra_bad e φ)) * Fintype.card (Sym2 W) ^ r ≤
      Fintype.card Y * ((k * Fintype.card W) ^ r *
        Fintype.card (Sym2 W) ^ (k * Fintype.card W)) := ra_many e
  have h2 : (∑ φ : Fin (k * Fintype.card W) → Sym2 W, (#(ra_bad e φ) : ℝ)) *
      (Fintype.card (Sym2 W) : ℝ) ^ r ≤ (Fintype.card W : ℝ) ^ r *
        ((k * Fintype.card W : ℝ) ^ r *
          (Fintype.card (Sym2 W) : ℝ) ^ (k * Fintype.card W)) := by
    rw [hY] at h1
    exact_mod_cast h1
  have h3 := (ra_card (W := W)).2
  have h4 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have h5 : (0 : ℝ) < Fintype.card (Sym2 W) := by nlinarith
  refine le_of_mul_le_mul_right (h2.trans ?_) (pow_pos h5 r)
  calc _ = ((k : ℝ) ^ r * (Fintype.card (Sym2 W) : ℝ) ^ (k * Fintype.card W)) *
        ((Fintype.card W : ℝ) ^ 2) ^ r := by ring
    _ ≤ ((k : ℝ) ^ r * (Fintype.card (Sym2 W) : ℝ) ^ (k * Fintype.card W)) *
        (2 * Fintype.card (Sym2 W)) ^ r := by
      gcongr
    _ = _ := by ring

theorem ra_pick {W : Type} [Fintype W] [Nonempty W] (R : W → W → Prop) (β s d : ℝ) (k : ℕ)
    (hk : 2 ≤ β * k) (hd : 2 * ((2 * k) ^ 3 + (2 * k) ^ 4) < d)
    (hB : ∀ S : Finset W, s ≤ (#S : ℝ) → ∀ T : Finset (Sym2 W),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → s(u, v) ∈ T) →
        β * Fintype.card (Sym2 W) ≤ (#T : ℝ)) :
    ∃ φ : Fin (k * Fintype.card W) → Sym2 W,
      (∀ S : Finset W, s ≤ (#S : ℝ) → ∃ j, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ R u v ∧ s(u, v) = φ j) ∧
      (#(ra_bad ra_tri φ) : ℝ) + #(ra_bad ra_cua φ) ≤ d := by
  set K := k * Fintype.card W with hK
  set M : ℝ := (Fintype.card (Sym2 W) : ℝ) with hM
  let E : Finset W → Finset (Sym2 W) := fun S =>
    {e : Sym2 W | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ R u v ∧ s(u, v) = e}
  let A : (Fin K → Sym2 W) → Finset (Finset W) := fun φ => {S | s ≤ (#S : ℝ) ∧ ∀ j, φ j ∉ E S}
  have n1 : 1 ≤ Fintype.card W := Fintype.card_pos
  have d0 : 0 < d := lt_of_le_of_lt (by positivity) hd
  have m0 : 0 < M := by
    have h3 := (ra_card (W := W)).2
    have h4 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    nlinarith
  have a1 : ∑ φ, (#(A φ) : ℝ) ≤ 1 / 2 * M ^ K := by
    have h1 : ∑ φ, #(A φ) =
        ∑ S : Finset W, #{φ : Fin K → Sym2 W | s ≤ (#S : ℝ) ∧ ∀ j, φ j ∉ E S} := by
      simp only [A, card_filter]
      exact sum_comm
    have h2 : ∀ S : Finset W, (#{φ : Fin K → Sym2 W | s ≤ (#S : ℝ) ∧ ∀ j, φ j ∉ E S} : ℝ) ≤
        Real.exp (-β) ^ K * M ^ K := fun S => by
      by_cases hS : s ≤ (#S : ℝ)
      · exact ra_miss (E S) β (hB S hS (E S) fun u hu v hv hne hr =>
          mem_filter.2 ⟨mem_univ _, u, hu, v, hv, hne, hr, rfl⟩) _ fun φ h => (mem_filter.1 h).2.2
      · simp only [hS, false_and, filter_false, card_empty, Nat.cast_zero]
        positivity
    have h3 : Real.exp (-β) ^ k ≤ 1 / 4 := by
      rw [← Real.exp_nat_mul]
      have h4 : Real.exp (k * -β) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      have h5 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
      have h6 : (4 : ℝ) ≤ Real.exp 2 := by
        have h7 := Real.add_one_le_exp (1 : ℝ)
        have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      nlinarith [Real.exp_pos (-2)]
    rw [← Nat.cast_sum, h1, Nat.cast_sum]
    refine (sum_le_sum fun S _ => h2 S).trans ?_
    rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hK, pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    have h9 : (2 : ℝ) * Real.exp (-β) ^ k ≤ 1 / 2 := by linarith
    calc _ ≤ (1 / 2 : ℝ) ^ Fintype.card W := pow_le_pow_left₀ (by positivity) h9 _
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) n1
      _ = _ := pow_one _
  have a2 := ra_mean (W := W) (k := k) ra_tri (by simp only [Fintype.card_prod]; ring)
  have a3 := ra_mean (W := W) (k := k) ra_cua (by simp only [Fintype.card_prod]; ring)
  have a4 : ∑ φ : Fin K → Sym2 W,
      (d * #(A φ) + (#(ra_bad ra_tri φ) + #(ra_bad ra_cua φ) : ℝ)) <
        ∑ φ : Fin K → Sym2 W, d := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have h1 : 0 < M ^ K := pow_pos m0 _
    have h2 := mul_le_mul_of_nonneg_left a1 d0.le
    have h3 := mul_lt_mul_of_pos_right hd h1
    have h4 := add_le_add a2 a3
    rw [← hM, ← hK] at h4
    rw [← hM]
    linarith
  obtain ⟨φ, _, h⟩ := exists_lt_of_sum_lt a4
  have h0 : (0 : ℝ) ≤ #(ra_bad ra_tri φ) + #(ra_bad ra_cua φ) := by positivity
  have h1 : (0 : ℝ) ≤ d * #(A φ) := by positivity
  refine ⟨φ, fun S hS => ?_, by linarith⟩
  by_contra hc
  have h2 : S ∈ A φ := mem_filter.2 ⟨mem_univ _, hS, fun j hj =>
    hc ⟨j, (mem_filter.1 hj).2⟩⟩
  have h3 : (1 : ℝ) ≤ #(A φ) := by exact_mod_cast card_pos.2 ⟨S, h2⟩
  nlinarith

theorem ra_graph {W : Type} [Fintype W] [Nonempty W] (R : W → W → Prop)
    (hR : ∀ u v, R u v → R v u) (β s d : ℝ) (k : ℕ)
    (hk : 2 ≤ β * k) (hd : 2 * ((2 * k) ^ 3 + (2 * k) ^ 4) < d)
    (hB : ∀ S : Finset W, s ≤ (#S : ℝ) → ∀ T : Finset (Sym2 W),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → s(u, v) ∈ T) →
        β * Fintype.card (Sym2 W) ≤ (#T : ℝ)) :
    ∃ G : SimpleGraph W, (∀ u v, G.Adj u v → R u v) ∧ NoTriangle G ∧ NoSquare G ∧
      ∀ S : Finset W, G.IsIndepSet S → (#S : ℝ) ≤ s + d := by
  obtain ⟨φ, h1, h2⟩ := ra_pick R β s d k hk hd hB
  let D : Finset W := (ra_bad ra_tri φ).image Prod.fst ∪ (ra_bad ra_cua φ).image Prod.fst
  let G : SimpleGraph W :=
    { Adj := fun u v => u ≠ v ∧ R u v ∧ (∃ j, φ j = s(u, v)) ∧ u ∉ D ∧ v ∉ D
      symm := ⟨fun u v h => ⟨h.1.symm, hR _ _ h.2.1, by rw [Sym2.eq_swap]; exact h.2.2.1,
        h.2.2.2.2, h.2.2.2.1⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have hD : (#D : ℝ) ≤ d := by
    refine le_trans ?_ h2
    exact_mod_cast (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  refine ⟨G, fun u v h => h.2.1, ?_, ?_, ?_⟩
  · intro a b c q1 q2 q3
    refine q1.2.2.2.1 (mem_union_left _ (mem_image.2 ⟨(a, b, c),
      ra_mem (ra_tri_inj q1.1 q2.1 q3.1) fun i => ?_, rfl⟩))
    fin_cases i
    · exact q1.2.2.1
    · exact q2.2.2.1
    · exact q3.2.2.1
  · intro a b u v hab huv q1 q2 q3 q4
    refine q1.2.2.2.1 (mem_union_right _ (mem_image.2 ⟨(a, b, u, v),
      ra_mem (ra_cua_inj hab huv q1.1 q2.1 q3.1 q4.1) fun i => ?_, rfl⟩))
    fin_cases i
    · exact q1.2.2.1
    · exact q2.2.2.1
    · exact q3.2.2.1
    · exact q4.2.2.1
  · intro S hS
    have h3 : (#(S \ D) : ℝ) ≤ s := by
      by_contra hc
      obtain ⟨j, u, hu, v, hv, huv, hr, he⟩ := h1 (S \ D) (not_le.1 hc).le
      have hu := mem_sdiff.1 hu
      have hv := mem_sdiff.1 hv
      exact hS hu.1 hv.1 huv ⟨huv, hr, ⟨j, he.symm⟩, hu.2, hv.2⟩
    have h4 : (#S : ℝ) ≤ #(S \ D) + #D := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith

theorem ra_dense {P : Type} [Fintype P] [Nonempty P] (rel : P → P → Prop) (η : ℝ) (hη : 0 < η)
    (H : ∀ S : Finset P, η * Fintype.card P ≤ (#S : ℝ) → ∃ a ∈ S, ∃ b ∈ S, rel a b) (t : ℕ)
    (ht : 2 ≤ η * t) (S : Finset (P × Fin t))
    (hS : 3 * η * Fintype.card P * t ≤ (#S : ℝ)) (T : Finset (Sym2 (P × Fin t)))
    (hT : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → rel u.1 v.1 → s(u, v) ∈ T) :
    (η * t) ^ 2 / 4 ≤ (#T : ℝ) := by
  have t0 : (0 : ℝ) < t := by
    by_contra h
    nlinarith
  let F : P → Finset (P × Fin t) := fun a => {x ∈ S | x.1 = a}
  let Q : Finset P := {a | η * t ≤ (#(F a) : ℝ)}
  have f1 : ∀ a, (#(F a) : ℝ) ≤ t := fun a => by
    have h := card_le_card_of_injOn (s := F a) (t := (univ : Finset (Fin t))) Prod.snd
      (fun _ _ => mem_univ _) fun p hp q hq h =>
        Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have f2 : (#S : ℝ) = ∑ a, (#(F a) : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _
  have f3 : (#S : ℝ) ≤ #Q * t + Fintype.card P * (η * t) := by
    rw [f2]
    have h : ∀ a, (#(F a) : ℝ) ≤ (if a ∈ Q then (t : ℝ) else 0) + η * t := fun a => by
      by_cases ha : a ∈ Q
      · rw [ite_eq_left ha]
        linarith [f1 a]
      · rw [ite_eq_right ha]
        have : ¬ η * t ≤ (#(F a) : ℝ) := fun h => ha (mem_filter.2 ⟨mem_univ _, h⟩)
        linarith
    refine (sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, nsmul_eq_mul,
      nsmul_eq_mul]
  have p0 : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have f4 : η * Fintype.card P ≤ (#Q : ℝ) := by
    refine le_of_mul_le_mul_right ?_ t0
    have : 0 < η * Fintype.card P * t := by positivity
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := H Q f4
  refine ra_pairs (F a) (F b) (η * t) ht (mem_filter.1 ha).2 (mem_filter.1 hb).2 T
    fun u hu v hv hne => ?_
  obtain ⟨h1, e1⟩ := mem_filter.1 hu
  obtain ⟨h2, e2⟩ := mem_filter.1 hv
  exact hT u h1 v h2 hne (by rw [e1, e2]; exact hab)

theorem ra_final {P : Type} [Fintype P] [Nonempty P] (rel : P → P → Prop) (η : ℝ) (hη : 0 < η)
    (hs : ∀ a b, rel a b → rel b a)
    (H : ∀ S : Finset P, η * Fintype.card P ≤ (#S : ℝ) → ∃ a ∈ S, ∃ b ∈ S, rel a b) (β : ℝ)
    (hβ : β * (Fintype.card P : ℝ) ^ 2 = η ^ 2 / 4) (β0 : 0 < β) (k : ℕ) (hk : 2 ≤ β * k) (t : ℕ)
    (ht : 2 * ((2 * (k : ℝ)) ^ 3 + (2 * k) ^ 4) + 2 ≤ η * t) :
    ∃ G : SimpleGraph (P × Fin t),
        (∀ u v, G.Adj u v → rel u.1 v.1) ∧ NoTriangle G ∧ NoSquare G ∧
          ∀ S : Finset (P × Fin t), G.IsIndepSet S →
            (#S : ℝ) ≤ 3 * η * Fintype.card P * t + η * Fintype.card P * t := by
  have p1 : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) ≤ 2 * ((2 * (k : ℝ)) ^ 3 + (2 * k) ^ 4) := by positivity
  have h4 : 2 ≤ η * t := by linarith
  have t1 : (0 : ℝ) < t := by
    by_contra h
    nlinarith
  have : Nonempty (Fin t) := ⟨⟨0, by exact_mod_cast t1⟩⟩
  have h5 : η * t ≤ η * Fintype.card P * t := by
    have := mul_le_mul_of_nonneg_left p1 (mul_pos hη t1).le
    linarith
  refine ra_graph (W := P × Fin t) (fun u v => rel u.1 v.1) (fun u v => hs u.1 v.1) β _ _ k hk
    (by linarith) fun S hS T hT => ?_
  refine le_trans ?_ (ra_dense rel η hη H t h4 S hS T hT)
  have h3 := (ra_card (W := P × Fin t)).1
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h3
  refine (mul_le_mul_of_nonneg_left h3 β0.le).trans (le_of_eq ?_)
  rw [mul_pow, ← mul_assoc, hβ]
  ring

theorem sparse : Sparse := by
  intro P _ _ rel η hη hs H
  have p0 : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have β0 : 0 < η ^ 2 / 4 / (Fintype.card P : ℝ) ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / (η ^ 2 / 4 / (Fintype.card P : ℝ) ^ 2))
  rw [div_le_iff₀' β0] at hk
  obtain ⟨t₀, h0⟩ := exists_nat_ge ((2 * ((2 * (k : ℝ)) ^ 3 + (2 * k) ^ 4) + 2) / η)
  rw [div_le_iff₀' hη] at h0
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨G, g1, g2, g3, g4⟩ := ra_final rel η hη hs H _
    (div_mul_cancel₀ _ (pow_pos p0 2).ne') β0 k hk t
    (h0.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) hη.le))
  exact ⟨G, g1, g2, g3, fun S hS => (g4 S hS).trans (le_of_eq (by ring))⟩

end

section

def cu_c {h : ℕ} (b : Bool) (x : Cube h) : Cube (h + 1) := Fin.cons b x

def cu_t {h : ℕ} (x : Cube (h + 1)) : Cube h := fun j => x j.succ

def cu_n {h : ℕ} (x : Cube h) : Cube h := fun j => !x j

theorem cu_n_n {h : ℕ} : Function.Involutive (cu_n : Cube h → Cube h) := fun x => by
  funext j
  simp [cu_n]

theorem cu_sum_n {h : ℕ} (f : Cube h → ℝ) : ∑ x, f (cu_n x) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm cu_n cu_n_n) f

theorem cu_sum {h : ℕ} (f : Cube (h + 1) → ℝ) :
    ∑ x, f x = ∑ x : Cube h, (f (cu_c true x) + f (cu_c false x)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib]
  rfl

theorem cu_card (h : ℕ) : ∑ _x : Cube h, (1 : ℝ) = 2 ^ h := by
  simp

theorem cu_agree_succ {h : ℕ} (x c : Cube (h + 1)) :
    agree x c = (if x 0 = c 0 then 1 else 0) + agree (cu_t x) (cu_t c) := by
  unfold agree
  rw [Fin.card_filter_univ_succ']
  rfl

theorem cu_agree_c {h : ℕ} (b : Bool) (x : Cube h) (c : Cube (h + 1)) :
    agree (cu_c b x) c = (if b = c 0 then 1 else 0) + agree x (cu_t c) :=
  cu_agree_succ _ _

theorem cu_agree_self {h : ℕ} (x : Cube h) : agree x x = h := by
  simp [agree]

theorem cu_agree_n {h : ℕ} (x c : Cube h) : agree x c + agree (cu_n x) c = h := by
  have hb : ∀ u v : Bool, ((!u) = v) ↔ ¬ u = v := by decide
  have h1 : agree (cu_n x) c = #{j | ¬ x j = c j} := by
    unfold agree
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact hb _ _
  rw [h1]
  unfold agree
  rw [card_filter_add_card_filter_not]
  simp

theorem cu_tri {h : ℕ} (x y c : Cube h) : agree x c + agree x y ≤ agree y c + h := by
  unfold agree
  rw [← card_union_add_card_inter, add_comm]
  refine Nat.add_le_add (card_le_card fun j hj => ?_) ((card_le_univ _).trans (by simp))
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.2.symm.trans hj.1

theorem cu_var : ∀ (h : ℕ) (F : Cube h → ℝ), (∀ x y, F x + agree x y ≤ F y + h) →
    2 ^ h * ∑ x, F x ^ 2 - (∑ x, F x) ^ 2 ≤ h / 4 * (2 ^ h) ^ 2 := by
  intro h
  induction h with
  | zero =>
    intro F _
    simp
  | succ h ih =>
    intro F hF
    have hh : ∀ b, ∀ x y : Cube h, F (cu_c b x) + agree x y ≤ F (cu_c b y) + h := by
      intro b x y
      have := hF (cu_c b x) (cu_c b y)
      have e : cu_t (cu_c b y) = y := rfl
      rw [cu_agree_c, e] at this
      push_cast at this
      split_ifs at this with h1
      · linarith
      · exact absurd rfl h1
    have hd : ∀ b b', ∀ x : Cube h, F (cu_c b x) ≤ F (cu_c b' x) + 1 := by
      intro b b' x
      have := hF (cu_c b x) (cu_c b' x)
      have e : cu_t (cu_c b' x) = x := rfl
      rw [cu_agree_c, e, cu_agree_self] at this
      push_cast at this
      split_ifs at this <;> linarith
    have h1 := ih _ (hh true)
    have h0 := ih _ (hh false)
    have d1 : ∑ x : Cube h, F (cu_c true x) ≤ ∑ x : Cube h, F (cu_c false x) + 2 ^ h := by
      rw [← cu_card h, ← sum_add_distrib]
      exact sum_le_sum fun x _ => hd _ _ x
    have d0 : ∑ x : Cube h, F (cu_c false x) ≤ ∑ x : Cube h, F (cu_c true x) + 2 ^ h := by
      rw [← cu_card h, ← sum_add_distrib]
      exact sum_le_sum fun x _ => hd _ _ x
    rw [cu_sum, cu_sum, sum_add_distrib, sum_add_distrib]
    have d2 : (∑ x : Cube h, F (cu_c true x) - ∑ x : Cube h, F (cu_c false x)) ^ 2 ≤ (2 ^ h) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    push_cast
    rw [pow_succ]
    linarith

theorem cube_near : CubeNear := by
  intro h ε hε S hS
  by_contra hcon
  have hN : (0 : ℝ) < 2 ^ h := by positivity
  have hc : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hS
  have hne : S.Nonempty := card_pos.1 (by exact_mod_cast hc)
  obtain ⟨F, hF⟩ : ∃ F : Cube h → ℝ, F = fun x => ((S.inf' hne (agree x) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hL : ∀ x y, F x + agree x y ≤ F y + h := by
    intro x y
    obtain ⟨c, hcS, hcy⟩ := S.exists_mem_eq_inf' hne (agree y)
    have h1 : S.inf' hne (agree x) ≤ agree x c := inf'_le _ hcS
    have h2 := cu_tri x y c
    rw [hF]
    simp only [hcy]
    exact_mod_cast (by omega : S.inf' hne (agree x) + agree x y ≤ agree y c + h)
  have hz : ∀ x ∈ S, F (cu_n x) = 0 := by
    intro x hx
    have h1 : S.inf' hne (agree (cu_n x)) ≤ agree (cu_n x) x := inf'_le _ hx
    have h2 := cu_agree_n x x
    rw [cu_agree_self] at h2
    rw [hF]
    dsimp only
    exact_mod_cast (by omega : S.inf' hne (agree (cu_n x)) = 0)
  have hb : ∀ x ∈ S, √(h / ε) < F x := by
    intro x hx
    obtain ⟨d, hd, hxd⟩ := S.exists_mem_eq_inf' hne (agree x)
    have h1 : ¬ Near ε x d := fun hn => hcon ⟨x, hx, d, hd, hn⟩
    unfold Near at h1
    rw [hF]
    simp only [hxd]
    rw [Real.sqrt_lt (by positivity) (by positivity), div_lt_iff₀ hε]
    linarith
  have hr : √((h : ℝ) / ε) ^ 2 = h / ε := Real.sq_sqrt (by positivity)
  have hr0 := Real.sqrt_nonneg ((h : ℝ) / ε)
  have hv := cu_var h F hL
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ x, F x) / 2 ^ h := ⟨_, rfl⟩
  have hμ' : ∑ x, F x = μ * 2 ^ h := by rw [hμ]; field_simp
  have hV : ∑ x, (F x - μ) ^ 2 ≤ h / 4 * 2 ^ h := by
    have e : ∑ x, (F x - μ) ^ 2 = ∑ x, F x ^ 2 - 2 * μ * ∑ x, F x + μ ^ 2 * ∑ _x : Cube h, (1 : ℝ) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e, cu_card, hμ']
    rw [hμ'] at hv
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have ha : ε * 2 ^ h * μ ^ 2 ≤ h / 4 * 2 ^ h := by
    calc ε * 2 ^ h * μ ^ 2 ≤ #S * μ ^ 2 := by gcongr
      _ = ∑ x ∈ S, (F (cu_n x) - μ) ^ 2 := by
        rw [sum_congr rfl fun x hx => by rw [hz x hx], sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ x, (F (cu_n x) - μ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ x, (F x - μ) ^ 2 := cu_sum_n fun x => (F x - μ) ^ 2
      _ ≤ _ := hV
  have hm : μ ≤ √(h / ε) / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, hr, div_div, le_div_iff₀ (by positivity)]
    have := le_of_mul_le_mul_right (a := 2 ^ h) (by linarith : ε * μ ^ 2 * 2 ^ h ≤ h / 4 * 2 ^ h) hN
    linarith
  have hB : ∑ _x ∈ S, (√(h / ε) / 2) ^ 2 < ∑ x ∈ S, (F x - μ) ^ 2 :=
    sum_lt_sum_of_nonempty hne fun x hx =>
      pow_lt_pow_left₀ (by linarith [hb x hx]) (by positivity) two_ne_zero
  have hC : ∑ x ∈ S, (F x - μ) ^ 2 ≤ ∑ x, (F x - μ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_const, nsmul_eq_mul, div_pow, hr] at hB
  have hD : ε * 2 ^ h * (h / ε / 2 ^ 2) ≤ #S * (h / ε / 2 ^ 2) := by gcongr
  have hE : ε * 2 ^ h * (h / ε / 2 ^ 2) = h / 4 * 2 ^ h := by
    field_simp
    norm_num
  linarith

noncomputable def cu_S {h : ℕ} (x c : Cube h) : ℝ := 2 * (agree x c : ℝ) - h

theorem cu_S_c {h : ℕ} (b : Bool) (x : Cube h) (c : Cube (h + 1)) :
    cu_S (cu_c b x) c = (if b = c 0 then 1 else -1) + cu_S x (cu_t c) := by
  unfold cu_S
  rw [cu_agree_c]
  push_cast
  split_ifs <;> ring

theorem cu_S_n {h : ℕ} (x c : Cube h) : cu_S (cu_n x) c = -cu_S x c := by
  have h1 : (agree x c : ℝ) + agree (cu_n x) c = h := by exact_mod_cast cu_agree_n x c
  unfold cu_S
  linarith

theorem cu_m2 : ∀ (h : ℕ) (c : Cube h), ∑ x, cu_S x c ^ 2 = h * 2 ^ h := by
  intro h
  induction h with
  | zero => intro c; simp [cu_S, agree]
  | succ h ih =>
    intro c
    have e : ∀ x : Cube h, cu_S (cu_c true x) c ^ 2 + cu_S (cu_c false x) c ^ 2 =
        2 * cu_S x (cu_t c) ^ 2 + 2 * 1 := by
      intro x
      rw [cu_S_c, cu_S_c]
      cases c 0 <;> simp <;> ring
    rw [cu_sum, sum_congr rfl fun x _ => e x, sum_add_distrib, ← mul_sum, ← mul_sum, ih, cu_card]
    push_cast
    ring

theorem cu_m4 : ∀ (h : ℕ) (c : Cube h), ∑ x, cu_S x c ^ 4 = (3 * h ^ 2 - 2 * h) * 2 ^ h := by
  intro h
  induction h with
  | zero => intro c; simp [cu_S, agree]
  | succ h ih =>
    intro c
    have e : ∀ x : Cube h, cu_S (cu_c true x) c ^ 4 + cu_S (cu_c false x) c ^ 4 =
        2 * cu_S x (cu_t c) ^ 4 + 12 * cu_S x (cu_t c) ^ 2 + 2 * 1 := by
      intro x
      rw [cu_S_c, cu_S_c]
      cases c 0 <;> simp <;> ring
    rw [cu_sum, sum_congr rfl fun x _ => e x, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, ih, cu_m2, cu_card]
    push_cast
    ring

theorem cube_cap : CubeCap := by
  intro h hh c
  have h0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hN : (0 : ℝ) < 2 ^ h := by positivity
  have hs : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (h : ℝ)
  obtain ⟨f, hf⟩ : ∃ f : Cube h → ℝ, f = fun x => if Cap x c then 1 else 0 := ⟨_, rfl⟩
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    rw [hf]
    dsimp only
    split_ifs <;> norm_num
  have hf1 : ∀ x, √(h : ℝ) < 2 * cu_S x c → f x = 1 := by
    intro x hx
    have hx' : Cap x c := hx
    rw [hf]
    simp [hx']
  have key : ∀ x, 8 * h * cu_S x c ^ 2 ≤
      2 * h ^ 2 * 1 + cu_S x c ^ 4 + 16 * h ^ 2 * (f x + f (cu_n x)) := by
    intro x
    have h1 := hf0 x
    have h2 := hf0 (cu_n x)
    have big : 1 ≤ f x + f (cu_n x) → 8 * h * cu_S x c ^ 2 ≤
        2 * h ^ 2 * 1 + cu_S x c ^ 4 + 16 * h ^ 2 * (f x + f (cu_n x)) := by
      intro h3
      have h4 : (16 * h ^ 2 : ℝ) * 1 ≤ 16 * h ^ 2 * (f x + f (cu_n x)) := by gcongr
      nlinarith [sq_nonneg (cu_S x c ^ 2 - 4 * h), sq_nonneg (h : ℝ)]
    by_cases c1 : √(h : ℝ) < 2 * cu_S x c
    · exact big (by rw [hf1 x c1]; linarith)
    by_cases c2 : √(h : ℝ) < 2 * cu_S (cu_n x) c
    · exact big (by rw [hf1 _ c2]; linarith)
    rw [cu_S_n] at c2
    have h3 : (2 * cu_S x c) ^ 2 ≤ √(h : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [hs] at h3
    have h4 : (0 : ℝ) ≤ 16 * h ^ 2 * (f x + f (cu_n x)) := by positivity
    have h5 : (0 : ℝ) ≤ cu_S x c ^ 4 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * h)
    linarith
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (Cube h))) => key x
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, cu_sum_n,
    cu_m2, cu_m4, cu_card] at hsum
  have hP : ∑ x, f x = (#{x : Cube h | Cap x c} : ℝ) := by
    rw [hf]
    exact sum_boole _ _
  rw [hP] at hsum
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 32 * h ^ 2)
  have : (0 : ℝ) ≤ 2 * h * 2 ^ h := by positivity
  linarith

theorem cu_two (a s t : ℝ) :
    Real.exp (a * ((1 + s) + (1 + t))) + Real.exp (a * ((-1 + s) + (-1 + t))) ≤
      2 * Real.exp (2 * a ^ 2) * Real.exp (a * (s + t)) := by
  have h1 := Real.cosh_le_exp_half_sq (2 * a)
  rw [Real.cosh_eq, show (2 * a) ^ 2 / 2 = 2 * a ^ 2 by ring] at h1
  have e1 : Real.exp (a * ((1 + s) + (1 + t))) = Real.exp (2 * a) * Real.exp (a * (s + t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (a * ((-1 + s) + (-1 + t))) = Real.exp (-(2 * a)) * Real.exp (a * (s + t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1, e2, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem cu_exp (a : ℝ) : ∀ (h : ℕ) (c d : Cube h),
    ∑ x, Real.exp (a * (cu_S x c + cu_S x d)) ≤ 2 ^ h * Real.exp (2 * a ^ 2 * agree c d) := by
  intro h
  induction h with
  | zero => intro c d; simp [cu_S, agree]
  | succ h ih =>
    intro c d
    have key : ∀ x : Cube h, Real.exp (a * (cu_S (cu_c true x) c + cu_S (cu_c true x) d)) +
        Real.exp (a * (cu_S (cu_c false x) c + cu_S (cu_c false x) d)) ≤
        2 * Real.exp (2 * a ^ 2 * (if c 0 = d 0 then 1 else 0)) *
          Real.exp (a * (cu_S x (cu_t c) + cu_S x (cu_t d))) := by
      intro x
      have h1 := cu_two a (cu_S x (cu_t c)) (cu_S x (cu_t d))
      have e1 : ∀ s t : ℝ, a * ((1 + s) + (-1 + t)) = a * (s + t) := fun s t => by ring
      have e2 : ∀ s t : ℝ, a * ((-1 + s) + (1 + t)) = a * (s + t) := fun s t => by ring
      simp only [cu_S_c]
      cases c 0 <;> cases d 0 <;> simp [e1, e2] at h1 ⊢ <;> linarith
    rw [cu_sum]
    refine (sum_le_sum fun x _ => key x).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (ih _ _) (by positivity)).trans (le_of_eq ?_)
    rw [cu_agree_succ c d]
    push_cast
    rw [mul_add, Real.exp_add]
    ring

theorem cube_edge : CubeEdge := by
  intro h ε hε c d hcd
  unfold Near at hcd
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = √ε / 4 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hp : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hp0 := Real.sqrt_nonneg ε
  have hle : ∀ x : Cube h, (if Cap x c ∧ Cap x d then (1 : ℝ) else 0) ≤
      Real.exp (-(a * √(h : ℝ))) * Real.exp (a * (cu_S x c + cu_S x d)) := by
    intro x
    rw [← Real.exp_add]
    split_ifs with hx
    · have h1 : √(h : ℝ) < 2 * cu_S x c := hx.1
      have h2 : √(h : ℝ) < 2 * cu_S x d := hx.2
      have h3 := mul_le_mul_of_nonneg_left (by linarith : √(h : ℝ) ≤ cu_S x c + cu_S x d) ha0
      exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  have hP : ∑ x : Cube h, (if Cap x c ∧ Cap x d then (1 : ℝ) else 0) =
      (#{x : Cube h | Cap x c ∧ Cap x d} : ℝ) := sum_boole _ _
  rw [← hP]
  refine (sum_le_sum fun x _ => hle x).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (cu_exp a h c d) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have hm : √ε * agree c d ≤ √(h : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hp]
    exact hcd
  have h1 := mul_le_mul_of_nonneg_left hm hp0
  rw [Real.sqrt_mul hε.le, ha]
  linarith

end

section

noncomputable def inf_S {V : Type} (φ : ℝ → ℝ) (q : ℝ) (U : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ v ∈ U, mean q U (fun J => φ (f (insert v J) - f (J.erase v)))

theorem inf_mean_self {V : Type} (φ : ℝ → ℝ) (q : ℝ) {U : Finset V} {v : V} (hv : v ∉ U)
    (f : Finset V → ℝ) :
    mean q (insert v U) (fun J => φ (f (insert v J) - f (J.erase v))) =
      mean q U (fun J => φ (f (insert v J) - f J)) := by
  rw [mean_insert q hv]
  have h1 : mean q U (fun J => φ (f (insert v (insert v J)) - f ((insert v J).erase v))) =
      mean q U (fun J => φ (f (insert v J) - f J)) := mean_congr q fun J hJ => by
    rw [Finset.insert_idem, Finset.erase_insert (fun h => hv (hJ h))]
  have h2 : mean q U (fun J => φ (f (insert v J) - f (J.erase v))) =
      mean q U (fun J => φ (f (insert v J) - f J)) := mean_congr q fun J hJ => by
    rw [Finset.erase_eq_of_notMem (fun h => hv (hJ h))]
  rw [h1, h2]
  ring

theorem inf_mean_ne {V : Type} (φ : ℝ → ℝ) (q : ℝ) {U : Finset V} {u v : V} (hv : v ∉ U)
    (hu : u ∈ U) (f : Finset V → ℝ) :
    mean q (insert v U) (fun J => φ (f (insert u J) - f (J.erase u))) =
      q * mean q U (fun J => φ (f (insert v (insert u J)) - f (insert v (J.erase u)))) +
        (1 - q) * mean q U (fun J => φ (f (insert u J) - f (J.erase u))) := by
  have huv : v ≠ u := fun h => hv (h ▸ hu)
  rw [mean_insert q hv]
  congr 2
  refine mean_congr q fun J _ => ?_
  rw [Finset.insert_comm u v J, Finset.erase_insert_of_ne huv]

theorem inf_S_insert {V : Type} (φ : ℝ → ℝ) (q : ℝ) {U : Finset V} {v : V} (hv : v ∉ U)
    (f : Finset V → ℝ) :
    inf_S φ q (insert v U) f = mean q U (fun J => φ (f (insert v J) - f J)) +
      (q * inf_S φ q U (fun J => f (insert v J)) + (1 - q) * inf_S φ q U f) := by
  unfold inf_S
  rw [sum_insert hv, inf_mean_self φ q hv f, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun u hu => inf_mean_ne φ q hv hu f

theorem inf_mean_nonneg {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {U : Finset V}
    {f : Finset V → ℝ} (h : ∀ J, 0 ≤ f J) : 0 ≤ mean q U f := by
  have := mean_mono h0.le h1.le (U := U) (f := fun _ => 0) (g := f) fun J _ => h J
  rwa [mean_const] at this

theorem inf_S_nonneg {V : Type} {φ : ℝ → ℝ} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (U : Finset V)
    (f : Finset V → ℝ) (h : ∀ x, 0 ≤ φ x) : 0 ≤ inf_S φ q U f :=
  sum_nonneg fun _ _ => inf_mean_nonneg h0 h1 fun _ => h _

theorem inf_sq_null {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (U : Finset V) :
    ∀ g : Finset V → ℝ, mean q U (fun J => |g J|) = 0 → mean q U (fun J => g J ^ 2) = 0 := by
  induction U using Finset.induction_on with
  | empty =>
    intro g h
    rw [mean_empty] at h ⊢
    rw [abs_eq_zero.1 h]
    norm_num
  | insert v U hv ih =>
    intro g h
    rw [mean_insert q hv] at h ⊢
    have a1 : 0 ≤ mean q U (fun J => |g (insert v J)|) := inf_mean_nonneg h0 h1 fun _ => abs_nonneg _
    have a0 : 0 ≤ mean q U (fun J => |g J|) := inf_mean_nonneg h0 h1 fun _ => abs_nonneg _
    have hq : 0 < 1 - q := by linarith
    have b1 := mul_nonneg h0.le a1
    have b0 := mul_nonneg hq.le a0
    have c1 := (mul_eq_zero.1 (by linarith : q * mean q U (fun J => |g (insert v J)|) = 0)).resolve_left h0.ne'
    have c0 := (mul_eq_zero.1 (by linarith : (1 - q) * mean q U (fun J => |g J|) = 0)).resolve_left hq.ne'
    rw [ih _ c1, ih _ c0]
    ring

theorem inf_cs {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (U : Finset V) (f g : Finset V → ℝ) :
    mean q U (fun J => f J * g J) ^ 2 ≤
      mean q U (fun J => f J ^ 2) * mean q U (fun J => g J ^ 2) := by
  have hq : 0 < 1 - q := by linarith
  unfold mean
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun J _ => by positivity) (fun J _ => by positivity)
    fun J _ => le_of_eq (by ring)

theorem inf_log_aux {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y = 0 → x = 0) :
    x * Real.log a - 2 * (x * Real.log b) ≤
      x * Real.log x - 2 * (x * Real.log y) + 2 * (y * a / b - x) + (x ^ 2 / a - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · have : 0 ≤ y * a / b := by positivity
    simp
    linarith
  have hy : 0 < y := lt_of_le_of_ne hy fun e => hx.ne' (h e.symm)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y * a / (b * x) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < x / a by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hy.ne' ha.ne',
    Real.log_mul hb.ne' hx.ne'] at h1
  rw [Real.log_div hx.ne' ha.ne'] at h2
  have e1 : x * (y * a / (b * x) - 1) = y * a / b - x := by field_simp
  have e2 : x * (x / a - 1) = x ^ 2 / a - x := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  have h4 := mul_le_mul_of_nonneg_left h2 hx.le
  rw [e1] at h3
  rw [e2] at h4
  linarith

theorem inf_two {q x y z w : ℝ} (h0 : 0 < q) (h1 : q < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hzx : z = 0 → x = 0) (hwy : w = 0 → y = 0) :
    (q * x + (1 - q) * y) * Real.log (q * x + (1 - q) * y) -
        2 * ((q * x + (1 - q) * y) * Real.log (q * z + (1 - q) * w)) ≤
      (x + y - 2 * (√x * √y)) + (q * (x * Real.log x - 2 * (x * Real.log z)) +
        (1 - q) * (y * Real.log y - 2 * (y * Real.log w))) := by
  have hq : 0 < 1 - q := by linarith
  have px := mul_nonneg h0.le hx
  have py := mul_nonneg hq.le hy
  have pz := mul_nonneg h0.le hz
  have pw := mul_nonneg hq.le hw
  rcases (add_nonneg px py).eq_or_lt with ha | ha
  · have ex := (mul_eq_zero.1 (by linarith : q * x = 0)).resolve_left h0.ne'
    have ey := (mul_eq_zero.1 (by linarith : (1 - q) * y = 0)).resolve_left hq.ne'
    subst ex ey
    simp
  have hb : 0 < q * z + (1 - q) * w := by
    refine lt_of_le_of_ne (add_nonneg pz pw) fun e => ha.ne' ?_
    rw [hzx ((mul_eq_zero.1 (by linarith : q * z = 0)).resolve_left h0.ne'),
      hwy ((mul_eq_zero.1 (by linarith : (1 - q) * w = 0)).resolve_left hq.ne')]
    ring
  have k1 := mul_le_mul_of_nonneg_left (inf_log_aux ha hb hx hz hzx) h0.le
  have k0 := mul_le_mul_of_nonneg_left (inf_log_aux ha hb hy hw hwy) hq.le
  have key : q * x ^ 2 + (1 - q) * y ^ 2 ≤
      (x + y - 2 * (√x * √y) + (q * x + (1 - q) * y)) * (q * x + (1 - q) * y) := by
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ x = s ^ 2 := ⟨√x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ y = r ^ 2 := ⟨√y, Real.sqrt_nonneg y, (Real.sq_sqrt hy).symm⟩
    rw [Real.sqrt_sq hs, Real.sqrt_sq hr]
    nlinarith [sq_nonneg ((s - r) * (q * s - (1 - q) * r))]
  have key2 := (div_le_iff₀ ha).2 key
  generalize hA : q * x + (1 - q) * y = a at *
  generalize hB : q * z + (1 - q) * w = b at *
  have e1 : q * (z * a / b) + (1 - q) * (w * a / b) = a := by
    rw [show q * (z * a / b) + (1 - q) * (w * a / b) = (q * z + (1 - q) * w) * a / b by ring, hB]
    field_simp
  have e2 : q * (x ^ 2 / a) + (1 - q) * (y ^ 2 / a) = (q * x ^ 2 + (1 - q) * y ^ 2) / a := by ring
  have e3 : a * Real.log a = q * (x * Real.log a) + (1 - q) * (y * Real.log a) := by
    rw [← hA]; ring
  have e4 : a * Real.log b = q * (x * Real.log b) + (1 - q) * (y * Real.log b) := by
    rw [← hA]; ring
  rw [e3, e4]
  linarith

theorem inf_nash {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (U : Finset V) :
    ∀ g : Finset V → ℝ,
      mean q U (fun J => g J ^ 2) * Real.log (mean q U (fun J => g J ^ 2)) -
        2 * (mean q U (fun J => g J ^ 2) * Real.log (mean q U (fun J => |g J|))) ≤
          inf_S (fun x => x ^ 2) q U g := by
  induction U using Finset.induction_on with
  | empty =>
    intro g
    simp only [mean_empty, inf_S, sum_empty, Real.log_abs, Real.log_pow]
    apply le_of_eq
    push_cast
    ring
  | insert v U hv ih =>
    intro g
    have hq : 0 < 1 - q := by linarith
    rw [mean_insert q hv, mean_insert q hv, inf_S_insert _ q hv]
    refine (inf_two h0 h1 (inf_mean_nonneg h0 h1 fun _ => sq_nonneg _)
      (inf_mean_nonneg h0 h1 fun _ => sq_nonneg _) (inf_mean_nonneg h0 h1 fun _ => abs_nonneg _)
      (inf_mean_nonneg h0 h1 fun _ => abs_nonneg _) (inf_sq_null h0 h1 U _)
      (inf_sq_null h0 h1 U _)).trans ?_
    refine add_le_add ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih _) h0.le)
      (mul_le_mul_of_nonneg_left (ih _) hq.le))
    have hc := Real.le_sqrt_of_sq_le (inf_cs h0 h1 U (fun J => g (insert v J)) g)
    rw [Real.sqrt_mul (inf_mean_nonneg h0 h1 fun _ => sq_nonneg _)] at hc
    have e : mean q U (fun J => (g (insert v J) - g J) ^ 2) =
        mean q U (fun J => g (insert v J) ^ 2) + mean q U (fun J => g J ^ 2) -
          2 * mean q U (fun J => g (insert v J) * g J) := by
      rw [← mean_smul, ← mean_add, ← mean_sub]
      exact mean_congr q fun J _ => by ring
    rw [e]
    linarith

theorem inf_small {κ : ℝ} (hκ : 0 < κ) : ∃ τ : ℝ, 0 < τ ∧
    ∀ (V : Type) (q : ℝ), 0 < q → q < 1 → ∀ (U : Finset V) (g : Finset V → ℝ),
      mean q U (fun J => |g J|) ≤ τ → mean q U (fun J => g J ^ 2) ≤
        κ * (mean q U (fun J => |g J|) + inf_S (fun x => x ^ 2) q U g) := by
  refine ⟨κ * Real.exp (-(1 / κ)), by positivity, fun V q h0 h1 U g hb => ?_⟩
  by_contra hn
  push Not at hn
  have hN := inf_nash h0 h1 U g
  have hz := inf_sq_null h0 h1 U g
  have hE : 0 ≤ inf_S (fun x => x ^ 2) q U g := inf_S_nonneg h0 h1 U g fun x => sq_nonneg x
  have hB : 0 ≤ mean q U (fun J => |g J|) := inf_mean_nonneg h0 h1 fun _ => abs_nonneg _
  generalize mean q U (fun J => g J ^ 2) = a at *
  generalize mean q U (fun J => |g J|) = b at *
  generalize inf_S (fun x => x ^ 2) q U g = E at *
  have hκE := mul_nonneg hκ.le hE
  have hκB := mul_nonneg hκ.le hB
  have ha : 0 < a := by linarith
  have hb0 : 0 < b := lt_of_le_of_ne hB fun e => ha.ne' (hz e.symm)
  have l1 : Real.log κ + Real.log b ≤ Real.log a := by
    rw [← Real.log_mul hκ.ne' hb0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have l2 : Real.log b ≤ Real.log κ - 1 / κ := by
    have := Real.log_le_log hb0 hb
    rw [Real.log_mul hκ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have l3 : a * (1 / κ) ≤ a * (Real.log a - 2 * Real.log b) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have l4 : a * (1 / κ) ≤ E := by linarith
  have l5 : a ≤ E * κ := by
    rw [mul_one_div] at l4
    exact (div_le_iff₀ hκ).1 l4
  linarith

theorem inf_conv {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (x y : ℝ) :
    |q * x + (1 - q) * y| + (q * x + (1 - q) * y) ^ 2 + q * (1 - q) * (x - y) ^ 2 ≤
      q * (|x| + x ^ 2) + (1 - q) * (|y| + y ^ 2) := by
  have h := abs_add_le (q * x) ((1 - q) * y)
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : 0 < 1 - q)] at h
  nlinarith

theorem inf_mean_bar {V : Type} (q : ℝ) {U : Finset V} {v : V} (hv : v ∉ U) (f : Finset V → ℝ) :
    mean q (insert v U) f = mean q U (fun J => q * f (insert v J) + (1 - q) * f J) := by
  rw [mean_insert q hv, mean_add, mean_smul, mean_smul]

theorem inf_mean_prod {V : Type} (q : ℝ) {U : Finset V} {v : V} (hv : v ∉ U)
    (f g : Finset V → ℝ) :
    mean q (insert v U) (fun J => f J * g J) =
      mean q U (fun J => (q * f (insert v J) + (1 - q) * f J) *
        (q * g (insert v J) + (1 - q) * g J)) +
        q * (1 - q) * mean q U (fun J => (f (insert v J) - f J) * (g (insert v J) - g J)) := by
  rw [inf_mean_bar q hv, ← mean_smul, ← mean_add]
  exact mean_congr q fun J _ => by ring

theorem inf_S_bar {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {U : Finset V} {v : V} (hv : v ∉ U)
    (f : Finset V → ℝ) :
    inf_S (fun x => |x| + x ^ 2) q U (fun J => q * f (insert v J) + (1 - q) * f J) +
        q * (1 - q) * (mean q U (fun J => |f (insert v J) - f J|) +
          inf_S (fun x => x ^ 2) q U (fun J => f (insert v J) - f J)) ≤
      inf_S (fun x => |x| + x ^ 2) q (insert v U) f := by
  have hq : 0 < 1 - q := by linarith
  rw [inf_S_insert _ q hv]
  have k1 : q * (1 - q) * mean q U (fun J => |f (insert v J) - f J|) ≤
      mean q U (fun J => |f (insert v J) - f J| + (f (insert v J) - f J) ^ 2) := by
    rw [← mean_smul]
    refine mean_mono h0.le h1.le fun J _ => ?_
    nlinarith [abs_nonneg (f (insert v J) - f J), sq_nonneg (f (insert v J) - f J),
      sq_nonneg (q - 1 / 2)]
  have k2 : inf_S (fun x => |x| + x ^ 2) q U (fun J => q * f (insert v J) + (1 - q) * f J) +
      q * (1 - q) * inf_S (fun x => x ^ 2) q U (fun J => f (insert v J) - f J) ≤
        q * inf_S (fun x => |x| + x ^ 2) q U (fun J => f (insert v J)) +
          (1 - q) * inf_S (fun x => |x| + x ^ 2) q U f := by
    unfold inf_S
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← mean_smul, ← mean_smul, ← mean_smul, ← mean_add, ← mean_add]
    refine mean_mono h0.le h1.le fun J _ => ?_
    have := inf_conv h0 h1 (f (insert v (insert u J)) - f (insert v (J.erase u)))
      (f (insert u J) - f (J.erase u))
    ring_nf at this ⊢
    exact this
  linarith

theorem inf_abs_bar {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {U : Finset V} {u v : V}
    (hv : v ∉ U) (hu : u ∈ U) (f : Finset V → ℝ) :
    mean q U (fun J => |(q * f (insert v (insert u J)) + (1 - q) * f (insert u J)) -
      (q * f (insert v (J.erase u)) + (1 - q) * f (J.erase u))|) ≤
        mean q (insert v U) (fun J => |f (insert u J) - f (J.erase u)|) := by
  rw [inf_mean_ne (fun x => |x|) q hv hu f, ← mean_smul, ← mean_smul, ← mean_add]
  refine mean_mono h0.le h1.le fun J _ => ?_
  have h := abs_add_le (q * (f (insert v (insert u J)) - f (insert v (J.erase u))))
    ((1 - q) * (f (insert u J) - f (J.erase u)))
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : 0 < 1 - q)] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

theorem inf_young {V : Type} {q c d : ℝ} (h0 : 0 < q) (h1 : q < 1) (hd : 0 < d) (hcd : c * d = 1)
    (U : Finset V) (f g : Finset V → ℝ) :
    mean q U (fun J => f J * g J) ≤
      c / 2 * mean q U (fun J => f J ^ 2) + d / 2 * mean q U (fun J => g J ^ 2) := by
  rw [← mean_smul, ← mean_smul, ← mean_add]
  refine mean_mono h0.le h1.le fun J _ => ?_
  have h := mul_nonneg hd.le (sq_nonneg (c * f J - g J))
  have e : d * (c * f J - g J) ^ 2 =
      c * d * (c * f J ^ 2) - 2 * (c * d) * (f J * g J) + d * g J ^ 2 := by ring
  rw [e, hcd] at h
  linarith

theorem inf_cov {V : Type} {q κ τ c d : ℝ} (h0 : 0 < q) (h1 : q < 1) (hκ : 0 < κ) (hc : 0 < c)
    (hd : 0 < d) (hcd : c * d = 1)
    (hs : ∀ (U : Finset V) (g : Finset V → ℝ), mean q U (fun J => |g J|) ≤ τ →
      mean q U (fun J => g J ^ 2) ≤
        κ * (mean q U (fun J => |g J|) + inf_S (fun x => x ^ 2) q U g))
    (U : Finset V) : ∀ f g : Finset V → ℝ,
      (∀ v ∈ U, mean q U (fun J => |f (insert v J) - f (J.erase v)|) ≤ τ ∨
        mean q U (fun J => |g (insert v J) - g (J.erase v)|) ≤ τ) →
      mean q U (fun J => f J * g J) - mean q U f * mean q U g ≤
        c / 2 * (κ * (inf_S (fun x => |x| + x ^ 2) q U f + inf_S (fun x => |x| + x ^ 2) q U g)) +
          d / 2 * ((mean q U (fun J => f J * f J) - mean q U f * mean q U f) +
            (mean q U (fun J => g J * g J) - mean q U g * mean q U g)) := by
  induction U using Finset.induction_on with
  | empty =>
    intro f g _
    simp only [mean_empty, inf_S, sum_empty]
    apply le_of_eq
    ring
  | insert v U hv ih =>
    intro f g h
    have hq : 0 < q * (1 - q) := mul_pos h0 (by linarith)
    have IH := ih (fun J => q * f (insert v J) + (1 - q) * f J)
      (fun J => q * g (insert v J) + (1 - q) * g J) fun u hu =>
        (h u (mem_insert_of_mem hu)).imp (inf_abs_bar h0 h1 hv hu f).trans
          (inf_abs_bar h0 h1 hv hu g).trans
    have hv' := h v (mem_insert_self v U)
    rw [inf_mean_self (fun x => |x|) q hv f, inf_mean_self (fun x => |x|) q hv g] at hv'
    rw [inf_mean_prod q hv f g, inf_mean_prod q hv f f, inf_mean_prod q hv g g,
      inf_mean_bar q hv f, inf_mean_bar q hv g]
    have Sf := inf_S_bar h0 h1 hv f
    have Sg := inf_S_bar h0 h1 hv g
    have nn : ∀ k : Finset V → ℝ, 0 ≤ mean q U (fun J => |k J|) + inf_S (fun x => x ^ 2) q U k :=
      fun k => add_nonneg (inf_mean_nonneg h0 h1 fun _ => abs_nonneg _)
        (inf_S_nonneg h0 h1 U k fun x => sq_nonneg x)
    have nf := nn fun J => f (insert v J) - f J
    have ng := nn fun J => g (insert v J) - g J
    have sf := hs U fun J => f (insert v J) - f J
    have sg := hs U fun J => g (insert v J) - g J
    have yf := inf_young h0 h1 hd hcd U (fun J => f (insert v J) - f J)
      (fun J => g (insert v J) - g J)
    have yg := inf_young h0 h1 hd hcd U (fun J => g (insert v J) - g J)
      (fun J => f (insert v J) - f J)
    have ec : mean q U (fun J => (g (insert v J) - g J) * (f (insert v J) - f J)) =
        mean q U (fun J => (f (insert v J) - f J) * (g (insert v J) - g J)) :=
      mean_congr q fun J _ => by ring
    have ef : mean q U (fun J => (f (insert v J) - f J) * (f (insert v J) - f J)) =
        mean q U (fun J => (f (insert v J) - f J) ^ 2) := mean_congr q fun J _ => by ring
    have eg : mean q U (fun J => (g (insert v J) - g J) * (g (insert v J) - g J)) =
        mean q U (fun J => (g (insert v J) - g J) ^ 2) := mean_congr q fun J _ => by ring
    have pf : 0 ≤ mean q U (fun J => (f (insert v J) - f J) ^ 2) :=
      inf_mean_nonneg h0 h1 fun _ => sq_nonneg _
    have pg : 0 ≤ mean q U (fun J => (g (insert v J) - g J) ^ 2) :=
      inf_mean_nonneg h0 h1 fun _ => sq_nonneg _
    rw [ec] at yg
    rw [ef, eg]
    have step : mean q U (fun J => (f (insert v J) - f J) * (g (insert v J) - g J)) ≤
        c / 2 * (κ * ((mean q U (fun J => |f (insert v J) - f J|) +
          inf_S (fun x => x ^ 2) q U (fun J => f (insert v J) - f J)) +
            (mean q U (fun J => |g (insert v J) - g J|) +
              inf_S (fun x => x ^ 2) q U (fun J => g (insert v J) - g J)))) +
          d / 2 * (mean q U (fun J => (f (insert v J) - f J) ^ 2) +
            mean q U (fun J => (g (insert v J) - g J) ^ 2)) := by
      have kf := mul_nonneg hκ.le nf
      have kg := mul_nonneg hκ.le ng
      have df := mul_nonneg hd.le pf
      have dg := mul_nonneg hd.le pg
      rcases hv' with hv' | hv'
      · have t := mul_le_mul_of_nonneg_left ((sf hv').trans (le_add_of_nonneg_right kg)) hc.le
        linarith
      · have t := mul_le_mul_of_nonneg_left ((sg hv').trans (le_add_of_nonneg_left kf)) hc.le
        linarith
    have m1 := mul_le_mul_of_nonneg_left step hq.le
    have m2 := mul_le_mul_of_nonneg_left (add_le_add Sf Sg)
      (mul_pos (half_pos hc) hκ).le
    linarith

theorem inf_ind_sub {V : Type} {f : Finset V → Prop} (hf : Monotone f) {I J : Finset V}
    (h : I ⊆ J) : ind f J - ind f I = 0 ∨ ind f J - ind f I = 1 := by
  unfold ind
  by_cases hI : f I
  · have hJ : f J := hf h hI
    simp [hI, hJ]
  · by_cases hJ : f J <;> simp [hI, hJ]

theorem inf_ind_S {V : Type} [Fintype V] (q : ℝ) {f : Finset V → Prop} (hf : Monotone f) :
    inf_S (fun x => |x| + x ^ 2) q univ (ind f) = 2 * ∑ v, infl q v f := by
  unfold inf_S infl
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← mean_smul]
  refine mean_congr q fun J _ => ?_
  rcases inf_ind_sub hf ((erase_subset v J).trans (subset_insert v J)) with h | h <;>
    rw [h] <;> norm_num

theorem inf_ind_abs {V : Type} [Fintype V] (q : ℝ) {f : Finset V → Prop} (hf : Monotone f)
    (v : V) : mean q univ (fun J => |ind f (insert v J) - ind f (J.erase v)|) = infl q v f := by
  refine mean_congr q fun J _ => ?_
  rcases inf_ind_sub hf ((erase_subset v J).trans (subset_insert v J)) with h | h <;>
    rw [h] <;> norm_num

theorem inf_ind_var {V : Type} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (U : Finset V)
    (f : Finset V → Prop) :
    mean q U (fun J => ind f J * ind f J) - mean q U (ind f) * mean q U (ind f) ≤ 1 := by
  have h : mean q U (fun J => ind f J * ind f J) ≤ mean q U (fun _ => 1) :=
    mean_mono h0.le h1.le fun J _ => by unfold ind; split_ifs <;> norm_num
  rw [mean_const] at h
  linarith [mul_self_nonneg (mean q U (ind f))]

theorem two_infl : TwoInfl := by
  intro ε hε
  obtain ⟨τ, hτ, hs⟩ := inf_small (κ := ε ^ 2 / 32) (by positivity)
  refine ⟨τ, hτ, fun V _ f g q hf hg hq0 hq1 hi hcov => ?_⟩
  by_contra hn
  push Not at hn
  have h0 : 0 < q := by linarith
  have h1 : q < 1 := by linarith
  have key := inf_cov (κ := ε ^ 2 / 32) (τ := τ) (c := 2 / ε) (d := ε / 2) h0 h1 (by positivity)
    (by positivity) (by positivity) (by field_simp) (hs V q h0 h1) univ (ind f) (ind g) fun v _ => by
      rw [inf_ind_abs q hf v, inf_ind_abs q hg v]
      by_cases h : τ ≤ infl q v f
      · exact Or.inr (hn v h).le
      · exact Or.inl (not_le.1 h).le
  rw [inf_ind_S q hf, inf_ind_S q hg] at key
  have e : 2 / ε / 2 * (ε ^ 2 / 32 * (2 * ∑ v, infl q v f + 2 * ∑ v, infl q v g)) =
      ε / 16 * (∑ v, infl q v f + ∑ v, infl q v g) := by
    field_simp
    ring
  rw [e] at key
  have a1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ε / 16)
  have a2 := mul_le_mul_of_nonneg_left
    (add_le_add (inf_ind_var h0 h1 univ f) (inf_ind_var h0 h1 univ g))
    (by positivity : 0 ≤ ε / 2 / 2)
  linarith

end

section

theorem pa_russo {V : Type} (q : ℝ) (U : Finset V) : ∀ F : Finset V → ℝ,
    HasDerivAt (fun x => mean x U F)
      (∑ v ∈ U, mean q U (fun J => F (insert v J) - F (J.erase v))) q := by
  induction U using Finset.induction_on with
  | empty =>
    intro F
    simp only [mean_empty, sum_empty]
    exact hasDerivAt_const q _
  | insert v U hv ih =>
    intro F
    have h1 := (hasDerivAt_id' q).mul (ih (fun J => F (insert v J)))
    have h2 := ((hasDerivAt_id' q).const_sub 1).mul (ih F)
    have e1 : (fun x => mean x (insert v U) F) =
        fun x => x * mean x U (fun J => F (insert v J)) + (1 - x) * mean x U F :=
      funext fun x => mean_insert x hv F
    have e2 : mean q U (fun J => F (insert v (insert v J)) - F ((insert v J).erase v)) =
        mean q U (fun J => F (insert v J)) - mean q U F := by
      rw [← mean_sub]
      refine mean_congr q fun J hJ => ?_
      have h : v ∉ J := fun h => hv (hJ h)
      simp only [insert_idem, erase_insert h]
    have e3 : mean q U (fun J => F (insert v J) - F (J.erase v)) =
        mean q U (fun J => F (insert v J)) - mean q U F := by
      rw [← mean_sub]
      refine mean_congr q fun J hJ => ?_
      have h : v ∉ J := fun h => hv (hJ h)
      simp only [erase_eq_of_notMem h]
    have e4 : ∑ w ∈ U, mean q (insert v U) (fun J => F (insert w J) - F (J.erase w)) =
        q * ∑ w ∈ U, mean q U (fun J => F (insert v (insert w J)) - F (insert v (J.erase w))) +
          (1 - q) * ∑ w ∈ U, mean q U (fun J => F (insert w J) - F (J.erase w)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun w hw => ?_
      have hne : v ≠ w := fun h => hv (h ▸ hw)
      rw [mean_insert q hv]
      simp only [Finset.insert_comm w v,erase_insert_of_ne hne]
    rw [e1]
    refine (h1.add h2).congr_deriv ?_
    rw [sum_insert hv, mean_insert q hv, e2, e3, e4]
    ring

theorem pa_diff_nonneg {V : Type} {F : Finset V → ℝ} (hF : Monotone F) (v : V) (J : Finset V) :
    0 ≤ F (insert v J) - F (J.erase v) :=
  sub_nonneg.2 (hF ((erase_subset v J).trans (subset_insert v J)))

theorem pa_nonneg {V : Type} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {U : Finset V}
    {F : Finset V → ℝ} (h : ∀ J, 0 ≤ F J) : 0 ≤ mean q U F := by
  have := mean_mono h0 h1 (U := U) (f := fun _ => 0) (g := F) fun J _ => h J
  rwa [mean_const] at this

theorem pa_mono {V : Type} {F : Finset V → ℝ} (hF : Monotone F) (U : Finset V) {p q : ℝ}
    (h0 : 0 ≤ p) (h : p ≤ q) (h1 : q ≤ 1) : mean p U F ≤ mean q U F := by
  refine monotoneOn_of_deriv_nonneg (f := fun x => mean x U F) (convex_Icc (0 : ℝ) 1)
    (fun x _ => (pa_russo x U F).continuousAt.continuousWithinAt)
    (fun x _ => (pa_russo x U F).differentiableAt.differentiableWithinAt) ?_
    ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h
  intro x hx
  rw [interior_Icc] at hx
  rw [(pa_russo x U F).deriv]
  exact sum_nonneg fun v _ => pa_nonneg hx.1.le hx.2.le (pa_diff_nonneg hF v)

theorem pa_split {V : Type} [Fintype V] (q : ℝ) (F : Finset V → ℝ) (v : V) :
    mean q univ F = q * mean q univ (fun J => F (insert v J)) +
      (1 - q) * mean q univ (fun J => F (J.erase v)) := by
  have hv : v ∉ (univ : Finset V).erase v := notMem_erase v _
  have hu : (univ : Finset V) = insert v (univ.erase v) := (insert_erase (mem_univ v)).symm
  have e : mean q (univ.erase v) (fun J => F ((insert v J).erase v)) =
      mean q (univ.erase v) F := mean_congr q fun J hJ => by
    rw [erase_insert fun h => hv (hJ h)]
  have e' : mean q (univ.erase v) (fun J => F (J.erase v)) =
      mean q (univ.erase v) F := mean_congr q fun J hJ => by
    rw [erase_eq_of_notMem fun h => hv (hJ h)]
  rw [hu, mean_insert q hv, mean_insert q hv, mean_insert q hv, e, e']
  simp only [insert_idem]
  ring

theorem pa_stable {V : Type} [Fintype V] {F : Finset V → ℝ} (hF : Monotone F) (v : V)
    {p q δ : ℝ} (h0 : 0 ≤ p) (h : p ≤ q) (h1 : q ≤ 3 / 4)
    (hd : mean q univ F - mean p univ F ≤ δ) :
    mean p univ (fun J => F (insert v J) - F (J.erase v)) ≤
      mean q univ (fun J => F (insert v J) - F (J.erase v)) + 4 * δ := by
  have a1 := pa_mono (F := fun J => F (insert v J))
    (fun I J hIJ => hF (insert_subset_insert v hIJ)) univ h0 h (by linarith)
  have a0 := pa_mono (F := fun J => F (J.erase v))
    (fun I J hIJ => hF (erase_subset_erase v hIJ)) univ h0 h (by linarith)
  have hi := pa_nonneg (h0.trans h) (by linarith : q ≤ 1) (U := univ) (pa_diff_nonneg hF v)
  rw [pa_split q F v, pa_split p F v] at hd
  rw [mean_sub] at hi ⊢
  rw [mean_sub]
  nlinarith [mul_nonneg (sub_nonneg.2 h) hi, mul_nonneg h0 (sub_nonneg.2 a1),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 4 - p) (sub_nonneg.2 a0)]

theorem pa_compl {V : Type} [Fintype V] (q : ℝ) (φ : Finset V → ℝ) :
    mean q univ (fun J => φ Jᶜ) = mean (1 - q) univ φ := by
  unfold mean
  refine sum_nbij' (fun J => Jᶜ) (fun J => Jᶜ) ?_ ?_ ?_ ?_ ?_
  · intro J _
    simp
  · intro J _
    simp
  · intro J _
    simp
  · intro J _
    simp
  · intro J _
    have h : #J ≤ Fintype.card V := card_le_univ J
    rw [card_univ, card_compl, Nat.sub_sub_self h, sub_sub_cancel]
    ring

theorem pa_ind_mono {V : Type} {F : Finset V → Prop} (hF : Monotone F) : Monotone (ind F) := by
  intro I J h
  unfold ind
  by_cases hI : F I
  · rw [ite_eq_left hI, ite_eq_left (hF h hI)]
  · rw [ite_eq_right hI]
    split_ifs <;> norm_num

theorem pa_ind_mem {V : Type} (F : Finset V → Prop) (J : Finset V) : 0 ≤ ind F J ∧ ind F J ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem pa_ind_compl {V : Type} [Fintype V] (g : Finset V → Prop) (J : Finset V) :
    ind (fun J => ¬ g Jᶜ) J = 1 - ind g Jᶜ := by
  unfold ind
  by_cases h : g Jᶜ
  · simp [h]
  · simp [h]

theorem pa_mean_dual {V : Type} [Fintype V] (q : ℝ) (g : Finset V → Prop) :
    mean q univ (ind fun J => ¬ g Jᶜ) = 1 - mean (1 - q) univ (ind g) := by
  rw [← pa_compl q (ind g), ← mean_const q 1 (univ : Finset V), ← mean_sub]
  exact mean_congr q fun J _ => pa_ind_compl g J

theorem pa_infl_dual {V : Type} [Fintype V] (q : ℝ) (g : Finset V → Prop) (v : V) :
    infl q v (fun J => ¬ g Jᶜ) = infl (1 - q) v g := by
  unfold infl
  rw [← pa_compl q]
  refine mean_congr q fun J _ => ?_
  rw [pa_ind_compl, pa_ind_compl, compl_insert, compl_erase]
  ring

theorem pa_step {V : Type} [Fintype V] {f H : Finset V → Prop} (hf : Monotone f)
    (hH : Monotone H) {R : ℕ} (hR : 1 ≤ R) :
    ∃ j < R, ∃ p : ℝ, 1 / 4 ≤ p ∧ p ≤ 1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R) ∧
      1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R) ≤ 3 / 4 ∧
      ∑ v, infl p v f + ∑ v, infl p v H ≤ 4 ∧
      mean (1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R)) univ (ind f) - mean p univ (ind f) ≤ 2 / R ∧
      mean (1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R)) univ (ind H) - mean p univ (ind H) ≤ 2 / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set m : ℝ → ℝ := fun x => mean x univ (ind f) + mean x univ (ind H) with hm
  have hder : ∀ x, HasDerivAt m (∑ v, infl x v f + ∑ v, infl x v H) x := fun x =>
    (pa_russo x univ (ind f)).add (pa_russo x univ (ind H))
  have hbd : ∀ (F : Finset V → Prop) (x : ℝ), 0 ≤ x → x ≤ 1 →
      0 ≤ mean x univ (ind F) ∧ mean x univ (ind F) ≤ 1 := by
    intro F x h0 h1
    refine ⟨pa_nonneg h0 h1 fun J => (pa_ind_mem F J).1, ?_⟩
    have := mean_mono h0 h1 (U := univ) (f := ind F) (g := fun _ => 1)
      fun J _ => (pa_ind_mem F J).2
    rwa [mean_const] at this
  have hend : (1 : ℝ) / 4 + (R : ℝ) / (2 * R) = 3 / 4 := by
    field_simp
    norm_num
  have hsum : ∑ j ∈ range R, (m (1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R)) -
      m (1 / 4 + (j : ℝ) / (2 * R))) ≤ ∑ _j ∈ range R, 2 / (R : ℝ) := by
    rw [sum_range_sub (fun j : ℕ => m (1 / 4 + (j : ℝ) / (2 * R))) R, sum_const, card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ hR0.ne', hend]
    have a := hbd f (3 / 4) (by norm_num) (by norm_num)
    have b := hbd H (3 / 4) (by norm_num) (by norm_num)
    have c := hbd f (1 / 4 + ((0 : ℕ) : ℝ) / (2 * R)) (by norm_num) (by norm_num)
    have d := hbd H (1 / 4 + ((0 : ℕ) : ℝ) / (2 * R)) (by norm_num) (by norm_num)
    simp only [hm]
    linarith [a.2, b.2, c.1, d.1]
  obtain ⟨j, hj, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 (by omega)) hsum
  have hjR : j < R := mem_range.1 hj
  have hjR' : ((j + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hjR
  have hb : (1 : ℝ) / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R) =
      1 / 4 + (j : ℝ) / (2 * R) + 1 / (2 * R) := by
    push_cast
    ring
  have hb1 : (1 : ℝ) / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R) ≤ 3 / 4 := by
    rw [← hend]
    gcongr
  have ha0 : (0 : ℝ) ≤ (j : ℝ) / (2 * R) := by positivity
  have hw : (0 : ℝ) < 1 / (2 * R) := by positivity
  refine ⟨j, hjR, ?_⟩
  generalize (1 : ℝ) / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R) = b at hle hb hb1 ⊢
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := exists_hasDerivAt_eq_slope m
    (fun x => ∑ v, infl x v f + ∑ v, infl x v H) (a := 1 / 4 + (j : ℝ) / (2 * R)) (b := b)
    (by linarith) (fun x _ => (hder x).continuousAt.continuousWithinAt) fun x _ => hder x
  have q0 : (0 : ℝ) ≤ 1 / 4 + (j : ℝ) / (2 * R) := by linarith
  have mf := pa_mono (pa_ind_mono hf) univ q0 hp1.le (by linarith)
  have mH := pa_mono (pa_ind_mono hH) univ q0 hp1.le (by linarith)
  have mf' := pa_mono (pa_ind_mono hf) univ (q0.trans hp1.le) hp2.le (by linarith)
  have mH' := pa_mono (pa_ind_mono hH) univ (q0.trans hp1.le) hp2.le (by linarith)
  refine ⟨p, by linarith, hp2.le, hb1, ?_, ?_, ?_⟩
  · have e : b - (1 / 4 + (j : ℝ) / (2 * R)) = 1 / (2 * R) := by linarith
    have e2 : (4 : ℝ) * (1 / (2 * R)) = 2 / R := by
      field_simp
      norm_num
    rw [hp, e, div_le_iff₀ hw, e2]
    exact hle
  · simp only [hm] at hle
    linarith
  · simp only [hm] at hle
    linarith

theorem pair_of (hT : TwoInfl) : Pair := by
  intro ε hε
  obtain ⟨τ, hτ, hT⟩ := hT (ε ^ 2) (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_ge (16 / τ + 1)
  have hτ' : 0 < 16 / τ := by positivity
  have hR0 : (0 : ℝ) < R := by linarith
  have hRτ : 4 * (2 / (R : ℝ)) ≤ τ / 2 := by
    have h : 16 / τ ≤ R := by linarith
    rw [div_le_iff₀ hτ] at h
    rw [← mul_div_assoc, div_le_iff₀ hR0]
    linarith
  have hR1 : 1 ≤ R := by exact_mod_cast hR0
  refine ⟨R, hR1, τ / 2, by positivity, ?_⟩
  intro V _ f g hf hg h1 h2 hd
  have hH : Monotone fun J => ¬ g Jᶜ := fun I J h hI hJ =>
    hI (hg (compl_subset_compl.2 h) hJ)
  obtain ⟨j, hj, p, hp1, hp2, hp3, hs, df, dH⟩ := pa_step hf hH hR1
  have hfH : mean p univ (fun J => ind f J * ind (fun J => ¬ g Jᶜ) J) = mean p univ (ind f) := by
    refine mean_congr p fun J _ => ?_
    by_cases h : f J
    · have h' : ¬ g Jᶜ := fun h' => hd J Jᶜ h h' disjoint_compl_right
      simp [ind, h, h']
    · simp [ind, h]
  have m1 := pa_mono (pa_ind_mono hf) univ (by norm_num) hp1 (by linarith)
  have m2 := pa_mono (pa_ind_mono hg) univ (by norm_num) (by linarith : (1 : ℝ) / 4 ≤ 1 - p)
    (by linarith)
  obtain ⟨v, hv1, hv2⟩ := hT V f (fun J => ¬ g Jᶜ) p hf hH hp1 (hp2.trans hp3) hs (by
    rw [hfH, pa_mean_dual]
    nlinarith [mul_le_mul (h1.trans m1) (h2.trans m2) hε.le (hε.le.trans (h1.trans m1))])
  have s1 := pa_stable (pa_ind_mono hf) v (by linarith) hp2 hp3 df
  have s2 := pa_stable (pa_ind_mono hH) v (by linarith) hp2 hp3 dH
  refine ⟨v, ⟨j + 1, hj, ?_⟩, R - (j + 1), Nat.sub_le _ _, ?_⟩
  · unfold infl at hv1 ⊢
    linarith
  · have e : (1 : ℝ) / 4 + ((R - (j + 1) : ℕ) : ℝ) / (2 * R) =
        1 - (1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * R)) := by
      rw [Nat.cast_sub hj]
      field_simp
      ring
    rw [e, ← pa_infl_dual]
    unfold infl at hv2 ⊢
    linarith

end

section

theorem nu_card_zeros {V : Type} [Fintype V] (J : Finset V) :
    #{y : V → Fin 4 | zeros y = J} = 3 ^ (Fintype.card V - #J) := by
  have h : ({y : V → Fin 4 | zeros y = J} : Finset (V → Fin 4)) =
      Fintype.piFinset (fun v => if v ∈ J then ({0} : Finset (Fin 4)) else {1, 2, 3}) := by
    ext y
    have h4 : ∀ x : Fin 4, x ∈ ({1, 2, 3} : Finset (Fin 4)) ↔ x ≠ 0 := by decide
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, zeros]
    constructor
    · rintro rfl v
      by_cases hv : y v = 0
      · simp [hv]
      · simpa [hv] using (h4 (y v)).2 hv
    · intro h
      ext v
      have h5 := h v
      by_cases hv : v ∈ J
      · simpa [hv] using h5
      · rw [ite_eq_right hv] at h5
        simpa [hv] using (h4 (y v)).1 h5
  rw [h, Fintype.card_piFinset]
  have h3 : ∀ v, #(if v ∈ J then ({0} : Finset (Fin 4)) else {1, 2, 3}) =
      if v ∈ J then 1 else 3 := by
    intro v
    split_ifs <;> rfl
  simp only [h3]
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← card_compl]
  congr 2
  ext v
  simp

theorem nu_mean_quarter {V : Type} [Fintype V] (F : Finset V → Prop) :
    (#{y : V → Fin 4 | F (zeros y)} : ℝ) =
      4 ^ Fintype.card V * mean (1 / 4) univ (ind F) := by
  have h1 : #{y : V → Fin 4 | F (zeros y)} =
      ∑ J : Finset V, if F J then 3 ^ (Fintype.card V - #J) else 0 := by
    rw [card_eq_sum_card_fiberwise (f := zeros) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun J _ => ?_
    rw [filter_filter]
    split_ifs with h
    · rw [← nu_card_zeros J]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h2 => h2.2, fun h2 => ⟨h2 ▸ h, h2⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro y - ⟨h2, h3⟩
      exact h (h3 ▸ h2)
  rw [h1, mean, powerset_univ, mul_sum]
  push_cast
  refine sum_congr rfl fun J _ => ?_
  have hc : #J ≤ Fintype.card V := card_le_univ J
  unfold ind
  split_ifs
  · rw [card_univ]
    have h4 : (4 : ℝ) ^ Fintype.card V = 4 ^ #J * 4 ^ (Fintype.card V - #J) := by
      rw [← pow_add, Nat.add_sub_cancel' hc]
    rw [h4, mul_one]
    calc (3 : ℝ) ^ (Fintype.card V - #J)
        = (4 * (1 / 4)) ^ #J * (4 * (1 - 1 / 4)) ^ (Fintype.card V - #J) := by norm_num
      _ = _ := by rw [mul_pow, mul_pow]; ring
  · simp

theorem nu_mean_diff {V : Type} (q : ℝ) {U : Finset V} {w : V} (hw : w ∉ U)
    (f : Finset V → ℝ) :
    mean q (insert w U) (fun J => f (insert w J) - f (J.erase w)) =
      mean q U (fun J => f (insert w J)) - mean q U f := by
  rw [mean_insert q hw, ← mean_sub]
  have h1 : mean q U (fun J => f (insert w (insert w J)) - f ((insert w J).erase w)) =
      mean q U (fun J => f (insert w J) - f J) :=
    mean_congr q fun J hJ => by rw [insert_idem, erase_insert (fun h => hw (hJ h))]
  have h2 : mean q U (fun J => f (insert w J) - f (J.erase w)) =
      mean q U (fun J => f (insert w J) - f J) :=
    mean_congr q fun J hJ => by rw [erase_eq_of_notMem (fun h => hw (hJ h))]
  rw [h1, h2]
  ring

theorem nu_bessel {V : Type} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (U : Finset V) :
    ∀ f : Finset V → ℝ,
      q * (1 - q) * ∑ v ∈ U, (mean q U fun J => f (insert v J) - f (J.erase v)) ^ 2 ≤
        mean q U (fun J => f J ^ 2) - mean q U f ^ 2 := by
  have h2 : 0 ≤ 1 - q := sub_nonneg.2 h1
  induction U using Finset.induction_on with
  | empty => intro f; simp [mean_empty]
  | insert w U hw ih =>
    intro f
    have hf1 := ih (fun J => f (insert w J))
    have hf0 := ih f
    have e2 : ∀ v ∈ U, (mean q (insert w U) fun J => f (insert v J) - f (J.erase v)) ^ 2 ≤
        q * (mean q U fun J => f (insert w (insert v J)) - f (insert w (J.erase v))) ^ 2 +
          (1 - q) * (mean q U fun J => f (insert v J) - f (J.erase v)) ^ 2 := by
      intro v hv
      have hne : w ≠ v := fun h => hw (h ▸ hv)
      have e3 : (mean q (insert w U) fun J => f (insert v J) - f (J.erase v)) =
          q * (mean q U fun J => f (insert w (insert v J)) - f (insert w (J.erase v))) +
            (1 - q) * mean q U fun J => f (insert v J) - f (J.erase v) := by
        rw [mean_insert q hw]
        congr 2
        refine mean_congr q fun J _ => ?_
        rw [Finset.insert_comm v w, erase_insert_of_ne hne]
      rw [e3]
      nlinarith [mul_nonneg (mul_nonneg h0 h2) (sq_nonneg
        ((mean q U fun J => f (insert w (insert v J)) - f (insert w (J.erase v))) -
          mean q U fun J => f (insert v J) - f (J.erase v)))]
    have key := sum_le_sum e2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at key
    rw [sum_insert hw, nu_mean_diff q hw, mean_insert q hw (fun J => f J ^ 2),
      mean_insert q hw f]
    have k1 := mul_le_mul_of_nonneg_left key (mul_nonneg h0 h2)
    have k2 := mul_le_mul_of_nonneg_left hf1 h0
    have k3 := mul_le_mul_of_nonneg_left hf0 h2
    nlinarith [k1, k2, k3]

theorem nu_infl_sq {V : Type} [Fintype V] {q : ℝ} (h0 : 1 / 4 ≤ q) (h1 : q ≤ 3 / 4)
    (F : Finset V → Prop) : ∑ v, infl q v F ^ 2 ≤ 4 / 3 := by
  have h := nu_bessel (by linarith) (by linarith) univ (ind F) (q := q)
  have h2 : mean q univ (fun J => ind F J ^ 2) = mean q univ (ind F) := by
    congr 1
    funext J
    unfold ind
    split_ifs <;> norm_num
  rw [h2] at h
  change q * (1 - q) * ∑ v, infl q v F ^ 2 ≤ _ at h
  have hS : 0 ≤ ∑ v, infl q v F ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg (mean q univ (ind F) - 1 / 2),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) hS]

theorem nu_q {R j : ℕ} (hR : 1 ≤ R) (hj : j ≤ R) :
    1 / 4 ≤ (1 / 4 + j / (2 * R) : ℝ) ∧ (1 / 4 + j / (2 * R) : ℝ) ≤ 3 / 4 := by
  have h1 : (0 : ℝ) < R := by exact_mod_cast hR
  have h2 : (j : ℝ) ≤ R := by exact_mod_cast hj
  have h3 : (j / (2 * R) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h4 : (0 : ℝ) ≤ j / (2 * R) := by positivity
  constructor <;> linarith

noncomputable def nu_Z {V : Type} [Fintype V] (R : ℕ) (τ : ℝ) (F : Finset V → Prop) :
    Finset V :=
  {v | ∃ j ≤ R, τ ≤ infl (1 / 4 + j / (2 * R)) v F}

noncomputable def nu_Phi {V : Type} [Fintype V] (R : ℕ) (F : Finset V → Prop) : ℝ :=
  ∑ j ∈ range (R + 1), mean (1 / 4 + j / (2 * R)) univ (ind F)

def nu_sh {V : Type} (A : Finset V → Prop) (K J : Finset V) : Prop := ∃ I ⊆ J ∪ K, A I

theorem nu_sh_mono {V : Type} (A : Finset V → Prop) (K : Finset V) : Monotone (nu_sh A K) := by
  rintro J J' h ⟨I, hI, hA⟩
  exact ⟨I, hI.trans (union_subset_union_left h), hA⟩

theorem nu_sh_insert {V : Type} (A : Finset V → Prop) (K J : Finset V) (v : V) :
    nu_sh A (insert v K) J = nu_sh A K (insert v J) := by
  unfold nu_sh
  rw [insert_union, union_insert]

theorem nu_card_Z {V : Type} [Fintype V] {R : ℕ} (hR : 1 ≤ R) {τ : ℝ} (hτ : 0 < τ)
    (F : Finset V → Prop) : (#(nu_Z R τ F) : ℝ) ≤ (R + 1) * (4 / (3 * τ ^ 2)) := by
  have h1 : (#(nu_Z R τ F) : ℝ) * τ ^ 2 ≤
      ∑ v, ∑ j ∈ range (R + 1), infl (1 / 4 + (j : ℝ) / (2 * R)) v F ^ 2 := by
    calc (#(nu_Z R τ F) : ℝ) * τ ^ 2 = ∑ v ∈ nu_Z R τ F, τ ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ nu_Z R τ F, ∑ j ∈ range (R + 1), infl (1 / 4 + (j : ℝ) / (2 * R)) v F ^ 2 := by
          refine sum_le_sum fun v hv => ?_
          obtain ⟨j, hj, h⟩ := (mem_filter.1 hv).2
          exact (pow_le_pow_left₀ hτ.le h 2).trans
            (single_le_sum (f := fun j : ℕ => infl (1 / 4 + (j : ℝ) / (2 * R)) v F ^ 2)
              (fun _ _ => sq_nonneg _) (mem_range.2 (by omega)))
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun v => sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_comm] at h1
  have h2 : ∑ j ∈ range (R + 1), ∑ v, infl (1 / 4 + (j : ℝ) / (2 * R)) v F ^ 2 ≤
      ∑ _j ∈ range (R + 1), (4 / 3 : ℝ) := by
    refine sum_le_sum fun j hj => ?_
    have h3 := nu_q hR (Nat.lt_succ_iff.1 (mem_range.1 hj))
    exact nu_infl_sq h3.1 h3.2 F
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  push_cast at h2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

theorem nu_ind_le_one {V : Type} (F : Finset V → Prop) (J : Finset V) : ind F J ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem nu_ind_nonneg {V : Type} (F : Finset V → Prop) (J : Finset V) : 0 ≤ ind F J := by
  unfold ind
  split_ifs <;> norm_num

theorem nu_ind_mono {V : Type} {F G : Finset V → Prop} {I J : Finset V} (h : F I → G J) :
    ind F I ≤ ind G J := by
  unfold ind
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · norm_num
  · exact le_rfl

theorem nu_Phi_le {V : Type} [Fintype V] {R : ℕ} (hR : 1 ≤ R) (F : Finset V → Prop) :
    nu_Phi R F ≤ R + 1 := by
  have h : nu_Phi R F ≤ ∑ _j ∈ range (R + 1), (1 : ℝ) := by
    refine sum_le_sum fun j hj => ?_
    have h3 := nu_q hR (Nat.lt_succ_iff.1 (mem_range.1 hj))
    refine (mean_mono (by linarith) (by linarith) fun J _ => nu_ind_le_one F J).trans_eq ?_
    exact mean_const _ _ _
  simpa using h

theorem nu_Phi_nonneg {V : Type} [Fintype V] {R : ℕ} (hR : 1 ≤ R) (F : Finset V → Prop) :
    0 ≤ nu_Phi R F := by
  refine sum_nonneg fun j hj => ?_
  have h3 := nu_q hR (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine (mean_const _ _ _).symm.trans_le
    (mean_mono (by linarith) (by linarith) fun J _ => nu_ind_nonneg F J)

theorem nu_mean_step {V : Type} [Fintype V] (q : ℝ) (v : V) (f : Finset V → ℝ) :
    mean q univ (fun J => f (insert v J)) = mean q univ f +
      (1 - q) * mean q univ (fun J => f (insert v J) - f (J.erase v)) := by
  have hv : v ∉ (univ : Finset V).erase v := notMem_erase v _
  rw [← insert_erase (mem_univ v), nu_mean_diff q hv, mean_insert q hv, mean_insert q hv]
  simp only [insert_idem]
  ring

theorem nu_infl_nonneg {V : Type} [Fintype V] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (v : V)
    {F : Finset V → Prop} (hF : Monotone F) : 0 ≤ infl q v F := by
  refine (mean_const q 0 univ).symm.trans_le (mean_mono h0 h1 fun J _ => ?_)
  exact sub_nonneg.2 (nu_ind_mono (hF ((erase_subset v J).trans (subset_insert v J))))

theorem nu_Phi_step {V : Type} [Fintype V] {R : ℕ} (hR : 1 ≤ R) {τ : ℝ} (hτ : 0 < τ)
    (A : Finset V → Prop) (K : Finset V) {v : V} (hv : v ∈ nu_Z R τ (nu_sh A K)) :
    nu_Phi R (nu_sh A K) + τ / 4 ≤ nu_Phi R (nu_sh A (insert v K)) := by
  have hm := nu_sh_mono A K
  have h1 : nu_Phi R (nu_sh A (insert v K)) = nu_Phi R (nu_sh A K) +
      ∑ j ∈ range (R + 1), (1 - (1 / 4 + (j : ℝ) / (2 * R))) *
        infl (1 / 4 + (j : ℝ) / (2 * R)) v (nu_sh A K) := by
    unfold nu_Phi
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [infl, ← nu_mean_step]
    refine mean_congr _ fun J _ => ?_
    unfold ind
    simp only [nu_sh_insert]
  obtain ⟨j, hj, h⟩ := (mem_filter.1 hv).2
  have h2 : (1 - (1 / 4 + (j : ℝ) / (2 * R))) * infl (1 / 4 + (j : ℝ) / (2 * R)) v (nu_sh A K) ≤
      ∑ j ∈ range (R + 1), (1 - (1 / 4 + (j : ℝ) / (2 * R))) *
        infl (1 / 4 + (j : ℝ) / (2 * R)) v (nu_sh A K) := by
    refine single_le_sum (f := fun j : ℕ => (1 - (1 / 4 + (j : ℝ) / (2 * R))) *
        infl (1 / 4 + (j : ℝ) / (2 * R)) v (nu_sh A K)) (fun i hi => ?_) (mem_range.2 (by omega))
    have h3 := nu_q hR (Nat.lt_succ_iff.1 (mem_range.1 hi))
    exact mul_nonneg (by linarith) (nu_infl_nonneg (by linarith) (by linarith) v hm)
  have h3 := nu_q hR hj
  have h4 : 1 / 4 * τ ≤
      (1 - (1 / 4 + (j : ℝ) / (2 * R))) * infl (1 / 4 + (j : ℝ) / (2 * R)) v (nu_sh A K) :=
    mul_le_mul (by linarith) h hτ.le (by linarith)
  rw [h1]
  linarith

theorem nu_mean_ge {V : Type} [Fintype V] {ε : ℝ} (A : Finset V → Prop) (K : Finset V)
    (h : ε * 4 ^ Fintype.card V ≤ (#{y : V → Fin 4 | A (zeros y)} : ℝ)) :
    ε ≤ mean (1 / 4) univ (ind (nu_sh A K)) := by
  rw [nu_mean_quarter, mul_comm] at h
  have h1 := le_of_mul_le_mul_left h (by positivity)
  exact h1.trans (mean_mono (by norm_num) (by norm_num) fun J _ =>
    nu_ind_mono fun h2 => ⟨J, subset_union_left, h2⟩)

theorem nu_stages {ι V : Type} (Φ : Finset V → ι → ℝ) (Z : Finset V → ι → Finset V) (B δ : ℝ)
    (hB : ∀ K a, Φ K a ≤ B) (hΦ : ∀ K a, ∀ v ∈ Z K a, Φ K a + δ ≤ Φ (insert v K) a)
    (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∀ (r : ℕ) (T : Finset ι) (K : Finset V) (c : ℝ), B < c + r * δ → (∀ a ∈ T, c ≤ Φ K a) →
      N * L ^ r ≤ #T → ∃ T' : Finset ι, ∃ K' : Finset V, #K' ≤ #K + r ∧ N ≤ #T' ∧
        ∀ v, L * #{a ∈ T' | v ∈ Z K' a} < #T' := by
  intro r
  induction r with
  | zero =>
    intro T K c h1 h2 h3
    exfalso
    rw [pow_zero, mul_one] at h3
    obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le hN h3)
    have h4 := h2 a ha
    have h5 := hB K a
    simp only [Nat.cast_zero, zero_mul, add_zero] at h1
    linarith
  | succ r ih =>
    intro T K c h1 h2 h3
    by_cases h : ∃ v, #T ≤ L * #{a ∈ T | v ∈ Z K a}
    · obtain ⟨v, hv⟩ := h
      have h9 : N * L ^ r ≤ #{a ∈ T | v ∈ Z K a} := by
        refine Nat.le_of_mul_le_mul_left (le_trans ?_ hv) hL
        refine le_trans (le_of_eq ?_) h3
        ring
      obtain ⟨T', K', h4, h5, h6⟩ := ih {a ∈ T | v ∈ Z K a} (insert v K) (c + δ)
        (by push_cast at h1 ⊢; linarith)
        (fun a ha => by
          obtain ⟨h7, h8⟩ := mem_filter.1 ha
          linarith [h2 a h7, hΦ K a v h8]) h9
      refine ⟨T', K', h4.trans ?_, h5, h6⟩
      have h10 := card_insert_le v K
      omega
    · push Not at h
      exact ⟨T, K, by omega, le_trans (Nat.le_mul_of_pos_right _ (pow_pos hL _)) h3, h⟩

theorem nu_greedy {ι V : Type} (T : Finset ι) (Z : ι → Finset V) (M s : ℕ) (hM : 1 ≤ M)
    (hZ : ∀ a, #(Z a) ≤ M) (hT : s * s ≤ #T)
    (h : ∀ v, M * s * #{a ∈ T | v ∈ Z a} < #T) :
    ∀ i ≤ s, ∃ S ⊆ T, #S = i ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Z a) (Z b) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨∅, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨S, hS, hc, hd⟩ := ih (by omega)
    obtain ⟨D, hD⟩ : ∃ D, D = (S.biUnion Z).biUnion fun v => {b ∈ T | v ∈ Z b} := ⟨_, rfl⟩
    have h1 : #(S.biUnion Z) ≤ i * M := by
      rw [← hc]
      exact card_biUnion_le_card_mul _ _ _ fun a _ => hZ a
    have h2 : M * s * #D ≤ i * M * #T := by
      calc M * s * #D ≤ M * s * ∑ v ∈ S.biUnion Z, #{b ∈ T | v ∈ Z b} := by
            rw [hD]
            exact Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ v ∈ S.biUnion Z, M * s * #{b ∈ T | v ∈ Z b} := mul_sum _ _ _
        _ ≤ ∑ _v ∈ S.biUnion Z, #T := sum_le_sum fun v _ => (h v).le
        _ = #(S.biUnion Z) * #T := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    have h3 : #(S ∪ D) < #T := by
      have h4 := card_union_le S D
      have h5 : s * #D ≤ i * #T :=
        Nat.le_of_mul_le_mul_left (by nlinarith [h2] : M * (s * #D) ≤ M * (i * #T)) hM
      by_contra h6
      push Not at h6
      have e1 : s * #T ≤ s * (i + #D) := Nat.mul_le_mul_left _ (by omega)
      have e2 : (i + 1) * #T ≤ s * #T := Nat.mul_le_mul_right _ hi
      have e3 : s * (i + 1) ≤ s * s := Nat.mul_le_mul_left _ hi
      have e4 : 1 ≤ s := by omega
      nlinarith [e1, e2, e3, e4, h5, hT]
    obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card h3
    have key : ∀ a ∈ S, Disjoint (Z a) (Z b) := fun a ha => disjoint_left.2 fun v hv hv' =>
      hb' (mem_union_right _ (hD ▸ mem_biUnion.2
        ⟨v, mem_biUnion.2 ⟨a, ha, hv⟩, mem_filter.2 ⟨hb, hv'⟩⟩))
    refine ⟨insert b S, insert_subset hb hS, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => hb' (mem_union_left _ h)), hc]
    · intro a ha c hc' hne
      rcases mem_insert.1 ha with h7 | h7 <;> rcases mem_insert.1 hc' with h8 | h8
      · exact absurd (h7.trans h8.symm) hne
      · rw [h7]
        exact (key c h8).symm
      · rw [h8]
        exact key a h7
      · exact hd a h7 c h8 hne

theorem kernel (hP : Pair) : Kernel := by
  intro ε hε
  obtain ⟨R, hR, τ, hτ, hpair⟩ := hP ε hε
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈((R : ℝ) + 1) * (4 / (3 * τ ^ 2))⌉₊ + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  obtain ⟨k, hk⟩ := exists_nat_gt (((R : ℝ) + 1) / (τ / 4))
  rw [div_lt_iff₀ (by positivity)] at hk
  refine ⟨M ^ k + k + 2, fun s hs V _ A hA => ?_⟩
  have hZ : ∀ F : Finset V → Prop, #(nu_Z R τ F) ≤ M := by
    intro F
    have h1 := (nu_card_Z hR hτ F).trans (Nat.le_ceil _)
    have h2 : #(nu_Z R τ F) ≤ ⌈((R : ℝ) + 1) * (4 / (3 * τ ^ 2))⌉₊ := by exact_mod_cast h1
    omega
  have hcard : s * s * (M * s) ^ k ≤
      #(univ : Finset (Fin ((M ^ k + k + 2) * s ^ (M ^ k + k + 2)))) := by
    rw [card_univ, Fintype.card_fin]
    calc s * s * (M * s) ^ k = M ^ k * s ^ (k + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hs (by omega))
  obtain ⟨T, K, hK, hT, hv⟩ := nu_stages (fun K a => nu_Phi R (nu_sh (A a) K))
    (fun K a => nu_Z R τ (nu_sh (A a) K)) (R + 1) (τ / 4) (fun K a => nu_Phi_le hR _)
    (fun K a v hv => nu_Phi_step hR hτ (A a) K hv) (s * s) (M * s) (Nat.mul_pos hs hs)
    (Nat.mul_pos hM1 hs) k univ ∅ 0 (by linarith) (fun a _ => nu_Phi_nonneg hR _) hcard
  obtain ⟨S, -, hSc, hd⟩ := nu_greedy T (fun a => nu_Z R τ (nu_sh (A a) K)) M s hM1
    (fun a => hZ _) hT hv s le_rfl
  refine ⟨S, hSc, K, ?_, fun a ha b hb hab => ?_⟩
  · rw [card_empty] at hK
    omega
  by_contra hcon
  obtain ⟨v, hva, hvb⟩ := hpair V (nu_sh (A a) K) (nu_sh (A b) K) (nu_sh_mono _ _)
    (nu_sh_mono _ _) (nu_mean_ge _ _ (hA a)) (nu_mean_ge _ _ (hA b)) (by
      rintro I' J' ⟨I, hI, hAI⟩ ⟨J, hJ, hAJ⟩ hdis
      refine hcon ⟨I, J, hAI, hAJ, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := mem_inter.1 hx
      rcases mem_union.1 (hI h1) with h3 | h3
      · rcases mem_union.1 (hJ h2) with h4 | h4
        · exact absurd h4 (disjoint_left.1 hdis h3)
        · exact h4
      · exact h3)
  exact disjoint_left.1 (hd a ha b hb hab) (mem_filter.2 ⟨mem_univ _, hva⟩)
    (mem_filter.2 ⟨mem_univ _, hvb⟩)

end

section

theorem pe_size (ε : ℝ) (hε : 0 < ε) (C : ℕ) : ∃ h : ℕ, 1 ≤ h ∧
    4 * ((C * (C ^ 2 * h + 1) ^ C : ℕ) : ℝ) * (2 / ε * Real.exp (-(√(ε * h) / 8))) < 1 := by
  have h1 : Tendsto (fun h : ℕ => √(ε * h) / 8) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num) ?_
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * C)).comp h1
  have h3 := h2.const_mul (4 * (C : ℝ) * (((C : ℝ) ^ 2 + 1) * (64 / ε)) ^ C * (2 / ε))
  rw [mul_zero] at h3
  obtain ⟨h, hh, hge⟩ := ((h3.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  refine ⟨h, hge, lt_of_le_of_lt ?_ hh⟩
  have h4 : (1 : ℝ) ≤ h := by exact_mod_cast hge
  have h5 : ((√(ε * h) / 8) ^ (2 * C) : ℝ) = (ε * h / 64) ^ C := by
    rw [pow_mul, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have h6 : ((C : ℝ) ^ 2 * h + 1) ^ C ≤
      (((C : ℝ) ^ 2 + 1) * (64 / ε)) ^ C * (√(ε * h) / 8) ^ (2 * C) := by
    rw [h5, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ((C : ℝ) ^ 2 + 1) * (64 / ε) * (ε * h / 64) = ((C : ℝ) ^ 2 + 1) * h := by
      field_simp
    rw [this]
    nlinarith
  have h7 : (0 : ℝ) ≤ 4 * C * (2 / ε) * Real.exp (-(√(ε * h) / 8)) := by positivity
  have h8 := mul_le_mul_of_nonneg_left h6 h7
  simp only [Function.comp_apply]
  push_cast
  calc _ = 4 * C * (2 / ε) * Real.exp (-(√(ε * h) / 8)) * ((C : ℝ) ^ 2 * h + 1) ^ C := by ring
    _ ≤ _ := h8
    _ = _ := by ring

theorem pe_dense {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (S : Finset (α × β)) (ε : ℝ)
    (hε : 0 < ε) (hS : ε * Fintype.card (α × β) ≤ (#S : ℝ)) :
    ε / 2 * Fintype.card α ≤
      (#{x : α | ε / 2 * Fintype.card β ≤ (#{y : β | (x, y) ∈ S} : ℝ)} : ℝ) := by
  have h0 : (#S : ℝ) = ∑ x : α, (#{y : β | (x, y) ∈ S} : ℝ) := by
    have : #S = ∑ x : α, #{y : β | (x, y) ∈ S} := by
      simp only [card_filter]
      rw [← Fintype.sum_prod_type (fun p : α × β => if p ∈ S then 1 else 0)]
      simp
    exact_mod_cast this
  have hb : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hc : 0 ≤ ε / 2 * Fintype.card β := by positivity
  have h1 : ∀ x : α, (#{y : β | (x, y) ∈ S} : ℝ) ≤
      (if ε / 2 * Fintype.card β ≤ (#{y : β | (x, y) ∈ S} : ℝ) then (1 : ℝ) else 0) *
        Fintype.card β + ε / 2 * Fintype.card β := by
    intro x
    have h2 : (#{y : β | (x, y) ∈ S} : ℝ) ≤ Fintype.card β := by exact_mod_cast card_le_univ _
    split_ifs with h
    · linarith
    · push Not at h
      linarith
  have h2 := sum_le_sum fun x (_ : x ∈ (univ : Finset α)) => h1 x
  rw [← h0, sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul] at h2
  rw [Fintype.card_prod] at hS
  push_cast at hS
  refine le_of_mul_le_mul_right ?_ hb
  linarith

theorem pe_union {α ι : Type} (h Q : ℕ) (hh : 1 ≤ h) (X : Finset α) (hX : X.Nonempty)
    (δ M : ℝ) (I : Finset ι) (P : ι → α → Prop) (hd : 0 ≤ δ) (hM : 0 ≤ M) (hI : (#I : ℝ) ≤ M ^ h)
    (hP : ∀ i ∈ I, (#{x ∈ X | P i x} : ℝ) ≤ δ * #X) (hs : M * Q * δ < 1) :
    ∃ φ : Fin Q → α, (∀ a, φ a ∈ X) ∧
      ∀ i ∈ I, ∀ H : Finset (Fin Q), #H = h → ∃ a ∈ H, ¬ P i (φ a) := by
  by_contra hno
  push Not at hno
  have hsub : Fintype.piFinset (fun _ : Fin Q => X) ⊆
      (I ×ˢ powersetCard h (univ : Finset (Fin Q))).biUnion
        (fun z => Fintype.piFinset fun a => if a ∈ z.2 then {x ∈ X | P z.1 x} else X) := by
    intro φ hφ
    rw [Fintype.mem_piFinset] at hφ
    obtain ⟨i, hi, H, hH, hb⟩ := hno φ hφ
    refine mem_biUnion.2 ⟨(i, H), mem_product.2 ⟨hi, mem_powersetCard.2 ⟨subset_univ _, hH⟩⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro a
    by_cases ha : a ∈ H
    · simp only [ha, ite_true]
      exact mem_filter.2 ⟨hφ a, hb a ha⟩
    · simp only [ha, ite_false]
      exact hφ a
  have hN : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have hone : ∀ z ∈ I ×ˢ powersetCard h (univ : Finset (Fin Q)),
      (#(Fintype.piFinset fun a => if a ∈ z.2 then {x ∈ X | P z.1 x} else X) : ℝ) ≤
        δ ^ h * (#X : ℝ) ^ Q := by
    rintro ⟨i, H⟩ hz
    obtain ⟨hi, hH⟩ := mem_product.1 hz
    have hH' : #H = h := (mem_powersetCard.1 hH).2
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ a : Fin Q, (#(if a ∈ H then {x ∈ X | P i x} else X) : ℝ)
        ≤ ∏ a : Fin Q, (if a ∈ H then δ else 1) * (#X : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro a _
            positivity
          intro a _
          by_cases ha : a ∈ H
          · simpa [ha] using hP i hi
          · simp [ha]
      _ = δ ^ h * (#X : ℝ) ^ Q := by
          rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, hH']
          simp
  have hsum : ((#X : ℝ)) ^ Q ≤ (M * Q * δ) ^ h * (#X : ℝ) ^ Q := by
    calc ((#X : ℝ)) ^ Q = (#(Fintype.piFinset (fun _ : Fin Q => X)) : ℝ) := by
          simp [Fintype.card_piFinset]
      _ ≤ (#((I ×ˢ powersetCard h (univ : Finset (Fin Q))).biUnion
            (fun z => Fintype.piFinset fun a => if a ∈ z.2 then {x ∈ X | P z.1 x} else X)) : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ z ∈ I ×ˢ powersetCard h (univ : Finset (Fin Q)),
            (#(Fintype.piFinset fun a => if a ∈ z.2 then {x ∈ X | P z.1 x} else X) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _z ∈ I ×ˢ powersetCard h (univ : Finset (Fin Q)), δ ^ h * (#X : ℝ) ^ Q :=
          sum_le_sum hone
      _ = (#I : ℝ) * (Q.choose h : ℝ) * (δ ^ h * (#X : ℝ) ^ Q) := by
          rw [sum_const, card_product, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ M ^ h * (Q : ℝ) ^ h * (δ ^ h * (#X : ℝ) ^ Q) := by
          have : (Q.choose h : ℝ) ≤ (Q : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow Q h
          gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hlt : (M * Q * δ) ^ h < 1 := pow_lt_one₀ (by positivity) hs (by omega)
  have : (0 : ℝ) < (#X : ℝ) ^ Q := by positivity
  nlinarith

theorem profiles_of (hE : CubeEdge) (hK : Kernel) : Profiles := by
  intro ε hε
  obtain ⟨C, hC⟩ := hK (ε / 2) (by positivity)
  obtain ⟨h, h1, hsize⟩ := pe_size ε hε C
  refine ⟨h, h1, ?_⟩
  intro V _ Γ c hsq hnear S hS
  by_contra hno
  push Not at hno
  set X : Finset (Cube h) :=
    {x : Cube h | ε / 2 * Fintype.card (V → Fin 4) ≤ (#{y : V → Fin 4 | (x, y) ∈ S} : ℝ)} with hXdef
  have hXc : ε / 2 * 2 ^ h ≤ (#X : ℝ) := by
    have := pe_dense S ε hε hS
    rw [show (Fintype.card (Cube h) : ℝ) = 2 ^ h by simp [Cube]] at this
    convert this
  have h2h : (0 : ℝ) < 2 ^ h := by positivity
  have hXp : (0 : ℝ) < #X := lt_of_lt_of_le (by positivity) hXc
  have hXn : X.Nonempty := card_pos.1 (by exact_mod_cast hXp)
  obtain ⟨φ, hφX, hφ⟩ := pe_union h (C * (C ^ 2 * h + 1) ^ C) h1 X hXn
    (2 / ε * Real.exp (-(√(ε * h) / 8))) 4
    ({p : Cube h × Cube h | Near ε p.1 p.2} : Finset _)
    (fun p x => Cap x p.1 ∧ Cap x p.2) (by positivity) (by norm_num)
    (by
      have h3 : #({p : Cube h × Cube h | Near ε p.1 p.2} : Finset _) ≤ 4 ^ h := by
        refine (card_le_univ _).trans (le_of_eq ?_)
        simp only [Cube, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← mul_pow]
        norm_num
      exact_mod_cast h3)
    (by
      intro p hp
      have h3 := hE h ε hε p.1 p.2 (mem_filter.1 hp).2
      have h4 : (#{x ∈ X | Cap x p.1 ∧ Cap x p.2} : ℝ) ≤
          #{x : Cube h | Cap x p.1 ∧ Cap x p.2} := by
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      have h5 : (2 : ℝ) ^ h ≤ 2 / ε * #X := by
        have := mul_le_mul_of_nonneg_left hXc (by positivity : (0 : ℝ) ≤ 2 / ε)
        have h6 : 2 / ε * (ε / 2 * 2 ^ h) = 2 ^ h := by field_simp
        linarith
      have h7 : Real.exp (-(√(ε * h) / 8)) * 2 ^ h ≤
          2 / ε * Real.exp (-(√(ε * h) / 8)) * #X := by
        calc _ ≤ Real.exp (-(√(ε * h) / 8)) * (2 / ε * #X) := by gcongr
          _ = _ := by ring
      convert (h4.trans h3).trans h7)
    hsize
  obtain ⟨T, hT, K, hKc, hTK⟩ := hC (C ^ 2 * h + 1) (by omega) V
    (fun a I => ∃ y, (φ a, y) ∈ S ∧ zeros y = I) (by
      intro a
      have h3 := (mem_filter.1 (hφX a)).2
      have h4 : (#{y : V → Fin 4 | (φ a, y) ∈ S} : ℝ) ≤
          #{y : V → Fin 4 | ∃ y', (φ a, y') ∈ S ∧ zeros y' = zeros y} := by
        have h6 : ({y : V → Fin 4 | (φ a, y) ∈ S} : Finset _) ⊆
            ({y : V → Fin 4 | ∃ y', (φ a, y') ∈ S ∧ zeros y' = zeros y} : Finset _) := by
          intro y hy
          exact mem_filter.2 ⟨mem_univ _, y, (mem_filter.1 hy).2, rfl⟩
        exact_mod_cast card_le_card h6
      have h5 : (Fintype.card (V → Fin 4) : ℝ) = 4 ^ Fintype.card V := by simp
      rw [h5] at h3
      convert h3.trans h4)
  have hCp : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · obtain ⟨a, -⟩ : T.Nonempty := card_pos.1 (by omega)
      have := a.2
      simp [h0] at this
    · exact h0
  let B : V × V → Fin (C * (C ^ 2 * h + 1) ^ C) → Prop := fun p a =>
    p.1 ≠ p.2 ∧ ∃ l, Γ.Adj l p.1 ∧ Γ.Adj l p.2 ∧ Cap (φ a) (c p.1) ∧ Cap (φ a) (c l)
  have hpair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (∃ p ∈ K ×ˢ K, B p a) ∨ (∃ p ∈ K ×ˢ K, B p b) := by
    intro a ha b hb hab
    obtain ⟨I, J, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩, hIJ⟩ := hTK a ha b hb hab
    have h3 := hno _ hy _ hz
    unfold Compat at h3
    push Not at h3
    obtain ⟨i, hi, j, hj, hij, l, hl, hli, hlj⟩ := h3
    have hin : ∀ i ∈ mask c (φ a, y) ∩ mask c (φ b, z),
        i ∈ K ∧ Cap (φ a) (c i) ∧ Cap (φ b) (c i) := by
      intro i hi
      obtain ⟨h4, h5⟩ := mem_inter.1 hi
      have h6 := (mem_filter.1 h4).2
      have h7 := (mem_filter.1 h5).2
      exact ⟨hIJ (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, h6.1⟩, mem_filter.2 ⟨mem_univ _, h7.1⟩⟩),
        h6.2, h7.2⟩
    obtain ⟨hiK, hia, hib⟩ := hin i hi
    obtain ⟨hjK, -, -⟩ := hin j hj
    rcases mem_union.1 hl with h4 | h4
    · exact Or.inl ⟨(i, j), mem_product.2 ⟨hiK, hjK⟩, hij, l, hli, hlj, hia, (mem_filter.1 h4).2.2⟩
    · exact Or.inr ⟨(i, j), mem_product.2 ⟨hiK, hjK⟩, hij, l, hli, hlj, hib, (mem_filter.1 h4).2.2⟩
  have hbad : C ^ 2 * h ≤ #{a ∈ T | ∃ p ∈ K ×ˢ K, B p a} := by
    have h3 := card_filter_add_card_filter_not (s := T) (fun a => ∃ p ∈ K ×ˢ K, B p a)
    have h4 : #{a ∈ T | ¬ ∃ p ∈ K ×ˢ K, B p a} ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      by_contra hab
      rcases hpair a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab with h5 | h5
      · exact (mem_filter.1 ha).2 h5
      · exact (mem_filter.1 hb).2 h5
    omega
  have hpig : ∃ p ∈ K ×ˢ K, h ≤ #{a ∈ T | B p a} := by
    by_contra hsmall
    push Not at hsmall
    have h3 : ({a ∈ T | ∃ p ∈ K ×ˢ K, B p a} : Finset _) ⊆
        (K ×ˢ K).biUnion fun p => {a ∈ T | B p a} := by
      intro a ha
      obtain ⟨h4, p, hp, h5⟩ := mem_filter.1 ha
      exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨h4, h5⟩⟩
    have h4 := (card_le_card h3).trans
      (card_biUnion_le_card_mul (K ×ˢ K) _ (h - 1) fun p hp => Nat.le_sub_one_of_lt (hsmall p hp))
    rw [card_product] at h4
    have h5 : #K * #K * (h - 1) ≤ C ^ 2 * (h - 1) := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hKc hKc)
    have h6 : C ^ 2 * (h - 1) < C ^ 2 * h := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    omega
  obtain ⟨p, -, hp⟩ := hpig
  obtain ⟨H, hHs, hHc⟩ := exists_subset_card_eq hp
  obtain ⟨a₀, ha₀⟩ : H.Nonempty := card_pos.1 (by omega)
  obtain ⟨hne, l, hl1, hl2, -, -⟩ := (mem_filter.1 (hHs ha₀)).2
  obtain ⟨a, ha, hna⟩ := hφ (c l, c p.1) (mem_filter.2 ⟨mem_univ _, hnear l p.1 hl1⟩) H hHc
  obtain ⟨-, m, hm1, hm2, hc1, hc2⟩ := (mem_filter.1 (hHs ha)).2
  have hlm : l = m := by
    by_contra hlm
    exact hsq l m p.1 p.2 hlm hne hl1 hl2 hm1 hm2
  subst hlm
  exact hna ⟨hc2, hc1⟩

end

section

def glue {A V : Type} (GA : SimpleGraph A) (Γ : SimpleGraph V) (n : ℕ) (M : A → Finset V) :
    SimpleGraph (A ⊕ (V × Fin n)) where
  Adj
    | .inl a, .inl b => GA.Adj a b
    | .inr u, .inr v => Γ.Adj u.1 v.1 ∧ u.2 = v.2
    | .inl a, .inr v => v.1 ∈ M a
    | .inr v, .inl a => v.1 ∈ M a
  symm := ⟨by
    rintro (a | u) (b | v) h
    · exact GA.adj_symm h
    · exact h
    · exact h
    · exact ⟨Γ.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | u) h
    · exact GA.loopless.irrefl a h
    · exact Γ.loopless.irrefl u.1 h.1⟩

theorem split : ∀ σ : Fin 3 → Fin 2 → Bool,
    (∃ s, ∃ a b c, σ 0 a = s ∧ σ 1 b = s ∧ σ 2 c = s) ∨
    (∃ s, ∃ i j, i ≠ j ∧ ∀ a, σ i a = s ∧ σ j a = s) ∨
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (∀ a, σ i a = true) ∧ (∀ a, σ k a = false) ∧
      ∃ a b, σ j a = true ∧ σ j b = false := by
  decide

theorem glue_free {A V : Type} (GA : SimpleGraph A) (Γ : SimpleGraph V) (n : ℕ)
    (M : A → Finset V) (h1 : NoTriangle GA) (h2 : NoSquare GA) (h3 : NoTriangle Γ)
    (h4 : NoSquare Γ) (h5 : ∀ a b, GA.Adj a b → Compat Γ (M a) (M b)) :
    octahedron.Free (glue GA Γ n M) := by
  rintro ⟨f⟩
  have adj : ∀ i j a b, i ≠ j → (glue GA Γ n M).Adj (f ⟨i, a⟩) (f ⟨j, b⟩) := fun i j a b h =>
    f.toHom.map_adj (by simpa [octahedron] using h)
  have ne : ∀ i, f ⟨i, 0⟩ ≠ f ⟨i, 1⟩ := fun i h => by
    have := f.injective h
    simp at this
  rcases split (fun i a => (f ⟨i, a⟩).isLeft) with ⟨s, a, b, c, ha, hb, hc⟩ | ⟨s, i, j, hij, h⟩ |
    ⟨i, j, k, hij, hjk, hik, hi, hk, a, b, ha, hb⟩
  · have q1 := adj 0 1 a b (by decide)
    have q2 := adj 1 2 b c (by decide)
    have q3 := adj 0 2 a c (by decide)
    revert ha hb hc q1 q2 q3
    generalize f ⟨0, a⟩ = x
    generalize f ⟨1, b⟩ = y
    generalize f ⟨2, c⟩ = z
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> cases s <;>
      simp only [Sum.isLeft, reduceCtorEq, false_implies, implies_true, true_implies]
    · exact fun q1 q2 q3 => h1 _ _ _ q1 q2 q3
    · exact fun q1 q2 q3 => h3 _ _ _ q1.1 q2.1 q3.1
  · have q1 := adj i j 0 0 hij
    have q2 := adj i j 0 1 hij
    have q3 := adj i j 1 0 hij
    have q4 := adj i j 1 1 hij
    have e1 := ne i
    have e2 := ne j
    obtain ⟨r1, r2⟩ := h 0
    obtain ⟨r3, r4⟩ := h 1
    revert r1 r2 r3 r4 e1 e2 q1 q2 q3 q4
    generalize f ⟨i, 0⟩ = x
    generalize f ⟨i, 1⟩ = y
    generalize f ⟨j, 0⟩ = z
    generalize f ⟨j, 1⟩ = w
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      rcases w with w | w <;> cases s <;>
      simp only [Sum.isLeft, reduceCtorEq, false_implies, implies_true, true_implies]
    · intro q1 q2 q3 q4 e1 e2
      exact h2 x y z w (fun h => e1 (by rw [h])) (fun h => e2 (by rw [h])) q1 q2 q3 q4
    · intro q1 q2 q3 q4 e1 e2
      refine h4 x.1 y.1 z.1 w.1 (fun h => e1 ?_) (fun h => e2 ?_) q1.1 q2.1 q3.1 q4.1
      · rw [Prod.ext h (q1.2.trans q3.2.symm)]
      · rw [Prod.ext h (q1.2.symm.trans q2.2)]
  · have q1 := adj i j 0 a hij
    have q2 := adj i j 0 b hij
    have q3 := adj i k 0 0 hik
    have q4 := adj i k 0 1 hik
    have q5 := adj j k a 0 hjk
    have q6 := adj j k a 1 hjk
    have q7 := adj j k b 0 hjk
    have q8 := adj j k b 1 hjk
    have e := ne k
    have r1 := hi 0
    have r2 := hk 0
    have r3 := hk 1
    revert ha hb q1 q2 q3 q4 q5 q6 q7 q8 e r1 r2 r3
    generalize f ⟨i, 0⟩ = x
    generalize f ⟨j, a⟩ = y
    generalize f ⟨j, b⟩ = z
    generalize f ⟨k, 0⟩ = u
    generalize f ⟨k, 1⟩ = v
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      rcases u with u | u <;> rcases v with v | v <;>
      simp only [Sum.isLeft, reduceCtorEq, false_implies, implies_true, true_implies]
    intro q1 q2 q3 q4 q5 q6 q7 q8 e
    refine h5 x y q1 u.1 (mem_inter.2 ⟨q3, q5⟩) v.1 (mem_inter.2 ⟨q4, q6⟩)
      (fun h => e ?_) z.1 (mem_union_left _ q2) ⟨q7.1, q8.1⟩
    rw [Prod.ext h (q7.2.symm.trans q8.2)]

theorem glue_indep {A V : Type} [Fintype A] [Fintype V] (GA : SimpleGraph A) (Γ : SimpleGraph V)
    (n : ℕ) (M : A → Finset V) {α β : ℝ} (h1 : ∀ S : Finset A, GA.IsIndepSet S → (#S : ℝ) ≤ α)
    (h2 : ∀ S : Finset V, Γ.IsIndepSet S → (#S : ℝ) ≤ β) (S : Finset (A ⊕ (V × Fin n)))
    (hS : (glue GA Γ n M).IsIndepSet S) : (#S : ℝ) ≤ α + β * n := by
  rw [← card_toLeft_add_card_toRight, Nat.cast_add]
  refine add_le_add (h1 _ fun a ha b hb hab h => ?_) ?_
  · exact hS (mem_toLeft.1 ha) (mem_toLeft.1 hb) (fun h => hab (Sum.inl.inj h)) h
  · have h3 : #S.toRight = ∑ t : Fin n, #{v : V | (v, t) ∈ S.toRight} := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun t _ => ?_
      refine card_bij' (fun x _ => x.1) (fun v _ => (v, t)) ?_ ?_ ?_ ?_
      · rintro ⟨v, r⟩ h
        obtain ⟨h', h''⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨mem_univ _, h'' ▸ h'⟩
      · intro v h
        exact mem_filter.2 ⟨(mem_filter.1 h).2, rfl⟩
      · rintro ⟨v, r⟩ h
        exact Prod.ext rfl (mem_filter.1 h).2.symm
      · intro v h
        rfl
    rw [h3, Nat.cast_sum]
    refine (sum_le_sum fun t _ => h2 _ fun a ha b hb hab h => ?_).trans
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])
    have ha := mem_toRight.1 (mem_filter.1 ha).2
    have hb := mem_toRight.1 (mem_filter.1 hb).2
    exact hS ha hb (fun h => hab (congrArg Prod.fst (Sum.inr.inj h))) ⟨h, rfl⟩

theorem glue_edges {A V : Type} [Fintype A] [Fintype V] (GA : SimpleGraph A) (Γ : SimpleGraph V)
    (n : ℕ) (M : A → Finset V) : (∑ a, #(M a)) * n ≤ #(glue GA Γ n M).edgeFinset := by
  have h1 : (∑ a, #(M a)) * n = #(univ.sigma fun a => M a ×ˢ (univ : Finset (Fin n))) := by
    rw [card_sigma, sum_mul]
    simp
  rw [h1]
  refine card_le_card_of_injOn (fun x => s(Sum.inl x.1, Sum.inr x.2)) (fun x hx => ?_) ?_
  · have := (mem_product.1 (mem_sigma.1 hx).2).1
    rw [mem_coe, mem_edgeFinset, mem_edgeSet]
    exact this
  · rintro ⟨a, u⟩ _ ⟨b, v⟩ _ h
    simpa using h

theorem four_zero {V : Type} [Fintype V] (v : V) :
    4 * #{y : V → Fin 4 | y v = 0} = 4 ^ Fintype.card V := by
  have h1 : ∀ i : Fin 4, #{y : V → Fin 4 | y v = i} = #{y : V → Fin 4 | y v = 0} := fun i => by
    refine card_bij' (fun y _ => Function.update y v 0) (fun y _ => Function.update y v i) ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp [← hy]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp [← hy]
  have h2 := card_eq_sum_card_fiberwise (f := fun y : V → Fin 4 => y v) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_fun] at h2
  exact h2.symm

theorem mask_mass (hC : CubeCap) {h : ℕ} (h1 : 1 ≤ h) {V : Type} [Fintype V] (c : V → Cube h) :
    3 / 128 * (Fintype.card (Cube h × (V → Fin 4)) * Fintype.card V : ℝ) ≤
      ((∑ w, #(mask c w) : ℕ) : ℝ) := by
  have e1 : ∑ w, #(mask c w) = ∑ v, #{w : Cube h × (V → Fin 4) | w.2 v = 0 ∧ Cap w.1 (c v)} := by
    simp only [mask, card_filter]
    exact sum_comm
  have e2 : ∀ v, 3 / 128 * (Fintype.card (Cube h × (V → Fin 4)) : ℝ) ≤
      (#{w : Cube h × (V → Fin 4) | w.2 v = 0 ∧ Cap w.1 (c v)} : ℝ) := fun v => by
    have e3 : ({w : Cube h × (V → Fin 4) | w.2 v = 0 ∧ Cap w.1 (c v)} : Finset _) =
        ({x : Cube h | Cap x (c v)} : Finset _) ×ˢ ({y : V → Fin 4 | y v = 0} : Finset _) := by
      ext w
      simp [and_comm]
    have e4 : (4 : ℝ) * #{y : V → Fin 4 | y v = 0} = 4 ^ Fintype.card V := by
      exact_mod_cast four_zero v
    have e5 := hC h h1 (c v)
    rw [e3, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have e6 : (0 : ℝ) ≤ #{y : V → Fin 4 | y v = 0} := Nat.cast_nonneg _
    rw [← e4]
    nlinarith
  rw [e1, Nat.cast_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => e2 v)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem assemble (hR : Sparse) (ε : ℝ) (he : 0 < ε) (V Ω : Type) [Fintype V] [Nonempty V]
    [Fintype Ω] [Nonempty Ω] (Γ : SimpleGraph V) (M : Ω → Finset V) (g2 : NoTriangle Γ)
    (g3 : NoSquare Γ) (g4 : ∀ S : Finset V, Γ.IsIndepSet S → (#S : ℝ) ≤ 4 * ε * Fintype.card V)
    (hP : ∀ S : Finset Ω, ε * Fintype.card Ω ≤ (#S : ℝ) →
      ∃ w ∈ S, ∃ z ∈ S, Compat Γ (M w) (M z))
    (hM : 3 / 128 * (Fintype.card Ω * Fintype.card V : ℝ) ≤ ((∑ w, #(M w) : ℕ) : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ W : Type, ∃ _ : Fintype W, ∃ G : SimpleGraph W,
      Fintype.card W = 2 * (k * r) ∧ octahedron.Free G ∧
      3 / 128 * ((k : ℝ) * r) ^ 2 ≤ #G.edgeFinset ∧
      ∀ S : Finset W, G.IsIndepSet S → (#S : ℝ) ≤ 8 * ε * (k * r) := by
  obtain ⟨t₀, hT⟩ := hR Ω (fun w z => Compat Γ (M w) (M z)) ε he
    (fun w z hwz i hi j hj hij l hl => hwz i (by rwa [inter_comm]) j (by rwa [inter_comm]) hij l
      (by rwa [union_comm])) hP
  have w1 : 1 ≤ Fintype.card Ω := Fintype.card_pos
  have v1 : 1 ≤ Fintype.card V := Fintype.card_pos
  refine ⟨Fintype.card V * Fintype.card Ω, Nat.mul_pos v1 w1, t₀, fun r hr => ?_⟩
  obtain ⟨GA, a1, a2, a3, a4⟩ := hT (Fintype.card V * r) (hr.trans (Nat.le_mul_of_pos_left r v1))
  refine ⟨(Ω × Fin (Fintype.card V * r)) ⊕ (V × Fin (Fintype.card Ω * r)), inferInstance,
    glue GA Γ (Fintype.card Ω * r) fun a => M a.1, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  · exact glue_free _ _ _ _ a2 a3 g2 g3 fun a b => a1 a b
  · refine le_trans ?_ (Nat.cast_le.2 (glue_edges GA Γ (Fintype.card Ω * r) fun a => M a.1))
    have e1 : ∑ a : Ω × Fin (Fintype.card V * r), #(M a.1) =
        (∑ w, #(M w)) * (Fintype.card V * r) := by
      rw [Fintype.sum_prod_type, sum_mul]
      exact sum_congr rfl fun w _ => by simp [mul_comm]
    rw [e1]
    push_cast at hM ⊢
    have e3 : (0 : ℝ) ≤ (Fintype.card V * r) * (Fintype.card Ω * r) := by positivity
    calc _ = 3 / 128 * ((Fintype.card Ω : ℝ) * Fintype.card V) *
          ((Fintype.card V * r) * (Fintype.card Ω * r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM e3
      _ = _ := by ring
  · intro S hS
    refine (glue_indep GA Γ _ _ a4 g4 S hS).trans (le_of_eq ?_)
    push_cast
    ring

theorem near_symm (ε : ℝ) {h : ℕ} (c d : Cube h) (H : Near ε c d) : Near ε d c := by
  have : agree d c = agree c d := by simp only [agree, eq_comm]
  rwa [Near, this]

theorem gamma (hR : Sparse) (hN : CubeNear) (ε : ℝ) (he : 0 < ε) (h : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (Γ : SimpleGraph V) (c : V → Cube h),
      (∀ u v, Γ.Adj u v → Near ε (c u) (c v)) ∧ NoTriangle Γ ∧ NoSquare Γ ∧
        ∀ S : Finset V, Γ.IsIndepSet S → (#S : ℝ) ≤ 4 * ε * Fintype.card V := by
  obtain ⟨L₀, hL⟩ := hR (Cube h) (Near ε) ε he (near_symm ε) (fun S hS => hN h ε he S (by
    rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at hS))
  obtain ⟨Γ, g1, g2, g3, g4⟩ := hL (L₀ + 1) (Nat.le_succ _)
  refine ⟨Cube h × Fin (L₀ + 1), inferInstance, inferInstance, Γ, Prod.fst, g1, g2, g3,
    fun S hS => (g4 S hS).trans (le_of_eq ?_)⟩
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]

theorem build (hR : Sparse) (hN : CubeNear) (hC : CubeCap) (hP : Profiles) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ W : Type, ∃ _ : Fintype W, ∃ G : SimpleGraph W,
      Fintype.card W = 2 * (k * r) ∧ octahedron.Free G ∧
      3 / 128 * ((k : ℝ) * r) ^ 2 ≤ #G.edgeFinset ∧
      ∀ S : Finset W, G.IsIndepSet S → (#S : ℝ) ≤ 8 * ε * (k * r) := by
  obtain ⟨h, h1, hP⟩ := hP ε he
  obtain ⟨V, _, _, Γ, c, g1, g2, g3, g4⟩ := gamma hR hN ε he h
  exact assemble hR ε he V (Cube h × (V → Fin 4)) Γ (mask c) g2 g3 g4 (hP V Γ c g3 g1)
    (mask_mass hC h1 c)

theorem not_erdos_579 : ¬ (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), octahedron.Free G →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          c * n ≤ (G.indepNum : ℝ)) := by
  intro H
  obtain ⟨c, c0, H⟩ := H (1 / 200) (by norm_num)
  obtain ⟨n₀, H⟩ := eventually_atTop.1 H
  obtain ⟨k, k1, r₀, B⟩ := build sparse cube_near cube_cap (profiles_of cube_edge (kernel (pair_of two_infl))) (c / 8) (by positivity)
  obtain ⟨W, _, G, w1, w2, w3, w4⟩ := B (max r₀ (max n₀ 1)) (le_max_left _ _)
  set r := max r₀ (max n₀ 1) with hr
  have r1 : n₀ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have r2 : 1 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have m1 : r ≤ k * r := Nat.le_mul_of_pos_left r k1
  have m0 : (0 : ℝ) < k * r := by exact_mod_cast (Nat.mul_pos k1 r2)
  have e : Fin (2 * (k * r)) ≃ W := (Fintype.equivFinOfCardEq w1).symm
  have i : G.comap e ≃g G := ⟨e, Iff.rfl⟩
  have h1 := H (2 * (k * r)) (by omega) (G.comap e)
    (fun h => w2 (h.trans ⟨i.toEmbedding.toCopy⟩)) (by
      refine le_trans ?_ (w3.trans (Nat.cast_le.2 (le_of_eq ?_)))
      · push_cast
        nlinarith
      · convert i.card_edgeFinset_eq.symm)
  obtain ⟨S, s1, s2⟩ := (G.comap e).exists_isNIndepSet_indepNum
  have h2 := w4 (S.map e.toEmbedding) (by
    intro a ha b hb hab h
    rw [coe_map] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact s1 hx hy (fun h => hab (by rw [h])) h)
  rw [card_map, s2] at h2
  push_cast at h1
  nlinarith

end

end Erdos579.OctahedronFree
