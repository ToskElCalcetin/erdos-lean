import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open Finset SimpleGraph
open scoped Classical

namespace Erdos583.SmallDenseSet

def Splits {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (w : ∀ i, G.Walk (a i) (b i)),
    (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ ∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges

noncomputable def p {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Splits G k}

def RobustOut {V : Type*} [Fintype V] (D : V → V → Prop) (ν τ : ℝ) : Prop :=
  ∀ X : Finset V, τ * Fintype.card V ≤ #X → (#X : ℝ) ≤ (1 - τ) * Fintype.card V →
    (#X : ℝ) + ν * Fintype.card V ≤ #{v : V | ν * Fintype.card V ≤ (#{u ∈ X | D u v} : ℝ)}

def KuhnOsthus : Prop :=
  ∀ α : ℝ, 0 < α → ∃ τ : ℝ, 0 < τ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ τ → ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] (D : V → V → Prop) (r : ℕ),
      n₀ ≤ Fintype.card V → (∀ v, ¬ D v v) → α * Fintype.card V ≤ r →
      (∀ v, #{u : V | D v u} = r ∧ #{u : V | D u v} = r) → RobustOut D ν τ →
      ∃ σ : Fin r → Equiv.Perm V, (∀ i, (σ i).IsCycle ∧ (σ i).support = univ) ∧
        (∀ i u, D u (σ i u)) ∧ ∀ u v, D u v → ∃! i, σ i u = v

def Grande (Λ : ℝ) (n N : ℕ) : Prop :=
  Λ ≤ Real.log n ∧ Λ * Real.log n ^ 10 * N ≤ n ∧ Λ * ((n : ℝ) * Real.log n) ^ 5 ≤ (N : ℝ) ^ 6

section

section Listas
variable {X : Type*}

noncomputable def en (z : Option X) (l : List X) : ℕ :=
  (if l.head? = z then 1 else 0) + if l.getLast? = z then 1 else 0

noncomputable def lk (t : X) (e : Sym2 X) (z : Option X) : ℕ :=
  if z.map (s(t, ·)) = some e then 1 else 0

noncomputable def ed (e : Sym2 X) : List X → ℕ
  | [] => 0
  | x :: l => ed e l + lk x e l.head?

noncomputable def tot (f : List X → ℕ) (M : Multiset (List X)) : ℕ := (M.map f).sum

@[simp] theorem tot_cons (f : List X → ℕ) (l M) : tot f (l ::ₘ M) = f l + tot f M := by simp [tot]

theorem ed_append (e : Sym2 X) (A B : List X) (t : X) :
    ed e (A ++ t :: B) = ed e A + ed e B + lk t e A.getLast? + lk t e B.head? := by
  induction A with
  | nil => simp [ed, lk]
  | cons x A ih =>
    rcases A with _ | ⟨y, A⟩
    · simp [ed, lk, Sym2.eq_swap]; ring
    · simp only [List.cons_append, List.getLast?_cons_cons, ed, List.head?_cons] at ih ⊢
      omega

theorem ed_reverse (e : Sym2 X) (l : List X) : ed e l.reverse = ed e l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.reverse_cons, ed_append, ih]; simp [ed, lk]

theorem en_reverse (z : Option X) (l : List X) : en z l.reverse = en z l := by
  simp [en, add_comm]

theorem orient {z : Option X} {l : List X} (h : en z l ≠ 0) :
    ∃ A : List X, A.getLast? = z ∧ (∀ x, A.count x = l.count x) ∧ (∀ y, en y A = en y l) ∧
      ∀ e, ed e A = ed e l := by
  by_cases h' : l.getLast? = z
  · exact ⟨l, h', by simp⟩
  · refine ⟨l.reverse, ?_, by simp [en_reverse, ed_reverse]⟩
    simp only [en, h', ite_false, add_zero, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    simpa using h

theorem join {z y : Option X} {P Q : List X} (M : Multiset (List X)) (t : X)
    (hz : en z P ≠ 0) (hy : en y Q ≠ 0) :
    ∃ N : Multiset (List X), N.card = M.card + 1 ∧
      (∀ x, tot (List.count x) N = tot (List.count x) (P ::ₘ Q ::ₘ M) + if t = x then 1 else 0) ∧
      (∀ x, tot (en (some x)) N + ((if z = some x then 1 else 0) + if y = some x then 1 else 0) =
        tot (en (some x)) (P ::ₘ Q ::ₘ M) +
          if t = x then (if z = none then 1 else 0) + (if y = none then 1 else 0) else 0) ∧
      ∀ e, tot (ed e) N = tot (ed e) (P ::ₘ Q ::ₘ M) + (lk t e z + lk t e y) := by
  obtain ⟨A, rfl, h1, h2, h3⟩ := orient hz
  obtain ⟨B, rfl, h4, h5, h6⟩ := orient hy
  refine ⟨(A ++ t :: B.reverse) ::ₘ M, by simp, fun x => ?_, fun x => ?_, fun e => ?_⟩
  · simp [← h1, ← h4, List.count_cons]; ring
  · simp only [tot_cons, ← h2, ← h5]
    rcases A.eq_nil_or_concat with rfl | ⟨A, a, rfl⟩ <;>
    rcases B.eq_nil_or_concat with rfl | ⟨B, b, rfl⟩ <;> simp [en, List.getLast?_cons] <;>
    split_ifs <;> omega
  · simp [ed_append, ed_reverse, ← h3, ← h6]; ring
end Listas

section Eleccion
theorem hall {α β : Type*} [Fintype α] [Fintype β] (W : α → β → ℕ) (C : Finset β) {d : ℕ}
    (hd : 0 < d) (rows : ∀ a, ∑ b ∈ C, W a b = d) (cols : ∀ b ∈ C, ∑ a, W a b = d) :
    ∃ f : α → β, f.Injective ∧ (∀ a, W a (f a) ≠ 0) ∧ ∀ b, b ∈ C ↔ ∃ a, f a = b := by
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun a => {b ∈ C | W a b ≠ 0}).1 fun s => by
    refine Nat.le_of_mul_le_mul_right ?_ hd
    calc #s * d = ∑ a ∈ s, ∑ b ∈ s.biUnion fun a => {b ∈ C | W a b ≠ 0}, W a b := by
          rw [← smul_eq_mul, ← sum_const]
          refine sum_congr rfl fun a ha => ?_
          rw [← rows a, ← sum_filter_ne_zero]
          refine sum_subset (subset_biUnion_of_mem (fun a => {b ∈ C | W a b ≠ 0}) ha) ?_
          simp; tauto
      _ ≤ ∑ b ∈ s.biUnion fun a => {b ∈ C | W a b ≠ 0}, ∑ a, W a b := by
          rw [sum_comm]; gcongr; exact subset_univ s
      _ = _ := by
          rw [sum_congr rfl fun b hb => cols b (by simp at hb; tauto)]; simp
  simp only [mem_filter] at h
  refine ⟨f, hf, fun a => (h a).2, fun b => ?_⟩
  have : univ.image f = C := by
    refine eq_of_subset_of_card_le (by simp [subset_iff]; exact fun a => (h a).1) ?_
    rw [card_image_of_injective _ hf]
    refine Nat.le_of_mul_le_mul_right ?_ hd
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl cols, sum_comm, sum_congr rfl fun a _ => rows a]
    simp
  simp [← this]

variable {X ι : Type*}

theorem en_le (x : X) (l : List X) : en (some x) l ≤ 2 * l.count x := by
  by_cases h : x ∈ l
  · have := List.count_pos_iff.2 h
    unfold en; split_ifs <;> omega
  · have h1 : l.head? ≠ some x := fun h' => h (List.mem_of_head? h')
    have h2 : l.getLast? ≠ some x := fun h' => h (List.mem_of_getLast? h')
    simp [en, h1, h2]

theorem tot_eq (f : List X → ℕ) (M : Multiset (List X)) : tot f M = ∑ q : M, f q := by
  rw [tot, ← Multiset.map_univ]; rfl

theorem sum_en [Fintype X] (R : Finset X) (l : List X) (h : ∀ x ∈ R, l.count x = 0) :
    ∑ x ∈ Rᶜ, en (some x) l + en none l = 2 := by
  have : ∑ z, en z l = 2 := by simp [en, sum_add_distrib]
  rw [Fintype.sum_option, ← sum_add_sum_compl R,
    sum_eq_zero fun x hx => by have := en_le x l; rw [h x hx] at this; omega] at this
  omega

theorem choice [Fintype X] [Fintype ι] (K : SimpleGraph X) (M : ι → Multiset (List X))
    (R : Finset X) {g : ℕ} (hR : #R = g + 2) (hX : Fintype.card X = 2 * Fintype.card ι + 2)
    (card : ∀ i, (M i).card = g + 2) (occ : ∀ i, ∀ x ∈ R, tot (List.count x) (M i) = 0)
    (ends : ∀ x ∉ R, ∑ i, tot (en (some x)) (M i) = #{t ∈ R | K.Adj t x})
    (miss : ∀ t ∈ R, ∃ h ∉ R, ∀ x, K.Adj t x ↔ x ≠ t ∧ x ≠ h) :
    ∃ t ∈ R, ∃ z y : ι → Option X,
      (∀ i, ∃ P Q N, M i = P ::ₘ Q ::ₘ N ∧ en (z i) P ≠ 0 ∧ en (y i) Q ≠ 0) ∧
      ∀ x, ∑ i, ((if z i = some x then 1 else 0) + if y i = some x then 1 else 0) =
        if x ∉ R ∧ K.Adj t x then 1 else 0 := by
  have count : ∀ i, ∀ q : M i, ∀ x ∈ R, (q : List X).count x = 0 := fun i q x hx => by
    have := occ i x hx
    rw [tot_eq] at this
    exact sum_eq_zero_iff.1 this q (mem_univ q)
  have cmp : ∀ t ∈ R, #{x ∈ Rᶜ | ¬ K.Adj t x} = 1 := fun t ht => by
    obtain ⟨h, h1, h2⟩ := miss t ht
    rw [card_eq_one]
    refine ⟨h, ext fun x => ?_⟩
    simp only [h2, mem_filter, mem_compl, mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩; by_contra h5; exact h4 ⟨fun h6 => h3 (h6 ▸ ht), h5⟩
    · rintro rfl; exact ⟨h1, by simp⟩
  have tot2 : ∀ i, ∑ x ∈ Rᶜ, tot (en (some x)) (M i) + tot (en none) (M i) = 2 * (g + 2) :=
    fun i => by
    simp only [tot_eq]
    rw [sum_comm, ← sum_add_distrib, sum_congr rfl fun (q : M i) _ => sum_en R (q : List X) (count i q)]
    simp [card, mul_comm]
  have hmiss : ∑ x ∈ Rᶜ, #{t ∈ R | ¬ K.Adj t x} = g + 2 := by
    rw [← hR, card_eq_sum_ones R, ← sum_congr rfl cmp]
    simp only [card_filter]; exact sum_comm
  have hpart : ∀ x, #{t ∈ R | K.Adj t x} + #{t ∈ R | ¬ K.Adj t x} = g + 2 := fun x => by
    rw [card_filter_add_card_filter_not, hR]
  have hempty : ∑ i, tot (en none) (M i) = (g + 2) * (g + 1) := by
    have h1 := sum_congr rfl fun i (_ : i ∈ (univ : Finset ι)) => tot2 i
    rw [sum_add_distrib, sum_comm, sum_congr rfl fun x hx => ends x (mem_compl.1 hx)] at h1
    have h2 := sum_congr rfl fun x (_ : x ∈ Rᶜ) => hpart x
    rw [sum_add_distrib, hmiss] at h2
    have h3 := card_compl R
    have h4 := card_le_univ R
    simp only [sum_const, smul_eq_mul, card_univ] at h1 h2
    have h5 : #Rᶜ + (g + 2) = 2 * Fintype.card ι + 2 := by omega
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ι → ι → ℕ, ∀ i j, D i j = if i = j then g + 1 else 0 := ⟨_, fun _ _ => rfl⟩
  let W : Option (Σ i, M i) → X ⊕ (Fin (g + 1) ⊕ ι × Fin g) → ℕ
    | none, .inl x => #{t ∈ R | ¬ K.Adj t x} * (g + 1)
    | none, .inr _ => 0
    | some q, .inl x => en (some x) (q.2 : List X) * (g + 1)
    | some q, .inr (.inl _) => en none (q.2 : List X)
    | some q, .inr (.inr k) => D q.1 k.1

  obtain ⟨f, hf, hW, hC⟩ := hall W (Rᶜ.disjSum univ) (d := (g + 2) * (g + 1)) (by positivity)
    (by
      rintro (_ | ⟨i, q⟩)
      · simp [W, ← sum_mul, hmiss]
      · have := sum_en R q (count i q)
        simp only [W, sum_disjSum, ← sum_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [hD]
        nlinarith)
    (by
      rintro (x | k | ⟨j, k⟩) hx
      · have h1 := ends x (by simpa using hx)
        have h2 := hpart x
        simp only [W, Fintype.sum_option, Fintype.sum_sigma, ← sum_mul, ← tot_eq, h1, ← add_mul]
        rw [add_comm, h2]
      · simp only [W, Fintype.sum_option, Fintype.sum_sigma, ← tot_eq, hempty, zero_add]
      · simp only [W, Fintype.sum_option, Fintype.sum_sigma]
        simp [hD, card])
  have hW0 : ∀ {i j k} {q : M i}, f (some ⟨i, q⟩) = .inr (.inr (j, k)) → i = j := fun {i j k q} h => by
    have := hW (some ⟨i, q⟩)
    rw [h] at this
    by_contra h'
    exact this (by simp [W, hD, h'])
  have key : ∀ i, ∃ P Q : M i, P ≠ Q ∧ (∀ k, f (some ⟨i, P⟩) ≠ .inr (.inr k)) ∧
      (∀ k, f (some ⟨i, Q⟩) ≠ .inr (.inr k)) ∧
      ∀ q, q ≠ P → q ≠ Q → ∃ k, f (some ⟨i, q⟩) = .inr (.inr k) := fun i => by
    have h1 : ∀ k, ∃ q : M i, f (some ⟨i, q⟩) = .inr (.inr (i, k)) := fun k => by
      obtain ⟨_ | ⟨j, q⟩, h⟩ := (hC (.inr (.inr (i, k)))).1 (by simp)
      · exact absurd (h ▸ hW none) (by simp [W])
      · obtain rfl := hW0 h
        exact ⟨q, h⟩
    choose φ hφ using h1
    have h2 : φ.Injective := fun a b h => by
      have := (hφ a).symm.trans (h ▸ hφ b)
      simpa using this
    have h3 : #(univ.image φ)ᶜ = 2 := by
      rw [card_compl, card_image_of_injective _ h2, Multiset.card_coe, card]; simp
    obtain ⟨P, Q, h4, h5⟩ := card_eq_two.1 h3
    have h6 : ∀ q, q ∈ ({P, Q} : Finset (M i)) → ∀ k, f (some ⟨i, q⟩) ≠ .inr (.inr k) := by
      rintro q hq ⟨j, k⟩ h
      obtain rfl := hW0 h
      have := hf (h.trans (hφ k).symm)
      rw [← h5] at hq
      simp at this hq
      exact hq k this.symm
    refine ⟨P, Q, h4, h6 P (by simp), h6 Q (by simp), fun q h7 h8 => ?_⟩
    have : q ∉ (univ.image φ)ᶜ := by rw [h5]; simp [h7, h8]
    simp only [mem_compl, mem_image, mem_univ, true_and, not_not] at this
    obtain ⟨k, rfl⟩ := this
    exact ⟨_, hφ k⟩
  choose P Q hPQ hP hQ hrest using key
  obtain ⟨x₀, hx₀⟩ : ∃ x, f none = .inl x := by
    rcases h : f none with x | x
    · exact ⟨x, rfl⟩
    · exact absurd (h ▸ hW none) (by simp [W])
  have hx₁ : x₀ ∉ R := by simpa using (hC (.inl x₀)).2 ⟨_, hx₀⟩
  obtain ⟨t, ht⟩ : ∃ t, t ∈ ({t ∈ R | ¬ K.Adj t x₀} : Finset X) := by
    have := hx₀ ▸ hW none
    exact card_pos.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul this))
  rw [mem_filter] at ht
  let e : X ⊕ (Fin (g + 1) ⊕ ι × Fin g) → Option X := Sum.elim some fun _ => none
  have he : ∀ i (q : M i), (∀ k, f (some ⟨i, q⟩) ≠ .inr (.inr k)) →
      en (e (f (some ⟨i, q⟩))) (q : List X) ≠ 0 := fun i q hq => by
    have h1 := hW (some ⟨i, q⟩)
    rcases h : f (some ⟨i, q⟩) with x | k | k
    · rw [h] at h1; exact left_ne_zero_of_mul h1
    · rw [h] at h1; exact h1
    · exact absurd h (hq k)
  refine ⟨t, ht.1, fun i => e (f (some ⟨i, P i⟩)), fun i => e (f (some ⟨i, Q i⟩)), fun i => ?_,
    fun x => ?_⟩
  · have h1 : ({P i, Q i} : Finset (M i)).val.map (fun q : M i => (q : List X)) ≤
        univ.val.map (fun q : M i => (q : List X)) :=
      Multiset.map_le_map (val_le_iff.2 (subset_univ _))
    rw [Multiset.map_univ_coe, insert_val_of_notMem (by simpa using hPQ i)] at h1
    obtain ⟨N, h⟩ := Multiset.le_iff_exists_add.1 h1
    exact ⟨P i, Q i, N, by simpa using h, he i _ (hP i), he i _ (hQ i)⟩
  · have h2 : ∀ i, ((if e (f (some ⟨i, P i⟩)) = some x then 1 else 0) +
        if e (f (some ⟨i, Q i⟩)) = some x then 1 else 0) =
        ∑ q : M i, if f (some ⟨i, q⟩) = .inl x then 1 else 0 := fun i => by
      have h3 : ∀ b, e b = some x ↔ b = .inl x := by rintro (_ | _) <;> simp [e]
      simp only [h3]
      rw [← sum_subset (subset_univ {P i, Q i}), sum_pair (hPQ i)]
      intro q _ hq
      simp only [mem_insert, mem_singleton, not_or] at hq
      obtain ⟨k, hk⟩ := hrest i q hq.1 hq.2
      simp [hk]
    simp only [h2]
    by_cases hx : x ∈ R
    · have h1 : ∀ a, f a ≠ .inl x := fun a ha => by simpa [hx] using (hC (.inl x)).2 ⟨a, ha⟩
      simp [h1, hx]
    have h1 : ∑ a, (if f a = .inl x then 1 else 0) = 1 := by
      obtain ⟨a, ha⟩ := (hC (.inl x)).1 (by simpa using hx)
      rw [← ha]; simp [hf.eq_iff]
    rw [Fintype.sum_option, Fintype.sum_sigma, hx₀] at h1
    obtain ⟨h, h3, h4⟩ := miss t ht.1
    have h5 : x₀ = h := by_contra fun h5 => ht.2 ((h4 _).2 ⟨fun h6 => hx₁ (h6 ▸ ht.1), h5⟩)
    have h6 : x ≠ t := fun h6 => hx (h6 ▸ ht.1)
    subst h5
    by_cases h7 : x = x₀
    · subst h7; simpa [h4] using h1
    · simpa [h4, h6, h7, hx, Ne.symm h7] using h1
end Eleccion

section Paso
variable {X ι : Type*} [Fintype X] [Fintype ι]

omit [Fintype X] in
theorem lk_self (t x : X) (z : Option X) : lk t s(t, x) z = if z = some x then 1 else 0 := by
  rcases z with _ | z
  · simp [lk]
  · simp only [lk, Option.map_some, Option.some.injEq, Sym2.eq_iff]
    congr 1; rw [eq_iff_iff]; constructor
    · rintro (h | ⟨rfl, rfl⟩) <;> simp_all
    · simp +contextual

omit [Fintype X] in
theorem lk_ne {t x y : X} (z : Option X) (hx : x ≠ t) (hy : y ≠ t) : lk t s(x, y) z = 0 := by
  cases z <;> simp [lk, hx.symm, hy.symm]

omit [Fintype X] in
theorem tot_en_le (x : X) (M : Multiset (List X)) :
    tot (en (some x)) M ≤ 2 * tot (List.count x) M := by
  simp only [tot_eq, mul_sum]
  exact sum_le_sum fun q _ => en_le x q

structure St (K : SimpleGraph X) (w : X) (M : ι → Multiset (List X)) (R : Finset X) : Prop where
  card : ∀ i, (M i).card = #R
  occ : ∀ i x, tot (List.count x) (M i) ≤ if x ∈ R then 0 else 1
  occw : ∀ i, tot (List.count w) (M i) = 1
  ends : ∀ x ∉ R, ∑ i, tot (en (some x)) (M i) = #{t ∈ R | K.Adj t x}
  mult : ∀ x y, x ≠ w → y ≠ w →
    ∑ i, tot (ed s(x, y)) (M i) = if K.Adj x y ∧ x ∉ R ∧ y ∉ R then 1 else 0

theorem step (K : SimpleGraph X) (w : X) (M : ι → Multiset (List X)) (R : Finset X) {g : ℕ}
    (hR : #R = g + 2) (hX : Fintype.card X = 2 * Fintype.card ι + 2)
    (miss : ∀ t ∈ R, ∃ h ∉ R, ∀ x, K.Adj t x ↔ x ≠ t ∧ x ≠ h) (S : St K w M R) :
    ∃ t ∈ R, ∃ M' : ι → Multiset (List X), St K w M' (R.erase t) := by
  have occ : ∀ i, ∀ x ∈ R, tot (List.count x) (M i) = 0 := fun i x hx => by
    simpa [hx] using S.occ i x
  obtain ⟨t, ht, z, y, h1, h2⟩ := choice K M R hR hX (by simpa [hR] using S.card) occ S.ends miss
  have key : ∀ i, ∃ N : Multiset (List X), N.card = g + 1 ∧
      (∀ x, tot (List.count x) N = tot (List.count x) (M i) + if t = x then 1 else 0) ∧
      (∀ x, tot (en (some x)) N +
          ((if z i = some x then 1 else 0) + if y i = some x then 1 else 0) =
        tot (en (some x)) (M i) +
          if t = x then (if z i = none then 1 else 0) + (if y i = none then 1 else 0) else 0) ∧
      ∀ e, tot (ed e) N = tot (ed e) (M i) + (lk t e (z i) + lk t e (y i)) := fun i => by
    obtain ⟨P, Q, N, h3, h4, h5⟩ := h1 i
    obtain ⟨N', h6, h7⟩ := join N t h4 h5
    have := S.card i
    rw [h3, hR] at this
    simp at this
    exact ⟨N', by omega, h3 ▸ h7⟩
  choose M' m1 m2 m3 m4 using key

  refine ⟨t, ht, M', ⟨fun i => by rw [m1, card_erase_of_mem ht, hR]; rfl, fun i x => ?_, fun i => ?_,
    fun x hx => ?_, fun x y hx hy => ?_⟩⟩
  · rw [m2]
    have := S.occ i x
    by_cases h : t = x
    · subst h; simp [occ i t ht]
    · simpa [h, Ne.symm h] using this
  · rw [m2, S.occw]
    simp [show t ≠ w by rintro rfl; simpa [S.occw] using occ i t ht]
  · have h3 := sum_congr rfl fun i (_ : i ∈ (univ : Finset ι)) => m3 i x
    rw [sum_add_distrib, h2, sum_add_distrib] at h3
    by_cases hxt : t = x
    · subst hxt
      have h4 : ∑ i, tot (en (some t)) (M i) = 0 := sum_eq_zero fun i _ => by
        have := tot_en_le t (M i)
        rw [occ i t ht] at this; omega
      have h5 : ∑ v : Option X, ∑ i, ((if z i = v then 1 else 0) + if y i = v then 1 else 0) =
          2 * Fintype.card ι := by
        rw [sum_comm]; simp [sum_add_distrib, mul_comm]
      obtain ⟨h, h6, h7⟩ := miss t ht
      have h8 : ({x | x ∉ R ∧ K.Adj t x} : Finset X) = Rᶜ.erase h := by
        ext v
        simp only [h7, mem_filter, mem_univ, true_and, mem_erase, mem_compl]
        exact ⟨fun ⟨a, _, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, fun c => b (c ▸ ht), a⟩⟩
      have h9 : {t' ∈ R.erase t | K.Adj t' t} = R.erase t := filter_true_of_mem fun v hv => by
        obtain ⟨h', a, b⟩ := miss v (mem_of_mem_erase hv)
        exact (b t).2 ⟨(ne_of_mem_erase hv).symm, fun c => a (c ▸ ht)⟩
      rw [Fintype.sum_option] at h5
      simp only [h2] at h5
      rw [← card_filter, h8, card_erase_of_mem (by simpa using h6), card_compl, hX, hR] at h5
      have h10 : 0 < #Rᶜ := card_pos.2 ⟨h, by simpa using h6⟩
      rw [card_compl, hX, hR] at h10
      rw [h9, card_erase_of_mem ht, hR]
      simp [ht, h4] at h3
      omega
    · have hxR : x ∉ R := fun h => hx (mem_erase.2 ⟨Ne.symm hxt, h⟩)
      rw [S.ends x hxR] at h3
      rw [filter_erase]
      by_cases h : K.Adj t x
      · rw [card_erase_of_mem (by simp [ht, h])]
        simp [hxR, h, hxt] at h3; omega
      · rw [erase_eq_of_notMem (by simp [h])]
        simpa [hxR, h, hxt] using h3
  · simp only [m4]
    rw [sum_add_distrib, S.mult x y hx hy]
    by_cases hxt : x = t
    · subst hxt
      simp only [lk_self, h2]
      by_cases h : y = x
      · simp [h]
      · simp [ht, h]; simp [and_comm]
    by_cases hyt : y = t
    · subst hyt
      simp only [Sym2.eq_swap (a := x), lk_self, h2]
      simp [ht, hxt, K.adj_comm x, and_comm]
    · simp [lk_ne _ hxt hyt, hxt, hyt]
end Paso

section Final
variable {X ι : Type*} [Fintype X] [Fintype ι]

theorem last (K : SimpleGraph X) (w : X) (M : ι → Multiset (List X)) (t : X)
    (S : St K w M {t}) :
    ∃ L : ι → List X, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length ∧ w ∉ L i) ∧
      ∀ x y, x ≠ w → y ≠ w → ∑ i, ed s(x, y) (L i) = if K.Adj x y then 1 else 0 := by
  have key : ∀ i, ∃ A B : List X, M i = {A ++ w :: B} := fun i => by
    obtain ⟨l, hl⟩ := Multiset.card_eq_one.1 (by simpa using S.card i)
    have : l.count w = 1 := by simpa [hl, tot] using S.occw i
    obtain ⟨A, B, h⟩ := List.append_of_mem (List.count_pos_iff.1 (this ▸ Nat.one_pos))
    exact ⟨A, B, h ▸ hl⟩
  choose A B hM using key
  have occ : ∀ i x, (A i).count x + (B i).count x + (if w = x then 1 else 0) ≤
      if x = t then 0 else 1 := fun i x => by
    have := S.occ i x
    simp only [hM, tot, Multiset.map_singleton, Multiset.sum_singleton, List.count_append,
      List.count_cons, beq_iff_eq, mem_singleton] at this
    omega
  have hend : ∀ i x, x ≠ w → (if (B i).getLast? = some x then 1 else 0) +
      (if (A i).head? = some x then 1 else 0) = tot (en (some x)) (M i) := fun i x hx => by
    simp only [hM, tot, Multiset.map_singleton, Multiset.sum_singleton, en]
    rcases (A i) with _ | ⟨a, A⟩ <;> rcases (B i).eq_nil_or_concat with h | ⟨B, b, h⟩ <;>
      simp [h, hx.symm, List.getLast?_cons, add_comm]
  have hsum : ∀ x, x ≠ w → ∑ i, ((if (B i).getLast? = some x then 1 else 0) +
      if (A i).head? = some x then 1 else 0) = if K.Adj t x then 1 else 0 := fun x hx => by
    simp only [hend _ x hx]
    by_cases h : x = t
    · subst h
      simp only [K.irrefl, ite_false, sum_eq_zero_iff]
      intro i _
      have h1 := tot_en_le x (M i)
      have h2 := S.occ i x
      simp at h2
      omega
    · rw [S.ends x (by simpa using h), filter_singleton]; split_ifs <;> simp
  refine ⟨fun i => B i ++ t :: A i, fun i => ⟨?_, ?_, ?_⟩, fun x y hx hy => ?_⟩
  · refine List.nodup_iff_count_le_one.2 fun x => ?_
    have := occ i x
    simp only [List.count_append, List.count_cons, beq_iff_eq]
    by_cases h : x = t
    · rw [ite_eq_left h] at this; rw [ite_eq_left h.symm]; omega
    · rw [ite_eq_right h] at this; rw [ite_eq_right (Ne.symm h)]; omega
  · by_contra h
    have h1 : A i = [] ∧ B i = [] := by
      simp only [← List.length_eq_zero_iff]; simp at h; omega
    have h2 := S.ends w ?_
    · have h3 := single_le_sum (f := fun i => tot (en (some w)) (M i)) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      have h4 := card_filter_le ({t} : Finset X) fun t' => K.Adj t' w
      simp [hM, h1, tot, en] at h2 h3 h4
      omega
    · have := occ i w; simp at this ⊢; rintro rfl; simp at this
  · have := occ i w
    simp only [List.mem_append, List.mem_cons, not_or, ← List.count_eq_zero]
    simp at this
    split_ifs at this with h
    · omega
    · exact ⟨by omega, h, by omega⟩
  · have h1 := S.mult x y hx hy
    simp only [hM, tot, Multiset.map_singleton, Multiset.sum_singleton, ed_append, lk_ne _ hx hy,
      add_zero, mem_singleton] at h1
    simp only [ed_append, add_assoc, sum_add_distrib] at h1 ⊢
    rw [← add_assoc, add_comm (∑ i, ed _ (B i)), h1, ← sum_add_distrib]
    by_cases hxt : x = t
    · subst hxt; simp only [lk_self]; rw [hsum y hy]; simp
    by_cases hyt : y = t
    · subst hyt; simp only [Sym2.eq_swap (a := x), lk_self]; rw [hsum x hx]; simp [K.adj_comm x]
    · simp [lk_ne _ hxt hyt, hxt, hyt]

theorem detach (K : SimpleGraph X) (w : X) (hX : Fintype.card X = 2 * Fintype.card ι + 2)
    (R : Finset X) (hR : R.Nonempty) (M : ι → Multiset (List X))
    (miss : ∀ t ∈ R, ∃ h ∉ R, ∀ x, K.Adj t x ↔ x ≠ t ∧ x ≠ h) (S : St K w M R) :
    ∃ L : ι → List X, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length ∧ w ∉ L i) ∧
      ∀ x y, x ≠ w → y ≠ w → ∑ i, ed s(x, y) (L i) = if K.Adj x y then 1 else 0 := by
  obtain ⟨g, hg⟩ : ∃ g, #R = g + 1 := ⟨#R - 1, by have := hR.card_pos; omega⟩
  induction g generalizing R M with
  | zero => obtain ⟨t, rfl⟩ := card_eq_one.1 hg; exact last K w M t S
  | succ g ih =>
    obtain ⟨t, ht, M', S'⟩ := step K w M R hg hX miss S
    have h1 : #(R.erase t) = g + 1 := by rw [card_erase_of_mem ht, hg]; rfl
    refine ih (R.erase t) (card_pos.1 (by omega)) M' (fun t' ht' => ?_) S' h1
    obtain ⟨h, h2, h3⟩ := miss t' (mem_of_mem_erase ht')
    exact ⟨h, fun h4 => h2 (mem_of_mem_erase h4), h3⟩
end Final

section Codicioso
variable {X ι : Type*}

theorem pick {f : List X → ℕ} {M : Multiset (List X)} (h : tot f M ≠ 0) :
    ∃ l N, M = l ::ₘ N ∧ f l ≠ 0 := by
  by_contra! h'
  refine h (Multiset.sum_eq_zero fun a ha => ?_)
  obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hl
  exact h' l N rfl

theorem attach {M : Multiset (List X)} {x y : X} (hxy : x ≠ y) (occ : tot (List.count x) M ≤ 1)
    (hx : 2 ≤ tot (en (some x)) M) (hy : 1 ≤ tot (en (some y)) M) :
    ∃ N : Multiset (List X), N.card = M.card ∧ (∀ v, tot (List.count v) N = tot (List.count v) M) ∧
      (∀ v, tot (en (some v)) N + ((if x = v then 1 else 0) + if y = v then 1 else 0) =
        tot (en (some v)) M) ∧
      ∀ e, tot (ed e) N = tot (ed e) M + if s(x, y) = e then 1 else 0 := by
  obtain ⟨l, M₁, rfl, hl⟩ := pick (by omega : tot (en (some x)) M ≠ 0)
  have h1 := en_le x l
  have h2 := tot_en_le x M₁
  simp only [tot_cons] at occ hx hy
  have h3 : l = [x] := by
    have h4 : en (some x) l = 2 := by omega
    have h5 : l.head? = some x ∧ l.getLast? = some x := by
      unfold en at h4; split_ifs at h4 <;> simp_all
    rcases l with _ | ⟨a, l⟩
    · simp at h5
    · obtain ⟨h5, h6⟩ := h5
      simp at h5; subst h5
      rcases l.eq_nil_or_concat with rfl | ⟨l, b, rfl⟩
      · rfl
      · simp [List.getLast?_cons] at h6; subst h6; simp at occ; omega
  subst h3
  obtain ⟨q, M₂, rfl, hq⟩ := pick (f := en (some y)) (M := M₁) (by simp [en, hxy] at hy; omega)
  obtain ⟨N, h4, h5, h6, h7⟩ := join (z := none) (P := []) ([] ::ₘ M₂) x (by simp [en]) hq
  refine ⟨N, by simpa using h4, fun v => ?_, fun v => ?_, fun e => ?_⟩
  · rw [h5]; simp [List.count_cons]; ring
  · have := h6 v
    simp [en] at this ⊢; split_ifs at * <;> omega
  · rw [h7]; simp [ed, lk]

theorem attach' {M : Multiset (List X)} {x y : X} (hxy : x ≠ y)
    (occ : ∀ v, tot (List.count v) M ≤ 1) (h : 3 ≤ tot (en (some x)) M + tot (en (some y)) M) :
    ∃ N : Multiset (List X), N.card = M.card ∧ (∀ v, tot (List.count v) N = tot (List.count v) M) ∧
      (∀ v, tot (en (some v)) N + ((if x = v then 1 else 0) + if y = v then 1 else 0) =
        tot (en (some v)) M) ∧
      ∀ e, tot (ed e) N = tot (ed e) M + if s(x, y) = e then 1 else 0 := by
  have h1 := tot_en_le x M
  have h2 := tot_en_le y M
  have h3 := occ x
  have h4 := occ y
  by_cases h5 : 2 ≤ tot (en (some x)) M
  · exact attach hxy h3 h5 (by omega)
  · obtain ⟨N, a, b, c, d⟩ := attach hxy.symm h4 (by omega) (by omega)
    exact ⟨N, a, b, fun v => by rw [← c, add_comm (ite _ _ _)], fun e => by rw [d, Sym2.eq_swap]⟩

theorem greedy [Fintype X] [Fintype ι] (M : ι → Multiset (List X)) (F : Finset (Sym2 X))
    (occ : ∀ i x, tot (List.count x) (M i) ≤ 1)
    (hF : ∀ x y, s(x, y) ∈ F → x ≠ y ∧ 2 * Fintype.card ι + #{v | s(x, v) ∈ F} +
      #{v | s(y, v) ∈ F} < ∑ i, tot (en (some x)) (M i) + ∑ i, tot (en (some y)) (M i) + 2) :
    ∃ N : ι → Multiset (List X), (∀ i, (N i).card = (M i).card) ∧
      (∀ i v, tot (List.count v) (N i) = tot (List.count v) (M i)) ∧
      (∀ x, ∑ i, tot (en (some x)) (N i) + #{v | s(x, v) ∈ F} = ∑ i, tot (en (some x)) (M i)) ∧
      ∀ e, ∑ i, tot (ed e) (N i) = ∑ i, tot (ed e) (M i) + if e ∈ F then 1 else 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨M, by simp⟩
  | insert e F he ih =>
    induction e with | _ x y
    have hd : ∀ v, #{u | s(v, u) ∈ F} ≤ #{u | s(v, u) ∈ insert s(x, y) F} := fun v =>
      card_le_card fun u => by simp; tauto
    obtain ⟨N, a, b, c, d⟩ := ih fun u v h => by
      have := hF u v (mem_insert_of_mem h)
      have h1 := hd u
      have h2 := hd v
      exact ⟨this.1, by omega⟩
    obtain ⟨hxy, h⟩ := hF x y (mem_insert_self _ _)
    have hx : (univ.filter fun v => s(x, v) ∈ insert s(x, y) F) =
        insert y (univ.filter fun v => s(x, v) ∈ F) := by
      ext v; simp [hxy]
    have hy : (univ.filter fun v => s(y, v) ∈ insert s(x, y) F) =
        insert x (univ.filter fun v => s(y, v) ∈ F) := by
      ext v; simp [hxy, hxy.symm]
    have hy' := he
    rw [Sym2.eq_swap] at hy'
    rw [hx, hy, card_insert_of_notMem (by simpa using he),
      card_insert_of_notMem (by simpa using hy'), ← c x, ← c y] at h
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : ι => 2)
      (g := fun i => tot (en (some x)) (N i) + tot (en (some y)) (N i)) (by
        rw [sum_add_distrib]; simp; omega)
    obtain ⟨L, a', b', c', d'⟩ := attach' hxy (fun v => b i v ▸ occ i v) hi
    refine ⟨Function.update N i L, fun j => ?_, fun j v => ?_, fun v => ?_, fun e => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp [a', a]
      · simp [hj, a]
    · by_cases hj : j = i
      · subst hj; simp [b', b]
      · simp [hj, b]
    · rw [← c v]
      simp only [Function.apply_update (fun _ => tot (en (some v))), sum_update_of_mem (mem_univ i),
        ← add_sum_erase _ (fun i => tot (en (some v)) (N i)) (mem_univ i), ← c' v,
        ← sdiff_singleton_eq_erase]
      by_cases hvx : x = v
      · subst hvx; rw [hx, card_insert_of_notMem (by simpa using he)]; simp [hxy.symm]; ring
      by_cases hvy : y = v
      · subst hvy; rw [hy, card_insert_of_notMem (by simpa using hy')]; simp [hxy]; ring
      · simp [hvx, hvy, Ne.symm hvx, Ne.symm hvy]
    · have := d e
      simp only [Function.apply_update (fun _ => tot (ed e)), sum_update_of_mem (mem_univ i), d',
        ← add_sum_erase _ (fun i => tot (ed e) (N i)) (mem_univ i), mem_insert,
        ← sdiff_singleton_eq_erase] at this ⊢
      by_cases h1 : e = s(x, y)
      · subst h1; simp [he] at this ⊢; omega
      · simp [h1, Ne.symm h1]; omega

theorem start (w : X) (Y Z : Finset X) (hw : w ∉ Y) (hZ : Z ⊆ Y) (hZ2 : #Z ≤ 2) {N : ℕ}
    (hN : #Y < N) :
    ∃ M : Multiset (List X), M.card = N ∧
      (∀ x, tot (List.count x) M = if x ∈ insert w Y then 1 else 0) ∧
      (∀ x, x ≠ w → tot (en (some x)) M + (if x ∈ Z then 1 else 0) = if x ∈ Y then 2 else 0) ∧
      tot (en (some w)) M + #Z = 2 ∧ ∀ x y, x ≠ w → y ≠ w → tot (ed s(x, y)) M = 0 := by
  induction Z using Finset.induction_on with
  | empty =>
    obtain ⟨M, h0, h⟩ : ∃ M : Multiset (List X), M.card = N ∧ ∀ f, tot f M =
        f [w] + (∑ y ∈ Y, f [y] + (N - #Y - 1) * f []) :=
      ⟨[w] ::ₘ (Y.val.map (fun y => [y]) + Multiset.replicate (N - #Y - 1) []), by simp; omega,
        fun f => by simp [tot]⟩
    refine ⟨M, h0, fun x => ?_, fun x hx => ?_, ?_, fun x y hx hy => ?_⟩
    · rw [h]
      by_cases hx : w = x
      · subst hx; simp [List.count_cons, hw]
      · simp [List.count_cons, hx, Ne.symm hx]
    · rw [h]; simp [en, hx.symm, ← two_mul, sum_add_distrib]
    · rw [h]; simp [en, hw]
    · rw [h]; simp [ed, lk]
  | insert z Z hz ih =>
    rw [card_insert_of_notMem hz] at hZ2 ⊢
    obtain ⟨M, a, b, c, d, e⟩ := ih (fun x hx => hZ (mem_insert_of_mem hx)) (by omega)
    have hzY := hZ (mem_insert_self _ _)
    have hzw : z ≠ w := fun h => hw (h ▸ hzY)
    have h1 := c z hzw
    simp [hz, hzY] at h1
    obtain ⟨L, a', b', c', d'⟩ := attach hzw (by rw [b]; split_ifs <;> simp) h1.ge
      (by omega : 1 ≤ tot (en (some w)) M)
    refine ⟨L, a' ▸ a, fun x => by rw [b', b], fun x hx => ?_, ?_, fun x y hx hy => ?_⟩
    · rw [← c x hx, ← c' x]
      by_cases h : x = z
      · subst h; simp [hx.symm, hz]
      · simp [h, Ne.symm h, hx.symm]
    · rw [← d, ← c' w]; simp [hzw]; ring
    · rw [d', e x y hx hy]; simp [hx.symm, hy.symm]
end Codicioso

section Lados
variable {V : Type*} [Fintype V]

theorem sides (H : SimpleGraph V) (h : #{v | 2 ≤ H.degree v} ≤ #{v | H.degree v = 0}) :
    ∃ T : Finset V, (∀ t ∈ T, H.degree t ≤ 1 ∧ ∀ u ∈ T, ¬ H.Adj t u) ∧ #Tᶜ ≤ #T ∧
      ∀ x ∉ T, ∀ y ∉ T, x ≠ y →
        #Tᶜ + #{t ∈ T | H.Adj x t} + #{t ∈ T | H.Adj y t} ≤ #T + 2 := by
  obtain ⟨T, hT, hmax⟩ := (univ.filter fun T : Finset V =>
    ∀ t ∈ T, H.degree t ≤ 1 ∧ ∀ u ∈ T, ¬ H.Adj t u).exists_maximal ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hT hmax
  have h1 : ∀ s ∉ T, H.degree s ≤ 1 → ∃ t ∈ T, H.Adj s t := fun s hs hd => by
    by_contra! h2
    refine hs (hmax (y := insert s T) ?_ (subset_insert _ _) (mem_insert_self _ _))
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨hd, H.irrefl, h2⟩, fun t ht => ⟨(hT t ht).1, fun h3 => h2 t ht h3.symm, (hT t ht).2⟩⟩
  have h2 : ∀ s ∉ T, 1 ≤ #{t ∈ T | H.Adj s t} + if 2 ≤ H.degree s then 1 else 0 := fun s hs => by
    split_ifs with h3
    · omega
    · obtain ⟨t, h4, h5⟩ := h1 s hs (by omega)
      exact card_pos.2 ⟨t, by simp [h4, h5]⟩
  have h3 : ∑ s ∈ Tᶜ, #{t ∈ T | H.Adj s t} + #{v | H.degree v = 0} ≤ #T := by
    rw [← card_biUnion]
    · rw [← card_union_of_disjoint]
      · refine card_le_card fun v => ?_
        simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
        rintro (⟨s, -, h4, -⟩ | h4)
        · exact h4
        · by_contra h5
          obtain ⟨t, -, h6⟩ := h1 v h5 (by omega)
          exact ((H.degree_pos_iff_exists_adj v).2 ⟨t, h6⟩).ne' h4
      · rw [Finset.disjoint_left]
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        rintro v ⟨s, -, -, h4⟩ h5
        exact ((H.degree_pos_iff_exists_adj v).2 ⟨s, h4.symm⟩).ne' h5
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      simp only [mem_filter]
      rintro t ⟨h4, h5⟩ ⟨-, h6⟩
      have := (hT t h4).1
      rw [← card_neighborFinset_eq_degree, card_le_one] at this
      exact hab (this a (by simpa using h5.symm) b (by simpa using h6.symm))
  have h4 : ∑ s ∈ Tᶜ, (if 2 ≤ H.degree s then 1 else 0) ≤ #{v | 2 ≤ H.degree v} := by
    rw [card_filter]; exact sum_le_sum_of_subset (subset_univ _)
  refine ⟨T, hT, ?_, fun x hx y hy hxy => ?_⟩
  · have := sum_le_sum fun s (hs : s ∈ Tᶜ) => h2 s (mem_compl.1 hs)
    rw [sum_add_distrib, ← card_eq_sum_ones] at this
    omega
  · have hs : ({x, y} : Finset V) ⊆ Tᶜ := by simp [insert_subset_iff, hx, hy]
    have := sum_le_sum fun s (hs : s ∈ Tᶜ \ {x, y}) => h2 s (by simp at hs; exact hs.1)
    rw [sum_add_distrib, ← card_eq_sum_ones, card_sdiff_of_subset hs, card_pair hxy] at this
    have h5 := sum_sdiff hs (f := fun s => #{t ∈ T | H.Adj s t})
    have h6 := sum_le_sum_of_subset (f := fun s => if 2 ≤ H.degree s then 1 else 0)
      (sdiff_subset (s := Tᶜ) (t := {x, y}))
    rw [sum_pair hxy] at h5
    omega
end Lados

section Puntas
variable {V : Type*}

theorem lower (S : Finset V) (k : ℕ) (b : V → ℕ) (τ : ℕ) (h1 : ∑ s ∈ S, b s % 2 ≤ τ)
    (h2 : ∑ s ∈ S, b s = τ + 2 * k) :
    ∃ a : V → ℕ, (∀ s, a s ≤ b s ∧ a s % 2 = b s % 2) ∧ ∑ s ∈ S, a s = τ := by
  induction k generalizing b with
  | zero => exact ⟨b, by simp, h2⟩
  | succ k ih =>
    obtain ⟨s, hs, h3⟩ := exists_lt_of_sum_lt (s := S) (f := fun s => b s % 2) (g := b) (by omega)
    have h4 : ∀ v, Function.update b s (b s - 2) v % 2 = b v % 2 := fun v => by
      by_cases h : v = s
      · subst h; simp; omega
      · simp [h]
    obtain ⟨a, h5, h6⟩ := ih (Function.update b s (b s - 2)) (by simpa only [h4] using h1) (by
      rw [sum_update_of_mem hs, sdiff_singleton_eq_erase]
      rw [← add_sum_erase S b hs] at h2
      omega)
    refine ⟨a, fun v => ⟨(h5 v).1.trans ?_, (h5 v).2.trans (h4 v)⟩, h6⟩
    by_cases h : v = s
    · subst h; simp
    · simp [h]

theorem spread {P : ℕ} (S : Finset V) (a : V → ℕ) (ha : ∀ s, a s ≤ P)
    (hS : ∑ s ∈ S, a s ≤ 2 * P) :
    ∃ Q : V → Finset (Fin P), (∀ s ∈ S, #(Q s) = a s) ∧ ∀ i, #{s ∈ S | i ∈ Q s} ≤ 2 := by
  have key : ∃ (Q : V → Finset (Fin P)) (k : ℕ), (∀ s ∈ S, #(Q s) = a s) ∧
      ∀ i, #{s ∈ S | i ∈ Q s} = k ∨ #{s ∈ S | i ∈ Q s} = k + 1 := by
    clear hS
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, 0, by simp⟩
    | insert s S hs ih =>
      obtain ⟨Q, k, h1, h2⟩ := ih
      have h3 : ∀ Z : Finset (Fin P), ∀ i, #{v ∈ insert s S | i ∈ Function.update Q s Z v} =
          #{v ∈ S | i ∈ Q v} + if i ∈ Z then 1 else 0 := fun Z i => by
        have : ∀ v ∈ S, (i ∈ Function.update Q s Z v ↔ i ∈ Q v) := fun v hv => by
          rw [Function.update_of_ne (by rintro rfl; exact hs hv)]
        rw [filter_insert, filter_congr this]
        split_ifs with h h' h' <;> simp_all
      have h4 : ∀ Z : Finset (Fin P), #Z = a s → ∀ v ∈ insert s S,
          #(Function.update Q s Z v) = a v := fun Z hZ v hv => by
        by_cases h : v = s
        · subst h; simpa using hZ
        · simpa [h] using h1 v (by simpa [h] using hv)
      by_cases h5 : a s ≤ #{i | #{v ∈ S | i ∈ Q v} = k}
      · obtain ⟨Z, h6, h7⟩ := exists_subset_card_eq h5
        refine ⟨_, k, h4 Z h7, fun i => ?_⟩
        rw [h3]
        split_ifs with h
        · have := h6 h; simp at this; omega
        · exact h2 i
      · obtain ⟨Z, h6, -, h7⟩ := exists_subsuperset_card_eq
          (subset_univ {i | #{v ∈ S | i ∈ Q v} = k}) (not_le.1 h5).le (by simpa using ha s)
        refine ⟨_, k + 1, h4 Z h7, fun i => ?_⟩
        rw [h3]
        split_ifs with h
        · have := h2 i; omega
        · have := h2 i
          have h8 : #{v ∈ S | i ∈ Q v} ≠ k := fun h9 => h (h6 (by simpa using h9))
          omega
  obtain ⟨Q, k, h1, h2⟩ := key
  refine ⟨Q, h1, fun i => ?_⟩
  by_contra h
  have h3 : ∑ i, #{s ∈ S | i ∈ Q s} = ∑ s ∈ S, a s := by
    rw [← sum_congr rfl h1]
    simp only [card_filter]
    rw [sum_comm]
    simp
  have h4 := sum_lt_sum (s := univ) (f := fun _ : Fin P => 2) (g := fun i => #{s ∈ S | i ∈ Q s})
    (fun j _ => by have := h2 j; have := h2 i; omega) ⟨i, mem_univ i, by omega⟩
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
  omega

variable [Fintype V]

theorem demand (H : SimpleGraph V) {P : ℕ} (hn : Fintype.card V = 2 * P + 1)
    (hH : P ≤ #H.edgeFinset) (h1 : ∃ v, H.degree v ≤ P) :
    2 * P ≤ ∑ v, min (H.degree v) (2 * P - H.degree v) := by
  set U : Finset V := {v | P < H.degree v} with hU
  have h2 : ∑ v, min (H.degree v) (2 * P - H.degree v) =
      ∑ u ∈ U, (2 * P - H.degree u) + ∑ v ∈ Uᶜ, H.degree v := by
    rw [← sum_add_sum_compl U]
    congr 1 <;> refine sum_congr rfl fun v hv => ?_ <;> simp [hU] at hv <;> omega
  by_cases hU0 : U = ∅
  · rw [h2, hU0]; simp [H.sum_degrees_eq_twice_card_edges]; omega
  have h3 : ∀ u ∈ U, #{v ∈ Uᶜ | ¬ H.Adj u v} ≤ 2 * P - H.degree u := fun u hu => by
    have h4 : Hᶜ.degree u = 2 * P - H.degree u := by
      convert H.degree_compl u using 1; omega
    rw [← h4, ← card_neighborFinset_eq_degree]
    refine card_le_card fun v => ?_
    simp only [mem_filter, mem_compl, mem_neighborFinset, compl_adj]
    exact fun ⟨a, b⟩ => ⟨fun h => a (h ▸ hu), b⟩
  have h4 : ∀ v ∈ Uᶜ, #{u ∈ U | H.Adj u v} ≤ H.degree v := fun v _ => by
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card fun u => ?_
    simp only [mem_filter, mem_neighborFinset]
    exact fun h => h.2.symm
  have h5 : ∑ u ∈ U, #{v ∈ Uᶜ | ¬ H.Adj u v} + ∑ v ∈ Uᶜ, #{u ∈ U | H.Adj u v} = #U * #Uᶜ := by
    simp only [card_filter]
    rw [sum_comm (s := Uᶜ), ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, card_eq_sum_ones]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp_all
  have h6 := sum_le_sum h3
  have h7 := sum_le_sum h4
  have h8 : 0 < #U := card_pos.2 (nonempty_iff_ne_empty.2 hU0)
  have h9 : 0 < #Uᶜ := card_pos.2 (h1.imp fun v hv => by simp [hU, hv])
  have h10 := card_compl_add_card U
  rw [hn] at h10
  rw [h2]
  nlinarith

theorem letters (H : SimpleGraph V) {P : ℕ} (hn : Fintype.card V = 2 * P + 1)
    (hH : P ≤ #H.edgeFinset) (T : Finset V) (hT : ∀ t ∈ T, H.degree t ≤ 1) (hT' : #Tᶜ ≤ #T) :
    ∃ Y Z : Fin P → Finset V, (∀ i, Z i ⊆ Y i ∧ Y i ⊆ Tᶜ ∧ #(Z i) ≤ 2) ∧
      (∀ s ∉ T, 2 * #{i | s ∈ Y i} + H.degree s = #{i | s ∈ Z i} + 2 * P) ∧
      ∑ i, #(Z i) + ∑ t ∈ T, H.degree t = 2 * P := by
  have h0 := card_compl_add_card T
  rw [hn] at h0
  have hlt : ∀ v, H.degree v ≤ 2 * P := fun v => by have := H.degree_lt_card_verts v; omega
  have h1 : ∑ s ∈ Tᶜ, H.degree s + ∑ t ∈ T, H.degree t = 2 * #H.edgeFinset := by
    rw [← H.sum_degrees_eq_twice_card_edges, add_comm, sum_add_sum_compl]
  have hb : ∀ s, min (H.degree s) (2 * P - H.degree s) % 2 = H.degree s % 2 := fun s => by
    have := hlt s; omega
  have h2 : ∑ s ∈ Tᶜ, H.degree s % 2 ≤ #Tᶜ := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun s _ => by omega
  have h3 : ∑ t ∈ T, H.degree t ≤ #T := by rw [card_eq_sum_ones]; exact sum_le_sum hT
  have h4 : ∑ t ∈ T, min (H.degree t) (2 * P - H.degree t) ≤ ∑ t ∈ T, H.degree t :=
    sum_le_sum fun t _ => min_le_left _ _
  have h5 : 2 * P ≤ ∑ v, min (H.degree v) (2 * P - H.degree v) := by
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · simp
    · obtain ⟨t, ht⟩ : T.Nonempty := card_pos.1 (by omega)
      exact demand H hn hH ⟨t, (hT t ht).trans hP⟩
  rw [← sum_compl_add_sum T] at h5
  have h6 := sum_nat_mod Tᶜ 2 fun s => H.degree s
  have h7 := sum_nat_mod Tᶜ 2 fun s => min (H.degree s) (2 * P - H.degree s)
  simp only [hb] at h7
  obtain ⟨a, ha, hsum⟩ := lower Tᶜ
    ((∑ s ∈ Tᶜ, min (H.degree s) (2 * P - H.degree s) + ∑ t ∈ T, H.degree t - 2 * P) / 2)
    (fun s => min (H.degree s) (2 * P - H.degree s)) (2 * P - ∑ t ∈ T, H.degree t)
    (by simp only [hb]; omega) (by omega)
  simp only [hb] at ha
  obtain ⟨Q, hQ, hQ2⟩ := spread (P := P) Tᶜ a (fun s => by have := (ha s).1; omega) (by omega)
  have hJ : ∀ s ∈ Tᶜ, ∃ J ⊆ (Q s)ᶜ, #J = (H.degree s - a s) / 2 := fun s hs =>
    exists_subset_card_eq (by
      rw [card_compl, hQ s hs, Fintype.card_fin]; have := (ha s).1; have := hlt s; omega)
  choose! J hJ hJ' using hJ
  refine ⟨fun i => {s ∈ Tᶜ | i ∉ J s}, fun i => {s ∈ Tᶜ | i ∈ Q s}, fun i => ⟨fun s => ?_,
    filter_subset _ _, hQ2 i⟩, fun s hs => ?_, ?_⟩
  · simp only [mem_filter]
    exact fun ⟨h, h'⟩ => ⟨h, fun h'' => by simpa [h'] using hJ s h h''⟩
  · have hs' := mem_compl.2 hs
    have h8 : #{i | i ∈ Q s} = a s := by rw [← hQ s hs']; simp
    have h9 : #{i | i ∉ J s} = P - (H.degree s - a s) / 2 := by
      have := card_compl (J s)
      rw [Fintype.card_fin, hJ' s hs'] at this
      rw [← this]; congr 1; ext; simp
    simp only [mem_filter, hs', true_and, h8, h9]
    have := ha s
    have := hlt s
    omega
  · have : ∑ i, #{s ∈ Tᶜ | i ∈ Q s} = ∑ s ∈ Tᶜ, a s := by
      rw [← sum_congr rfl hQ]
      simp only [card_filter]
      rw [sum_comm]
      simp
    rw [this]; omega
end Puntas

section Caminos
variable {V : Type*}

theorem ed_map {Y : Type*} (f : V → Y) (hf : f.Injective) (e : Sym2 V) (l : List V) :
    ed (e.map f) (l.map f) = ed e l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, ed, ih, List.head?_map, lk, Option.map_map]
    congr 2
    rw [eq_iff_iff, ← (Option.map_injective (Sym2.map.injective hf)).eq_iff, Option.map_map]
    rfl

theorem walk_of_list (G : SimpleGraph V) (l : List V) (x : V)
    (h : ∀ e, ed e (x :: l) ≠ 0 → e ∈ G.edgeSet) :
    ∃ (y : V) (w : G.Walk x y), w.support = x :: l ∧ ∀ e, w.edges.count e = ed e (x :: l) := by
  induction l generalizing x with
  | nil => exact ⟨x, .nil, rfl, by simp [ed, lk]⟩
  | cons y l ih =>
    obtain ⟨z, w, h1, h2⟩ := ih y fun e he => h e (by rw [ed]; omega)
    have h3 : G.Adj x y := h s(x, y) (by rw [ed]; simp [lk])
    refine ⟨z, .cons h3 w, by simp [h1], fun e => ?_⟩
    rw [Walk.edges_cons, List.count_cons, h2, ed.eq_def e (x :: y :: l)]
    simp [lk]

theorem splits_of_lists [Fintype V] (G : SimpleGraph V) {k : ℕ} (L : Fin k → List V)
    (h1 : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length)
    (h2 : ∀ x y, ∑ i, ed s(x, y) (L i) = if G.Adj x y then 1 else 0) : Splits G k := by
  have key : ∀ i, ∃ (a b : V) (w : G.Walk a b), w.support = L i ∧
      ∀ e, w.edges.count e = ed e (L i) := fun i => by
    rcases h : L i with _ | ⟨x, l⟩
    · have := (h1 i).2; simp [h] at this
    · obtain ⟨y, w, hw⟩ := walk_of_list G l x fun e he => by
        induction e with | _ u v
        by_contra h3
        have := h2 u v
        rw [ite_eq_right (by simpa using h3), sum_eq_zero_iff] at this
        exact he (h ▸ this i (mem_univ i))
      exact ⟨x, y, w, hw⟩
  choose a b w h3 h4 using key
  refine ⟨a, b, w, fun i => ⟨?_, ?_⟩, fun e he => ?_⟩
  · rw [Walk.isPath_def, h3]; exact (h1 i).1
  · have := (w i).length_support; rw [h3] at this; have := (h1 i).2; omega
  · induction e with | _ u v
    have h5 := h2 u v
    rw [ite_eq_left (by simpa using he)] at h5
    simp only [← h4] at h5
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h5 ▸ one_ne_zero)
    refine ⟨i, List.count_pos_iff.1 (Nat.pos_of_ne_zero hi), fun j hj => by_contra fun hij => ?_⟩
    have h6 := sum_le_sum_of_subset (f := fun i => (w i).edges.count s(u, v))
      (subset_univ ({i, j} : Finset (Fin k)))
    rw [sum_pair (Ne.symm hij), h5] at h6
    have := List.count_pos_iff.2 hj
    omega

theorem p_le [Fintype V] (G : SimpleGraph V) (k : ℕ) : p G ≤ k ↔ ∃ j ≤ k, Splits G j := by
  refine ⟨fun h => ⟨p G, h, Nat.sInf_mem (s := {k | Splits G k}) ?_⟩,
    fun ⟨j, h, h'⟩ => (Nat.sInf_le h').trans h⟩
  have key : ∀ e : G.edgeFinset, ∃ (a b : V) (_ : G.Adj a b), e.1 = s(a, b) := fun ⟨e, he⟩ => by
    induction e with | _ a b
    exact ⟨a, b, by simpa using he, rfl⟩
  choose a b h1 h2 using key
  let φ := G.edgeFinset.equivFin.symm
  refine ⟨#G.edgeFinset, fun i => a (φ i), fun i => b (φ i), fun i => (h1 (φ i)).toWalk,
    fun i => ⟨by simp [(h1 (φ i)).ne], by simp⟩, fun e he => ?_⟩
  have he' := mem_edgeFinset.2 he
  refine ⟨φ.symm ⟨e, he'⟩, by simp [← h2], fun j hj => ?_⟩
  simp [← h2] at hj
  simp [hj]

theorem splits_card [Fintype V] (G : SimpleGraph V) {k : ℕ} (h : Splits G k) :
    #G.edgeFinset ≤ k * (Fintype.card V - 1) := by
  obtain ⟨a, b, w, h1, h2⟩ := h
  calc #G.edgeFinset ≤ #(univ.biUnion fun i => (w i).edges.toFinset) :=
        card_le_card fun e he => by
          obtain ⟨i, hi, -⟩ := h2 e (mem_edgeFinset.1 he)
          simpa using ⟨i, hi⟩
    _ ≤ ∑ i, #(w i).edges.toFinset := card_biUnion_le
    _ ≤ ∑ _i : Fin k, (Fintype.card V - 1) := sum_le_sum fun i _ => by
        have h3 := (w i).edges.toFinset_card_le
        have h4 := (h1 i).1.length_lt
        rw [Walk.length_edges] at h3
        omega
    _ = _ := by simp
end Caminos

section Uno
variable {V : Type*} [Fintype V]

attribute [-instance] Option.instDecidableEq

def addW (G H : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some v => H.degree v = 1
    | some v, none => H.degree v = 1
    | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) <;> simp [G.adj_comm]⟩
  loopless := ⟨by rintro (_ | u) <;> simp⟩

theorem addW_miss (G H : SimpleGraph V) (hGH : H = Gᶜ) (T : Finset V)
    (hT : ∀ t ∈ T, H.degree t ≤ 1 ∧ ∀ u ∈ T, ¬ H.Adj t u) :
    ∀ t ∈ T.map .some, ∃ h ∉ T.map .some, ∀ x, (addW G H).Adj t x ↔ x ≠ t ∧ x ≠ h := by
  intro t ht
  obtain ⟨t, h1, rfl⟩ := mem_map.1 ht
  have h2 : ∀ v, G.Adj t v ↔ v ≠ t ∧ ¬ H.Adj t v := fun v => by
    rw [hGH, compl_adj]
    exact ⟨fun h => ⟨h.ne', fun h' => h'.2 h⟩, fun h => by_contra fun h' => h.2 ⟨h.1.symm, h'⟩⟩
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (hT t h1).1) with h | h
  · refine ⟨none, by simp, ?_⟩
    have h3 : ∀ v, ¬ H.Adj t v := fun v hv =>
      ((H.degree_pos_iff_exists_adj t).2 ⟨v, hv⟩).ne' h
    rintro (_ | v)
    · simp [addW, h]
    · simp [addW, h2, h3]
  · obtain ⟨u, hu, hu'⟩ := degree_eq_one_iff_existsUnique_adj.1 h
    refine ⟨some u, by simpa using fun h3 => (hT t h1).2 u h3 hu, ?_⟩
    have h3 : ∀ v, H.Adj t v ↔ v = u := fun v => ⟨hu' v, fun h => h ▸ hu⟩
    rintro (_ | v)
    · simp [addW, h]
    · simp [addW, h2, h3]

omit [Fintype V] in
theorem unsome (l : List (Option V)) (h : none ∉ l) : ∃ l' : List V, l'.map some = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨l', rfl⟩ := ih h.2
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.1)
    exact ⟨x :: l', rfl⟩

theorem degree_add (G H : SimpleGraph V) (hGH : H = Gᶜ) (v : V) :
    G.degree v + H.degree v = Fintype.card V - 1 := by
  have := G.degree_lt_card_verts v
  have : H.degree v = Fintype.card V - 1 - G.degree v := by
    subst hGH; convert G.degree_compl v
  omega

theorem splits (G H : SimpleGraph V) (hGH : H = Gᶜ) {P : ℕ} (hn : Fintype.card V = 2 * P + 1)
    (h : #{v | 2 ≤ H.degree v} ≤ #{v | H.degree v = 0}) (hH : P ≤ #H.edgeFinset) :
    Splits G P := by
  obtain ⟨T, hT, hc, h2⟩ := sides H h
  obtain ⟨Y, Z, hYZ, hd, hl⟩ := letters H hn hH T (fun t ht => (hT t ht).1) hc
  have h0 := card_compl_add_card T
  rw [hn] at h0
  have hdeg : ∀ v, G.degree v + H.degree v = 2 * P := fun v => by
    rw [degree_add G H hGH, hn]; rfl
  have hsplit : ∀ v, #{u ∈ Tᶜ | G.Adj v u} + #{u ∈ T | G.Adj v u} = G.degree v := fun v => by
    rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint, ← filter_union]
    · congr 1; ext; simp [em']
    · exact disjoint_filter_filter disjoint_compl_left
  have hTv : ∀ v ∉ T, #{u ∈ T | G.Adj v u} + #{u ∈ T | H.Adj v u} = #T := fun v hv => by
    rw [← card_filter_add_card_filter_not (s := T) (p := fun u => G.Adj v u)]
    congr 2
    exact filter_congr fun u hu => by
      rw [hGH, compl_adj]; exact ⟨fun h => h.2, fun h => ⟨fun h' => hv (h' ▸ hu), h⟩⟩
  have hst := fun i => start (none : Option V) ((Y i).map .some) ((Z i).map .some) (by simp)
    (map_subset_map.2 (hYZ i).1) (by simpa using (hYZ i).2.2) (N := #T) (by
      have := card_le_card (hYZ i).2.1; rw [card_map]; omega)
  choose M m1 m2 m3 m4 m5 using hst
  let F : Finset (Sym2 (Option V)) :=
    {e | ∃ u v, u ∉ T ∧ v ∉ T ∧ G.Adj u v ∧ e = s(some u, some v)}
  have hF : ∀ u v, s(some u, some v) ∈ F ↔ u ∉ T ∧ v ∉ T ∧ G.Adj u v := fun u v => by
    simp only [F, mem_filter, mem_univ, true_and, Sym2.eq_iff, Option.some.injEq]
    constructor
    · rintro ⟨a, b, h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [⟨h1, h2, h3⟩, ⟨h2, h1, h3.symm⟩]
    · exact fun ⟨h1, h2, h3⟩ => ⟨u, v, h1, h2, h3, by simp⟩
  have hF0 : ∀ x, s(none, x) ∉ F := fun x => by simp [F]
  have hFd : ∀ s ∉ T, #{v | s(some s, v) ∈ F} = #{u ∈ Tᶜ | G.Adj s u} := fun s hs => by
    rw [← card_map (s := {u ∈ Tᶜ | G.Adj s u}) .some]
    congr 1; ext (_ | v)
    · simpa [Sym2.eq_swap] using hF0 (some s)
    · simp [hF, hs]
  have hc1 : ∀ s ∉ T, ∑ i, tot (en (some (some s))) (M i) = G.degree s := fun s hs => by
    have h3 := sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin P))) => m3 i (some s) (by simp)
    rw [sum_add_distrib] at h3
    have h4 := hd s hs
    have h5 := hdeg s
    simp [← sum_filter] at h3
    omega
  obtain ⟨N, n1, n2, n3, n4⟩ := greedy M F (fun i x => by rw [m2]; split_ifs <;> simp) (by
    rintro (_ | a) y hxy
    · exact absurd hxy (hF0 _)
    rcases y with _ | b
    · rw [Sym2.eq_swap] at hxy; exact absurd hxy (hF0 _)
    obtain ⟨ha, hb, hab⟩ := (hF a b).1 hxy
    refine ⟨by simpa using hab.ne, ?_⟩
    rw [hc1 a ha, hc1 b hb, hFd a ha, hFd b hb, ← hsplit a, ← hsplit b, Fintype.card_fin]
    have h3 := h2 a ha b hb hab.ne
    have h4 := hTv a ha
    have h5 := hTv b hb
    omega)
  have hS : St (addW G H) none N (T.map .some) := by
    refine ⟨fun i => by rw [n1, m1, card_map], fun i x => ?_, fun i => ?_, ?_, ?_⟩
    · rw [n2, m2]
      split_ifs with h3 h4 <;> simp
      obtain ⟨t, ht, rfl⟩ := mem_map.1 h4
      simp at h3
      exact absurd ht (mem_compl.1 ((hYZ i).2.1 h3))
    · rw [n2, m2]; simp
    · rintro (_ | s) hs
      · have h3 := n3 none
        have h4 := sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin P))) => m4 i
        rw [sum_add_distrib] at h4
        have h5 : #{t ∈ T | H.degree t = 1} = ∑ t ∈ T, H.degree t := by
          rw [card_filter]
          exact sum_congr rfl fun t ht => by have := (hT t ht).1; split_ifs <;> omega
        simp [hF0] at h3 h4
        rw [filter_map, card_map]
        simp only [Function.comp_def, Function.Embedding.some_apply, addW]
        omega
      · have hs' : s ∉ T := by simpa using hs
        have h3 := n3 (some s)
        rw [hc1 s hs', hFd s hs', ← hsplit s] at h3
        rw [filter_map, card_map]
        simp only [Function.comp_def, Function.Embedding.some_apply, addW, G.adj_comm _ s]
        omega
    · rintro (_ | u) (_ | v) hu hv
      · exact absurd rfl hu
      · exact absurd rfl hu
      · exact absurd rfl hv
      · rw [n4, sum_eq_zero fun i _ => m5 i _ _ hu hv, zero_add]
        simp only [hF, addW, mem_map, Function.Embedding.some_apply, Option.some.injEq,
          exists_eq_right]
        congr 1; rw [eq_iff_iff]; tauto
  obtain ⟨L, l1, l2⟩ := detach (addW G H) none (by simp [hn]) (T.map .some)
    (by rw [map_nonempty, ← card_pos]; omega) N (addW_miss G H hGH T hT) hS
  choose l hl using fun i => unsome (L i) (l1 i).2.2
  refine splits_of_lists G l (fun i => ⟨?_, ?_⟩) fun x y => ?_
  · exact List.Nodup.of_map _ (hl i ▸ (l1 i).1)
  · simpa [← hl] using (l1 i).2.1
  · refine Eq.trans ?_ (l2 (some x) (some y) (by simp) (by simp))
    exact sum_congr rfl fun i _ => by
      rw [← hl, ← ed_map some (Option.some_injective V)]; rfl

theorem main (G : SimpleGraph V) (hn : Odd (Fintype.card V))
    (h : #{v | G.degree v + 3 ≤ Fintype.card V} ≤ #{v | G.degree v + 1 = Fintype.card V}) :
    p G ≤ (Fintype.card V - 1) / 2 ↔
      #G.edgeFinset ≤ (Fintype.card V - 1) / 2 * (Fintype.card V - 1) := by
  obtain ⟨P, hP⟩ := hn
  obtain ⟨H, hGH⟩ : ∃ H, H = Gᶜ := ⟨_, rfl⟩
  have hdeg : ∀ v, G.degree v + H.degree v = 2 * P := fun v => by
    rw [degree_add G H hGH, hP]; rfl
  rw [p_le]
  constructor
  · rintro ⟨j, h1, h2⟩
    exact (splits_card G h2).trans (Nat.mul_le_mul_right _ h1)
  · intro h1
    refine ⟨_, le_rfl, ?_⟩
    have h2 : (Fintype.card V - 1) / 2 = P := by omega
    rw [h2] at h1 ⊢
    refine splits G H hGH hP ?_ ?_
    · have a1 : ∀ v, 2 ≤ H.degree v ↔ G.degree v + 3 ≤ Fintype.card V := fun v => by
        have := hdeg v; omega
      have a2 : ∀ v, H.degree v = 0 ↔ G.degree v + 1 = Fintype.card V := fun v => by
        have := hdeg v; omega
      simpa only [a1, a2] using h
    · have h3 := sum_congr rfl fun v (_ : v ∈ (univ : Finset V)) => hdeg v
      rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at h3
      simp only [sum_const, card_univ, hP, smul_eq_mul] at h3 h1
      simp at h1
      nlinarith
end Uno

section Resto
variable {V : Type*} [Fintype V]
theorem ends (G : SimpleGraph V)
    (h : #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1)) :
    p G ≤ Fintype.card V / 2 ∨ ∃ a : V → ℕ, (∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧
      G.degree v + a v ≤ 2 * (Fintype.card V / 2)) ∧ ∑ v, a v = 2 * (Fintype.card V / 2) := by
  set P := Fintype.card V / 2 with hP
  have h1 : (∑ v, G.degree v % 2) % 2 = 0 := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [← sum_nat_mod, this]; omega
  have h2 : ∑ v, G.degree v % 2 ≤ 2 * P := by
    have : ∑ v, G.degree v % 2 ≤ ∑ _v : V, 1 := sum_le_sum fun v _ => by omega
    simp at this; omega
  have hd := fun v => G.degree_lt_card_verts v
  have fin : ∀ b : V → ℕ, (∀ v, b v ≤ 3 ∧ b v % 2 = G.degree v % 2 ∧ G.degree v + b v ≤ 2 * P) →
      2 * P ≤ ∑ v, b v → ∃ a : V → ℕ, (∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧
      G.degree v + a v ≤ 2 * P) ∧ ∑ v, a v = 2 * P := fun b hb hs => by
    have h3 : (∑ v, b v) % 2 = 0 := by
      rw [sum_nat_mod, sum_congr rfl fun v _ => (hb v).2.1, h1]
    obtain ⟨a, a1, a2⟩ := lower univ ((∑ v, b v - 2 * P) / 2) b (2 * P)
      (by rw [sum_congr rfl fun v _ => (hb v).2.1]; exact h2) (by omega)
    refine ⟨a, fun v => ?_, a2⟩
    have := a1 v; have := hb v; omega
  rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine Or.inr (fin (fun v => 2 - G.degree v % 2) (fun v => ?_) ?_)
    · have := hd v; omega
    · have : ∑ v : V, (2 - G.degree v % 2) + ∑ v, G.degree v % 2 = ∑ _v : V, 2 := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by omega
      simp at this; omega
  · by_cases hs : 2 * P ≤ ∑ v, min (2 * P - G.degree v) (2 + G.degree v % 2)
    · refine Or.inr (fin _ (fun v => ?_) hs)
      have := hd v; omega
    · left
      have h4 := (main G ⟨m, hm⟩ (by
        have h5 : ∑ v : V, (1 + if G.degree v + 3 ≤ Fintype.card V then 1 else 0) ≤
            ∑ v : V, (min (2 * P - G.degree v) (2 + G.degree v % 2) +
              if G.degree v + 1 = Fintype.card V then 1 else 0) :=
          sum_le_sum fun v _ => by have := hd v; split_ifs <;> omega
        rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at h5
        simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h5
        omega)).2 (by
          have : (Fintype.card V - 1) / 2 = P := by omega
          rw [this]; exact h)
      omega
end Resto

section Konig
attribute [-instance] instDecidableEqSum Option.instDecidableEq
variable {I J : Type*} [Fintype I] [Fintype J]

theorem transport (r : I → ℕ) (c : J → ℕ) (h : ∑ i, r i = ∑ j, c j) :
    ∃ m : I → J → ℕ, (∀ i, ∑ j, m i j = r i) ∧ ∀ j, ∑ i, m i j = c j := by
  let e : (Σ i, Fin (r i)) ≃ Σ j, Fin (c j) := Fintype.equivOfCardEq (by simp [h])
  refine ⟨fun i j => ∑ x, if x.1 = i ∧ (e x).1 = j then 1 else 0, fun i => ?_, fun j => ?_⟩
  · rw [sum_comm]
    simp only [ite_and, sum_ite_eq, sum_ite_irrel, mem_univ, ite_true, sum_const_zero]
    rw [Fintype.sum_sigma, sum_eq_single i] <;> simp +contextual
  · rw [sum_comm]
    simp only [ite_and, sum_ite_eq, mem_univ, ite_true]
    rw [e.sum_comp fun y => if y.1 = j then 1 else 0, Fintype.sum_sigma, sum_eq_single j] <;>
      simp +contextual

theorem perms (k : ℕ) (B : I → J → ℕ) (hr : ∀ i, ∑ j, B i j = k) (hc : ∀ j, ∑ i, B i j = k) :
    ∃ σ : Fin k → I → J, (∀ c, (σ c).Bijective) ∧
      ∀ i j, ∑ c, (if σ c i = j then 1 else 0) = B i j := by
  induction k generalizing B with
  | zero =>
    exact ⟨Fin.elim0, fun c => c.elim0, fun i j => by
      simpa using ((sum_eq_zero_iff.1 (hr i)) j (mem_univ j)).symm⟩
  | succ k ih =>
    obtain ⟨f, f1, f2, f3⟩ := hall B univ (Nat.succ_pos k) hr (fun b _ => hc b)
    have f4 : f.Surjective := fun b => (f3 b).1 (mem_univ b)
    have key : ∀ i j, B i j - (if f i = j then 1 else 0) + (if f i = j then 1 else 0) = B i j :=
      fun i j => by
        split_ifs with h
        · subst h; have := f2 i; omega
        · rfl
    obtain ⟨σ, s1, s2⟩ := ih (fun i j => B i j - if f i = j then 1 else 0) (fun i => by
      have := hr i
      rw [← sum_congr rfl fun j _ => key i j, sum_add_distrib] at this
      simpa using this) (fun j => by
      have := hc j
      rw [← sum_congr rfl fun i _ => key i j, sum_add_distrib] at this
      obtain ⟨i, rfl⟩ := f4 j
      simp only [f1.eq_iff] at this ⊢
      simpa using this)
    refine ⟨Fin.cons f σ, fun c => ?_, fun i j => ?_⟩
    · refine Fin.cases ⟨f1, f4⟩ s1 c
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, s2]
      rw [add_comm, key]

theorem fill {S W : Type*} [Fintype S] [Fintype W] (k a b : ℕ) (B : S → S ⊕ W → ℕ)
    (hr : ∀ s, ∑ j, B s j ≤ k) (hc : ∀ j, ∑ s, B s j ≤ k) (hab : a = Fintype.card W + b)
    (h : k * Fintype.card S ≤ ∑ s, ∑ j, B s j + k * b) :
    ∃ σ : Fin k → S ⊕ Fin a → (S ⊕ W) ⊕ Fin b, (∀ c, (σ c).Bijective) ∧
      ∀ s j, ∑ c, (if σ c (.inl s) = .inl j then 1 else 0) = B s j := by
  have e1 : ∑ s, (k - ∑ j, B s j) + ∑ s, ∑ j, B s j = k * Fintype.card S := by
    rw [← sum_add_distrib, sum_congr rfl fun s _ => Nat.sub_add_cancel (hr s)]; simp [mul_comm]
  have e2 : ∑ j, (k - ∑ s, B s j) + ∑ s, ∑ j, B s j = k * (Fintype.card S + Fintype.card W) := by
    rw [sum_comm (f := B), ← sum_add_distrib, sum_congr rfl fun s _ => Nat.sub_add_cancel (hc s)]
    simp [mul_comm]
  have e3 : k * a = k * Fintype.card W + k * b := by rw [hab, mul_add]
  rw [mul_add] at e2
  obtain ⟨m, m1, m2⟩ := transport (I := Option S) (J := Fin b)
    (fun x => x.elim (k * b - ∑ s, (k - ∑ j, B s j)) fun s => k - ∑ j, B s j) (fun _ => k) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm b]
      omega)
  obtain ⟨n, n1, n2⟩ := transport (I := Fin a) (J := Option (S ⊕ W)) (fun _ => k)
    (fun x => x.elim (k * a - ∑ j, (k - ∑ s, B s j)) fun j => k - ∑ s, B s j) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm a]
      omega)
  obtain ⟨q, q1, q2⟩ := transport (fun i => n i none) (fun d => m none d) (by
    rw [m1, n2]; simp only [Option.elim]; omega)
  obtain ⟨σ, s1, s2⟩ := perms k (Sum.elim (fun s => Sum.elim (B s) (m (some s)))
    fun i => Sum.elim (fun j => n i (some j)) (q i)) (by
      rintro (s | i)
      · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, m1]
        simp only [Option.elim]; have := hr s; omega
      · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, q1]
        rw [← n1 i, Fintype.sum_option, add_comm]) (by
      rintro (j | d)
      · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, n2]
        simp only [Option.elim]; have := hc j; omega
      · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, q2]
        rw [← m2 d, Fintype.sum_option, add_comm])
  exact ⟨σ, s1, fun s j => s2 (.inl s) (.inl j)⟩

end Konig

section Cadenas
attribute [-instance] instDecidableEqSum
variable {S X A D : Type*}

variable [Fintype S] [Fintype A] [Fintype D]

end Cadenas

section Empaque
variable {V : Type*}

theorem ed_ne_zero {x y : V} {l : List V} (h : ed s(x, y) l ≠ 0) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [ed] at h
  | cons a l ih =>
    by_cases h' : ed s(x, y) l = 0
    · rw [ed, h', zero_add] at h
      rcases l with _ | ⟨b, l⟩
      · simp [lk] at h
      · simp only [lk, List.head?_cons, Option.map_some, Option.some.injEq, ne_eq,
          ite_eq_right_iff, one_ne_zero, imp_false, not_not, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have := ih h'
      simp [this]

theorem deg_list [Fintype V] (v : V) {l : List V} (h : l.Nodup) :
    ∑ y, ed s(v, y) l + en (some v) l = 2 * l.count v := by
  induction l with
  | nil => simp [ed, en]
  | cons a l ih =>
    have ih := ih (List.nodup_cons.1 h).2
    simp only [ed, sum_add_distrib]
    rcases l with _ | ⟨b, l⟩
    · simp [ed, lk, en, List.count_cons]; split_ifs <;> simp
    · have h1 : ∑ y, lk a s(v, y) (some b) = (if a = v then 1 else 0) + if b = v then 1 else 0 := by
        have hab : a ≠ b := fun h' => by simp [h'] at h
        by_cases hav : a = v
        · subst hav; simp [lk_self, hab.symm]
        by_cases hbv : b = v
        · subst hbv
          have : ∀ y, lk a s(b, y) (some b) = if a = y then 1 else 0 := fun y => by
            by_cases hy : a = y
            · subst hy; simp [lk, Sym2.eq_swap]
            · simp [lk, hy, hav]
          simp [this, hav]
        · simp [lk, hav, hbv]
      simp only [List.head?_cons, h1]
      simp only [en, List.head?_cons, List.getLast?_cons_cons, List.count_cons, Option.some.injEq,
        beq_iff_eq] at ih ⊢
      omega

attribute [-instance] instDecidableEqSum Sum.instBEq

end Empaque

section Grupos
attribute [-instance] instDecidableEqSum Sum.instBEq

theorem even_split {Γ : Type*} [Fintype Γ] (k : ℕ) (hΓ : 0 < Fintype.card Γ) :
    ∃ f : Γ → ℕ, ∑ g, f g = k ∧
      ∀ g, k / Fintype.card Γ ≤ f g ∧ f g ≤ k / Fintype.card Γ + 1 := by
  set m := Fintype.card Γ with hm
  refine ⟨fun g => k / m + if (Fintype.equivFin Γ g).1 < k % m then 1 else 0, ?_, fun g => ?_⟩
  · rw [(Fintype.equivFin Γ).sum_comp fun i => k / m + if i.1 < k % m then 1 else 0,
      Fin.sum_univ_eq_sum_range fun i => k / m + if i < k % m then 1 else 0, sum_add_distrib,
      ← card_filter]
    have h1 : filter (fun i => i < k % m) (range m) = range (k % m) := by
      ext i; have := Nat.mod_lt k hΓ; simp only [mem_filter, mem_range]; omega
    rw [h1, card_range, sum_const, card_range, smul_eq_mul, Nat.div_add_mod]
  · dsimp only; split_ifs <;> omega

end Grupos

section Chernoff
variable {I A : Type*} [Fintype I] [Fintype A]

noncomputable def pr (p : I → A → ℝ) (E : (I → A) → Prop) : ℝ :=
  ∑ ω, (∏ i, p i (ω i)) * if E ω then 1 else 0

theorem total (p : I → A → ℝ) (h : ∀ i, ∑ a, p i a = 1) : ∑ ω : I → A, ∏ i, p i (ω i) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [h]

theorem pr_mono {p : I → A → ℝ} (h0 : ∀ i a, 0 ≤ p i a) {E F : (I → A) → Prop}
    (h : ∀ ω, 0 < ∏ i, p i (ω i) → E ω → F ω) : pr p E ≤ pr p F := by
  refine sum_le_sum fun ω _ => ?_
  rcases (prod_nonneg fun i _ => h0 i (ω i)).eq_or_lt with h1 | h1
  · rw [← h1]; simp
  · refine mul_le_mul_of_nonneg_left ?_ h1.le
    by_cases h2 : E ω
    · simp [h2, h ω h1 h2]
    · rw [ite_eq_right h2]; split_ifs <;> simp

theorem mgf (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (X : I → A → ℝ) (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) (u : ℝ) (hu : |u| ≤ 1) :
    ∑ ω : I → A, (∏ i, p i (ω i)) *
      Real.exp (u * (∑ i, X i (ω i) - ∑ i, ∑ a, p i a * X i a)) ≤
        Real.exp (u ^ 2 * ∑ i, ∑ a, p i a * X i a) := by
  set m := ∑ i, ∑ a, p i a * X i a with hm
  have h2 : ∀ ω : I → A, (∏ i, p i (ω i)) * Real.exp (u * (∑ i, X i (ω i) - m)) =
      Real.exp (-(u * m)) * ∏ i, p i (ω i) * Real.exp (u * X i (ω i)) := fun ω => by
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have h3 : ∀ i, ∑ a, p i a * Real.exp (u * X i a) ≤
      Real.exp ((u + u ^ 2) * ∑ a, p i a * X i a) := fun i => by
    refine le_trans ?_ (Real.add_one_le_exp _)
    calc ∑ a, p i a * Real.exp (u * X i a)
        ≤ ∑ a, p i a * (1 + (u + u ^ 2) * X i a) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (h0 i a)
          have h4 : |u * X i a| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (x0 i a)]
            exact (mul_le_mul hu (x1 i a) (x0 i a) zero_le_one).trans_eq (one_mul 1)
          have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h4)).2
          have h6 : (u * X i a) ^ 2 ≤ u ^ 2 * X i a := by
            rw [mul_pow, sq (X i a)]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (x0 i a) (x1 i a)) (sq_nonneg u)
          linarith
      _ = _ := by
          simp only [mul_add, mul_one, sum_add_distrib, h1]
          rw [mul_sum, add_comm]
          congr 1; exact sum_congr rfl fun a _ => by ring
  rw [sum_congr rfl fun ω _ => h2 ω, ← mul_sum]
  have h4 := prod_univ_sum (fun _ : I => (univ : Finset A)) fun i a => p i a * Real.exp (u * X i a)
  rw [Fintype.piFinset_univ] at h4
  rw [← h4]
  calc _ ≤ Real.exp (-(u * m)) * ∏ i, Real.exp ((u + u ^ 2) * ∑ a, p i a * X i a) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => ?_) fun i _ => h3 i)
          (Real.exp_pos _).le
        exact sum_nonneg fun a _ => mul_nonneg (h0 i a) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_sum, ← mul_sum, ← Real.exp_add, ← hm]; congr 1; ring

theorem chernoff (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (X : I → A → ℝ) (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) (V D : ℝ) (hV : 0 < V)
    (hm : ∑ i, ∑ a, p i a * X i a ≤ V) (hD : 0 ≤ D) (hDV : D ≤ 2 * V) :
    pr p (fun ω => D ≤ |∑ i, X i (ω i) - ∑ i, ∑ a, p i a * X i a|) ≤
      2 * Real.exp (-(D ^ 2 / (4 * V))) := by
  set m := ∑ i, ∑ a, p i a * X i a with hm'
  obtain ⟨t, ht⟩ : ∃ t, t = D / (2 * V) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ by positivity
  have t1 : t ≤ 1 := ht ▸ (div_le_one (by positivity)).2 hDV
  have h2 : ∀ u, |u| ≤ 1 → u ^ 2 = t ^ 2 → Real.exp (-(t * D)) * ∑ ω : I → A, (∏ i, p i (ω i)) *
      Real.exp (u * (∑ i, X i (ω i) - m)) ≤ Real.exp (-(D ^ 2 / (4 * V))) := fun u hu hu2 => by
    refine (mul_le_mul_of_nonneg_left (mgf p h0 h1 X x0 x1 u hu) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ← hm', hu2]
    have h3 : t ^ 2 * m ≤ t ^ 2 * V := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
    have h4 : -(t * D) + t ^ 2 * V = -(D ^ 2 / (4 * V)) := by rw [ht]; field_simp; ring
    linarith
  have h3 := h2 t (by rwa [abs_of_nonneg t0]) rfl
  have h4 := h2 (-t) (by rwa [abs_neg, abs_of_nonneg t0]) (by ring)
  refine le_trans ?_ ((add_le_add h3 h4).trans_eq (by ring))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have h5 : 0 ≤ ∏ i, p i (ω i) := prod_nonneg fun i _ => h0 i (ω i)
  rw [mul_left_comm, mul_left_comm (Real.exp (-(t * D))), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h5
  rw [← Real.exp_add, ← Real.exp_add]
  have e1 := Real.exp_pos (-(t * D) + t * (∑ i, X i (ω i) - m))
  have e2 := Real.exp_pos (-(t * D) + -t * (∑ i, X i (ω i) - m))
  split_ifs with h
  · rcases le_abs.1 h with h6 | h6
    · have := Real.one_le_exp (x := -(t * D) + t * (∑ i, X i (ω i) - m))
        (by have := mul_le_mul_of_nonneg_left h6 t0; linarith)
      linarith
    · have := Real.one_le_exp (x := -(t * D) + -t * (∑ i, X i (ω i) - m))
        (by have := mul_le_mul_of_nonneg_left h6 t0; linarith)
      linarith
  · linarith

theorem cond_le (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1) (s : I)
    (E : (I → A) → Prop) (δ : ℝ)
    (h : ∀ a, pr (fun i b => if i = s then (if b = a then 1 else 0) else p i b)
      (fun ω => ω s = a ∧ E ω) ≤ δ) : pr p E ≤ δ := by
  have h2 : pr p E = ∑ a, p s a * pr (fun i b => if i = s then (if b = a then 1 else 0) else p i b)
      (fun ω => ω s = a ∧ E ω) := by
    simp only [pr, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (ω s)]
    · rw [← mul_assoc]
      congr 1
      · rw [← mul_prod_erase univ (fun i => p i (ω i)) (mem_univ s), ← mul_prod_erase univ
          (fun i => if i = s then (if ω i = ω s then (1 : ℝ) else 0) else p i (ω i)) (mem_univ s)]
        simp only [ite_true, one_mul]
        congr 1
        exact prod_congr rfl fun i hi => (ite_eq_right (ne_of_mem_erase hi)).symm
      · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  rw [h2]
  calc _ ≤ ∑ a, p s a * δ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (h0 s a)
    _ = δ := by rw [← sum_mul, h1, one_mul]

theorem exists_good (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    {J : Type*} [Fintype J] (bad : J → (I → A) → Prop) (δ : ℝ) (h : ∀ j, pr p (bad j) ≤ δ)
    (hδ : Fintype.card J * δ < 1) : ∃ ω, 0 < ∏ i, p i (ω i) ∧ ∀ j, ¬ bad j ω := by
  by_contra! h2
  have h3 : ∑ ω : I → A, ∏ i, p i (ω i) ≤ ∑ j, pr p (bad j) := by
    simp only [pr]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    rcases (prod_nonneg fun i _ => h0 i (ω i)).eq_or_lt with h4 | h4
    · rw [← h4]; simp
    · obtain ⟨j, hj⟩ := h2 ω h4
      refine le_mul_of_one_le_right h4.le ?_
      have := single_le_sum (f := fun j => if bad j ω then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> simp) (mem_univ j)
      simpa [hj] using this
  rw [total p h1] at h3
  have h4 := h3.trans (sum_le_sum fun j _ => h j)
  simp at h4
  linarith

end Chernoff

theorem coord {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ) (h1 : ∀ i, ∑ a, p i a = 1)
    (s : I) (f : A → ℝ) : ∑ ω : I → A, (∏ i, p i (ω i)) * f (ω s) = ∑ a, p s a * f a := by
  have h := prod_univ_sum (fun _ : I => (univ : Finset A)) fun i a =>
    p i a * if i = s then f a else 1
  rw [Fintype.piFinset_univ] at h
  rw [← mul_prod_erase univ _ (mem_univ s), prod_congr rfl fun i (hi : i ∈ univ.erase s) =>
    (?_ : ∑ a, p i a * (if i = s then f a else 1) = 1)] at h
  · simp only [ite_true, prod_const_one, mul_one] at h
    rw [h]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib]; simp
  · simp [ne_of_mem_erase hi, h1]

noncomputable def cnd {I A : Type*} (p : I → A → ℝ) (s : I) (a : A) : I → A → ℝ :=
  fun i b => if i = s then (if b = a then 1 else 0) else p i b

theorem cnd0 {I A : Type*} (p : I → A → ℝ) (h : ∀ i a, 0 ≤ p i a) (s : I) (a : A) (i : I)
    (b : A) : 0 ≤ cnd p s a i b := by
  unfold cnd; split_ifs <;> first | exact h _ _ | simp

theorem cnd1 {I A : Type*} [Fintype A] (p : I → A → ℝ) (h : ∀ i, ∑ a, p i a = 1) (s : I) (a : A)
    (i : I) : ∑ b, cnd p s a i b = 1 := by
  unfold cnd; split_ifs
  · simp
  · exact h i

theorem cnd_ne {I A : Type*} (p : I → A → ℝ) (s : I) (a : A) {i : I} (h : i ≠ s) :
    cnd p s a i = p i := by funext b; simp [cnd, h]

end

section

section Cadena
variable {V : Type*}

theorem ed_cons2 (e : Sym2 V) (x y : V) (l : List V) :
    ed e (x :: y :: l) = ed e (y :: l) + if s(x, y) = e then 1 else 0 := by
  rw [ed]; simp [lk]

theorem ed_le_one {l : List V} (h : l.Nodup) (u v : V) : ed s(u, v) l ≤ 1 := by
  induction l with
  | nil => simp [ed]
  | cons x l ih =>
    have ih := ih (List.nodup_cons.1 h).2
    have hx := (List.nodup_cons.1 h).1
    rcases l with _ | ⟨y, l⟩
    · simp [ed, lk]
    rw [ed_cons2]
    split_ifs with h1
    · have : ed s(u, v) (y :: l) = 0 := by
        by_contra h2
        have h3 := ed_ne_zero h2
        rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx h3.1
        · exact hx h3.2
      omega
    · omega

theorem ed_split {l : List V} {u v : V} (h : ed s(u, v) l ≠ 0) :
    ∃ A B, l = A ++ u :: v :: B ∨ l = A ++ v :: u :: B := by
  induction l with
  | nil => simp [ed] at h
  | cons x l ih =>
    rcases l with _ | ⟨y, l⟩
    · simp [ed, lk] at h
    rw [ed_cons2] at h
    by_cases h1 : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨[], l, .inl rfl⟩
      · exact ⟨[], l, .inr rfl⟩
    · obtain ⟨A, B, h2⟩ := ih (by simpa [h1] using h)
      exact ⟨x :: A, B, by simpa using h2⟩

theorem ed_chain {R : V → V → Prop} (hR : ∀ u v, R u v → R v u) {l : List V} (h : l.IsChain R)
    {u v : V} (h1 : ed s(u, v) l ≠ 0) : R u v := by
  obtain ⟨A, B, rfl | rfl⟩ := ed_split h1
  · exact (List.isChain_append_cons_cons.1 h).2.1
  · exact hR _ _ (List.isChain_append_cons_cons.1 h).2.1

theorem turnos [Fintype V] {O : Type*} (w : O → V → V → ℕ) (hw : ∀ o u v, w o u v = w o v u)
    (R : V → V → Prop) (hR : ∀ u v, R u v → R v u) (b p : ℕ) (hb : p ≤ b) (P : Fin p → O → Prop)
    (step : ∀ c, ∀ R' : V → V → Prop, (∀ u v, R' u v → R' v u) → (∀ u v, R' u v → R u v) →
      (∀ v, #{u | R v u ∧ ¬ R' v u} ≤ 2 * b) → ∃ o, P c o ∧ (∀ v, ∑ u, w o v u ≤ 2) ∧
        ∀ u v, w o u v ≤ if R' u v then 1 else 0) :
    ∃ L : Fin p → O, (∀ c, P c (L c)) ∧ (∀ v, ∑ u, ∑ c, w (L c) v u ≤ 2 * p) ∧
      ∀ u v, ∑ c, w (L c) u v ≤ if R u v then 1 else 0 := by
  induction p with
  | zero => exact ⟨Fin.elim0, fun c => c.elim0, by simp, by simp⟩
  | succ p ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih (by omega) (fun c => P c.castSucc) fun c => step c.castSucc
    obtain ⟨o, h4, h5, h6⟩ := step (Fin.last p) (fun u v => R u v ∧ ∑ c, w (L c) u v = 0)
      (fun u v h => ⟨hR u v h.1, by rw [← h.2]; exact sum_congr rfl fun c _ => hw _ _ _⟩)
      (fun u v h => h.1) fun v => by
        refine le_trans ?_ ((h2 v).trans (by omega))
        rw [card_filter]
        refine sum_le_sum fun u _ => ?_
        split_ifs with h
        · exact Nat.one_le_iff_ne_zero.2 fun h' => h.2 ⟨h.1, h'⟩
        · exact Nat.zero_le _
    refine ⟨Fin.snoc (α := fun _ => O) L o, fun c => ?_, fun v => ?_, fun u v => ?_⟩
    · refine Fin.lastCases ?_ (fun c => ?_) c
      · simpa using h4
      · simpa using h1 c
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib]
      have := h2 v; have := h5 v; omega
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have a := h3 u v
      have b := h6 u v
      by_cases h7 : R u v <;> by_cases h8 : ∑ c, w (L c) u v = 0 <;> simp [h7, h8] at a b ⊢ <;>
        omega

end Cadena

section Tramo
variable {V : Type*}

theorem hueco (p : V → Prop) : ∀ l : List V, (∃ A u v B, l = A ++ u :: v :: B ∧ p u ∧ p v) ∨
    l.length ≤ 2 * (l.filter fun v => ¬ p v).length + 1
  | [] => .inr (by simp)
  | [x] => .inr (by simp)
  | x :: y :: l => by
    by_cases hx : p x
    · by_cases hy : p y
      · exact .inl ⟨[], x, y, l, rfl, hx, hy⟩
      · rcases hueco p l with ⟨A, u, v, B, h1, h⟩ | h
        · exact .inl ⟨x :: y :: A, u, v, B, by simp [h1], h⟩
        · right
          rw [List.filter_cons_of_neg (by simpa using hx), List.filter_cons_of_pos (by simpa using hy)]
          simp only [List.length_cons]; omega
    · rcases hueco p (y :: l) with ⟨A, u, v, B, h1, h⟩ | h
      · exact .inl ⟨x :: A, u, v, B, by simp [h1], h⟩
      · right
        rw [List.filter_cons_of_pos (by simpa using hx)]
        simp only [List.length_cons] at h ⊢; omega

theorem paso [Fintype V] (H : SimpleGraph V) (T D : Finset V) (hDT : ∀ v ∈ D, v ∉ T) (c : ℕ)
    (hD : ∀ v ∈ D, #{u | ¬ H.Adj v u} ≤ c)
    (hc : ∀ u v, 2 * c + 12 ≤ #{w | w ∉ T ∧ H.Adj u w ∧ H.Adj v w}) (e e' y y' : V)
    (he : e ∉ T) (he' : e' ∉ T) (hy : y ∉ T) (hy' : y' ∉ T) (hne : [e, e', y, y'].Nodup) :
    ∃ A B : List V, (A ++ B).Nodup ∧ (∀ v ∈ A ++ B, v ∉ T) ∧ 2 ≤ A.length ∧ 2 ≤ B.length ∧
      A.head? = some e ∧ B.head? = some e' ∧ A.getLast? = some y ∧ B.getLast? = some y' ∧
      (∀ v ∈ D, v ∈ A ++ B) ∧ A.IsChain H.Adj ∧ B.IsChain H.Adj := by
  have com : ∀ u v (X : Finset V), #X ≤ 2 * c + 11 →
      ∃ w, w ∉ X ∧ w ∉ T ∧ H.Adj u w ∧ H.Adj v w := fun u v X hX => by
    obtain ⟨w, h1, h2⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_lt_of_le (by omega : #X < 2 * c + 12) (hc u v))
    exact ⟨w, h2, by simpa using h1⟩
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hne
  obtain ⟨z, z1, z2, z3, z4⟩ := com e' y' {e, y} (card_le_two.trans (by omega))
  obtain ⟨x, x1, x2, x3, x4⟩ := com e y {e', z, y'} (card_le_three.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at z1 x1
  have grow : ∀ n (A : List V), A.Nodup → A.IsChain H.Adj → 2 ≤ A.length → A.head? = some e →
      A.getLast? = some y → (∀ v ∈ A, v ∉ T ∧ v ∉ ({e', z, y'} : Finset V)) →
      #{v ∈ D | v ∉ A ∧ v ∉ ({e', z, y'} : Finset V)} ≤ n →
      ∃ A : List V, A.Nodup ∧ A.IsChain H.Adj ∧ 2 ≤ A.length ∧ A.head? = some e ∧
        A.getLast? = some y ∧ (∀ v ∈ A, v ∉ T ∧ v ∉ ({e', z, y'} : Finset V)) ∧
        ∀ v ∈ D, v ∈ A ∨ v ∈ ({e', z, y'} : Finset V) := by
    intro n
    induction n with
    | zero =>
      intro A a1 a2 a3 a4 a5 a6 a7
      refine ⟨A, a1, a2, a3, a4, a5, a6, fun v hv => ?_⟩
      by_contra! h
      have h' : v ∈ ({v ∈ D | v ∉ A ∧ v ∉ ({e', z, y'} : Finset V)} : Finset V) :=
        mem_filter.2 ⟨hv, h⟩
      have := card_pos.2 ⟨v, h'⟩
      omega
    | succ n ih =>
      intro A a1 a2 a3 a4 a5 a6 a7
      by_cases hall : ∀ v ∈ D, v ∈ A ∨ v ∈ ({e', z, y'} : Finset V)
      · exact ⟨A, a1, a2, a3, a4, a5, a6, hall⟩
      push Not at hall
      obtain ⟨v, v1, v2, v3⟩ := hall
      suffices h : ∃ A' : List V, A'.Nodup ∧ A'.IsChain H.Adj ∧ 2 ≤ A'.length ∧ A'.head? = some e ∧
          A'.getLast? = some y ∧ (∀ v ∈ A', v ∉ T ∧ v ∉ ({e', z, y'} : Finset V)) ∧
          v ∈ A' ∧ ∀ u ∈ A, u ∈ A' by
        obtain ⟨A', b1, b2, b3, b4, b5, b6, b7, b8⟩ := h
        refine ih A' b1 b2 b3 b4 b5 b6 (Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card ?_) a7))
        rw [ssubset_iff_of_subset]
        · exact ⟨v, mem_filter.2 ⟨v1, v2, v3⟩, fun h => (mem_filter.1 h).2.1 b7⟩
        · intro u hu
          rw [mem_filter] at hu ⊢
          exact ⟨hu.1, fun h => hu.2.1 (b8 u h), hu.2.2⟩
      rcases hueco (H.Adj v) A with ⟨A1, a, b, B1, rfl, h1, h2⟩ | h
      · refine ⟨A1 ++ a :: v :: b :: B1, ?_, ?_, by simp; omega, ?_, ?_, fun u hu => ?_, by simp,
          fun u hu => ?_⟩
        · have : A1 ++ a :: v :: b :: B1 = (A1 ++ [a]) ++ v :: (b :: B1) := by simp
          rw [this, List.nodup_middle, List.nodup_cons]
          exact ⟨by simpa using v2, by simpa using a1⟩
        · rw [List.isChain_append_cons_cons] at a2 ⊢
          exact ⟨a2.1, h1.symm, List.isChain_cons_cons.2 ⟨h2, a2.2.2⟩⟩
        · rcases A1 with _ | ⟨a', A1⟩ <;> simpa using a4
        · simpa [List.getLast?_append, List.getLast?_cons_cons] using a5
        · by_cases huv : u = v
          · exact huv ▸ ⟨hDT v v1, v3⟩
          · refine a6 u ?_
            simp [huv] at hu ⊢; exact hu
        · simp at hu ⊢; tauto
      · obtain ⟨b, r, rfl⟩ : ∃ b r, A = e :: b :: r := by
          rcases A with _ | ⟨a, _ | ⟨b, r⟩⟩
          · simp at a3
          · simp at a3
          · simp at a4; exact ⟨b, r, by rw [a4]⟩
        have hl : (e :: b :: r).length ≤ 2 * c + 1 := by
          refine h.trans ?_
          have h1 := hD v v1
          have h2 : ((e :: b :: r).filter fun u => ¬ H.Adj v u).length ≤ c := by
            rw [← List.toFinset_card_of_nodup (a1.filter _)]
            refine (card_le_card fun u hu => ?_).trans h1
            simp at hu ⊢; exact hu.2
          omega
        have hX := List.toFinset_card_le (e :: b :: r)
        obtain ⟨w, w1, w2, w3, w4⟩ := com e v ((e :: b :: r).toFinset ∪ {e', z, y'})
          ((card_union_le _ _).trans (by have := card_le_three (a := e') (b := z) (c := y'); omega))
        obtain ⟨w', w1', w2', w3', w4'⟩ := com v b (insert w ((e :: b :: r).toFinset ∪ {e', z, y'}))
          ((card_insert_le _ _).trans (by
            have := card_union_le (e :: b :: r).toFinset {e', z, y'}
            have := card_le_three (a := e') (b := z) (c := y'); omega))
        rw [mem_insert, not_or] at w1'
        obtain ⟨w5', w1'⟩ := w1'
        rw [mem_union, not_or, List.mem_toFinset] at w1 w1'
        rw [List.isChain_cons_cons] at a2
        have vw := w4.ne
        have vw' := w3'.ne
        refine ⟨e :: w :: v :: w' :: b :: r, ?_, ?_, by simp, by simp, ?_, fun u hu => ?_, by simp,
          fun u hu => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, not_or] at a1 w1 w1' v2 ⊢
          refine ⟨⟨Ne.symm w1.1.1, Ne.symm v2.1, Ne.symm w1'.1.1, a1.1⟩,
            ⟨vw.symm, Ne.symm w5', w1.1.2⟩, ⟨vw', v2.2⟩, w1'.1.2, a1.2⟩
        · simp only [List.isChain_cons_cons]
          exact ⟨w3, w4.symm, w3', w4'.symm, a2.2⟩
        · simpa [List.getLast?_cons_cons] using a5
        · simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | rfl | rfl | hu
          · exact a6 _ (by simp)
          · exact ⟨w2, w1.2⟩
          · exact ⟨hDT _ v1, v3⟩
          · exact ⟨w2', w1'.2⟩
          · exact a6 u (by simp [hu])
        · simp at hu ⊢; tauto
  obtain ⟨A, a1, a2, a3, a4, a5, a6, a7⟩ := grow _ [e, x, y]
    (by simp [x3.ne, x4.ne.symm, n2]) (by simp [x3, x4.symm]) (by simp) (by simp) (by simp)
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [mem_insert, mem_singleton, not_or]
      rcases hv with rfl | rfl | rfl
      · exact ⟨he, n1, Ne.symm z1.1, n3⟩
      · exact ⟨x2, x1⟩
      · exact ⟨hy, Ne.symm n4, Ne.symm z1.2, n6⟩) le_rfl
  refine ⟨A, [e', z, y'], ?_, fun v hv => ?_, a3, by simp, a4, rfl, a5, rfl, fun v hv => ?_, a2,
    by simp [z3, z4.symm]⟩
  · rw [List.nodup_append]
    refine ⟨a1, by simp [z3.ne, z4.ne.symm, n5], fun u hu v hv huv => (a6 u hu).2 ?_⟩
    subst huv; simpa using hv
  · rcases List.mem_append.1 hv with h | h
    · exact (a6 v h).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> assumption
  · rw [List.mem_append]
    exact (a7 v hv).imp id fun h => by simpa using h

end Tramo

theorem tramo {V : Type} [Fintype V] (G : SimpleGraph V) (T A : Finset V) (a k : V → ℕ) (Q : ℕ)
    (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) (ha : ∀ v, a v ≤ 3)
    (hs : ∑ v, a v = 2 * (Fintype.card V / 2))
    (hd : ∀ v, G.degree v + a v + 2 * k v = 2 * (Fintype.card V / 2))
    (hA : ∀ v, (1 / 2 + δ) * (#A : ℝ) ≤ (#{u ∈ A | G.Adj v u} : ℝ))
    (hTA : (8 : ℝ) * #T ≤ δ * #A) (hQ : 100 ≤ Q) (hQT : 50 * Q ≤ #T) :
    ∃ (y y' : V) (A B : Fin Q → List V), y ≠ y' ∧ y ∉ T ∧ y' ∉ T ∧
      (∀ i, (A i ++ B i).Nodup ∧ (∀ v ∈ A i ++ B i, v ∉ T) ∧ 2 ≤ (A i).length ∧
        2 ≤ (B i).length ∧ (A i).getLast? = some y ∧ (B i).getLast? = some y') ∧
      (∀ v, ∑ i, ((if (A i).head? = some v then 1 else 0) +
        if (B i).head? = some v then 1 else 0) ≤ a v) ∧
      (∀ u v, ∑ i, (ed s(u, v) (A i) + ed s(u, v) (B i)) ≤ if G.Adj u v then 1 else 0) ∧
      ∀ v ∉ T, k v < Q → ∀ i, v ∈ A i ++ B i := by
  have hAn : #A ≤ Fintype.card V := card_le_univ A
  have hT80 : 80 * #T ≤ #A := by
    have h2 : (δ : ℝ) * #A ≤ 1 / 10 * #A := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have h3 : (80 * #T : ℝ) ≤ #A := by linarith
    exact_mod_cast h3
  have common : ∀ u v, 16 * #T ≤ #{w ∈ A | G.Adj u w ∧ G.Adj v w} := fun u v => by
    have h2 := card_union_add_card_inter {w ∈ A | G.Adj u w} {w ∈ A | G.Adj v w}
    have h3 : #({w ∈ A | G.Adj u w} ∪ {w ∈ A | G.Adj v w}) ≤ #A :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [← filter_and] at h2
    have h4 := hA u
    have h5 := hA v
    have h6 : ((#({w ∈ A | G.Adj u w} ∪ {w ∈ A | G.Adj v w}) : ℕ) : ℝ) +
        (#{w ∈ A | G.Adj u w ∧ G.Adj v w} : ℕ) = (#{w ∈ A | G.Adj u w} : ℕ) +
          (#{w ∈ A | G.Adj v w} : ℕ) := by exact_mod_cast h2
    have h7 : ((#({w ∈ A | G.Adj u w} ∪ {w ∈ A | G.Adj v w}) : ℕ) : ℝ) ≤ #A := by exact_mod_cast h3
    have h8 : (16 * #T : ℝ) ≤ (#{w ∈ A | G.Adj u w ∧ G.Adj v w} : ℕ) := by linarith
    exact_mod_cast h8
  have hE : Fintype.card ((Fin Q ⊕ Fin Q) ⊕ Fin 2) ≤ Fintype.card {v // v ∉ T ∧ 1 ≤ a v} := by
    rw [Fintype.card_subtype]
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h2 : ∑ v, a v ≤ ∑ v, 3 * ((if v ∉ T ∧ 1 ≤ a v then 1 else 0) + if v ∈ T then 1 else 0) :=
      sum_le_sum fun v _ => by
        have := ha v
        by_cases h3 : v ∈ T <;> by_cases h4 : 1 ≤ a v <;> simp [h3, h4] <;> omega
    rw [← mul_sum, sum_add_distrib, ← card_filter, ← card_filter] at h2
    have h3 : #{v | v ∈ T} = #T := by congr 1; ext; simp
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hE
  have hg : ∀ s t, (g s : V) = g t → s = t := fun s t h => g.injective (Subtype.ext h)
  have key := turnos (O := List V × List V)
    (fun o u v => ed s(u, v) o.1 + ed s(u, v) o.2) (fun o u v => by rw [Sym2.eq_swap]) G.Adj
    (fun u v h => h.symm) Q Q le_rfl (fun i o => (o.1 ++ o.2).Nodup ∧ (∀ v ∈ o.1 ++ o.2, v ∉ T) ∧
      2 ≤ o.1.length ∧ 2 ≤ o.2.length ∧ o.1.head? = some (g (.inl (.inl i)) : V) ∧
      o.2.head? = some (g (.inl (.inr i)) : V) ∧ o.1.getLast? = some (g (.inr 0) : V) ∧
      o.2.getLast? = some (g (.inr 1) : V) ∧ ∀ v ∈ ({v | v ∉ T ∧ k v < Q} : Finset V), v ∈ o.1 ++ o.2)
    fun i R' r1 r2 r3 => by
      let H : SimpleGraph V := ⟨R', ⟨r1⟩, ⟨fun v h => G.irrefl (r2 _ _ h)⟩⟩
      have r4 : ∀ v, #{u | G.Adj v u ∧ ¬ H.Adj v u} ≤ 2 * Q := r3
      obtain ⟨A', B', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := paso H T
        {v | v ∉ T ∧ k v < Q} (fun v hv => (mem_filter.1 hv).2.1) (4 * Q + 2) (fun v hv => by
          have h2 := (mem_filter.1 hv).2.2
          have h3 : #{u | G.Adj v u} + #{u | ¬ G.Adj v u} = Fintype.card V := by
            rw [card_filter_add_card_filter_not, card_univ]
          have h4 : #{u | G.Adj v u} = G.degree v := by
            rw [← card_neighborFinset_eq_degree]; congr 1; ext; simp
          have h5 := hd v
          have h6 := ha v
          have h7 := r4 v
          have h8 : ({u | ¬ H.Adj v u} : Finset V) ⊆
              ({u | ¬ G.Adj v u} : Finset V) ∪ ({u | G.Adj v u ∧ ¬ H.Adj v u} : Finset V) := fun u hu => by
            simp only [mem_filter, mem_univ, true_and, mem_union] at hu ⊢; tauto
          have h9 := (card_le_card h8).trans (card_union_le _ _)
          omega) (fun u v => by
          have h2 := common u v
          have h3 := r4 u
          have h4 := r4 v
          have h5 : ({w ∈ A | G.Adj u w ∧ G.Adj v w} : Finset V) ⊆
              ({w | w ∉ T ∧ H.Adj u w ∧ H.Adj v w} : Finset V) ∪ (T ∪
                (({w | G.Adj u w ∧ ¬ H.Adj u w} : Finset V) ∪
              ({w | G.Adj v w ∧ ¬ H.Adj v w} : Finset V))) :=
            fun w hw => by
              simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢; tauto
          have h6 := (card_le_card h5).trans (card_union_le _ _)
          have h7 := card_union_le T
            (({w | G.Adj u w ∧ ¬ H.Adj u w} : Finset V) ∪
              ({w | G.Adj v w ∧ ¬ H.Adj v w} : Finset V))
          have h8 := card_union_le ({w | G.Adj u w ∧ ¬ H.Adj u w} : Finset V)
            ({w | G.Adj v w ∧ ¬ H.Adj v w} : Finset V)
          omega) (g (.inl (.inl i))) (g (.inl (.inr i))) (g (.inr 0)) (g (.inr 1))
          (g _).2.1 (g _).2.1 (g _).2.1 (g _).2.1 (by
            have h2 : ∀ {s t}, s ≠ t → (g s : V) ≠ g t := fun h h' => h (hg _ _ h')
            simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
              List.nodup_nil, and_true]
            refine ⟨⟨h2 ?_, h2 ?_, h2 ?_⟩, ⟨h2 ?_, h2 ?_⟩, h2 ?_⟩ <;> simp)
      have b12 := List.nodup_append.1 b1
      refine ⟨(A', B'), ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, fun v => ?_, fun u v => ?_⟩
      · have h2 := deg_list v b12.1
        have h3 := deg_list v b12.2.1
        have h4 := List.nodup_iff_count_le_one.1 b1 v
        rw [List.count_append] at h4
        simp only [sum_add_distrib]
        omega
      · have h2 := ed_le_one b12.1 u v
        have h3 := ed_le_one b12.2.1 u v
        by_cases h4 : ed s(u, v) A' = 0
        · by_cases h5 : ed s(u, v) B' = 0
          · simp [h4, h5]
          · have : R' u v := ed_chain r1 b11 h5
            simp [h4, this, h3]
        · have : R' u v := ed_chain r1 b10 h4
          have h5 : ed s(u, v) B' = 0 := by
            by_contra h5
            exact b12.2.2 u (ed_ne_zero h4).1 u (ed_ne_zero h5).1 rfl
          simp [h5, this, h2]
  obtain ⟨L, l1, -, l3⟩ := key
  refine ⟨g (.inr 0), g (.inr 1), fun i => (L i).1, fun i => (L i).2, fun h => ?_, (g _).2.1,
    (g _).2.1, fun i => ?_, fun v => ?_, l3, fun v hv hk i => ?_⟩
  · simpa using hg _ _ h
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := l1 i
    exact ⟨b1, b2, b3, b4, b7, b8⟩
  · have h2 : ∑ i, ((if (L i).1.head? = some v then 1 else 0) +
        if (L i).2.head? = some v then 1 else 0) =
        #{s : Fin Q ⊕ Fin Q | (g (.inl s) : V) = v} := by
      rw [card_filter, Fintype.sum_sum_type, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := l1 i
      rw [b5, b6]; simp only [Option.some.injEq]
    rw [h2]
    rcases ({s : Fin Q ⊕ Fin Q | (g (.inl s) : V) = v} : Finset _).eq_empty_or_nonempty with h3 | ⟨s, hs⟩
    · rw [h3]; simp
    · have h4 := (mem_filter.1 hs).2
      refine le_trans (card_le_one.2 fun s hs t ht => ?_) (h4 ▸ (g (.inl s)).2.2)
      have := hg _ _ ((mem_filter.1 hs).2.trans (mem_filter.1 ht).2.symm)
      simpa using this
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := l1 i
    exact b9 v (by simp [hv, hk])

section Giro
variable {V : Type*}

theorem ed_pos (A B : List V) (u v : V) : ed s(u, v) (A ++ u :: v :: B) ≠ 0 := by
  have h : lk u s(u, v) (some v) = 1 := by simp [lk]
  rw [ed_append, List.head?_cons, h]; omega

theorem ed_join {A B : List V} {x y : V} (hA : A.getLast? = some x) (hB : B.head? = some y)
    (e : Sym2 V) : ed e (A ++ B) = ed e A + ed e B + if s(x, y) = e then 1 else 0 := by
  rcases B with _ | ⟨z, B⟩
  · simp at hB
  · simp only [List.head?_cons, Option.some.injEq] at hB
    subst hB
    rw [ed_append, hA, ed]
    simp only [lk, Option.map_some, Option.some.injEq, Sym2.eq_swap (a := z)]
    ring

theorem giro {A M C : List V} {x m m' c : V} (hA : A.getLast? = some x) (hM : M.head? = some m)
    (hM' : M.getLast? = some m') (hC : C.head? = some c) (e : Sym2 V) :
    ed e (A ++ (M.reverse ++ C)) + (if s(x, m) = e then 1 else 0) + (if s(m', c) = e then 1 else 0) =
      ed e (A ++ (M ++ C)) + (if s(x, m') = e then 1 else 0) + if s(m, c) = e then 1 else 0 := by
  rw [ed_join hA (y := m') (by simp [List.head?_append, hM']),
    ed_join hA (y := m) (by simp [List.head?_append, hM]),
    ed_join (x := m) (by simpa using hM) hC, ed_join hM' hC, ed_reverse]
  ring

theorem cruce (Z Y Na Nb : Finset V) (hb : Nb ⊆ Z) : ∀ l : List V,
    (∀ A u w B, l = A ++ u :: w :: B → w ∈ Na → u ∈ Z ∨ w ∈ Y) →
    (∃ A u w B, l = A ++ u :: w :: B ∧ w ∈ Na ∧ u ∈ Nb) ∨
      l.tail.countP (· ∈ Na) + l.dropLast.countP (· ∈ Nb) ≤
        l.countP (· ∈ Z) + l.tail.countP (· ∈ Y)
  | [], _ => .inr (by simp)
  | [x], _ => .inr (by simp)
  | x :: y :: l, h => by
    rcases cruce Z Y Na Nb hb (y :: l) fun A u w B h1 =>
        h (x :: A) u w B (by rw [h1]; rfl) with ⟨A, u, w, B, h1, h2⟩ | h1
    · exact .inl ⟨x :: A, u, w, B, by rw [h1]; rfl, h2⟩
    by_cases h2 : y ∈ Na ∧ x ∈ Nb
    · exact .inl ⟨[], x, y, l, rfl, h2⟩
    right
    have h3 := h [] x y l rfl
    have h4 := @hb x
    simp only [List.tail_cons, List.dropLast_cons_cons, List.countP_cons, decide_eq_true_eq] at h1 ⊢
    by_cases a1 : y ∈ Na <;> by_cases a2 : x ∈ Nb <;> by_cases a3 : x ∈ Z <;>
      by_cases a4 : y ∈ Y <;> simp [a1, a2, a3, a4] at h2 h3 h4 h1 ⊢ <;> omega

theorem cuenta {l : List V} (h : l.Nodup) (N : Finset V) : l.countP (· ∈ N) ≤ #N := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _)]
  exact card_le_card fun v hv => by simpa using (List.mem_filter.1 (List.mem_toFinset.1 hv)).2

theorem cuenta' {l : List V} (N : Finset V) (hN : ∀ v ∈ N, v ∈ l) : #N ≤ l.countP (· ∈ N) := by
  rw [List.countP_eq_length_filter]
  refine le_trans (card_le_card fun v hv => ?_) (List.toFinset_card_le _)
  simp [hv, hN v hv]

theorem dosopt [Fintype V] (Z Y : Finset V) (R : V → V → Prop) (hR : ∀ u v, R u v → R v u)
    (hRi : ∀ v, ¬ R v v) (deg : ∀ z ∈ Z, #Z + #Y < 2 * #{w ∈ Z | R z w}) (a b : V) (ha : a ∉ Z)
    (hb : b ∉ Z) (n : ℕ) (l : List V) (h1 : l.Nodup) (h2 : ∀ z ∈ Z, z ∈ l)
    (h3 : l.head? = some b) (h4 : l.getLast? = some a)
    (h5 : ∀ u v, ed s(u, v) l ≠ 0 → u ∉ Z → v ∈ Z → v ∈ Y)
    (h6 : ∑ e : Sym2 V with ∃ u v, e = s(u, v) ∧ u ∈ Z ∧ v ∈ Z ∧ ¬ R u v, ed e l ≤ n) :
    ∃ l' : List V, l'.Perm l ∧ l'.head? = some b ∧ l'.getLast? = some a ∧
      (∀ u v, ¬ (u ∈ Z ∧ v ∈ Z) → ed s(u, v) l' = ed s(u, v) l) ∧
      ∀ u v, u ∈ Z → v ∈ Z → ed s(u, v) l' ≠ 0 → R u v := by
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (Sym2 V), Bad =
      ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ u ∈ Z ∧ v ∈ Z ∧ ¬ R u v} : Finset (Sym2 V)) := ⟨_, rfl⟩
  have mB : ∀ u v, s(u, v) ∈ Bad ↔ u ∈ Z ∧ v ∈ Z ∧ ¬ R u v := fun u v => by
    rw [hBad]; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u', v', h, a1, a2, a3⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a1, a2, a3⟩
      · exact ⟨a2, a1, fun h => a3 (hR _ _ h)⟩
    · exact fun h => ⟨u, v, rfl, h⟩
  rw [← hBad] at h6
  induction n generalizing l with
  | zero =>
    refine ⟨l, .refl _, h3, h4, fun _ _ _ => rfl, fun u v hu hv h => ?_⟩
    by_contra h7
    have := single_le_sum (f := fun e => ed e l) (fun _ _ => Nat.zero_le _) ((mB u v).2 ⟨hu, hv, h7⟩)
    omega
  | succ n ih =>
    have paso2 : ∀ (A M C : List V) (x m m' c : V), l = A ++ (M ++ C) → A.getLast? = some x →
        M.head? = some m → M.getLast? = some m' → C.head? = some c → x ∈ Z → m ∈ Z → m' ∈ Z →
        c ∈ Z → R x m' → R m c → (¬ R x m ∨ ¬ R m' c) → ∃ l' : List V, l'.Perm l ∧
          l'.head? = some b ∧ l'.getLast? = some a ∧
          (∀ u v, ¬ (u ∈ Z ∧ v ∈ Z) → ed s(u, v) l' = ed s(u, v) l) ∧
          ∀ u v, u ∈ Z → v ∈ Z → ed s(u, v) l' ≠ 0 → R u v := by
      intro A M C x m m' c hl hA hM hM' hC z1 z2 z3 z4 r1 r2 r3
      have hp : (A ++ (M.reverse ++ C)).Perm l := by
        rw [hl]
        exact (((List.reverse_perm M).append_right C).append_left A)
      have key := giro hA hM hM' hC
      rw [← hl] at key
      have off : ∀ u v, ¬ (u ∈ Z ∧ v ∈ Z) →
          ed s(u, v) (A ++ (M.reverse ++ C)) = ed s(u, v) l := fun u v huv => by
        have h7 : ∀ {u' v'}, u' ∈ Z → v' ∈ Z → ¬ s(u', v') = s(u, v) := fun h8 h9 h => by
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv ⟨h8, h9⟩
          · exact huv ⟨h9, h8⟩
        have := key s(u, v)
        simpa [h7 z1 z2, h7 z3 z4, h7 z1 z3, h7 z2 z4] using this
      have hs := sum_congr (rfl : Bad = Bad) fun e _ => key e
      simp only [sum_add_distrib, sum_ite_eq, mB, z1, z2, z3, z4, true_and, r1, r2, not_true,
        ite_false, add_zero] at hs
      obtain ⟨l', b1, b2, b3, b4, b5⟩ := ih (A ++ (M.reverse ++ C)) (hp.nodup_iff.2 h1)
        (fun z hz => hp.mem_iff.2 (h2 z hz)) (by
          rw [hl, List.head?_append] at h3
          rw [List.head?_append]
          rcases A with _ | ⟨x', A⟩
          · simp at hA
          · simpa using h3) (by
          rw [hl, List.getLast?_append, List.getLast?_append] at h4
          rw [List.getLast?_append, List.getLast?_append]
          rcases C.eq_nil_or_concat with rfl | ⟨C, x', rfl⟩
          · simp at hC
          · simpa using h4) (fun u v h hu hv => h5 u v (off u v (fun h => hu h.1) ▸ h) hu hv) (by
          rcases r3 with r3 | r3 <;> simp only [r3, not_false_eq_true, ite_true] at hs <;> omega)
      exact ⟨l', b1.trans hp, b2, b3, fun u v h => (b4 u v h).trans (off u v h), b5⟩
    by_cases hz : ∑ e ∈ Bad, ed e l = 0
    · exact ih l h1 h2 h3 h4 h5 (by omega)
    obtain ⟨e, he, he'⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨A, y, x, B, hl, hyx⟩ : ∃ A y x B, l = A ++ y :: x :: B ∧ s(y, x) ∈ Bad := by
      induction e with | _ u v
      obtain ⟨A, B, h | h⟩ := ed_split he'
      · exact ⟨A, u, v, B, h, he⟩
      · exact ⟨A, v, u, B, h, by rwa [Sym2.eq_swap]⟩
    obtain ⟨y1, x1, yx⟩ := (mB y x).1 hyx
    rcases cruce Z Y {w ∈ Z | R x w} {w ∈ Z | R y w} (filter_subset _ _) l
      (fun A u w B h hw => by
        by_contra! h7
        refine h7.2 (h5 u w ?_ h7.1 (mem_filter.1 hw).1)
        rw [h]; exact ed_pos A B u w) with ⟨A1, u, w, B1, hl', hw, hu⟩ | h7
    · obtain ⟨w1, xw⟩ := mem_filter.1 hw
      obtain ⟨u1, yu⟩ := mem_filter.1 hu
      rcases List.append_eq_append_iff.1 (hl'.symm.trans hl) with ⟨as, h7, h8⟩ | ⟨bs, h7, h8⟩
      · rcases as with _ | ⟨u', as⟩
        · simp at h8; exact absurd (h8.1 ▸ yu) (hRi _)
        · simp only [List.cons_append, List.cons.injEq] at h8
          obtain ⟨rfl, h8⟩ := h8
          refine paso2 (A1 ++ [u]) (as ++ [y]) (x :: B) u w y x (by rw [hl, h7]; simp) (by simp) ?_
            (by simp) rfl u1 w1 y1 x1 (hR _ _ yu) (hR _ _ xw) (.inr yx)
          rcases as with _ | ⟨w', as⟩ <;> simp at h8 ⊢ <;> exact h8.1.symm
      · rcases bs with _ | ⟨u', bs⟩
        · simp at h8; exact absurd (h8.1 ▸ yu) (hRi _)
        · simp only [List.cons_append, List.cons.injEq] at h8
          obtain ⟨rfl, h8⟩ := h8
          refine paso2 (A ++ [y]) (bs ++ [u]) (w :: B1) y x u w (by rw [hl', h7]; simp) (by simp) ?_
            (by simp) rfl y1 x1 u1 w1 yu xw (.inl yx)
          rcases bs with _ | ⟨w', bs⟩ <;> simp at h8 ⊢ <;> exact h8.1.symm
    · exfalso
      have d1 := deg x x1
      have d2 := deg y y1
      obtain ⟨t, rfl⟩ : ∃ t, l = b :: t := by
        rcases l with _ | ⟨b', t⟩
        · simp at h3
        · simp at h3; exact ⟨t, by rw [h3]⟩
      have c1 := cuenta' (l := t) {w ∈ Z | R x w} fun v hv => by
        have h8 := (mem_filter.1 hv).1
        rcases List.mem_cons.1 (h2 v h8) with rfl | h9
        · exact absurd h8 hb
        · exact h9
      have c2 := cuenta' (l := (b :: t).dropLast) {w ∈ Z | R y w} fun v hv => by
        have h8 := (mem_filter.1 hv).1
        have h9 := h2 v h8
        rw [← List.dropLast_append_getLast? a h4, List.mem_append] at h9
        rcases h9 with h9 | h9
        · exact h9
        · rw [List.mem_singleton] at h9; exact absurd (h9 ▸ h8) ha
      have c3 := cuenta h1 Z
      have c4 := cuenta (List.nodup_cons.1 h1).2 Y
      rw [List.tail_cons] at h7
      omega

end Giro

section Lista
variable {X : Type*}

theorem lista (E : X → X → Prop) (ψ : X → ℕ) (hψ : ∀ s t, E s t → ψ s < ψ t)
    (u1 : ∀ s t t', E s t → E s t' → t = t') (u2 : ∀ s s' t, E s t → E s' t → s = s')
    (S : Finset X) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      (∀ u ∈ S, ∀ v ∈ S, E u v → ∃ A B, l = A ++ u :: v :: B) ∧
      l.IsChain fun u v => E u v ∨ (∀ t ∈ S, ¬ E u t) ∧ ∀ s ∈ S, ¬ E s v := by
  induction S using Finset.induction_on_max_value ψ with
  | empty => exact ⟨[], by simp⟩
  | insert a S ha hmax ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    have na : ∀ t ∈ insert a S, ¬ E a t := fun t ht h => by
      have h5 := hψ _ _ h
      rcases mem_insert.1 ht with rfl | h6
      · omega
      · have := hmax t h6; omega
    have hal : a ∉ l := fun h => ha ((h2 a).1 h)
    by_cases hu : ∃ u ∈ S, E u a
    · obtain ⟨u, huS, hua⟩ := hu
      obtain ⟨A, B, rfl⟩ := List.append_of_mem ((h2 u).2 huS)
      have hnd := List.nodup_middle.1 h1
      have hne : ∀ x, x ≠ u → ∀ y ∈ S, (E x y ∨ (∀ t ∈ S, ¬ E x t) ∧ ∀ s ∈ S, ¬ E s y) →
          (E x y ∨ (∀ t ∈ insert a S, ¬ E x t) ∧ ∀ s ∈ insert a S, ¬ E s y) := by
        rintro x hx y hy (h | ⟨h, h'⟩)
        · exact .inl h
        · refine .inr ⟨fun t ht h5 => ?_, fun s hs h5 => ?_⟩
          · rcases mem_insert.1 ht with rfl | h6
            · exact hx (u2 _ _ _ h5 hua)
            · exact h t h6 h5
          · rcases mem_insert.1 hs with rfl | h6
            · exact na y (mem_insert_of_mem hy) h5
            · exact h' s h6 h5
      refine ⟨A ++ u :: a :: B, ?_, fun x => ?_, fun x hx y hy hxy => ?_, ?_⟩
      · have : A ++ u :: a :: B = (A ++ [u]) ++ a :: B := by simp
        rw [this, List.nodup_middle, List.nodup_cons]
        exact ⟨by simpa using hal, by simpa using h1⟩
      · have := h2 x
        simp only [List.mem_append, List.mem_cons, mem_insert] at this ⊢
        rw [← this]; tauto
      · rcases mem_insert.1 hx with rfl | hx
        · exact absurd hxy (na y hy)
        rcases mem_insert.1 hy with rfl | hy
        · obtain rfl := u2 _ _ _ hxy hua
          exact ⟨A, B, rfl⟩
        have hxu : x ≠ u := by rintro rfl; exact ha (u1 _ _ _ hxy hua ▸ hy)
        obtain ⟨A1, B1, h5⟩ := h3 x hx y hy hxy
        rcases List.append_eq_append_iff.1 h5 with ⟨as, h6, h7⟩ | ⟨bs, h6, h7⟩
        · rcases as with _ | ⟨u', as⟩
          · simp at h7; exact absurd h7.1.symm hxu
          · simp only [List.cons_append, List.cons.injEq] at h7
            obtain ⟨rfl, h7⟩ := h7
            exact ⟨A ++ u :: a :: as, B1, by rw [h7]; simp⟩
        · rcases bs with _ | ⟨x', _ | ⟨y', bs⟩⟩
          · simp at h7; exact absurd h7.1 hxu
          · simp only [List.cons_append, List.cons.injEq, List.nil_append] at h7
            obtain ⟨rfl, rfl, h7⟩ := h7
            exact ⟨A1, a :: B, by rw [h6]; simp⟩
          · simp only [List.cons_append, List.cons.injEq] at h7
            obtain ⟨rfl, rfl, h7⟩ := h7
            exact ⟨A1, bs ++ u :: a :: B, by rw [h6]; simp⟩
      · rw [List.isChain_split] at h4
        rw [List.isChain_append_cons_cons]
        refine ⟨?_, .inl hua, ?_⟩
        · rw [List.isChain_append] at h4 ⊢
          have hAu : ∀ x ∈ A, x ≠ u := fun x hx h => (List.nodup_cons.1 hnd).1 (by simp [← h, hx])
          refine ⟨h4.1.1.imp_of_mem_imp fun x y hx hy h => hne x (hAu x hx) y
            ((h2 y).1 (by simp [hy])) h, by simp, fun x hx y hy => ?_⟩
          have hy' : u = y := by simpa using hy
          subst hy'
          exact hne x (hAu x (List.mem_of_getLast? hx)) u huS (h4.1.2.2 x hx u hy)
        · rcases B with _ | ⟨w, B⟩
          · simp
          rw [List.isChain_cons_cons] at h4 ⊢
          have hw : w ∈ S := (h2 w).1 (by simp)
          refine ⟨.inr ⟨na, fun s hs h5 => ?_⟩, h4.2.2.imp_of_mem_imp fun x y hx hy h => ?_⟩
          · rcases mem_insert.1 hs with rfl | h6
            · exact na w (mem_insert_of_mem hw) h5
            · rcases h4.2.1 with h7 | h7
              · exact ha (u1 _ _ _ h7 hua ▸ hw)
              · exact h7.2 s h6 h5
          · refine hne x (fun h => (List.nodup_cons.1 hnd).1 ?_) y ((h2 y).1 ?_) h
            · rw [← h, List.mem_append]; exact .inr hx
            · rw [List.mem_append]; exact .inr (List.mem_cons_of_mem _ hy)
    · push Not at hu
      have nb : ∀ s ∈ insert a S, ¬ E s a := fun s hs => by
        rcases mem_insert.1 hs with rfl | h
        · exact na _ hs
        · exact hu s h
      refine ⟨l ++ [a], ?_, fun x => ?_, fun x hx y hy hxy => ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨h1, by simp, fun x hx y hy h => hal (by simp at hy; rwa [← hy, ← h])⟩
      · simp [h2, or_comm]
      · rcases mem_insert.1 hx with rfl | hx
        · exact absurd hxy (na y hy)
        rcases mem_insert.1 hy with rfl | hy
        · exact absurd hxy (nb x hx)
        obtain ⟨A, B, rfl⟩ := h3 x hx y hy hxy
        exact ⟨A, B ++ [a], by simp⟩
      · rw [List.isChain_append]
        refine ⟨h4.imp_of_mem_imp fun x y hx hy h => ?_, by simp, fun x hx y hy => ?_⟩
        · rcases h with h | ⟨h, h'⟩
          · exact .inl h
          refine .inr ⟨fun t ht h5 => ?_, fun s hs h5 => ?_⟩
          · rcases mem_insert.1 ht with rfl | h6
            · exact hu x ((h2 x).1 hx) h5
            · exact h t h6 h5
          · rcases mem_insert.1 hs with rfl | h6
            · exact na y (mem_insert_of_mem ((h2 y).1 hy)) h5
            · exact h' s h6 h5
        · have hy' : a = y := by simpa using hy
          subst hy'
          have hxl := List.mem_of_getLast? hx
          refine .inr ⟨fun t ht h5 => ?_, nb⟩
          rcases mem_insert.1 ht with rfl | h6
          · exact hu x ((h2 x).1 hxl) h5
          · obtain ⟨A, B, rfl⟩ := h3 x ((h2 x).1 hxl) t h6 h5
            have h7 : x ∈ t :: B := by
              rw [show A ++ x :: t :: B = (A ++ [x]) ++ t :: B by simp, List.getLast?_append] at hx
              rcases h8 : (t :: B).getLast? with _ | x'
              · simp at h8
              · rw [h8] at hx
                have : x' = x := by simpa using hx
                exact this ▸ List.mem_of_getLast? h8
            have h8 := List.nodup_cons.1 (List.nodup_middle.1 h1)
            exact h8.1 (List.mem_append.2 (.inr h7))

theorem color {V : Type*} [Fintype V] (Z Y : Finset V) (E : Option V → Option V → Prop)
    (S : Finset (Option V)) (ψ : Option V → ℕ) (hψ : ∀ s t, E s t → ψ s < ψ t)
    (u1 : ∀ s t t', E s t → E s t' → t = t') (u2 : ∀ s s' t, E s t → E s' t → s = s')
    (hn : none ∈ S) (hE : ∀ s t, E s t → s ∈ S ∧ t ∈ S)
    (hs : ∀ s ∈ S, (∀ t, ¬ E s t) → ∃ z ∈ Z, s = some z)
    (hp : ∀ t ∈ S, (∀ s, ¬ E s t) → ∃ z ∈ Z, t = some z) (hZS : ∀ z ∈ Z, some z ∈ S)
    (hnZ : ∀ v, E none (some v) ∨ E (some v) none → v ∉ Z)
    (hY : ∀ u v, E (some u) (some v) ∨ E (some v) (some u) → v ∈ Z → v ∈ Y)
    (R : V → V → Prop) (hR : ∀ u v, R u v → R v u) (hRi : ∀ v, ¬ R v v)
    (deg : ∀ z ∈ Z, #Z + #Y < 2 * #{w ∈ Z | R z w}) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ some v ∈ S) ∧
      (∃ b, l.head? = some b ∧ E none (some b)) ∧ (∃ a, l.getLast? = some a ∧ E (some a) none) ∧
      (∀ u v, ¬ (u ∈ Z ∧ v ∈ Z) →
        (ed s(u, v) l ≠ 0 ↔ E (some u) (some v) ∨ E (some v) (some u))) ∧
      ∀ u v, u ∈ Z → v ∈ Z → ed s(u, v) l ≠ 0 → R u v := by
  have irr : ∀ s, ¬ E s s := fun s h => (hψ _ _ h).ne rfl
  obtain ⟨a, haE⟩ : ∃ a, E (some a) none := by
    by_contra! h
    obtain ⟨z, -, h1⟩ := hp none hn (by rintro (_ | s); exacts [irr none, h s])
    simp at h1
  obtain ⟨b, hbE⟩ : ∃ b, E none (some b) := by
    by_contra! h
    obtain ⟨z, -, h1⟩ := hs none hn (by rintro (_ | s); exacts [irr none, h s])
    simp at h1
  obtain ⟨l₀, h1, h2, h3, h4⟩ := lista E ψ hψ u1 u2 S
  obtain ⟨A, B, hAB⟩ := h3 _ (hE _ _ haE).1 _ hn haE
  obtain ⟨A', B', hAB'⟩ := h3 _ hn _ (hE _ _ hbE).2 hbE
  have hnn : none ∉ (A ++ [some a]) ++ B := by
    rw [show A ++ some a :: none :: B = (A ++ [some a]) ++ none :: B by simp] at hAB
    exact (List.nodup_cons.1 (List.nodup_middle.1 (hAB ▸ h1))).1
  have hnn' : none ∉ A' ++ some b :: B' :=
    (List.nodup_cons.1 (List.nodup_middle.1 (hAB' ▸ h1))).1
  rw [List.mem_append, not_or] at hnn hnn'
  have hj : (A ++ [some a]) ++ none :: B = A' ++ none :: some b :: B' := by
    rw [← hAB', hAB]; simp
  obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem hnn.1 hnn.2).1 hj
  have hl₀ : l₀ = (A ++ [some a]) ++ none :: (some b :: B') := by rw [hAB]; simp
  have hperm : (none :: ((some b :: B') ++ (A ++ [some a]))).Perm l₀ := by
    rw [hl₀]
    exact (List.perm_append_comm.cons _).trans List.perm_middle.symm
  have hnd := List.nodup_cons.1 (hperm.nodup_iff.2 h1)
  obtain ⟨l₁, hl₁⟩ := unsome _ hnd.1
  have hmem : ∀ v, v ∈ l₁ ↔ some v ∈ S := fun v => by
    rw [← h2, ← hperm.mem_iff, ← hl₁]; simp
  have hnd₁ : l₁.Nodup := List.Nodup.of_map _ (hl₁ ▸ hnd.2)
  have hhead : l₁.head? = some b := by
    have : (l₁.map some).head? = some (some b) := by rw [hl₁]; simp
    simpa using this
  have hlast : l₁.getLast? = some a := by
    have : (l₁.map some).getLast? = some (some a) := by
      rw [hl₁, List.getLast?_append, List.getLast?_append]; simp
    simpa using this
  have hch : l₁.IsChain fun u v => E (some u) (some v) ∨ u ∈ Z ∧ v ∈ Z := by
    have h5 : ((some b :: B') ++ (A ++ [some a])).IsChain fun u v => E u v ∨
        (∀ t ∈ S, ¬ E u t) ∧ ∀ s ∈ S, ¬ E s v := by
      have h6 := h4
      rw [hl₀, List.isChain_split, List.isChain_cons_cons] at h6
      rw [List.isChain_append]
      refine ⟨h6.2.2, (List.isChain_append.1 h6.1).1, fun x hx y hy => .inr
        ⟨fun t ht h7 => ?_, fun s hs' h7 => ?_⟩⟩
      · have hxS : x ∈ S := (hE _ _ h7).1
        obtain ⟨A₂, B₂, h8⟩ := h3 x hxS t ht h7
        have h9 : l₀.getLast? = some x := by
          rw [hl₀, List.getLast?_append, List.getLast?_cons_cons, hx]; rfl
        have h10 := h1
        rw [h8, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at h10
        refine h10.1.2 ?_
        rw [h8, show A₂ ++ x :: t :: B₂ = (A₂ ++ [x]) ++ t :: B₂ by simp, List.getLast?_append] at h9
        rcases h11 : (t :: B₂).getLast? with _ | x'
        · simp at h11
        · rw [h11] at h9
          have : x' = x := by simpa using h9
          exact this ▸ List.mem_of_getLast? h11
      · have hyS : y ∈ S := (hE _ _ h7).2
        obtain ⟨A₂, B₂, h8⟩ := h3 s hs' y hyS h7
        have h9 : l₀.head? = some y := by
          rw [hl₀, List.head?_append, hy]; rfl
        have h10 := h1
        rw [h8, show A₂ ++ s :: y :: B₂ = (A₂ ++ [s]) ++ y :: B₂ by simp, List.nodup_middle,
          List.nodup_cons, List.mem_append, not_or] at h10
        refine h10.1.1 ?_
        rw [h8] at h9
        rcases A₂ with _ | ⟨x', A₂⟩
        · have : s = y := by simpa using h9
          simp [this]
        · have : x' = y := by simpa using h9
          simp [this]
    rw [← hl₁, List.isChain_map] at h5
    refine h5.imp_of_mem_imp fun u v hu hv h => ?_
    rcases h with h | ⟨h, h'⟩
    · exact .inl h
    · obtain ⟨z, hz, h6⟩ := hs _ ((hmem u).1 hu) fun t h7 => h t (hE _ _ h7).2 h7
      obtain ⟨z', hz', h6'⟩ := hp _ ((hmem v).1 hv) fun t h7 => h' t (hE _ _ h7).1 h7
      simp only [Option.some.injEq] at h6 h6'
      subst h6 h6'
      exact .inr ⟨hz, hz'⟩
  have harc : ∀ u v, E (some u) (some v) → ed s(u, v) l₁ ≠ 0 := fun u v h => by
    obtain ⟨A₂, B₂, h5⟩ := h3 _ (hE _ _ h).1 _ (hE _ _ h).2 h
    have h6 : ed s(some u, some v) l₀ ≠ 0 := by
      rw [h5]; exact ed_pos _ _ _ _
    have h7 := ed_map some (Option.some_injective V) s(u, v) l₁
    rw [Sym2.map_mk] at h7
    rw [← h7, hl₁, ed_join (x := (some b :: B').getLast (by simp))
      (y := (A ++ [some a]).head (by simp)) (List.getLast?_eq_some_getLast _)
      (List.head?_eq_some_head _)]
    rw [hl₀, ed_append, lk_ne _ (by simp) (by simp), lk_ne _ (by simp) (by simp)] at h6
    omega
  have hiff : ∀ u v, ¬ (u ∈ Z ∧ v ∈ Z) →
      (ed s(u, v) l₁ ≠ 0 ↔ E (some u) (some v) ∨ E (some v) (some u)) := fun u v huv => by
    constructor
    · intro h
      obtain ⟨A₂, B₂, h5 | h5⟩ := ed_split h
      · exact .inl (((List.isChain_append_cons_cons.1 (h5 ▸ hch)).2.1).resolve_right huv)
      · exact .inr (((List.isChain_append_cons_cons.1 (h5 ▸ hch)).2.1).resolve_right
          fun h => huv ⟨h.2, h.1⟩)
    · rintro (h | h)
      · exact harc u v h
      · rw [Sym2.eq_swap]; exact harc v u h
  obtain ⟨l, c1, c2, c3, c4, c5⟩ := dosopt Z Y R hR hRi deg a b (hnZ a (.inr haE)) (hnZ b (.inl hbE))
    _ l₁ hnd₁ (fun z hz => (hmem z).2 (hZS z hz)) hhead hlast (fun u v h hu hv =>
      hY u v ((hiff u v fun h => hu h.1).1 h) hv) le_rfl
  exact ⟨l, c1.nodup_iff.2 hnd₁, fun v => c1.mem_iff.trans (hmem v), ⟨b, c2, hbE⟩, ⟨a, c3, haE⟩,
    fun u v h => by rw [c4 u v h, hiff u v h], c5⟩

end Lista

section Colores
attribute [-instance] instDecidableEqSum Option.instDecidableEq Sum.instBEq

theorem falta {X : Type*} [Fintype X] {p : ℕ} (ρ : Fin p → X → Prop)
    (hu : ∀ c t t', ρ c t → ρ c t' → t = t') (m : X → ℕ)
    (hm : ∀ t, ∑ c, (if ρ c t then 1 else 0) = m t) : #{c | ∀ t, ¬ ρ c t} + ∑ t, m t = p := by
  have h : ∀ c, (if ∀ t, ¬ ρ c t then 1 else 0) + ∑ t, (if ρ c t then 1 else 0) = 1 := fun c => by
    by_cases h : ∀ t, ¬ ρ c t
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨t, ht⟩ := h
      rw [sum_eq_single t (fun t' _ h' => ite_eq_right fun h => h' (hu c _ _ h ht)) (by simp),
        ite_eq_left ht]
  rw [card_filter, ← sum_congr rfl fun t _ => hm t, sum_comm, ← sum_add_distrib,
    sum_congr rfl fun c _ => h c]
  simp

theorem colores {X : Type*} [Fintype X] (m : X → X → ℕ) (p q : ℕ) (hr : ∀ s, ∑ t, m s t ≤ p)
    (hc : ∀ t, ∑ s, m s t ≤ p) (h : p * Fintype.card X ≤ ∑ s, ∑ t, m s t + p * q) :
    ∃ τ : Fin p → X → X → Prop, (∀ c s t t', τ c s t → τ c s t' → t = t') ∧
      (∀ c s s' t, τ c s t → τ c s' t → s = s') ∧
      (∀ s t, ∑ c, (if τ c s t then 1 else 0) = m s t) ∧
      (∀ c, #{s | ∀ t, ¬ τ c s t} ≤ q) ∧ ∀ c, #{t | ∀ s, ¬ τ c s t} ≤ q := by
  obtain ⟨σ, s1, s2⟩ := fill (W := Empty) p q q (fun s j => j.elim (m s) fun e => e.elim)
    (fun s => by simpa using hr s) (by
      rintro (t | e)
      · simpa using hc t
      · exact e.elim) (by simp) (by simpa using h)
  refine ⟨fun c s t => σ c (.inl s) = .inl (.inl t), fun c s t t' h h' => ?_,
    fun c s s' t h h' => ?_, fun s t => s2 s (.inl t), fun c => ?_, fun c => ?_⟩
  · simpa using h.symm.trans h'
  · simpa using (s1 c).1 (h.trans h'.symm)
  · have h1 : #(({s | ∀ t, ¬ σ c (.inl s) = .inl (.inl t)} : Finset X).image fun s => σ c (.inl s)) ≤
        #((univ : Finset (Fin q)).image fun d => (.inr d : (X ⊕ Empty) ⊕ Fin q)) :=
      card_le_card fun j hj => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
        have hs := (mem_filter.1 hs).2
        rcases hj : σ c (.inl s) with (t | e) | d
        · exact absurd hj (hs t)
        · exact e.elim
        · exact mem_image_of_mem _ (mem_univ d)
    rw [card_image_of_injective _ fun s s' h => by simpa using (s1 c).1 h] at h1
    exact h1.trans (card_image_le.trans (by simp))
  · have h1 : #(({t | ∀ s, ¬ σ c (.inl s) = .inl (.inl t)} : Finset X).image
        fun t => (.inl (.inl t) : (X ⊕ Empty) ⊕ Fin q)) ≤
        #((univ : Finset (Fin q)).image fun a => σ c (.inr a)) :=
      card_le_card fun j hj => by
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
        have ht := (mem_filter.1 ht).2
        obtain ⟨s | a, hs⟩ := (s1 c).2 (.inl (.inl t))
        · exact absurd hs (ht s)
        · exact mem_image.2 ⟨a, mem_univ a, hs⟩
    rw [card_image_of_injective _ fun s s' h => by simpa using h] at h1
    exact h1.trans (card_image_le.trans (by simp))

theorem enumera {α : Type*} (U : Finset α) (J : ℕ) (h : #U ≤ J) :
    ∃ f : α → ℕ, (∀ a ∈ U, f a < J) ∧ ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b := by
  refine ⟨fun a => if h : a ∈ U then U.equivFin ⟨a, h⟩ else 0, fun a ha => ?_, fun a ha b hb h => ?_⟩
  · simp only [ha, dite_true]; exact (U.equivFin ⟨a, ha⟩).2.trans_le h
  · simp only [ha, hb, dite_true] at h
    simpa using U.equivFin.injective (Fin.ext h)

theorem arcos {V : Type*} [Fintype V] (Z : Finset V) (φ : V → ℕ) (h q : ℕ) (F : V → V → Prop)
    (hF : ∀ u v, F u v → φ u < φ v ∧ u ∉ Z ∧ v ∉ Z) (τ : Option V → Option V → Prop)
    (a1 : ∀ s t t', τ s t → τ s t' → t = t') (a2 : ∀ s s' t, τ s t → τ s' t → s = s')
    (t1 : ∀ u v, τ (some u) (some v) → u = v ∨ F u v) (t2 : ∀ u, τ (some u) none → φ u ≤ h ∧ u ∉ Z)
    (t3 : ∀ v, τ none (some v) → h < φ v ∧ v ∉ Z) (t4 : ¬ τ none none)
    (t5 : ∀ z ∈ Z, τ (some z) (some z)) (n1 : ∃ t, τ none t) (n2 : ∃ s, τ s none)
    (Un : V → Bool → Prop) (hUt : ∀ v, Un v true ↔ ∀ t, ¬ τ (some v) t)
    (hUf : ∀ v, Un v false ↔ ∀ s, ¬ τ s (some v)) (hUZ : ∀ v b, Un v b → v ∉ Z) (g : V → Bool → V)
    (gZ : ∀ v b, Un v b → g v b ∈ Z)
    (gi : ∀ v b v' b', Un v b → Un v' b' → g v b = g v' b' → v = v' ∧ b = b')
    (gc : #{w | ∃ v b, Un v b ∧ g v b = w} ≤ 2 * q)
    (R : V → V → Prop) (hR : ∀ u v, R u v → R v u) (hRi : ∀ v, ¬ R v v)
    (deg : ∀ z ∈ Z, #Z + 2 * q < 2 * #{w ∈ Z | R z w}) :
    ∃ l : List V, l.Nodup ∧ 2 ≤ l.length ∧
      (∀ v, l.count v + (if v ∉ Z ∧ τ (some v) (some v) then 1 else 0) = 1) ∧
      (∀ v, en (some v) l = (if τ (some v) none then 1 else 0) +
        if τ none (some v) then 1 else 0) ∧
      (∀ u v, F u v → ed s(u, v) l = if τ (some u) (some v) then 1 else 0) ∧
      ∀ u v, ed s(u, v) l ≠ 0 → F u v ∨ F v u ∨ (u ∈ Z ∧ v ∈ Z ∧ R u v) ∨
        (∃ b, Un u b ∧ v = g u b) ∨ ∃ b, Un v b ∧ u = g v b := by
  obtain ⟨E, hE⟩ : ∃ E : Option V → Option V → Prop, ∀ s t, E s t ↔ (s ≠ t ∧ τ s t) ∨
      (∃ v, Un v false ∧ s = some (g v false) ∧ t = some v) ∨
      ∃ v, Un v true ∧ s = some v ∧ t = some (g v true) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨ψ, p0, p1, p2, p3⟩ : ∃ ψ : Option V → ℕ, ψ none = 2 * h + 2 ∧
      (∀ v ∉ Z, ψ (some v) = 2 * φ v + 1) ∧ (∀ v, Un v false → ψ (some (g v false)) = 0) ∧
      ∀ v, Un v true → ∀ w, 2 * φ w + 1 < ψ (some (g v true)) := by
    refine ⟨fun s => s.elim (2 * h + 2) fun v => if v ∈ Z then
      if ∃ w, Un w false ∧ g w false = v then 0 else 2 * ∑ w, φ w + 2 else 2 * φ v + 1, rfl,
      fun v hv => by simp [hv], fun v hv => ?_, fun v hv w => ?_⟩
    · have h1 : ∃ w, Un w false ∧ g w false = g v false := ⟨v, hv, rfl⟩
      simp only [Option.elim, gZ v _ hv, ite_true, h1]
    · have h1 : ¬ ∃ w, Un w false ∧ g w false = g v true := by
        rintro ⟨w, hw, h2⟩
        simpa using (gi _ _ _ _ hw hv h2).2
      simp only [Option.elim, gZ v _ hv, ite_true, h1, ite_false]
      have := single_le_sum (f := φ) (fun _ _ => Nat.zero_le _) (mem_univ w)
      omega
  have fz : ∀ z ∈ Z, ∀ t, τ (some z) t → t = some z := fun z hz t ht => a1 _ _ _ ht (t5 z hz)
  have fz' : ∀ z ∈ Z, ∀ s, τ s (some z) → s = some z := fun z hz s hs => a2 _ _ _ hs (t5 z hz)
  have hS : ∀ s t, E s t → s ∈ ({s | ∀ v, s = some v → v ∉ Z → ¬ τ (some v) (some v)} :
      Finset (Option V)) ∧ t ∈ ({s | ∀ v, s = some v → v ∉ Z → ¬ τ (some v) (some v)} :
      Finset (Option V)) := by
    intro s t hst
    simp only [mem_filter, mem_univ, true_and]
    rcases (hE s t).1 hst with ⟨h1, h2⟩ | ⟨v, h1, rfl, rfl⟩ | ⟨v, h1, rfl, rfl⟩
    · exact ⟨fun v hv _ h3 => h1 (by subst hv; exact a1 _ _ _ h3 h2),
        fun v hv _ h3 => h1 (by subst hv; exact a2 _ _ _ h2 h3)⟩
    · refine ⟨fun w hw hwZ => ?_, fun w hw _ => ?_⟩
      · simp only [Option.some.injEq] at hw; exact absurd (hw ▸ gZ _ _ h1) hwZ
      · simp only [Option.some.injEq] at hw; exact hw ▸ (hUf v).1 h1 _
    · refine ⟨fun w hw _ => ?_, fun w hw hwZ => ?_⟩
      · simp only [Option.some.injEq] at hw; exact hw ▸ (hUt v).1 h1 _
      · simp only [Option.some.injEq] at hw; exact absurd (hw ▸ gZ _ _ h1) hwZ
  obtain ⟨l, l1, l2, ⟨b, l3, l3'⟩, ⟨a, l4, l4'⟩, l5, l6⟩ := color Z
    {w | ∃ v b, Un v b ∧ g v b = w} E _ ψ (fun s t hst => by
      rcases (hE s t).1 hst with ⟨h1, h2⟩ | ⟨v, h1, rfl, rfl⟩ | ⟨v, h1, rfl, rfl⟩
      · rcases s with _ | u <;> rcases t with _ | v
        · exact absurd h2 t4
        · have := t3 v h2
          rw [p0, p1 v this.2]; omega
        · have := t2 u h2
          rw [p0, p1 u this.2]; omega
        · rcases t1 u v h2 with rfl | h3
          · exact absurd rfl h1
          · have := hF u v h3
            rw [p1 u this.2.1, p1 v this.2.2]; omega
      · rw [p2 v h1, p1 v (hUZ _ _ h1)]; omega
      · rw [p1 v (hUZ _ _ h1)]; exact p3 v h1 v)
    (fun s t t' h1 h2 => by
      rcases (hE s t).1 h1 with ⟨b1, b2⟩ | ⟨v, b1, rfl, rfl⟩ | ⟨v, b1, rfl, rfl⟩ <;>
        rcases (hE _ t').1 h2 with ⟨c1, c2⟩ | ⟨w, c1, c2, rfl⟩ | ⟨w, c1, c2, rfl⟩
      · exact a1 _ _ _ b2 c2
      · subst c2; exact absurd (fz _ (gZ _ _ c1) _ b2).symm b1
      · subst c2; exact absurd b2 ((hUt w).1 c1 _)
      · exact absurd (fz _ (gZ _ _ b1) _ c2).symm c1
      · rw [(gi _ _ _ _ b1 c1 (by simpa using c2)).1]
      · simp only [Option.some.injEq] at c2; exact absurd (c2 ▸ gZ _ _ b1) (hUZ _ _ c1)
      · exact absurd c2 ((hUt v).1 b1 _)
      · simp only [Option.some.injEq] at c2; exact absurd (c2 ▸ gZ _ _ c1) (hUZ _ _ b1)
      · simp only [Option.some.injEq] at c2; rw [c2])
    (fun s s' t h1 h2 => by
      rcases (hE s t).1 h1 with ⟨b1, b2⟩ | ⟨v, b1, rfl, rfl⟩ | ⟨v, b1, rfl, rfl⟩ <;>
        rcases (hE s' _).1 h2 with ⟨c1, c2⟩ | ⟨w, c1, rfl, c2⟩ | ⟨w, c1, rfl, c2⟩
      · exact a2 _ _ _ b2 c2
      · subst c2; exact absurd b2 ((hUf w).1 c1 _)
      · subst c2; exact absurd (fz' _ (gZ _ _ c1) _ b2) b1
      · exact absurd c2 ((hUf v).1 b1 _)
      · simp only [Option.some.injEq] at c2; rw [c2]
      · simp only [Option.some.injEq] at c2; exact absurd (c2 ▸ gZ _ _ c1) (hUZ _ _ b1)
      · exact absurd (fz' _ (gZ _ _ b1) _ c2) c1
      · simp only [Option.some.injEq] at c2; exact absurd (c2 ▸ gZ _ _ b1) (hUZ _ _ c1)
      · rw [(gi _ _ _ _ b1 c1 (by simpa using c2)).1])
    (by simp) hS
    (fun s hs h1 => by
      rcases s with _ | v
      · obtain ⟨t, ht⟩ := n1
        exact absurd ((hE _ _).2 (.inl ⟨fun h2 => t4 (by rwa [← h2] at ht), ht⟩)) (h1 t)
      · by_contra h2
        have hv : v ∉ Z := fun h3 => h2 ⟨v, h3, rfl⟩
        by_cases h3 : Un v true
        · exact h1 _ ((hE _ _).2 (.inr (.inr ⟨v, h3, rfl, rfl⟩)))
        · rw [hUt] at h3; push Not at h3
          obtain ⟨t, ht⟩ := h3
          refine h1 t ((hE _ _).2 (.inl ⟨fun h4 => ?_, ht⟩))
          exact (mem_filter.1 hs).2 v rfl hv (by rwa [← h4] at ht))
    (fun s hs h1 => by
      rcases s with _ | v
      · obtain ⟨t, ht⟩ := n2
        exact absurd ((hE _ _).2 (.inl ⟨fun h2 => t4 (by rwa [h2] at ht), ht⟩)) (h1 t)
      · by_contra h2
        have hv : v ∉ Z := fun h3 => h2 ⟨v, h3, rfl⟩
        by_cases h3 : Un v false
        · exact h1 _ ((hE _ _).2 (.inr (.inl ⟨v, h3, rfl, rfl⟩)))
        · rw [hUf] at h3; push Not at h3
          obtain ⟨t, ht⟩ := h3
          refine h1 t ((hE _ _).2 (.inl ⟨fun h4 => ?_, ht⟩))
          exact (mem_filter.1 hs).2 v rfl hv (by rwa [h4] at ht))
    (fun z hz => by
      simp only [mem_filter, mem_univ, true_and, Option.some.injEq]
      rintro v rfl hv; exact absurd hz hv)
    (by
      rintro v (h1 | h1)
      · rcases (hE _ _).1 h1 with ⟨-, h2⟩ | ⟨w, -, h2, -⟩ | ⟨w, -, h2, -⟩
        · exact (t3 v h2).2
        · simp at h2
        · simp at h2
      · rcases (hE _ _).1 h1 with ⟨-, h2⟩ | ⟨w, -, -, h2⟩ | ⟨w, -, -, h2⟩
        · exact (t2 v h2).2
        · simp at h2
        · simp at h2)
    (by
      intro u v h1 hv
      simp only [mem_filter, mem_univ, true_and]
      rcases h1 with h1 | h1
      · rcases (hE _ _).1 h1 with ⟨h2, h3⟩ | ⟨w, h2, -, h3⟩ | ⟨w, h2, -, h3⟩
        · exact absurd (fz' v hv _ h3) h2
        · simp only [Option.some.injEq] at h3; exact absurd (h3 ▸ hv) (hUZ _ _ h2)
        · simp only [Option.some.injEq] at h3; exact ⟨w, true, h2, h3.symm⟩
      · rcases (hE _ _).1 h1 with ⟨h2, h3⟩ | ⟨w, h2, h3, -⟩ | ⟨w, h2, h3, -⟩
        · exact absurd (fz v hv _ h3).symm h2
        · simp only [Option.some.injEq] at h3; exact ⟨w, false, h2, h3.symm⟩
        · simp only [Option.some.injEq] at h3; exact absurd (h3 ▸ hv) (hUZ _ _ h2))
    R hR hRi (fun z hz => lt_of_le_of_lt (Nat.add_le_add_left gc _) (deg z hz))
  have hb : τ none (some b) := by
    rcases (hE _ _).1 l3' with ⟨-, h2⟩ | ⟨w, -, h2, -⟩ | ⟨w, -, h2, -⟩
    · exact h2
    · simp at h2
    · simp at h2
  have ha : τ (some a) none := by
    rcases (hE _ _).1 l4' with ⟨-, h2⟩ | ⟨w, -, -, h2⟩ | ⟨w, -, -, h2⟩
    · exact h2
    · simp at h2
    · simp at h2
  refine ⟨l, l1, ?_, fun v => ?_, fun v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩
    · simp at l3
    · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at l3 l4
      have h1 := t2 a ha
      have h2 := t3 b hb
      rw [← l3, l4] at h2
      omega
    · simp
  · have h1 := l2 v
    simp only [mem_filter, mem_univ, true_and, Option.some.injEq, forall_eq'] at h1
    by_cases h2 : v ∈ l
    · rw [List.count_eq_one_of_mem l1 h2, ite_eq_right fun h3 => h1.1 h2 h3.1 h3.2]
    · rw [List.count_eq_zero.2 h2, ite_eq_left]
      rw [h1] at h2; push Not at h2; exact h2
  · have h1 : l.head? = some v ↔ τ none (some v) := by
      rw [l3, Option.some.injEq]
      exact ⟨fun h => h ▸ hb, fun h => by simpa using a1 _ _ _ hb h⟩
    have h2 : l.getLast? = some v ↔ τ (some v) none := by
      rw [l4, Option.some.injEq]
      exact ⟨fun h => h ▸ ha, fun h => by simpa using a2 _ _ _ ha h⟩
    simp only [en, h1, h2]; ring
  · obtain ⟨h1, h2, h3⟩ := hF u v huv
    have h4 := l5 u v fun h => h2 h.1
    have h5 := ed_le_one l1 u v
    by_cases h6 : τ (some u) (some v)
    · have := h4.2 (.inl ((hE _ _).2 (.inl ⟨fun h7 => by simp at h7; subst h7; omega, h6⟩)))
      rw [ite_eq_left h6]; omega
    · rw [ite_eq_right h6]
      by_contra h7
      rcases h4.1 h7 with h8 | h8
      · rcases (hE _ _).1 h8 with ⟨-, h9⟩ | ⟨w, h9, h10, -⟩ | ⟨w, h9, -, h10⟩
        · exact h6 h9
        · simp only [Option.some.injEq] at h10; exact h2 (h10 ▸ gZ _ _ h9)
        · simp only [Option.some.injEq] at h10; exact h3 (h10 ▸ gZ _ _ h9)
      · rcases (hE _ _).1 h8 with ⟨-, h9⟩ | ⟨w, h9, h10, -⟩ | ⟨w, h9, -, h10⟩
        · rcases t1 _ _ h9 with rfl | h10
          · omega
          · have := (hF _ _ h10).1; omega
        · simp only [Option.some.injEq] at h10; exact h3 (h10 ▸ gZ _ _ h9)
        · simp only [Option.some.injEq] at h10; exact h2 (h10 ▸ gZ _ _ h9)
  · by_cases hZ : u ∈ Z ∧ v ∈ Z
    · exact .inr (.inr (.inl ⟨hZ.1, hZ.2, l6 u v hZ.1 hZ.2 huv⟩))
    · rcases (l5 u v hZ).1 huv with h8 | h8
      · rcases (hE _ _).1 h8 with ⟨h9, h10⟩ | ⟨w, h9, h10, h11⟩ | ⟨w, h9, h10, h11⟩
        · exact .inl ((t1 u v h10).resolve_left fun h => h9 (by rw [h]))
        · simp only [Option.some.injEq] at h10 h11
          subst h11; exact .inr (.inr (.inr (.inr ⟨_, h9, h10⟩)))
        · simp only [Option.some.injEq] at h10 h11
          subst h10; exact .inr (.inr (.inr (.inl ⟨_, h9, h11⟩)))
      · rcases (hE _ _).1 h8 with ⟨h9, h10⟩ | ⟨w, h9, h10, h11⟩ | ⟨w, h9, h10, h11⟩
        · exact .inr (.inl ((t1 v u h10).resolve_left fun h => h9 (by rw [h])))
        · simp only [Option.some.injEq] at h10 h11
          subst h11; exact .inr (.inr (.inr (.inl ⟨_, h9, h10⟩)))
        · simp only [Option.some.injEq] at h10 h11
          subst h10; exact .inr (.inr (.inr (.inr ⟨_, h9, h11⟩)))

end Colores

section Cierre
attribute [-instance] instDecidableEqSum Option.instDecidableEq Sum.instBEq

theorem cierre {V : Type*} [Fintype V] (T Z : Finset V) (hZT : Z ⊆ T) (φ : V → ℕ) (h p q : ℕ)
    (hp : 0 < p) (F : V → V → Prop) (hF : ∀ u v, F u v → φ u < φ v ∧ u ∉ Z ∧ v ∉ Z)
    (k x y J : V → ℕ) (hx : ∑ v, x v = p) (hy : ∑ v, y v = p) (hxl : ∀ v, x v ≠ 0 → φ v ≤ h)
    (hyl : ∀ v, y v ≠ 0 → h < φ v) (hZ : ∀ v ∈ Z, k v = 0 ∧ x v = 0 ∧ y v = 0)
    (hS : ∀ v ∉ T, #{u | F v u} + x v + k v = p ∧ #{u | F u v} + y v + k v = p)
    (hT : ∀ v ∈ T, v ∉ Z → #{u | F v u} + x v + k v ≤ p ∧ #{u | F u v} + y v + k v ≤ p ∧
      2 * p ≤ #{u | F v u} + x v + k v + (#{u | F u v} + y v + k v) + J v)
    (hq : ∑ v ∈ T \ Z, (p - (#{u | F u v} + y v + k v)) ≤ q * p)
    (Λ : V → ℕ → Finset V) (hΛ : ∀ v j, Λ v j ⊆ Z)
    (hΛ' : ∀ v j j', j ≠ j' → Disjoint (Λ v j) (Λ v j'))
    (hall : ∀ X : Finset (V × ℕ), (∀ e ∈ X, e.1 ∈ T ∧ e.1 ∉ Z ∧ e.2 < J e.1) → #X ≤ 2 * q →
      #X ≤ #(X.biUnion fun e => Λ e.1 e.2))
    (R : V → V → Prop) (hR : ∀ u v, R u v → R v u)
    (hRZ : ∀ z ∈ Z, #Z + 4 * p + 2 * q + 4 ≤ 2 * #{w ∈ Z | w ≠ z ∧ R z w}) :
    ∃ L : Fin p → List V, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) ∧
      (∀ v, ∑ i, (L i).count v + k v = p) ∧ (∀ v, ∑ i, en (some v) (L i) = x v + y v) ∧
      (∀ u v, F u v → ∑ i, ed s(u, v) (L i) = 1) ∧ (∀ u v, ∑ i, ed s(u, v) (L i) ≤ 1) ∧
      ∀ u v, ∑ i, ed s(u, v) (L i) ≠ 0 → F u v ∨ F v u ∨ (u ∈ Z ∧ v ∈ Z ∧ u ≠ v ∧ R u v) ∨
        (u ∈ T ∧ u ∉ Z ∧ ∃ j < J u, v ∈ Λ u j) ∨ (v ∈ T ∧ v ∉ Z ∧ ∃ j < J v, u ∈ Λ v j) := by
  have hFi : ∀ v, ¬ F v v := fun v h => (hF v v h).1.ne rfl
  obtain ⟨kk, kk1, kk2⟩ : ∃ kk : V → ℕ, (∀ v ∈ Z, kk v = p) ∧ ∀ v ∉ Z, kk v = k v :=
    ⟨fun v => if v ∈ Z then p else k v, fun v hv => by simp [hv], fun v hv => by simp [hv]⟩
  obtain ⟨m, m1, m2, m3, m4⟩ : ∃ m : Option V → Option V → ℕ,
      (∀ u v, m (some u) (some v) = (if u = v then kk u else 0) + if F u v then 1 else 0) ∧
      (∀ u, m (some u) none = x u) ∧ (∀ v, m none (some v) = y v) ∧ m none none = 0 :=
    ⟨fun s t => match s, t with
      | some u, some v => (if u = v then kk u else 0) + if F u v then 1 else 0
      | some u, none => x u
      | none, some v => y v
      | none, none => 0, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have row : ∀ v, ∑ t, m (some v) t = x v + (kk v + #{u | F v u}) := fun v => by
    rw [Fintype.sum_option, m2]
    simp only [m1, sum_add_distrib, card_filter]
    simp
  have col : ∀ v, ∑ s, m s (some v) = y v + (kk v + #{u | F u v}) := fun v => by
    rw [Fintype.sum_option, m3]
    simp only [m1, sum_add_distrib, card_filter]
    simp
  have row0 : ∑ t, m none t = p := by rw [Fintype.sum_option, m4, zero_add, ← hy]; simp only [m3]
  have col0 : ∑ s, m s none = p := by rw [Fintype.sum_option, m4, zero_add, ← hx]; simp only [m2]
  have full : ∀ v, ¬ (v ∈ T ∧ v ∉ Z) → ∑ t, m (some v) t = p ∧ ∑ s, m s (some v) = p := by
    intro v hv
    rw [row, col]
    by_cases hvZ : v ∈ Z
    · have h1 : #{u | F v u} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; exact fun u _ h => (hF v u h).2.1 hvZ
      have h2 : #{u | F u v} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; exact fun u _ h => (hF u v h).2.2 hvZ
      have := hZ v hvZ
      rw [kk1 v hvZ]; omega
    · have := hS v fun h => hv ⟨h, hvZ⟩
      rw [kk2 v hvZ]; omega
  have part : ∀ v ∈ T, v ∉ Z → ∑ t, m (some v) t ≤ p ∧ ∑ s, m s (some v) ≤ p ∧
      2 * p ≤ ∑ t, m (some v) t + ∑ s, m s (some v) + J v := by
    intro v h1 h2
    have := hT v h1 h2
    rw [row, col, kk2 v h2]; omega
  obtain ⟨τ, a1, a2, a3, a4, a5⟩ := colores m p q
    (by
      rintro (_ | v)
      · exact row0.le
      · by_cases hv : v ∈ T ∧ v ∉ Z
        · exact (part v hv.1 hv.2).1
        · exact (full v hv).1.le)
    (by
      rintro (_ | v)
      · exact col0.le
      · by_cases hv : v ∈ T ∧ v ∉ Z
        · exact (part v hv.1 hv.2).2.1
        · exact (full v hv).2.le) (by
      rw [sum_comm]
      have h1 : ∑ t : Option V, (p - ∑ s, m s t) ≤ q * p := by
        rw [Fintype.sum_option, col0, Nat.sub_self, zero_add]
        refine le_trans (le_of_eq ?_) hq
        rw [← sum_subset (subset_univ (T \ Z)) fun v _ hv => by
          rw [(full v (by simpa using hv)).2, Nat.sub_self]]
        refine sum_congr rfl fun v hv => ?_
        rw [col, kk2 v (mem_sdiff.1 hv).2]; congr 1; ring
      have h2 : ∑ t : Option V, p ≤ ∑ t : Option V, (∑ s, m s t + (p - ∑ s, m s t)) :=
        sum_le_sum fun t _ => by omega
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at h2
      rw [mul_comm p, mul_comm p]; omega)
  have hτ : ∀ c s t, τ c s t → m s t ≠ 0 := fun c s t h h0 => by
    have h1 := a3 s t
    rw [h0, sum_eq_zero_iff] at h1
    simpa [h] using h1 c (mem_univ c)
  obtain ⟨Un, hUt, hUf⟩ : ∃ Un : V → Fin p → Bool → Prop,
      (∀ v c, Un v c true ↔ ∀ t, ¬ τ c (some v) t) ∧ ∀ v c, Un v c false ↔ ∀ s, ¬ τ c s (some v) :=
    ⟨fun v c b => if b then ∀ t, ¬ τ c (some v) t else ∀ s, ¬ τ c s (some v), by simp, by simp⟩
  have cntT : ∀ v, #{c | Un v c true} + ∑ t, m (some v) t = p := fun v => by
    simp only [hUt]
    exact falta (fun c t => τ c (some v) t) (fun c t t' => a1 c _ t t') _ (a3 (some v))
  have cntF : ∀ v, #{c | Un v c false} + ∑ s, m s (some v) = p := fun v => by
    simp only [hUf]
    exact falta (fun c s => τ c s (some v)) (fun c s s' => a2 c s s' _) _ fun s => a3 s (some v)
  have n1 : ∀ c, ∃ t, τ c none t := fun c => by
    have h1 := falta (fun c t => τ c none t) (fun c t t' => a1 c _ t t') _ (a3 none)
    by_contra! h2
    have h3 : c ∈ ({c | ∀ t, ¬ τ c none t} : Finset (Fin p)) := by simpa using h2
    have := card_pos.2 ⟨c, h3⟩
    omega
  have n2 : ∀ c, ∃ s, τ c s none := fun c => by
    have h1 := falta (fun c s => τ c s none) (fun c s s' => a2 c s s' _) _ fun s => a3 s none
    by_contra! h2
    have h3 : c ∈ ({c | ∀ s, ¬ τ c s none} : Finset (Fin p)) := by simpa using h2
    have := card_pos.2 ⟨c, h3⟩
    omega
  have hUT : ∀ v c b, Un v c b → v ∈ T ∧ v ∉ Z := fun v c b h1 => by
    by_contra h2
    have h3 := full v h2
    have h4 := cntT v
    have h5 := cntF v
    rcases b
    · have : c ∈ ({c | Un v c false} : Finset (Fin p)) := by simpa using h1
      have := card_pos.2 ⟨c, this⟩
      omega
    · have : c ∈ ({c | Un v c true} : Finset (Fin p)) := by simpa using h1
      have := card_pos.2 ⟨c, this⟩
      omega
  have hUJ : ∀ v, #{e : Fin p × Bool | Un v e.1 e.2} ≤ J v := fun v => by
    have h1 : #{e : Fin p × Bool | Un v e.1 e.2} = #{c | Un v c true} + #{c | Un v c false} := by
      simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
    have h4 := cntT v
    have h5 := cntF v
    by_cases h2 : v ∈ T ∧ v ∉ Z
    · have := part v h2.1 h2.2; omega
    · have := full v h2; omega
  choose ν v1 v2 using fun v => enumera ({e : Fin p × Bool | Un v e.1 e.2} : Finset _) (J v) (hUJ v)
  have hq2 : ∀ c, #{e : V × Bool | Un e.1 c e.2} ≤ 2 * q := fun c => by
    have h1 : #{e : V × Bool | Un e.1 c e.2} = #{v | Un v c true} + #{v | Un v c false} := by
      simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
    have h2 : #{v | Un v c true} ≤ q := (card_le_card_of_injOn some (fun v hv => by
      simpa [hUt] using hv) (Option.some_injective V).injOn).trans (a4 c)
    have h3 : #{v | Un v c false} ≤ q := (card_le_card_of_injOn some (fun v hv => by
      simpa [hUf] using hv) (Option.some_injective V).injOn).trans (a5 c)
    omega
  have hg : ∀ c, ∃ g : V → Bool → V, (∀ v b, Un v c b → g v b ∈ Λ v (ν v (c, b))) ∧
      (∀ v b v' b', Un v c b → Un v' c b' → g v b = g v' b' → v = v' ∧ b = b') ∧
      #{w | ∃ v b, Un v c b ∧ g v b = w} ≤ 2 * q := fun c => by
    obtain ⟨I, hI⟩ : ∃ I : Finset (V × Bool), I =
        ({e : V × Bool | Un e.1 c e.2} : Finset (V × Bool)) := ⟨_, rfl⟩
    have mI : ∀ v b, (v, b) ∈ I ↔ Un v c b := fun v b => by rw [hI]; simp
    have cI : #I ≤ 2 * q := hI ▸ hq2 c
    obtain ⟨f, f1, f2⟩ := (all_card_le_biUnion_card_iff_exists_injective
      fun e : I => Λ e.1.1 (ν e.1.1 (c, e.1.2))).1 fun s => by
      have h1 : #(s.image fun e : I => (e.1.1, ν e.1.1 (c, e.1.2))) = #s := by
        refine card_image_of_injective _ ?_
        rintro ⟨⟨v, b⟩, he⟩ ⟨⟨v', b'⟩, he'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have := v2 v _ (by simpa using (mI v b).1 he) _ (by simpa using (mI v b').1 he') h
        simpa using this
      have h2 := hall (s.image fun e : I => (e.1.1, ν e.1.1 (c, e.1.2))) (fun e he => by
        obtain ⟨⟨⟨v, b⟩, h3⟩, -, rfl⟩ := mem_image.1 he
        have h4 := (mI v b).1 h3
        exact ⟨(hUT v c b h4).1, (hUT v c b h4).2, v1 v (c, b) (by simpa using h4)⟩) (by
        rw [h1]; exact (card_le_univ s).trans (by simpa using cI))
      rw [h1, image_biUnion] at h2
      exact h2
    refine ⟨fun v b => if h : (v, b) ∈ I then f ⟨(v, b), h⟩ else v, fun v b h => ?_,
      fun v b v' b' h h' h1 => ?_, ?_⟩
    · have h := (mI v b).2 h
      simp only [h, dite_true]; exact f2 ⟨(v, b), h⟩
    · have h := (mI v b).2 h
      have h' := (mI v' b').2 h'
      simp only [h, h', dite_true] at h1
      simpa using f1 h1
    · refine le_trans (card_le_card (t := (univ : Finset I).image f) fun w hw => ?_)
        (card_image_le.trans (by simpa using cI))
      obtain ⟨v, b, h, h1⟩ := (mem_filter.1 hw).2
      have h := (mI v b).2 h
      simp only [h, dite_true] at h1
      exact mem_image.2 ⟨_, mem_univ _, h1⟩
  choose g g1 g2 g3 using hg
  have zfix : ∀ c, ∀ z ∈ Z, τ c (some z) (some z) := fun c z hz => by
    have h1 : ¬ Un z c true := fun h => (hUT z c true h).2 hz
    rw [hUt] at h1; push Not at h1
    obtain ⟨_ | v, ht⟩ := h1
    · exact absurd ((m2 z).trans (hZ z hz).2.1) (hτ _ _ _ ht)
    · have h2 := hτ _ _ _ ht
      rw [m1] at h2
      by_cases h3 : z = v
      · subst h3; exact ht
      · simp [h3] at h2; exact absurd hz (hF _ _ h2).2.1
  obtain ⟨L, l1, -, l3⟩ := turnos (O := List V)
    (fun l u v => if u ∈ Z ∧ v ∈ Z then ed s(u, v) l else 0)
    (fun l u v => by simp only [and_comm, Sym2.eq_swap])
    (fun u v => u ∈ Z ∧ v ∈ Z ∧ u ≠ v ∧ R u v)
    (fun u v h => ⟨h.2.1, h.1, h.2.2.1.symm, hR _ _ h.2.2.2⟩) p p le_rfl
    (fun c l => l.Nodup ∧ 2 ≤ l.length ∧
      (∀ v, l.count v + (if v ∉ Z ∧ τ c (some v) (some v) then 1 else 0) = 1) ∧
      (∀ v, en (some v) l = (if τ c (some v) none then 1 else 0) +
        if τ c none (some v) then 1 else 0) ∧
      (∀ u v, F u v → ed s(u, v) l = if τ c (some u) (some v) then 1 else 0) ∧
      ∀ u v, ed s(u, v) l ≠ 0 → F u v ∨ F v u ∨ (u ∈ Z ∧ v ∈ Z) ∨
        (∃ b, Un u c b ∧ v = g c u b) ∨ ∃ b, Un v c b ∧ u = g c v b)
    fun c R' r1 r2 r3 => by
      obtain ⟨l, b1, b2, b3, b4, b5, b6⟩ := arcos Z φ h q F hF (τ c) (a1 c) (a2 c)
        (fun u v ht => by
          have h2 := hτ _ _ _ ht
          rw [m1] at h2
          by_cases h3 : u = v
          · exact .inl h3
          · simp [h3] at h2; exact .inr h2)
        (fun u ht => by
          have h2 := hτ _ _ _ ht
          rw [m2] at h2
          exact ⟨hxl u h2, fun hu => h2 (hZ u hu).2.1⟩)
        (fun u ht => by
          have h2 := hτ _ _ _ ht
          rw [m3] at h2
          exact ⟨hyl u h2, fun hu => h2 (hZ u hu).2.2⟩)
        (fun ht => hτ _ _ _ ht m4) (zfix c) (n1 c) (n2 c) (fun v b => Un v c b)
        (fun v => hUt v c) (fun v => hUf v c) (fun v b h => (hUT v c b h).2) (g c)
        (fun v b h => hΛ _ _ (g1 c v b h)) (g2 c) (g3 c) R' r1 (fun v h => (r2 _ _ h).2.2.1 rfl)
        (fun z hz => by
          have h1 := hRZ z hz
          have h2 : #({u | (z ∈ Z ∧ u ∈ Z ∧ z ≠ u ∧ R z u) ∧ ¬ R' z u} : Finset V) ≤ 2 * p :=
            le_trans (card_le_card fun u hu => by
              simpa only [mem_filter, mem_univ, true_and] using hu) (r3 z)
          have h3 : ({w ∈ Z | w ≠ z ∧ R z w} : Finset V) ⊆ ({w ∈ Z | R' z w} : Finset V) ∪
              ({u | (z ∈ Z ∧ u ∈ Z ∧ z ≠ u ∧ R z u) ∧ ¬ R' z u} : Finset V) := fun w hw => by
            simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
            by_cases h4 : R' z w
            · exact .inl ⟨hw.1, h4⟩
            · exact .inr ⟨⟨hz, hw.1, hw.2.1.symm, hw.2.2⟩, h4⟩
          have h4 := (card_le_card h3).trans (card_union_le _ _)
          omega)
      refine ⟨l, ⟨b1, b2, b3, b4, b5, fun u v h => ?_⟩, fun v => ?_, fun u v => ?_⟩
      · rcases b6 u v h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ⟨h.1, h.2.1⟩))
        · exact .inr (.inr (.inr h))
      · have h1 := deg_list v b1
        have h2 := List.nodup_iff_count_le_one.1 b1 v
        have h3 : ∑ u, (if v ∈ Z ∧ u ∈ Z then ed s(v, u) l else 0) ≤ ∑ u, ed s(v, u) l :=
          sum_le_sum fun u _ => by split_ifs <;> simp
        omega
      · by_cases h1 : u ∈ Z ∧ v ∈ Z
        · rw [ite_eq_left h1]
          have h2 := ed_le_one b1 u v
          by_cases h3 : ed s(u, v) l = 0
          · rw [h3]; exact Nat.zero_le _
          · rcases b6 u v h3 with h | h | h | ⟨b, h, -⟩ | ⟨b, h, -⟩
            · exact absurd h1.1 (hF _ _ h).2.1
            · exact absurd h1.1 (hF _ _ h).2.2
            · rw [ite_eq_left h.2.2]; exact h2
            · exact absurd h1.1 (hUT _ _ _ h).2
            · exact absurd h1.2 (hUT _ _ _ h).2
        · rw [ite_eq_right h1]; exact Nat.zero_le _
  have Fone : ∀ u v, F u v → ∑ i, ed s(u, v) (L i) = 1 := fun u v huv => by
    rw [sum_congr rfl fun c _ => (l1 c).2.2.2.2.1 u v huv, a3, m1, ite_eq_left huv, ite_eq_right]
    rintro rfl; exact hFi _ huv
  have ZZ : ∀ u v, u ∈ Z → v ∈ Z → ∑ i, ed s(u, v) (L i) ≤ if u ≠ v ∧ R u v then 1 else 0 :=
    fun u v hu hv => by simpa only [hu, hv, true_and, and_self, ite_true] using l3 u v
  have gΛ : ∀ c v b, Un v c b → v ∈ T ∧ v ∉ Z ∧ ∃ j < J v, g c v b ∈ Λ v j := fun c v b h =>
    ⟨(hUT _ _ _ h).1, (hUT _ _ _ h).2, _, v1 v (c, b) (by simpa using h), g1 c v b h⟩
  have uni : ∀ v w, ∀ c c', (∃ b, Un v c b ∧ w = g c v b) → (∃ b, Un v c' b ∧ w = g c' v b) →
      c = c' := by
    rintro v w c c' ⟨b, h1, rfl⟩ ⟨b', h2, h3⟩
    by_contra h4
    refine Finset.disjoint_left.1 (hΛ' v (ν v (c, b)) (ν v (c', b')) fun h5 => h4 ?_) (g1 c v b h1)
      (h3 ▸ g1 c' v b' h2)
    have := v2 v _ (by simpa using h1) _ (by simpa using h2) h5
    exact (Prod.mk.injEq _ _ _ _ ▸ this).1
  refine ⟨L, fun i => ⟨(l1 i).1, (l1 i).2.1⟩, fun v => ?_, fun v => ?_, Fone, fun u v => ?_,
    fun u v huv => ?_⟩
  · have h1 := sum_congr (rfl : (univ : Finset (Fin p)) = univ) fun c _ => (l1 c).2.2.1 v
    rw [sum_add_distrib] at h1
    have h2 : ∑ c, (if v ∉ Z ∧ τ c (some v) (some v) then 1 else 0) = k v := by
      by_cases hv : v ∈ Z
      · simp [hv, (hZ v hv).1]
      · have := a3 (some v) (some v)
        rw [m1, ite_eq_left rfl, ite_eq_right (hFi v), add_zero, kk2 v hv] at this
        simpa [hv] using this
    rw [h2] at h1; simpa using h1
  · rw [sum_congr rfl fun c _ => (l1 c).2.2.2.1 v, sum_add_distrib, a3, a3, m2, m3]
  · by_cases h1 : u ∈ Z ∧ v ∈ Z
    · exact (ZZ u v h1.1 h1.2).trans (by split_ifs <;> simp)
    by_cases h2 : F u v
    · exact (Fone u v h2).le
    by_cases h3 : F v u
    · rw [Sym2.eq_swap]; exact (Fone v u h3).le
    by_cases h4 : ∑ i, ed s(u, v) (L i) = 0
    · omega
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero h4
    have h5 : ∀ c', ed s(u, v) (L c') ≠ 0 → c' = c := fun c' hc' => by
      have h6 := (((l1 c).2.2.2.2.2 u v hc).resolve_left h2).resolve_left h3 |>.resolve_left h1
      have h7 := (((l1 c').2.2.2.2.2 u v hc').resolve_left h2).resolve_left h3 |>.resolve_left h1
      rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7
      · exact uni u v _ _ h7 h6
      · obtain ⟨b, b1, b2⟩ := h6
        obtain ⟨b', b1', b2'⟩ := h7
        exact absurd (b2 ▸ hΛ _ _ (g1 c u b b1)) (hUT _ _ _ b1').2
      · obtain ⟨b, b1, b2⟩ := h6
        obtain ⟨b', b1', b2'⟩ := h7
        exact absurd (b2 ▸ hΛ _ _ (g1 c v b b1)) (hUT _ _ _ b1').2
      · exact uni v u _ _ h7 h6
    rw [sum_eq_single c (fun c' _ h => by_contra fun h' => h (h5 c' h')) (by simp)]
    exact ed_le_one (l1 c).1 u v
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero huv
    rcases (l1 c).2.2.2.2.2 u v hc with h | h | h | ⟨b, h, rfl⟩ | ⟨b, h, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr (.inl ⟨h.1, h.2, ?_⟩))
      by_contra h1
      have := ZZ u v h.1 h.2
      rw [ite_eq_right h1] at this
      omega
    · exact .inr (.inr (.inr (.inl (gΛ c u b h))))
    · exact .inr (.inr (.inr (.inr (gΛ c v b h))))

end Cierre

end

section

theorem pesos {S : Type*} [Fintype S] (K : SimpleGraph S) (c : S → ℝ) (r a b d : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hc : ∀ t, a ≤ c t ∧ c t ≤ b) (hd : ∀ t, d ≤ K.degree t)
    (hbd : b < d) (hb : 0 ≤ b) (har : Fintype.card S * r ≤ a)
    (key : (Fintype.card S - (d - b)) * b ≤ (d - b) * (a - Fintype.card S * r)) :
    ∃ w : S → S → ℝ, (∀ t u, w t u = w u t) ∧ (∀ t u, K.Adj t u → r ≤ w t u ∧ w t u ≤ 1) ∧
      (∀ t u, ¬ K.Adj t u → w t u = 0) ∧ ∀ t, ∑ u, w t u = c t := by
  let W : (Sym2 S → ℝ) → S → S → ℝ := fun f t u => if K.Adj t u then f s(t, u) else 0
  let e : (Sym2 S → ℝ) → S → ℝ := fun f t => ∑ u, W f t u - c t
  have hcont : Continuous fun f => ∑ t, e f t ^ 2 := by
    refine continuous_finsetSum _ fun t _ => ((continuous_finsetSum _ fun u _ => ?_).sub
      continuous_const).pow 2
    by_cases h : K.Adj t u
    · simpa [W, h] using continuous_apply _
    · simpa [W, h] using continuous_const
  obtain ⟨f, hf, hmin⟩ := (isCompact_univ_pi fun _ : Sym2 S => isCompact_Icc (a := r)
    (b := 1)).exists_isMinOn ⟨fun _ => r, fun _ _ => ⟨le_rfl, hr1⟩⟩ hcont.continuousOn
  have hf' : ∀ z, r ≤ f z ∧ f z ≤ 1 := fun z => hf z trivial
  have Wsym : ∀ t u, W f t u = W f u t := fun t u => by simp [W, K.adj_comm, Sym2.eq_swap]
  have upd : ∀ t u s, K.Adj t u → r ≤ f s(t, u) + s → f s(t, u) + s ≤ 1 →
      0 ≤ s * (e f t + e f u + s) := by
    intro t u s h h1 h2
    have h3 := hmin (a := Function.update f s(t, u) (f s(t, u) + s)) (fun z _ => by
      by_cases hz : z = s(t, u)
      · subst hz; simpa using ⟨h1, h2⟩
      · simpa [hz] using hf' z)
    have e1 : ∀ x, e (Function.update f s(t, u) (f s(t, u) + s)) x =
        e f x + ((if x = t then s else 0) + if x = u then s else 0) := fun x => by
      have : ∀ v, W (Function.update f s(t, u) (f s(t, u) + s)) x v = W f x v +
          ((if v = u then if x = t then s else 0 else 0) +
            if v = t then if x = u then s else 0 else 0) := fun v => by
        have hne := h.ne
        by_cases hz : s(x, v) = s(t, u)
        · have hz' := hz
          rw [Sym2.eq_iff] at hz'
          rcases hz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [W, h, hne]
          · simp [W, h.symm, hne, Sym2.eq_swap]
        · have hz' := hz
          rw [Sym2.eq_iff, not_or] at hz'
          have h5 : (if v = u then if x = t then s else 0 else 0) = 0 := by
            split_ifs with h6 h7
            · exact absurd ⟨h7, h6⟩ hz'.1
            · rfl
            · rfl
          have h8 : (if v = t then if x = u then s else 0 else 0) = 0 := by
            split_ifs with h6 h7
            · exact absurd ⟨h7, h6⟩ hz'.2
            · rfl
            · rfl
          simp [W, h5, h8, hz]
      simp only [e, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      ring
    have e2 : ∑ x, e (Function.update f s(t, u) (f s(t, u) + s)) x ^ 2 =
        ∑ x, e f x ^ 2 + ((2 * s * e f t + s ^ 2) + (2 * s * e f u + s ^ 2)) := by
      have : ∀ x, e (Function.update f s(t, u) (f s(t, u) + s)) x ^ 2 = e f x ^ 2 +
          ((if x = t then 2 * s * e f t + s ^ 2 else 0) +
            if x = u then 2 * s * e f u + s ^ 2 else 0) := fun x => by
        rw [e1]
        by_cases h5 : x = t
        · subst h5; simp [h.ne]; ring
        · by_cases h6 : x = u
          · subst h6; simp [h5]; ring
          · simp [h5, h6]
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    simp only [Set.mem_ofPred_eq, e2] at h3
    nlinarith
  have low : ∀ t u, K.Adj t u → f s(t, u) < 1 → 0 ≤ e f t + e f u := by
    intro t u h h1
    by_contra! h2
    obtain ⟨s, hs⟩ : ∃ s, s = min (1 - f s(t, u)) (-(e f t + e f u) / 2) := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs]; exact lt_min (by linarith) (by linarith)
    have s1 : s ≤ 1 - f s(t, u) := hs ▸ min_le_left _ _
    have s2 : s ≤ -(e f t + e f u) / 2 := hs ▸ min_le_right _ _
    have := upd t u s h (by linarith [(hf' s(t, u)).1]) (by linarith)
    nlinarith
  have high : ∀ t u, K.Adj t u → r < f s(t, u) → e f t + e f u ≤ 0 := by
    intro t u h h1
    by_contra! h2
    obtain ⟨s, hs⟩ : ∃ s, s = min (f s(t, u) - r) ((e f t + e f u) / 2) := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs]; exact lt_min (by linarith) (by linarith)
    have s1 : s ≤ f s(t, u) - r := hs ▸ min_le_left _ _
    have s2 : s ≤ (e f t + e f u) / 2 := hs ▸ min_le_right _ _
    have := upd t u (-s) h (by linarith) (by linarith [(hf' s(t, u)).2])
    nlinarith
  have W0 : ∀ t u, 0 ≤ W f t u := fun t u => by
    simp only [W]; split_ifs
    · exact hr.trans (hf' _).1
    · rfl
  have We : ∀ t, ∑ u, W f t u = c t + e f t := fun t => by simp [e]
  refine ⟨W f, Wsym, fun t u h => by simpa [W, h] using hf' s(t, u),
    fun t u h => by simp [W, h], fun x => ?_⟩
  by_contra hx
  have : Nonempty S := ⟨x⟩
  obtain ⟨t, ht⟩ := Finite.exists_max fun t => |e f t|
  obtain ⟨m, hm⟩ : ∃ m, m = |e f t| := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    exact (abs_pos.2 (show e f x ≠ 0 from sub_ne_zero.2 hx)).trans_le (ht x)
  have hle : ∀ x, -m ≤ e f x ∧ e f x ≤ m := fun x => abs_le.1 (hm ▸ ht x)
  have N0 : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have neg : ∀ t, e f t ≠ -m := by
    intro t h
    let P : Finset S := {u | e f u = m}
    let M : Finset S := {u | e f u = -m}
    have hdis : Disjoint P M := by
      rw [Finset.disjoint_left]; intro u hu hu'
      simp only [P, M, mem_filter, mem_univ, true_and] at hu hu'; linarith
    have hP : d - b ≤ #P := by
      have h1 : K.neighborFinset t ⊆ P ∪ ({u | K.Adj t u ∧ 1 ≤ f s(t, u)} : Finset S) :=
          fun u hu => by
        rw [mem_neighborFinset] at hu
        by_cases h2 : f s(t, u) < 1
        · have := low t u hu h2
          simp only [mem_union, P, mem_filter, mem_univ, true_and]
          exact .inl (le_antisymm (hle u).2 (by linarith))
        · simp [hu, not_lt.1 h2]
      have h2 : (#{u | K.Adj t u ∧ 1 ≤ f s(t, u)} : ℝ) ≤ ∑ u, W f t u := by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun u _ => ?_
        split_ifs with h3
        · simpa [W, h3.1] using h3.2
        · simpa using W0 t u
      have h3 := (card_le_card h1).trans (card_union_le _ _)
      rw [card_neighborFinset_eq_degree] at h3
      have h4 : (K.degree t : ℝ) ≤ #P + #({u | K.Adj t u ∧ 1 ≤ f s(t, u)} : Finset S) := by
        exact_mod_cast h3
      rw [We, h] at h2
      linarith [hd t, (hc t).2]
    have h1 : ∑ u ∈ P, (a + m) ≤ ∑ u ∈ P, (∑ v ∈ M, W f u v + Fintype.card S * r) := by
      refine sum_le_sum fun u hu => ?_
      simp only [P, mem_filter, mem_univ, true_and] at hu
      have h2 := We u
      rw [hu, ← sum_add_sum_compl M] at h2
      have h3 : ∑ v ∈ Mᶜ, W f u v ≤ ∑ v ∈ Mᶜ, r := sum_le_sum fun v hv => by
        simp only [M, mem_compl, mem_filter, mem_univ, true_and] at hv
        by_contra! h4
        by_cases h5 : K.Adj u v
        · have := high u v h5 (by simpa [W, h5] using h4)
          exact hv (le_antisymm (by linarith) (hle v).1)
        · simp [W, h5] at h4; linarith
      have h4 : ∑ v ∈ Mᶜ, r ≤ Fintype.card S * r := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) hr
      linarith [(hc u).1]
    have h2 : ∑ u ∈ P, ∑ v ∈ M, W f u v ≤ ∑ v ∈ M, (b - m) := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      simp only [M, mem_filter, mem_univ, true_and] at hv
      have h3 := We v
      rw [hv] at h3
      have h4 : ∑ u ∈ P, W f u v ≤ ∑ u, W f v u := by
        rw [sum_congr rfl fun u _ => Wsym u v]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => W0 v u
      linarith [(hc v).2]
    rw [sum_add_distrib (f := fun u => ∑ v ∈ M, W f u v)] at h1
    simp only [sum_const, nsmul_eq_mul] at h1 h2
    have h3 : (#P : ℝ) + #M ≤ Fintype.card S := by
      rw [← Nat.cast_add, ← card_union_of_disjoint hdis]; exact_mod_cast card_le_univ _
    have P0 : (0 : ℝ) < #P := by linarith
    have h4 : (0 : ℝ) ≤ #M := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right hP (sub_nonneg.2 har)
    have h6 := mul_pos P0 m0
    have h7 := mul_nonneg h4 m0.le
    have h8 : (#M : ℝ) * b ≤ (Fintype.card S - (d - b)) * b :=
      mul_le_mul_of_nonneg_right (by linarith) hb
    nlinarith
  rcases abs_choice (e f t) with h | h
  · rw [← hm] at h
    have h1 : ∃ u, r < W f t u := by
      by_contra! h1
      have h2 := sum_le_sum fun u (_ : u ∈ univ) => h1 u
      rw [We, sum_const, nsmul_eq_mul, card_univ] at h2
      linarith [(hc t).1]
    obtain ⟨u, hu⟩ := h1
    by_cases h5 : K.Adj t u
    · have := high t u h5 (by simpa [W, h5] using hu)
      exact neg u (le_antisymm (by linarith) (hle u).1)
    · simp [W, h5] at hu; linarith
  · exact neg t (by linarith)

theorem bueno {I A J : Type*} [Fintype I] [Fintype A] [Fintype J] (p : I → A → ℝ)
    (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1) (bad : J → (I → A) → Prop)
    (h : ∑ j, pr p (bad j) < 1) : ∃ ω, 0 < ∏ i, p i (ω i) ∧ ∀ j, ¬ bad j ω := by
  by_contra! h2
  have h3 : ∑ ω : I → A, ∏ i, p i (ω i) ≤ ∑ j, pr p (bad j) := by
    simp only [pr]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    rcases (prod_nonneg fun i _ => h0 i (ω i)).eq_or_lt with h4 | h4
    · rw [← h4]; simp
    · obtain ⟨j, hj⟩ := h2 ω h4
      refine le_mul_of_one_le_right h4.le ?_
      have := single_le_sum (f := fun j => if bad j ω then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> simp) (mem_univ j)
      simpa [hj] using this
  rw [total p h1] at h3
  linarith

section Sorteo
variable {S : Type*} [Fintype S]

noncomputable def pq (q : Bool → S → S → ℝ) (i : S × S) (a : Option (Bool × Bool)) : ℝ :=
  a.elim (1 - 2 * (q true i.1 i.2 + q false i.1 i.2)) fun x => q x.1 i.1 i.2

def ar (φ : S → ℕ) (ω : S × S → Option (Bool × Bool)) (c : Bool) (t u : S) : Prop :=
  φ t < φ u ∧ ω (t, u) = some (c, true) ∨ φ u < φ t ∧ ω (u, t) = some (c, false)

theorem una (φ : S → ℕ) (hφ : φ.Injective) (q : Bool → S → S → ℝ)
    (q0 : ∀ c t u, 0 ≤ q c t u) (q1 : ∀ t u, 2 * (q true t u + q false t u) ≤ 1)
    (qs : ∀ c t u, q c t u = q c u t) (qd : ∀ c t, q c t t = 0) (c : Bool) (X Y : Finset S)
    (V D : ℝ) (hV : 0 < V) (hm : ∑ t ∈ X, ∑ u ∈ Y, q c t u ≤ V) (hD : 0 ≤ D) (hDV : D ≤ 2 * V) :
    pr (pq q) (fun ω => D ≤ |∑ t ∈ X, (#{u ∈ Y | ar φ ω c t u} : ℝ) -
      ∑ t ∈ X, ∑ u ∈ Y, q c t u|) ≤ 2 * Real.exp (-(D ^ 2 / (4 * V))) := by
  let g : S → S → ℝ := fun t u => if t ∈ X ∧ u ∈ Y then 1 else 0
  have g0 : ∀ t u, 0 ≤ g t u ∧ g t u ≤ 1 := fun t u => by simp only [g]; split_ifs <;> simp
  let Z : S × S → Option (Bool × Bool) → ℝ := fun i a => if φ i.1 < φ i.2 then
    (if a = some (c, true) then g i.1 i.2 else 0) + (if a = some (c, false) then g i.2 i.1 else 0)
    else 0
  have gs : ∀ f : S → S → ℝ, ∑ t, ∑ u, f t u * g t u = ∑ t ∈ X, ∑ u ∈ Y, f t u := fun f => by
    simp only [g, mul_ite, mul_one, mul_zero, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem,
      univ_inter]
  have e1 : ∀ ω : S × S → Option (Bool × Bool), ∑ i, Z i (ω i) =
      ∑ t ∈ X, (#{u ∈ Y | ar φ ω c t u} : ℝ) := fun ω => by
    have : ∀ t ∈ X, (#{u ∈ Y | ar φ ω c t u} : ℝ) = ∑ u ∈ Y, if ar φ ω c t u then 1 else 0 :=
      fun t _ => by rw [card_filter]; push_cast; rfl
    rw [sum_congr rfl this, ← gs, Fintype.sum_prod_type]
    have h1 : ∀ t u, (if ar φ ω c t u then 1 else 0) * g t u =
        (if φ t < φ u ∧ ω (t, u) = some (c, true) then g t u else 0) +
          if φ u < φ t ∧ ω (u, t) = some (c, false) then g t u else 0 := fun t u => by
      by_cases h : φ t < φ u
      · simp [ar, h, h.not_gt]
      · simp [ar, h]
    simp only [h1, sum_add_distrib]
    rw [sum_comm (f := fun t u => if φ u < φ t ∧ ω (u, t) = some (c, false) then g t u else 0)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    by_cases h : φ t < φ u <;> simp [Z, h]
  have e2 : ∑ i, ∑ a, pq q i a * Z i a = ∑ t ∈ X, ∑ u ∈ Y, q c t u := by
    rw [← gs, Fintype.sum_prod_type]
    have h1 : ∀ t u, q c t u * g t u =
        (if φ t < φ u then q c t u * g t u else 0) + if φ u < φ t then q c u t * g t u else 0 :=
      fun t u => by
        rcases lt_trichotomy (φ t) (φ u) with h | h | h
        · simp [h, h.not_gt]
        · rw [hφ h]; simp [qd]
        · simp [h, h.not_gt, qs c t u]
    rw [sum_congr rfl fun t _ => sum_congr rfl fun u _ => h1 t u]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun t u => if φ u < φ t then q c u t * g t u else 0)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    by_cases h : φ t < φ u
    · cases c <;> simp [Z, h, pq, Fintype.sum_option, Fintype.sum_prod_type]
    · simp [Z, h]
  have h := chernoff (pq q) (fun i a => by
      rcases a with _ | x
      · simpa [pq] using q1 i.1 i.2
      · exact q0 _ _ _) (fun i => by
      simp [pq, Fintype.sum_option, Fintype.sum_prod_type]; ring) Z (fun i a => by
      simp only [Z]; split_ifs <;> linarith [(g0 i.1 i.2).1, (g0 i.2 i.1).1]) (fun i a => by
      simp only [Z]; split_ifs with h1 h2 h3
      · simp [h2] at h3
      · simpa using (g0 _ _).2
      · simpa using (g0 _ _).2
      · simp
      · simp) V D hV (e2 ▸ hm) hD hDV
  rw [e2] at h
  simpa only [e1] using h

theorem sorteo (q : Bool → S → S → ℝ) (q0 : ∀ c t u, 0 ≤ q c t u)
    (q1 : ∀ t u, 2 * (q true t u + q false t u) ≤ 1) (qs : ∀ c t u, q c t u = q c u t)
    (qd : ∀ c t, q c t t = 0) (s : ℝ) (hs : 10 ^ 4 ≤ s) (hN : s ^ 4 = Fintype.card S) :
    ∃ D : Bool → S → S → Prop, (∀ c t u, D c t u → q c t u ≠ 0) ∧
      (∀ c c' t u, D c t u → D c' t u → c = c') ∧ (∀ c c' t u, D c t u → ¬ D c' u t) ∧
      (∀ c t, |(#{u | D c t u} : ℝ) - ∑ u, q c t u| ≤ s ^ 3 / 4 ∧
        |(#{u | D c u t} : ℝ) - ∑ u, q c t u| ≤ s ^ 3 / 4) ∧
      ∀ c (X Y : Finset S), |∑ t ∈ X, (#{u ∈ Y | D c t u} : ℝ) -
        ∑ t ∈ X, ∑ u ∈ Y, q c t u| ≤ s ^ 7 := by
  have hφ : Function.Injective fun t : S => (Fintype.equivFin S t : ℕ) :=
    Fin.val_injective.comp (Fintype.equivFin S).injective
  set φ := fun t : S => (Fintype.equivFin S t : ℕ)
  have s0 : 0 < s := by linarith
  have s4 : 0 < s ^ 4 := by positivity
  have q2 : ∀ c t u, q c t u ≤ 1 := fun c t u => by
    have h1 := q0 true t u
    have h2 := q0 false t u
    cases c <;> linarith [q1 t u]
  have q3 : ∀ c t (Y : Finset S), ∑ u ∈ Y, q c t u ≤ s ^ 4 := fun c t Y => by
    refine (sum_le_sum fun u _ => q2 c t u).trans ?_
    rw [hN]; simpa using card_le_univ Y
  let F : (Bool × Bool × S) ⊕ (Bool × Finset S × Finset S) → Bool × Finset S × Finset S :=
    Sum.elim (fun x => (x.1, if x.2.1 then ({x.2.2}, univ) else (univ, {x.2.2}))) id
  let d : (Bool × Bool × S) ⊕ (Bool × Finset S × Finset S) → ℝ :=
    Sum.elim (fun _ => s ^ 3 / 4) fun _ => s ^ 7
  obtain ⟨ω, h1, h2⟩ := bueno (pq q) (fun i a => by
      rcases a with _ | x
      · simpa [pq] using q1 i.1 i.2
      · exact q0 _ _ _) (fun i => by
      simp [pq, Fintype.sum_option, Fintype.sum_prod_type]; ring)
    (fun j ω => d j ≤ |∑ t ∈ (F j).2.1, (#{u ∈ (F j).2.2 | ar φ ω (F j).1 t u} : ℝ) -
      ∑ t ∈ (F j).2.1, ∑ u ∈ (F j).2.2, q (F j).1 t u|) (by
    rw [Fintype.sum_sum_type]
    have b1 : ∀ x, pr (pq q) (fun ω => d (.inl x) ≤ |∑ t ∈ (F (.inl x)).2.1,
        (#{u ∈ (F (.inl x)).2.2 | ar φ ω (F (.inl x)).1 t u} : ℝ) - ∑ t ∈ (F (.inl x)).2.1,
          ∑ u ∈ (F (.inl x)).2.2, q (F (.inl x)).1 t u|) ≤
            2 * Real.exp (-((s ^ 3 / 4) ^ 2 / (4 * s ^ 4))) := fun x =>
      una φ hφ q q0 q1 qs qd _ _ _ (s ^ 4) _ s4 (by
        rcases x with ⟨c, b, t⟩
        cases b
        · simp only [F, Sum.elim_inl, Bool.false_eq_true, ite_false, sum_singleton]
          rw [sum_congr rfl fun u _ => qs c u t]
          exact q3 c t _
        · simpa only [F, Sum.elim_inl, ite_true, sum_singleton] using q3 c t _)
        (by simp only [d, Sum.elim_inl]; positivity) (by
          simp only [d, Sum.elim_inl]
          nlinarith [pow_pos s0 3])
    have b2 : ∀ x, pr (pq q) (fun ω => d (.inr x) ≤ |∑ t ∈ (F (.inr x)).2.1,
        (#{u ∈ (F (.inr x)).2.2 | ar φ ω (F (.inr x)).1 t u} : ℝ) - ∑ t ∈ (F (.inr x)).2.1,
          ∑ u ∈ (F (.inr x)).2.2, q (F (.inr x)).1 t u|) ≤
            2 * Real.exp (-((s ^ 7) ^ 2 / (4 * s ^ 8))) := fun x =>
      una φ hφ q q0 q1 qs qd _ _ _ (s ^ 8) _ (by positivity) (by
        refine (sum_le_sum fun t _ => q3 _ t _).trans ?_
        rw [sum_const, nsmul_eq_mul, show s ^ 8 = s ^ 4 * s ^ 4 by ring]
        refine mul_le_mul_of_nonneg_right ?_ s4.le
        rw [hN]; exact_mod_cast card_le_univ _)
        (by simp only [d, Sum.elim_inr]; positivity) (by
          simp only [d, Sum.elim_inr]
          nlinarith [pow_pos s0 7])
    refine (add_le_add (sum_le_sum fun x _ => b1 x) (sum_le_sum fun x _ => b2 x)).trans_lt ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ← hN, Nat.cast_pow]
    have c1 : s ^ 4 * Real.exp (-((s ^ 3 / 4) ^ 2 / (4 * s ^ 4))) ≤ 1 / 32 := by
      have h3 : (s ^ 3 / 4) ^ 2 / (4 * s ^ 4) = s ^ 2 / 64 := by field_simp; ring
      have h4 := Real.pow_div_factorial_le_exp (s ^ 2 / 64) (by positivity) 3
      rw [h3, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num))
      have h5 : (10 ^ 4) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
      have h6 := mul_le_mul_of_nonneg_left h5 s4.le
      norm_num [Nat.factorial] at h6 ⊢
      nlinarith
    have c2 : (2 : ℝ) ^ Fintype.card S * 2 ^ Fintype.card S *
        Real.exp (-((s ^ 7) ^ 2 / (4 * s ^ 8))) ≤ 1 / 32 := by
      have h3 : (s ^ 7) ^ 2 / (4 * s ^ 8) = s ^ 6 / 4 := by field_simp
      have h4 : (2 : ℝ) ^ Fintype.card S ≤ Real.exp (s ^ 4) := by
        rw [hN, ← Real.exp_one_pow]
        refine pow_le_pow_left₀ (by norm_num) ?_ _
        linarith [Real.add_one_le_exp 1]
      have h5 : (10 ^ 4) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
      have h6 := mul_le_mul_of_nonneg_left h5 s4.le
      have h7 : 1 ≤ s ^ 4 := one_le_pow₀ (by linarith)
      calc _ ≤ Real.exp (s ^ 4) * Real.exp (s ^ 4) * Real.exp (-((s ^ 7) ^ 2 / (4 * s ^ 8))) := by
            gcongr
        _ = Real.exp (-(s ^ 6 / 4 - 2 * s ^ 4)) := by
            rw [← Real.exp_add, ← Real.exp_add, h3]; congr 1; ring
        _ ≤ 1 / 32 := by
            rw [Real.exp_neg, one_div]
            refine inv_anti₀ (by norm_num) ?_
            refine le_trans ?_ (Real.add_one_le_exp _)
            nlinarith
    nlinarith)
  have h3 : ∀ i, pq q i (ω i) ≠ 0 := fun i => prod_ne_zero_iff.1 h1.ne' i (mem_univ i)
  refine ⟨ar φ ω, ?_, ?_, ?_, fun c t => ⟨?_, ?_⟩, fun c X Y => ?_⟩
  · rintro c t u (⟨-, h4⟩ | ⟨-, h4⟩)
    · have := h3 (t, u); rw [h4] at this; exact this
    · have := h3 (u, t); rw [h4] at this; rw [qs]; exact this
  · rintro c c' t u (⟨h4, h5⟩ | ⟨h4, h5⟩) (⟨h6, h7⟩ | ⟨h6, h7⟩)
    · rw [h5] at h7; simpa using h7
    · omega
    · omega
    · rw [h5] at h7; simpa using h7
  · rintro c c' t u (⟨h4, h5⟩ | ⟨h4, h5⟩) (⟨h6, h7⟩ | ⟨h6, h7⟩)
    · omega
    · rw [h5] at h7; simp at h7
    · rw [h5] at h7; simp at h7
    · omega
  · have := h2 (.inl (c, true, t))
    simpa only [F, d, Sum.elim_inl, ite_true, sum_singleton, not_le] using (not_le.1 this).le
  · have := (not_le.1 (h2 (.inl (c, false, t)))).le
    simp only [F, d, Sum.elim_inl, Bool.false_eq_true, ite_false, sum_singleton] at this
    rw [sum_congr rfl fun u _ => qs c u t] at this
    convert this using 3
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [filter_singleton]
    split_ifs <;> simp
  · exact (not_le.1 (h2 (.inr (c, X, Y)))).le

end Sorteo

section Orientar
variable {S : Type*} [Fintype S]

theorem orienta (F : SimpleGraph S) (b : S → ℕ) (hb : ∑ t, b t = #F.edgeFinset)
    (hall : ∀ X : Finset S, #{e ∈ F.edgeFinset | ∀ v ∈ e, v ∈ X} ≤ ∑ t ∈ X, b t) :
    ∃ O : S → S → Prop, (∀ t u, O t u → F.Adj t u) ∧ (∀ t u, F.Adj t u → (O t u ↔ ¬ O u t)) ∧
      ∀ t, #{u | O t u} = b t := by
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun e : F.edgeFinset => ({x | x.1 ∈ e.1} : Finset (Σ t, Fin (b t)))).1 fun E => by
    have h1 : (E.biUnion fun e => ({x | x.1 ∈ e.1} : Finset (Σ t, Fin (b t)))) =
        ({v | ∃ e ∈ E, v ∈ e.1} : Finset S).sigma fun _ => univ := by
      ext x; simp
    rw [h1, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    refine le_trans ?_ (hall _)
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun e he => ?_
    obtain ⟨e', h2, rfl⟩ := mem_map.1 he
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨e'.2, fun v hv => ⟨e', h2, hv⟩⟩
  simp only [mem_filter, mem_univ, true_and] at h
  have hs : f.Surjective := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe, hb]⟩).2
  have hm : ∀ {t u}, F.Adj t u → s(t, u) ∈ F.edgeFinset := fun h => by simpa using h
  refine ⟨fun t u => ∃ h : F.Adj t u, (f ⟨s(t, u), hm h⟩).1 = t, fun t u h => h.1,
    fun t u h1 => ?_, fun t => ?_⟩
  · have h2 := h ⟨s(t, u), hm h1⟩
    have h3 : (⟨s(u, t), hm h1.symm⟩ : F.edgeFinset) = ⟨s(t, u), hm h1⟩ :=
      Subtype.ext Sym2.eq_swap
    simp only [h1, h1.symm, exists_true_left, h3]
    rcases Sym2.mem_iff.1 h2 with h4 | h4
    · simp [h4, h1.ne]
    · simp [h4, h1.ne']
  · have h1 : ∀ y : Fin (b t), ∃ u, ∃ h : F.Adj t u, f ⟨s(t, u), hm h⟩ = ⟨t, y⟩ := fun y => by
      obtain ⟨⟨e, he⟩, h2⟩ := hs ⟨t, y⟩
      have h3 := h ⟨e, he⟩
      rw [h2] at h3
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 h3
      exact ⟨u, by simpa using he, h2⟩
    choose g g1 g2 using h1
    rw [← Fintype.card_fin (b t), ← card_univ]
    refine (card_bij (fun y _ => g y) (fun y _ => ?_) (fun y _ y' _ hy => ?_) fun u hu => ?_).symm
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨g1 y, by rw [g2]⟩
    · have a1 := g2 y
      have a2 := g2 y'
      simp only [hy] at a1
      rw [a1] at a2
      simpa using a2
    · simp only [mem_filter, mem_univ, true_and] at hu
      obtain ⟨h1, h2⟩ := hu
      obtain ⟨x, hx⟩ : ∃ x, x = f ⟨s(t, u), hm h1⟩ := ⟨_, rfl⟩
      rw [← hx] at h2
      obtain ⟨t', y⟩ := x
      obtain rfl : t' = t := h2
      refine ⟨y, mem_univ _, ?_⟩
      have := congrArg Subtype.val (hf ((g2 y).trans hx))
      exact Sym2.congr_right.1 this

theorem orden (R : SimpleGraph S) (D : S → S → Prop) (h1 : ∀ t u, D t u → R.Adj t u)
    (h2 : ∀ t u, D t u → ¬ D u t) (Q : ℕ) (U U' : Finset S) (hU : #U = #U') (hUU : Disjoint U U')
    (hd : ∀ t, R.degree t + (if t ∈ U ∨ t ∈ U' then 1 else 0) = 2 * Q) (m : ℝ)
    (h3 : ∀ t, #{u | D t u} + 1 ≤ Q)
    (h4 : ∀ t, |(#{u | D t u} : ℝ) - #{u | D u t}| + 1 ≤ m)
    (h5 : ∀ X : Finset S, 2 * #X ≤ Fintype.card S →
      m * #X ≤ ∑ t ∈ X, (#{u ∈ Xᶜ | R.Adj t u ∧ ¬ D t u ∧ ¬ D u t} : ℝ)) :
    ∃ O : S → S → Prop, (∀ t u, D t u → O t u) ∧ (∀ t u, O t u → R.Adj t u) ∧
      (∀ t u, R.Adj t u → (O t u ↔ ¬ O u t)) ∧
      ∀ t, #{u | O t u} + (if t ∈ U' then 1 else 0) = Q ∧
        #{u | O u t} + (if t ∈ U then 1 else 0) = Q := by
  obtain ⟨F, hF⟩ : ∃ F : SimpleGraph S, ∀ t u, F.Adj t u ↔ R.Adj t u ∧ ¬ D t u ∧ ¬ D u t :=
    ⟨{ Adj := fun t u => R.Adj t u ∧ ¬ D t u ∧ ¬ D u t
       symm := ⟨fun t u h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
       loopless := ⟨fun t h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have dF : ∀ t, F.degree t + #{u | D t u} + #{u | D u t} = R.degree t := fun t => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, add_assoc,
      ← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1; ext u
      simp only [mem_union, mem_neighborFinset, mem_filter, mem_univ, true_and, hF]
      have a1 := h1 t u
      have a2 := fun h => (h1 u t h).symm
      tauto
    · rw [Finset.disjoint_left]; intro u hu
      simp only [mem_union, mem_neighborFinset, mem_filter, mem_univ, true_and, hF] at hu ⊢
      tauto
    · rw [Finset.disjoint_left]; intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact h2 t u hu
  have dFX : ∀ (X : Finset S) t, F.degree t = #{u ∈ X | F.Adj t u} + #{u ∈ Xᶜ | F.Adj t u} :=
    fun X t => by
      rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
      · congr 1; ext u
        simp only [mem_union, mem_neighborFinset, mem_filter, mem_compl]
        tauto
      · rw [Finset.disjoint_left]; intro u hu
        simp only [mem_filter, mem_compl] at hu ⊢
        tauto
  have hs : ∀ X : Finset S, 2 * #{e ∈ F.edgeFinset | ∀ v ∈ e, v ∈ X} =
      ∑ t ∈ X, #{u ∈ X | F.Adj t u} := fun X => by
    let FX : SimpleGraph S :=
      { Adj := fun t u => F.Adj t u ∧ t ∈ X ∧ u ∈ X
        symm := ⟨fun t u h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun t h => h.1.ne rfl⟩ }
    have a1 : FX.edgeFinset = {e ∈ F.edgeFinset | ∀ v ∈ e, v ∈ X} := by
      ext e
      induction e with
      | _ t u => simp [FX]
    rw [← a1, ← sum_degrees_eq_twice_card_edges, ← sum_subset (subset_univ X)]
    · refine sum_congr rfl fun t ht => ?_
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext u
      simp only [mem_neighborFinset, mem_filter, FX, ht, true_and]
      tauto
    · intro t _ ht
      rw [← card_neighborFinset_eq_degree, card_eq_zero]
      ext u
      simp [FX, ht]
  let β : S → ℝ := fun t => (#{u | D t u} : ℝ) - #{u | D u t} +
    ((if t ∈ U' then 1 else 0) - if t ∈ U then 1 else 0)
  have β1 : ∀ t, |β t| ≤ m := fun t => by
    refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) (h4 t))
    split_ifs <;> simp
  have β0 : ∑ t, β t = 0 := by
    simp only [β, sum_add_distrib, sum_sub_distrib]
    have a1 : ∑ t, (#{u | D t u} : ℝ) = ∑ t, (#{u | D u t} : ℝ) := by
      simp only [card_filter, Nat.cast_sum]
      exact sum_comm
    rw [a1]
    simp [hU]
  let b : S → ℕ := fun t => Q - (if t ∈ U' then 1 else 0) - #{u | D t u}
  have hb : ∀ t, b t + #{u | D t u} + (if t ∈ U' then 1 else 0) = Q := fun t => by
    have := h3 t
    simp only [b]
    split_ifs <;> omega
  have hb2 : ∀ t, 2 * (b t : ℝ) = F.degree t - β t := fun t => by
    have a1 : 2 * b t + #{u | D t u} + (if t ∈ U' then 1 else 0) =
        F.degree t + #{u | D u t} + if t ∈ U then 1 else 0 := by
      have a2 := hb t
      have a3 := hd t
      have a4 := dF t
      have a5 : t ∈ U → t ∉ U' := fun h => Finset.disjoint_left.1 hUU h
      by_cases c1 : t ∈ U <;> by_cases c2 : t ∈ U' <;> simp only [c1, c2, or_true, or_false,
        or_self, ite_true, ite_false] at a2 a3 ⊢
      · exact absurd c2 (a5 c1)
      all_goals omega
    have a6 : 2 * (b t : ℝ) + #{u | D t u} + (if t ∈ U' then 1 else 0) =
        F.degree t + #{u | D u t} + if t ∈ U then 1 else 0 := by exact_mod_cast a1
    simp only [β]
    linarith
  have cut : ∀ X : Finset S, ∑ t ∈ X, β t ≤ ∑ t ∈ X, (#{u ∈ Xᶜ | F.Adj t u} : ℝ) := by
    intro X
    by_cases c : 2 * #X ≤ Fintype.card S
    · refine le_trans ?_ ((h5 X c).trans_eq (by simp only [hF]))
      rw [mul_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun t _ => (le_abs_self _).trans (β1 t)
    · have a1 := card_add_card_compl X
      have a2 := h5 Xᶜ (by omega)
      have a3 := sum_add_sum_compl X β
      have a4 : ∑ t ∈ Xᶜ, -β t ≤ m * #Xᶜ := by
        rw [mul_comm, ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun t _ => (neg_le_abs _).trans (β1 t)
      rw [sum_neg_distrib] at a4
      have a5 : ∑ t ∈ X, (#{u ∈ Xᶜ | F.Adj t u} : ℝ) =
          ∑ t ∈ Xᶜ, (#{u ∈ Xᶜᶜ | R.Adj t u ∧ ¬ D t u ∧ ¬ D u t} : ℝ) := by
        rw [compl_compl]
        simp only [card_filter, Nat.cast_sum]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
        simp only [F.adj_comm u t, hF]
      rw [a5]
      linarith
  obtain ⟨O, o1, o2, o3⟩ := orienta F b (by
    have a1 : ∑ t, 2 * (b t : ℝ) = 2 * #F.edgeFinset := by
      rw [sum_congr rfl fun t _ => hb2 t, sum_sub_distrib, β0, sub_zero]
      exact_mod_cast F.sum_degrees_eq_twice_card_edges
    rw [← mul_sum] at a1
    have a2 := mul_left_cancel₀ two_ne_zero a1
    exact_mod_cast a2) fun X => by
    have a1 : ∑ t ∈ X, 2 * (b t : ℝ) = ∑ t ∈ X, (#{u ∈ X | F.Adj t u} : ℝ) +
        ∑ t ∈ X, (#{u ∈ Xᶜ | F.Adj t u} : ℝ) - ∑ t ∈ X, β t := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [hb2, dFX X t]; push_cast; ring
    have a2 : 2 * (#{e ∈ F.edgeFinset | ∀ v ∈ e, v ∈ X} : ℝ) =
        ∑ t ∈ X, (#{u ∈ X | F.Adj t u} : ℝ) := by exact_mod_cast hs X
    rw [← mul_sum] at a1
    have a3 : (#{e ∈ F.edgeFinset | ∀ v ∈ e, v ∈ X} : ℝ) ≤ ∑ t ∈ X, (b t : ℝ) := by
      linarith [cut X]
    exact_mod_cast a3
  have oF : ∀ t u, O t u → R.Adj t u ∧ ¬ D t u ∧ ¬ D u t := fun t u h => (hF t u).1 (o1 t u h)
  obtain ⟨P, hP⟩ : ∃ P : S → S → Prop, ∀ t u, P t u ↔ D t u ∨ O t u := ⟨_, fun _ _ => Iff.rfl⟩
  have key : ∀ t u, R.Adj t u → (P t u ↔ ¬ P u t) := fun t u h => by
    rw [hP, hP]
    have a1 := h2 t u
    have a2 := oF t u
    have a3 := oF u t
    by_cases c1 : D t u
    · tauto
    by_cases c2 : D u t
    · tauto
    have := o2 t u ((hF t u).2 ⟨h, c1, c2⟩)
    tauto
  have pR : ∀ t u, P t u → R.Adj t u := fun t u h => ((hP t u).1 h).elim (h1 t u) fun h =>
    (oF t u h).1
  have out : ∀ t, #{u | P t u} + (if t ∈ U' then 1 else 0) = Q := fun t => by
    have a1 : univ.filter (fun u => P t u) = univ.filter (fun u => D t u) ∪
        univ.filter fun u => O t u := by ext; simp [hP]
    rw [a1, card_union_of_disjoint, o3, ← hb t]
    · ring
    · rw [Finset.disjoint_left]; intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact fun h => (oF t u h).2.1 hu
  refine ⟨P, fun t u h => (hP t u).2 (.inl h), pR, key, fun t => ⟨out t, ?_⟩⟩
  have a1 : #{u | P t u} + #{u | P u t} = R.degree t := by
    rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
    · congr 1; ext u
      simp only [mem_union, mem_neighborFinset, mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.elim (pR t u) fun h => (pR u t h).symm, fun h => ?_⟩
      have := key t u h
      tauto
    · rw [Finset.disjoint_left]; intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact (key t u (pR t u hu)).1 hu
  have a2 := out t
  have a3 := hd t
  have a5 : t ∈ U → t ∉ U' := fun h => Finset.disjoint_left.1 hUU h
  by_cases c1 : t ∈ U <;> by_cases c2 : t ∈ U' <;> simp only [c1, c2, or_true, or_false,
    or_self, ite_true, ite_false] at a2 a3 ⊢
  · exact absurd c2 (a5 c1)
  all_goals omega

end Orientar

section Ciclos
variable {S : Type*}

def sig (f : S → Option S) : List S → Prop
  | [] => True
  | x :: l => f x = l.head? ∧ sig f l

theorem sig_last (f : S → Option S) (v : S) (l : List S) (h : sig f l) (hl : l.Nodup)
    (hv : v ∈ l) : l.getLast? = some v ↔ f v = none := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h
    rcases l with _ | ⟨y, l⟩
    · obtain rfl : v = x := by simpa using hv
      simpa using h1
    · rw [List.getLast?_cons_cons]
      rcases List.mem_cons.1 hv with rfl | h3
      · rw [h1]
        refine ⟨fun h => absurd (List.mem_of_getLast? h) (List.nodup_cons.1 hl).1, by simp⟩
      · exact ih h2 (List.nodup_cons.1 hl).2 h3

theorem sig_ed (f : S → Option S) {u v : S} (huv : u ≠ v) (l : List S) (h : sig f l)
    (hl : l.Nodup) : ed s(u, v) l =
      (if u ∈ l ∧ f u = some v then 1 else 0) + if v ∈ l ∧ f v = some u then 1 else 0 := by
  induction l with
  | nil => simp [ed]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 hl
    have h5 : lk x s(u, v) (f x) =
        (if u = x ∧ f u = some v then 1 else 0) + if v = x ∧ f v = some u then 1 else 0 := by
      by_cases c1 : u = x
      · subst c1
        rcases h6 : f u with _ | y
        · simp [lk, huv.symm]
        · simp [lk, huv, huv.symm]
      · by_cases c2 : v = x
        · subst c2
          rcases h6 : f v with _ | y
          · simp [lk, c1]
          · rw [Sym2.eq_swap]; simp [lk, c1, huv.symm]
        · simp only [c1, c2, false_and, ite_false, add_zero]
          rcases h6 : f x with _ | y
          · simp [lk]
          · simp [lk, Ne.symm c1, Ne.symm c2]
    rw [ed, ih h2 h4, ← h1, h5]
    by_cases c1 : u = x
    · subst c1
      simp [h3, huv.symm]
      ring
    · by_cases c2 : v = x
      · subst c2
        simp [h3, c1]
      · simp [c1, c2]

theorem ed_lazo (u : S) (l : List S) (hl : l.Nodup) : ed s(u, u) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 hl
    rw [ed, ih h4, zero_add]
    rcases l with _ | ⟨y, l⟩
    · simp [lk]
    · have : x ≠ y := fun h => h3 (h ▸ List.mem_cons_self)
      simp only [lk, List.head?_cons, Option.map_some, Option.some.injEq, Sym2.eq_iff, or_self,
        ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      rintro rfl rfl
      exact this rfl

theorem sig_exists (σ : Equiv.Perm (Option S)) (n : ℕ) (a : Option S) (h : σ^[n] a = none)
    (h1 : none ∉ List.iterate σ a n) : ∃ l : List S, l.map some = List.iterate σ a n ∧
      sig (fun x => σ (some x)) l ∧ l.head? = a := by
  induction n generalizing a with
  | zero => exact ⟨[], by simp, trivial, by simpa using h.symm⟩
  | succ n ih =>
    rw [List.iterate, List.mem_cons, not_or] at h1
    obtain ⟨l, h2, h3, h4⟩ := ih (σ a) h h1.2
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h1.1)
    exact ⟨x :: l, by simp [h2, List.iterate], ⟨h4.symm, h3⟩, rfl⟩

theorem camino [Fintype S] (σ : Equiv.Perm (Option S)) (h : σ.IsCycle) (h' : σ.support = univ) :
    ∃ l : List S, l.Nodup ∧ (∀ v, v ∈ l) ∧ l.head? = σ none ∧
      (∀ v, l.getLast? = some v ↔ σ (some v) = none) ∧ ∀ u v, u ≠ v → ed s(u, v) l =
        (if σ (some u) = some v then 1 else 0) + if σ (some v) = some u then 1 else 0 := by
  have h0 : none ∈ σ.support := h' ▸ mem_univ _
  have h1 : σ.toList none = none :: List.iterate σ (σ none) (Fintype.card S) := by
    rw [Equiv.Perm.toList, h.cycleOf_eq (Equiv.Perm.mem_support.1 h0), h', card_univ,
      Fintype.card_option, List.iterate]
  have h2 := σ.nodup_toList none
  rw [h1, List.nodup_cons] at h2
  obtain ⟨l, l1, l2, l3⟩ := sig_exists σ (Fintype.card S) (σ none) (by
    rw [← Function.iterate_succ_apply, Equiv.Perm.iterate_eq_pow]
    have := pow_orderOf_eq_one σ
    rw [h.orderOf, h', card_univ, Fintype.card_option] at this
    rw [this]; rfl) h2.1
  have l4 : l.Nodup := by
    have := h2.2
    rw [← l1] at this
    exact this.of_map _
  have l5 : ∀ v, v ∈ l := fun v => by
    have h3 : some v ∈ σ.toList none := Equiv.Perm.mem_toList_iff.2
      ⟨h.sameCycle (Equiv.Perm.mem_support.1 h0) (Equiv.Perm.mem_support.1 (h' ▸ mem_univ _)), h0⟩
    rw [h1, List.mem_cons, ← l1] at h3
    simpa using h3
  refine ⟨l, l4, l5, l3, fun v => sig_last _ v l l2 l4 (l5 v), fun u v huv => ?_⟩
  rw [sig_ed _ huv l l2 l4]
  simp [l5]

variable [Fintype S]

def mas (P : S → S → Prop) (U U' : Finset S) (x y : Option S) : Prop :=
  x.elim (y.elim False (· ∈ U)) fun u => y.elim (u ∈ U') (P u)

theorem opt (p : Option S → Prop) :
    #{x | p x} = #{u | p (some u)} + if p none then 1 else 0 := by
  simp only [card_filter, Fintype.sum_option, add_comm]

theorem mas_reg (P : S → S → Prop) (U U' : Finset S) (Q : ℕ) (hU : #U = Q) (hU' : #U' = Q)
    (h : ∀ t, #{u | P t u} + (if t ∈ U' then 1 else 0) = Q ∧
      #{u | P u t} + (if t ∈ U then 1 else 0) = Q) (v : Option S) :
    #{u | mas P U U' v u} = Q ∧ #{u | mas P U U' u v} = Q := by
  rw [opt, opt]
  rcases v with _ | v
  · have h1 : ({u | mas P U U' none (some u)} : Finset S) = U := by
      ext t; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have h2 : ({u | mas P U U' (some u) none} : Finset S) = U' := by
      ext t; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [h1, h2]
    simp [mas, hU, hU']
  · exact ⟨by convert (h v).1 <;> exact Iff.rfl, by convert (h v).2 <;> exact Iff.rfl⟩

theorem cicla (R : SimpleGraph S) (P : S → S → Prop) (U U' : Finset S) (Q : ℕ)
    (h1 : ∀ t u, P t u → R.Adj t u) (h2 : ∀ t u, R.Adj t u → (P t u ↔ ¬ P u t))
    (σ : Fin Q → Equiv.Perm (Option S)) (h3 : ∀ i, (σ i).IsCycle ∧ (σ i).support = univ)
    (h4 : ∀ i u, mas P U U' u (σ i u)) (h5 : ∀ u v, mas P U U' u v → ∃! i, σ i u = v) :
    ∃ W : Fin Q → List S, (∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i) ∧
      (∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0) ∧
      (∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0) ∧
      ∀ u v, ∑ i, ed s(u, v) (W i) = if R.Adj u v then 1 else 0 := by
  have key : ∀ u v, ∑ i, (if σ i u = v then 1 else 0) = if mas P U U' u v then 1 else 0 :=
    fun u v => by
      split_ifs with h
      · obtain ⟨i, h6, h7⟩ := h5 u v h
        rw [sum_eq_single i (fun j _ hj => ite_eq_right fun h8 => hj (h7 j h8)) (by simp),
          ite_eq_left h6]
      · exact sum_eq_zero fun i _ => ite_eq_right fun h6 => h (by
          have := h4 i u; rwa [h6] at this)
  choose W w1 w2 w3 w4 w5 using fun i => camino (σ i) (h3 i).1 (h3 i).2
  refine ⟨W, fun i => ⟨w1 i, w2 i⟩, fun v => ?_, fun v => ?_, fun u v => ?_⟩
  · simp only [w3, key, mas, Option.elim]; congr
  · simp only [w4, key, mas, Option.elim]; congr
  · by_cases huv : u = v
    · subst huv
      rw [ite_eq_right (R.loopless.irrefl u)]
      exact sum_eq_zero fun i _ => ed_lazo u _ (w1 i)
    · rw [sum_congr rfl fun i _ => w5 i u v huv, sum_add_distrib, key, key]
      simp only [mas, Option.elim]
      by_cases h : R.Adj u v
      · have := h2 u v h
        by_cases c : P u v
        · simp [c, this.1 c, h]
        · have c' : P v u := by tauto
          simp [c, c', h]
      · have c : ¬ P u v := fun h' => h (h1 u v h')
        have c' : ¬ P v u := fun h' => h (h1 v u h').symm
        simp [c, c', h]

end Ciclos

theorem vecinos_en {S : Type*} [Fintype S] (K : SimpleGraph S) (t : S) (Y : Finset S) :
    (K.degree t : ℝ) + #Y - Fintype.card S ≤ #{u ∈ Y | K.Adj t u} := by
  have h1 := card_union_add_card_inter (K.neighborFinset t) Y
  have h2 : K.neighborFinset t ∩ Y = {u ∈ Y | K.Adj t u} := by ext; simp [and_comm]
  have h3 := card_le_univ (K.neighborFinset t ∪ Y)
  rw [h2, card_neighborFinset_eq_degree] at h1
  have h4 : (K.degree t : ℝ) + #Y ≤ Fintype.card S + #{u ∈ Y | K.Adj t u} := by
    exact_mod_cast h1 ▸ Nat.add_le_add_right h3 _
  linarith

theorem doble {S : Type*} (P : S → S → Prop) (X Y : Finset S) :
    ∑ t ∈ X, (#{u ∈ Y | P t u} : ℝ) = ∑ u ∈ Y, (#{t ∈ X | P t u} : ℝ) := by
  simp only [card_filter, Nat.cast_sum]
  exact sum_comm

theorem robusta {S : Type*} [Fintype S] (K : SimpleGraph S) (D : S → S → Prop)
    (D' : Option S → Option S → Prop) (hD : ∀ t u, D t u → D' (some t) (some u))
    (δ ρ τ ν : ℝ) (d0 : 0 < δ) (d1 : δ ≤ 1 / 10) (r0 : 0 < ρ) (r1 : ρ ≤ 1) (t0 : 0 < τ)
    (n0 : 0 < ν) (hν : ν ≤ ρ * δ * τ / 100) (hN : 1 ≤ ν * Fintype.card S)
    (hd : ∀ t, (1 / 2 + δ / 2) * (Fintype.card S : ℝ) ≤ K.degree t)
    (ha : ∀ X Y : Finset S, ρ * ∑ t ∈ X, (#{u ∈ Y | K.Adj t u} : ℝ) ≤
      ∑ t ∈ X, (#{u ∈ Y | D t u} : ℝ) + ν * (Fintype.card S : ℝ) ^ 2) : RobustOut D' ν τ := by
  intro X h1 h2
  rw [Fintype.card_option] at *
  push_cast at h1 h2 ⊢
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = Fintype.card S := ⟨_, rfl⟩
  rw [← hN'] at h1 h2 hN ha ⊢
  simp only [← hN'] at hd
  have N0 : 0 ≤ N := hN' ▸ Nat.cast_nonneg _
  let X₀ : Finset S := {t | some t ∈ X}
  let Y : Finset S := {t | ¬ ν * (N + 1) ≤ (#{u ∈ X | D' u (some t)} : ℝ)}
  have hX : (#X : ℝ) ≤ #X₀ + 1 := by
    have : X ⊆ insert none (X₀.map .some) := fun x hx => by
      rcases x with _ | x
      · simp
      · simpa [X₀] using hx
    have := (card_le_card this).trans (card_insert_le _ _)
    rw [card_map] at this
    exact_mod_cast this
  have hY : N - #Y ≤ #{v : Option S | ν * (N + 1) ≤ (#{u ∈ X | D' u v} : ℝ)} := by
    have a1 : Yᶜ.map .some ⊆ ({v | ν * (N + 1) ≤ (#{u ∈ X | D' u v} : ℝ)} :
        Finset (Option S)) := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
      simpa [Y] using ht
    have a2 := card_le_card a1
    rw [card_map] at a2
    have a3 : (#Y : ℝ) + #Yᶜ = N := by rw [hN']; exact_mod_cast card_add_card_compl Y
    have a4 : (#Yᶜ : ℝ) ≤ _ := Nat.cast_le.2 a2
    linarith
  have Y1 : (#Y : ℝ) ≤ N := by rw [hN']; exact_mod_cast card_le_univ Y
  have X0 : (0 : ℝ) ≤ #X₀ := Nat.cast_nonneg _
  have Y0 : (0 : ℝ) ≤ #Y := Nat.cast_nonneg _
  have harc : ∑ t ∈ X₀, (#{u ∈ Y | D t u} : ℝ) ≤ #Y * (ν * (N + 1)) := by
    rw [doble, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu => ?_
    have a1 : (#{u' ∈ X | D' u' (some u)} : ℝ) < ν * (N + 1) := by simpa [Y] using hu
    refine le_trans ?_ a1.le
    rw [← card_map .some]
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
      simp only [X₀, mem_filter, mem_univ, true_and] at ht
      exact mem_filter.2 ⟨ht.1, hD _ _ ht.2⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ t ∈ X₀, (#{u ∈ Y | K.Adj t u} : ℝ) := ⟨_, rfl⟩
  have hE1 := ha X₀ Y
  rw [← hE] at hE1
  have rd : 0 < ρ * δ := mul_pos r0 d0
  have c1 : ν ≤ τ * (1 / 1000) := by nlinarith [mul_le_mul r1 d1 d0.le zero_le_one, mul_pos rd t0]
  have c2 : τ ≤ 1 / 2 := by
    have : τ * (N + 1) ≤ (1 - τ) * (N + 1) := h1.trans h2
    have := le_of_mul_le_mul_right this (by linarith)
    linarith
  have c3 : ν * N ≤ τ * N * (1 / 1000) := by nlinarith
  have N1 : 1 ≤ N := by nlinarith
  have c4 : ν ≤ ν * N := by nlinarith
  have c5 : ρ * E ≤ 3 * ν * N ^ 2 := by
    have a1 : (#Y : ℝ) * (ν * (N + 1)) ≤ N * (ν * (N + N)) := by gcongr
    linarith [show N * (ν * (N + N)) = 2 * ν * N ^ 2 by ring]
  have c6 : 3 * ν * N ^ 2 ≤ ρ * δ * N * (3 * τ * N / 100) := by
    nlinarith [mul_le_mul_of_nonneg_right hν (sq_nonneg N)]
  have rdN : 0 < ρ * δ * N := by positivity
  by_contra! h3
  by_cases h4 : (1 / 2 - δ / 4) * N ≤ #X₀
  · have a1 : (#Y : ℝ) * (δ * N / 4) ≤ E := by
      rw [hE, doble, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun u _ => ?_
      have := vecinos_en K u X₀
      simp only [K.adj_comm u] at this
      linarith [hd u]
    have a2 : ρ * δ * N * (#Y / 4) ≤ ρ * δ * N * (3 * τ * N / 100) := by
      refine le_trans ?_ (c5.trans c6)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a1 r0.le)
      ring
    have a3 := le_of_mul_le_mul_left a2 rdN
    nlinarith
  · have a0 : N * δ ≤ N * (1 / 10) := mul_le_mul_of_nonneg_left d1 N0
    have b0 : 0 ≤ N * δ := by positivity
    have b3 : ρ * τ * δ ≤ 1 / 2 * δ := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left t0.le r1).trans c2) d0.le
    have b1 : ν * 200 ≤ δ := by linarith
    have b2 : ν * 200 * N ≤ δ * N := mul_le_mul_of_nonneg_right b1 N0
    have h5 := not_le.1 h4
    have a1 : N / 2 ≤ #Y := by linarith
    have a2 : (#X₀ : ℝ) * (δ * N / 2) ≤ E := by
      rw [hE, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t _ => ?_
      linarith [vecinos_en K t Y, hd t]
    have a3 : τ * N / 2 ≤ #X₀ := by linarith
    have a4 : ρ * δ * N * (τ * N / 4) ≤ ρ * δ * N * (3 * τ * N / 100) := by
      refine le_trans ?_ (c5.trans c6)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_trans
        (mul_le_mul_of_nonneg_right a3 (by positivity)) a2) r0.le)
      ring
    have a5 := le_of_mul_le_mul_left a4 rdN
    have a6 : 0 < τ * N := by positivity
    linarith

theorem corte {S : Type*} [Fintype S] (K : SimpleGraph S) (B : S → S → Prop) (δ ρ ν m N : ℝ)
    (d0 : 0 < δ) (d1 : δ ≤ 1 / 10) (r0 : 0 < ρ) (r1 : ρ ≤ 1) (hν : ν ≤ ρ ^ 2 * δ / 100)
    (hN : N = Fintype.card S) (hm : m ≤ ν * N)
    (hd : ∀ t, (1 / 2 + δ / 2) * N ≤ K.degree t)
    (h1 : ∀ t, ρ * K.degree t - m / 4 ≤ #{u | B t u})
    (h2 : ∀ X Y : Finset S, ρ * ∑ t ∈ X, (#{u ∈ Y | K.Adj t u} : ℝ) ≤
      ∑ t ∈ X, (#{u ∈ Y | B t u} : ℝ) + ν * N ^ 2) (X : Finset S)
    (hX : 2 * #X ≤ Fintype.card S) : m * #X ≤ ∑ t ∈ X, (#{u ∈ Xᶜ | B t u} : ℝ) := by
  have N0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  have X0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have X1 : (#X : ℝ) ≤ N / 2 := by
    have : 2 * (#X : ℝ) ≤ N := by rw [hN]; exact_mod_cast hX
    linarith
  have rr : 0 < ρ * ρ := mul_pos r0 r0
  have a1 : ρ ^ 2 * δ * N ≤ ρ * N * (1 / 10) := by
    have : ρ * (ρ * δ) ≤ ρ * (1 * (1 / 10)) := by gcongr
    calc _ = ρ * (ρ * δ) * N := by ring
      _ ≤ ρ * (1 * (1 / 10)) * N := mul_le_mul_of_nonneg_right this N0
      _ = _ := by ring
  have a2 := mul_le_mul_of_nonneg_right hν N0
  by_cases c : (#X : ℝ) ≤ ρ * N / 4
  · rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun t _ => ?_
    have h3 : (#{u | B t u} : ℝ) ≤ #{u ∈ Xᶜ | B t u} + #X := by
      have : ({u | B t u} : Finset S) ⊆ ({u ∈ Xᶜ | B t u} : Finset S) ∪ X := fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        simp only [mem_union, mem_filter, mem_compl, hu, and_true]
        tauto
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    have h4 := mul_le_mul_of_nonneg_left (hd t) r0.le
    have h5 : 0 ≤ ρ * δ * N := by positivity
    linarith [h1 t]
  · have h3 : (#X : ℝ) * (δ * N / 2) ≤ ∑ t ∈ X, (#{u ∈ Xᶜ | K.Adj t u} : ℝ) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t _ => ?_
      have h4 : (#X : ℝ) + #Xᶜ = N := by rw [hN]; exact_mod_cast card_add_card_compl X
      linarith [vecinos_en K t Xᶜ, hd t]
    have h4 := mul_le_mul_of_nonneg_left h3 r0.le
    have h5 := h2 X Xᶜ
    have h6 : m * #X ≤ ρ * δ * N * #X / 100 := by
      have : m ≤ ρ * δ * N / 100 := by
        refine hm.trans (a2.trans ?_)
        have : ρ * (ρ * δ * N) ≤ 1 * (ρ * δ * N) := by gcongr
        linarith
      calc _ ≤ ρ * δ * N / 100 * #X := mul_le_mul_of_nonneg_right this X0
        _ = _ := by ring
    have h7 : ν * N ^ 2 ≤ ρ * δ * N * #X / 25 := by
      have b1 := mul_le_mul_of_nonneg_right hν (sq_nonneg N)
      have b2 := mul_le_mul_of_nonneg_left (not_le.1 c).le
        (show 0 ≤ ρ * δ * N by positivity)
      linarith [show ρ * δ * N * (ρ * N / 4) * 4 = ρ ^ 2 * δ * N ^ 2 by ring]
    have h8 : 0 ≤ ρ * δ * N * #X := by positivity
    linarith

theorem suma4 {S : Type*} [Fintype S] (A B C E : S → Prop) (h1 : ∀ u, A u → ¬ B u)
    (h2 : ∀ u, A u → ¬ C u) (h3 : ∀ u, A u → ¬ E u) (h4 : ∀ u, B u → ¬ C u)
    (h5 : ∀ u, B u → ¬ E u) (h6 : ∀ u, C u → ¬ E u) :
    (#{u | (A u ∨ B u) ∨ (C u ∨ E u)} : ℝ) = #{u | A u} + #{u | B u} +
      (#{u | C u} + #{u | E u}) := by
  simp only [card_filter, Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases c1 : A u
  · simp [c1, h1 u c1, h2 u c1, h3 u c1]
  by_cases c2 : B u
  · simp [c1, c2, h4 u c2, h5 u c2]
  by_cases c3 : C u
  · simp [c1, c2, c3, h6 u c3]
  simp [c1, c2, c3]

theorem cola0 (hKO : KuhnOsthus) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ (S : Type) [Fintype S] (K : SimpleGraph S),
      N₀ ≤ Fintype.card S → (∀ t, (1 / 2 + δ / 2) * (Fintype.card S : ℝ) ≤ K.degree t) →
      ∀ h : S → ℝ, (∀ t, |h t - δ / 10 * Fintype.card S| ≤ κ * Fintype.card S) →
      ∃ H : SimpleGraph S, H ≤ K ∧
        (∀ t, |(H.degree t : ℝ) - h t| ≤ (Fintype.card S : ℝ) ^ (3 / 4 : ℝ)) ∧
        ∀ (Q : ℕ) (U U' : Finset S) (R : SimpleGraph S), δ / 20 * (Fintype.card S : ℝ) ≤ Q →
          Disjoint U U' → #U = Q → #U' = Q → H ≤ R → R ≤ K →
          (∀ t, R.degree t + (if t ∈ U ∨ t ∈ U' then 1 else 0) = 2 * Q) →
          ∃ W : Fin Q → List S, (∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i) ∧
            (∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0) ∧
            (∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0) ∧
            ∀ u v, ∑ i, ed s(u, v) (W i) = if R.Adj u v then 1 else 0 := by
  obtain ⟨τ, t0, hτ⟩ := hKO (δ / 40) (by positivity)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = δ ^ 2 / 200 := ⟨_, rfl⟩
  have r0 : 0 < ρ := by rw [hρ]; positivity
  have r2 : ρ ≤ δ / 2000 := by rw [hρ]; nlinarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨τ', ht'⟩ : ∃ τ', τ' = min τ 1 := ⟨_, rfl⟩
  have t1 : 0 < τ' := by rw [ht']; positivity
  have t2 : τ' ≤ τ := ht' ▸ min_le_left _ _
  have t3 : τ' ≤ 1 := ht' ▸ min_le_right _ _
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ρ ^ 2 * δ * τ' / 100 := ⟨_, rfl⟩
  have n0 : 0 < ν := by rw [hν]; positivity
  have n1 : ν ≤ ρ ^ 2 * δ / 100 := by
    rw [hν]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) t3) (by norm_num)
  have n2 : ν ≤ ρ * δ * τ / 100 := by
    rw [hν]
    refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right ?_ h0.le) t2 t1.le
      (by positivity)) (by norm_num)
    rw [pow_two]; exact mul_le_of_le_one_left r0.le r1
  have n3 : ν ≤ τ := by
    have : ρ * δ * τ ≤ 1 * 1 * τ := by gcongr; linarith
    linarith
  have n4 : ν ≤ ρ / 1000 := by
    have : ρ * (ρ * δ) ≤ ρ * (1 * (1 / 10)) := by gcongr
    linarith [show ρ ^ 2 * δ = ρ * (ρ * δ) by ring]
  obtain ⟨n₀, hn⟩ := hτ ν n0 n3
  refine ⟨ρ, r0, max n₀ ⌈(10 ^ 4 + 1 / ν) ^ 4⌉₊, fun S _ K hS hd h hh => ?_⟩
  have hS1 : n₀ ≤ Fintype.card S := (le_max_left _ _).trans hS
  have hS2 : (10 ^ 4 + 1 / ν) ^ 4 ≤ (Fintype.card S : ℝ) :=
    Nat.ceil_le.1 ((le_max_right _ _).trans hS)
  have hloop : ∀ N : ℝ, N = Fintype.card S → 0 ≤ N := fun N h => h ▸ Nat.cast_nonneg _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card S := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hloop N hN
  simp only [← hN] at hd hh hS2 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ Real.rpow_nonneg N0 _
  have s4 : s ^ 4 = N := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul N0]; norm_num
  have s3 : N ^ (3 / 4 : ℝ) = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul N0]; norm_num
  have ν' : 0 < 1 / ν := by positivity
  have s1 : 10 ^ 4 + 1 / ν ≤ s :=
    (pow_le_pow_iff_left₀ (by positivity) s0 (by norm_num)).1 (s4 ▸ hS2)
  have s2 : 10 ^ 4 ≤ s := by linarith
  have sν : 1 ≤ ν * s := by
    have : 1 / ν ≤ s := by linarith
    rwa [div_le_iff₀' n0] at this
  have e1 : s ^ 3 ≤ ν * N := by
    rw [← s4]
    calc s ^ 3 = 1 * s ^ 3 := (one_mul _).symm
      _ ≤ ν * s * s ^ 3 := mul_le_mul_of_nonneg_right sν (by positivity)
      _ = _ := by ring
  have e2 : s ^ 7 ≤ ν * N ^ 2 := by
    rw [← s4]
    calc s ^ 7 = 1 * s ^ 7 := (one_mul _).symm
      _ ≤ ν * s * s ^ 7 := mul_le_mul_of_nonneg_right sν (by positivity)
      _ = _ := by ring
  have e3 : 10 ^ 4 ≤ s ^ 3 := s2.trans (le_self_pow₀ (by linarith) (by norm_num))
  have e4 : 1 ≤ ν * N := by linarith
  have e5 : ν * N ≤ ρ / 1000 * N := mul_le_mul_of_nonneg_right n4 N0
  have e6 : ρ * N ≤ δ / 2000 * N := mul_le_mul_of_nonneg_right r2 N0
  have dN : 0 ≤ δ * N := by positivity
  have dN1 : δ * N ≤ 1 / 10 * N := mul_le_mul_of_nonneg_right h1 N0
  have rN : 0 ≤ ρ * N := by positivity
  have N1 : 0 < N := by
    refine N0.lt_of_ne fun h => ?_
    rw [← h] at e4; linarith
  obtain ⟨w, w1, w2, w3, w4⟩ := pesos K h (4 * ρ) ((δ / 10 - ρ) * N) ((δ / 10 + ρ) * N)
    ((1 / 2 + δ / 2) * N) (by positivity) (by linarith) (fun t => by
      have := abs_le.1 (hh t)
      constructor <;> linarith) hd (by linarith) (by positivity) (by rw [← hN]; linarith) (by
      rw [← hN]
      have : 0 ≤ N ^ 2 * (δ ^ 2 * (13 / 200 - 9 / 1000 * δ + δ ^ 2 / 10000)) := by
        have : 0 ≤ 13 / 200 - 9 / 1000 * δ + δ ^ 2 / 10000 := by
          linarith [sq_nonneg δ]
        positivity
      rw [hρ, ← sub_nonneg]
      refine this.trans_eq ?_
      ring)
  let q : Bool → S → S → ℝ := fun c t u =>
    if K.Adj t u then (if c then ρ else w t u / 2 - ρ) else 0
  have q0 : ∀ c t u, K.Adj t u → ρ ≤ q c t u := fun c t u h => by
    have := (w2 t u h).1
    cases c <;> simp only [q, h, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  have q0' : ∀ c t u, ¬ K.Adj t u → q c t u = 0 := fun c t u h => by simp [q, h]
  have q1 : ∀ t u, 2 * (q true t u + q false t u) = w t u := fun t u => by
    by_cases h : K.Adj t u
    · simp only [q, h, ite_true, Bool.false_eq_true, ite_false]; ring
    · simp [q, h, w3 t u h]
  have q2 : ∀ c t (Y : Finset S), ρ * #{u ∈ Y | K.Adj t u} ≤ ∑ u ∈ Y, q c t u := fun c t Y => by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun u _ => ?_
    split_ifs with h
    · exact q0 c t u h
    · rw [q0' c t u h]
  have qdeg : ∀ t, (K.degree t : ℝ) = #{u | K.Adj t u} := fun t => by
    rw [← card_neighborFinset_eq_degree]
    congr 2; ext; simp
  obtain ⟨D, D1, D2, D3, D4, D5⟩ := sorteo q (fun c t u => by
      by_cases h : K.Adj t u
      · exact r0.le.trans (q0 c t u h)
      · rw [q0' c t u h]) (fun t u => by
      rw [q1]
      by_cases h : K.Adj t u
      · exact (w2 t u h).2
      · rw [w3 t u h]; exact zero_le_one) (fun c t u => by
      simp only [q, K.adj_comm t u, w1 t u]) (fun c t => q0' c t t (K.loopless.irrefl t))
      s s2 (s4.trans hN)
  have DK : ∀ c t u, D c t u → K.Adj t u := fun c t u h => by
    by_contra h2
    exact D1 c t u h (q0' c t u h2)
  have D6 : ∀ c (X Y : Finset S), ρ * ∑ t ∈ X, (#{u ∈ Y | K.Adj t u} : ℝ) ≤
      ∑ t ∈ X, (#{u ∈ Y | D c t u} : ℝ) + ν * N ^ 2 := fun c X Y => by
    have a1 : ρ * ∑ t ∈ X, (#{u ∈ Y | K.Adj t u} : ℝ) ≤ ∑ t ∈ X, ∑ u ∈ Y, q c t u := by
      rw [mul_sum]; exact sum_le_sum fun t _ => q2 c t Y
    linarith [(abs_le.1 (D5 c X Y)).1]
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph S, ∀ t u, H.Adj t u ↔
      (D true t u ∨ D true u t) ∨ (D false t u ∨ D false u t) :=
    ⟨{ Adj := fun t u => (D true t u ∨ D true u t) ∨ (D false t u ∨ D false u t)
       symm := ⟨fun t u h => h.imp Or.symm Or.symm⟩
       loopless := ⟨fun t h => by
        rcases h with (h | h) | (h | h) <;> exact K.loopless.irrefl t (DK _ t t h)⟩ },
      fun _ _ => Iff.rfl⟩
  have HK : H ≤ K := fun t u h => by
    rcases (hH t u).1 h with (h | h) | (h | h)
    · exact DK _ _ _ h
    · exact (DK _ _ _ h).symm
    · exact DK _ _ _ h
    · exact (DK _ _ _ h).symm
  refine ⟨H, HK, fun t => ?_, fun Q U U' R hQ hUU hU hU' HR RK hR => ?_⟩
  · have a1 : (H.degree t : ℝ) = #{u | D true t u} + #{u | D true u t} +
        (#{u | D false t u} + #{u | D false u t}) := by
      rw [← card_neighborFinset_eq_degree]
      rw [← suma4 _ _ _ _ (fun u => D3 true true t u)
        (fun u h h' => Bool.noConfusion (D2 _ _ _ _ h h')) (fun u => D3 true false t u)
        (fun u h h' => D3 _ _ _ _ h h') (fun u h h' => Bool.noConfusion (D2 _ _ _ _ h h'))
        (fun u => D3 false false t u)]
      congr 2; ext u; simp [hH]
    have a2 : 2 * (∑ u, q true t u + ∑ u, q false t u) = h t := by
      rw [← sum_add_distrib, mul_sum, sum_congr rfl fun u _ => q1 t u, w4]
    have a3 := abs_le.1 (D4 true t).1
    have a4 := abs_le.1 (D4 true t).2
    have a5 := abs_le.1 (D4 false t).1
    have a6 := abs_le.1 (D4 false t).2
    rw [s3, a1, abs_le]
    constructor <;> linarith
  · obtain ⟨P, P1, P2, P3, P4⟩ := orden R (D true) (fun t u h => HR ((hH t u).2 (.inl (.inl h))))
      (D3 true true) Q U U' (hU.trans hU'.symm) hUU hR (s ^ 3) (fun t => by
        have a1 := abs_le.1 (D4 true t).1
        have a2 : ∑ u, q true t u ≤ ρ * N := by
          rw [hN, mul_comm, ← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun u _ => ?_
          simp only [q, ite_true]
          split_ifs
          · exact le_rfl
          · exact r0.le
        have a3 : (#{u | D true t u} : ℝ) + 1 ≤ Q := by linarith
        exact_mod_cast a3) (fun t => by
        have a1 := abs_le.1 (D4 true t).1
        have a2 := abs_le.1 (D4 true t).2
        have a3 : |(#{u | D true t u} : ℝ) - #{u | D true u t}| ≤ s ^ 3 / 2 :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith) (fun X hX => by
        refine (corte K (D false) δ ρ ν (s ^ 3) N h0 h1 r0 r1 n1 hN e1 hd
          (fun t => ?_) (D6 false) X hX).trans (sum_le_sum fun t _ => ?_)
        · have a1 := q2 false t univ
          rw [← qdeg] at a1
          linarith [(abs_le.1 (D4 false t).1).1]
        · refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
          simp only [mem_filter] at hu ⊢
          refine ⟨hu.1, HR ((hH t u).2 (.inr (.inl hu.2))), fun h => ?_, fun h => ?_⟩
          · simpa using D2 _ _ _ _ h hu.2
          · exact D3 _ _ _ _ h hu.2)
    obtain ⟨σ, o1, o2, o3⟩ := hn (Option S) (mas P U U') Q
      (hS1.trans (by rw [Fintype.card_option]; exact Nat.le_succ _)) (fun v => by
        rcases v with _ | v
        · simp [mas]
        · exact fun h => R.loopless.irrefl v (P2 v v h)) (by
        rw [Fintype.card_option]
        push_cast
        rw [← hN]
        linarith) (mas_reg P U U' Q hU hU' P4) (robusta K (D true) _ (fun t u h => P1 t u h) δ ρ τ ν
        h0 h1 r0 r1 t0 n0 n2 (hN ▸ e4) (hN ▸ hd) (by rw [← hN]; exact D6 true))
    exact cicla R P U U' Q P2 P3 σ (fun i => ⟨(o1 i).1, by convert (o1 i).2⟩) o2 o3

theorem sub_card {V : Type*} [Fintype V] (T : Finset V) (p : V → Prop) :
    #{u : T | p u} = #{u ∈ T | p u} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1; ext u
  simp [and_comm]

theorem sub_deg {V : Type*} [Fintype V] (T : Finset V) (G : SimpleGraph V) (K : SimpleGraph T)
    (hK : G.comap (Subtype.val : T → V) = K) (t : T) :
    K.degree t = #{u ∈ T | G.Adj t u} := by
  subst hK
  rw [← sub_card, ← card_neighborFinset_eq_degree]
  congr 1; ext u; simp

theorem deg_in {V : Type*} [Fintype V] (T : Finset V) (G : SimpleGraph V)
    (h : ∀ u v, G.Adj u v → u ∈ T ∧ v ∈ T) (t : V) : #{u ∈ T | G.Adj t u} = G.degree t := by
  rw [← card_neighborFinset_eq_degree]
  congr 1; ext u
  simp only [mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
  exact fun h' => (h t u h').2

theorem cola (hKO : KuhnOsthus) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Finset V),
      N₀ ≤ #T → (∀ t ∈ T, (1 / 2 + δ / 2) * (#T : ℝ) ≤ (#{u ∈ T | G.Adj t u} : ℝ)) →
      ∀ h : V → ℝ, (∀ t ∈ T, |h t - δ / 10 * #T| ≤ κ * #T) →
      ∃ H : SimpleGraph V, H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T) ∧
        (∀ t ∈ T, |(H.degree t : ℝ) - h t| ≤ (#T : ℝ) ^ (3 / 4 : ℝ)) ∧
        ∀ (Q : ℕ) (U U' : Finset V) (R : SimpleGraph V), δ / 20 * (#T : ℝ) ≤ Q →
          (Q : ℝ) ≤ δ / 10 * #T → U ⊆ T → U' ⊆ T → Disjoint U U' → #U = Q → #U' = Q →
          H ≤ R → R ≤ G → (∀ u v, R.Adj u v → u ∈ T ∧ v ∈ T) →
          (∀ t ∈ T, R.degree t + (if t ∈ U ∨ t ∈ U' then 1 else 0) = 2 * Q) →
          ∃ W : Fin Q → List V, (∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i ↔ v ∈ T) ∧
            (∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0) ∧
            (∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0) ∧
            ∀ u v, ∑ i, ed s(u, v) (W i) = if R.Adj u v then 1 else 0 := by
  obtain ⟨κ, k0, N₀, hc⟩ := cola0 hKO δ h0 h1
  refine ⟨κ, k0, N₀, fun V _ G T hT hd h hh => ?_⟩
  have hv : Function.Injective (Subtype.val : T → V) := Subtype.val_injective
  obtain ⟨H, H1, H2, H3⟩ := hc T (G.comap Subtype.val) (by simpa using hT)
    (fun t => by rw [sub_deg T G _ rfl, Fintype.card_coe]; exact hd t t.2) (fun t => h t)
    (fun t => by rw [Fintype.card_coe]; exact hh t t.2)
  obtain ⟨H', hH'⟩ : ∃ H' : SimpleGraph V, ∀ u v, H'.Adj u v ↔
      ∃ (hu : u ∈ T) (hv : v ∈ T), H.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    ⟨{ Adj := fun u v => ∃ (hu : u ∈ T) (hv : v ∈ T), H.Adj ⟨u, hu⟩ ⟨v, hv⟩
       symm := ⟨fun _ _ ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
       loopless := ⟨fun _ ⟨_, _, c⟩ => c.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have H4 : ∀ u v, H'.Adj u v → u ∈ T ∧ v ∈ T := fun u v h => by
    obtain ⟨a, b, -⟩ := (hH' u v).1 h
    exact ⟨a, b⟩
  have H5 : H'.comap (Subtype.val : T → V) = H := by
    ext u v
    simp [hH']
  refine ⟨H', fun u v h => ?_, H4, fun t ht => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := (hH' u v).1 h
    exact H1 c
  · have := H2 ⟨t, ht⟩
    rw [Fintype.card_coe] at this
    rwa [← deg_in T H' H4, ← sub_deg T H' H H5 ⟨t, ht⟩]
  · intro Q U U' R hQ _ hU hU' hUU cU cU' HR RG hR hdR
    have sub : ∀ X ⊆ T, #({t | t.1 ∈ X} : Finset T) = #X := fun X hX => by
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext u
      simpa using fun h => hX h
    obtain ⟨W, w1, w2, w3, w4⟩ := H3 Q {t | t.1 ∈ U} {t | t.1 ∈ U'} (R.comap Subtype.val)
      (by rw [Fintype.card_coe]; exact hQ) (by
        rw [Finset.disjoint_left]; intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht ⊢
        exact Finset.disjoint_left.1 hUU ht) ((sub U hU).trans cU) ((sub U' hU').trans cU')
      (H5 ▸ fun u v h => HR h) (fun u v h => RG h) (fun t => by
        rw [sub_deg T R _ rfl, deg_in T R hR, ← hdR t t.2]
        simp only [mem_filter, mem_univ, true_and])
    have ends : ∀ (f : Fin Q → Option T) (X : Finset V), X ⊆ T →
        (∀ v, ∑ i, (if f i = some v then 1 else 0) =
          if v ∈ ({t | t.1 ∈ X} : Finset T) then 1 else 0) →
        ∀ v, ∑ i, (if (f i).map Subtype.val = some v then 1 else 0) = if v ∈ X then 1 else 0 := by
      intro f X hX h v
      by_cases hv' : v ∈ T
      · have h3 := h ⟨v, hv'⟩
        simp only [mem_filter, mem_univ, true_and] at h3
        rw [← h3]
        refine sum_congr rfl fun i _ => ?_
        have : (f i).map Subtype.val = some v ↔ f i = some ⟨v, hv'⟩ := by
          rw [← (Option.map_injective hv).eq_iff]; rfl
        simp only [this]
      · rw [ite_eq_right fun h' => hv' (hX h')]
        refine sum_eq_zero fun i _ => ite_eq_right fun h' => ?_
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h'
        exact hv' x.2
    have wT : ∀ i v, v ∈ (W i).map Subtype.val ↔ v ∈ T := fun i v => by
      rw [List.mem_map]
      exact ⟨fun ⟨x, _, h⟩ => h ▸ x.2, fun h => ⟨⟨v, h⟩, (w1 i).2 _, rfl⟩⟩
    refine ⟨fun i => (W i).map Subtype.val, fun i => ⟨(w1 i).1.map hv, wT i⟩, ?_, ?_, ?_⟩
    · simp only [List.head?_map]
      exact fun v => by convert ends _ U hU (fun v => by convert w2 v) v
    · simp only [List.getLast?_map]
      exact fun v => by convert ends _ U' hU' (fun v => by convert w3 v) v
    · intro u v
      by_cases huv : u ∈ T ∧ v ∈ T
      · have h3 := w4 ⟨u, huv.1⟩ ⟨v, huv.2⟩
        simp only [comap_adj] at h3
        rw [← h3]
        exact sum_congr rfl fun i _ => ed_map Subtype.val hv s(⟨u, huv.1⟩, ⟨v, huv.2⟩) (W i)
      · rw [ite_eq_right fun h' => huv (hR u v h')]
        refine sum_eq_zero fun i _ => ?_
        by_contra h'
        have := ed_ne_zero h'
        exact huv ⟨(wT i u).1 this.1, (wT i v).1 this.2⟩

end

section

def inn (K a : ℕ) : Prop := 2 ≤ a ∧ a + 1 ≤ K

def st (b : Bool) (x y : ℕ) : Prop := if b then y = x + 1 else x = y + 1

def fit (K : ℕ) (b : Bool) (x y : ℕ) : Prop := inn K x ∧ inn K y ∧ st b x y

def casi (K : ℕ) (b : Bool) (x : ℕ) : Prop := ∃ y, fit K b x y

def spe (K a : ℕ) : Prop := a = 1 ∨ a = 2 ∨ a + 1 = K ∨ a = K

def mal (K a b : ℕ) : Prop := (a = 0 ∧ (b = 0 ∨ spe K b)) ∨ (b = 0 ∧ spe K a)

def alw (K : ℕ) (b : Bool) (x : ℕ) : Prop := if b then 1 ≤ x ∧ 2 * x ≤ K else K < 2 * x

noncomputable def avv {V Γ : Type} [Fintype Γ] (K : ℕ) (φ : V → Γ → ℕ) (u v : V) : ℕ :=
  #{g | ∃ b, fit K b (φ u g) (φ v g)}

noncomputable def fr {V Γ : Type} [Fintype Γ] (K : ℕ) (φ : V → Γ → ℕ) (v : V) (g : Γ) (b : Bool)
    (W : Finset V) : ℝ := ∑ u ∈ W with fit K b (φ v g) (φ u g), 1 / (avv K φ v u : ℝ)

structure Par (δ : ℝ) (n N M K q Q m J : ℕ) (ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ) : Prop where
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 10
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ δ / 100
  ζ0 : 0 < ζ
  ζ1 : 1000 * ζ ≤ δ
  υ0 : 0 < υ
  υ1 : 10 * υ ≤ ζ
  υK : υ * N * K = 8 * n
  Kev : Even K
  K1 : 10 ^ 4 ≤ K
  Kζ : 100 ≤ ζ * K
  MK : 10 ^ 5 * Real.log n * K ≤ M
  nN : 10 ^ 5 * N ≤ n
  Lg : 100 ≤ Real.log n
  nK : 10 ^ 6 * Real.log n * K ≤ n
  NK : 10 ^ 6 * Real.log n * K ^ 2 ≤ N
  ζN : 10 ^ 7 * Real.log n ≤ δ ^ 2 * ζ * N
  ζM : 10 ^ 6 * Real.log n ≤ ζ * M
  d0p : 0 < d0
  d0a : 40 * Real.log n * (ζ * M) ≤ d0 ^ 2
  d0b : 100 * d0 ≤ ζ * M
  d1p : 0 < d1
  d1a : 400 * Real.log n * n ≤ M * d1 ^ 2
  d1b : M * d1 ≤ n
  d1c : 100 * (n : ℝ) ≤ M * K * d1
  d2a : d1 + 20 * (N * (ζ + 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K) +
    (N : ℝ) ^ (3 / 4 : ℝ)) / M ≤ d2
  d3a : 3 * (υ * N / K + 40 * Real.log n) ≤ d3
  d4a : 3 * (2 * n / K ^ 2 + 40 * Real.log n) ≤ d4
  qQ : Q + M * q = n / 2
  qa : 10 * n ≤ 21 * (M * q)
  qb : 400 * (q : ℝ) ≤ δ * ζ * N
  Da : D = 2 * Q + 2 * ζ * (M * q) + E
  Db : |D - δ / 10 * N| ≤ ρ * N
  Ea : 10 ^ 4 * (M : ℝ) ≤ E
  er : 2 * d1 + 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) + d2 ≤
    E / (100 * M)
  er' : 4 * υ * (M * q) + 4 * q * d0 + 10 ≤ E / 100
  Ξa : 2 * d1 + 6 + q * K * d3 / n ≤ Ξ
  Ξb : 100 * M * Ξ ≤ N
  ma : 22 * (n / K) * q + N * J ≤ m * (q : ℝ)
  mb : 40 * (m : ℝ) ≤ δ * ζ * N
  Ja : 2 * E ≤ M * J
  Jb : 10 * (M * J) ≤ 21 * E
  h1 : 200 * (M * J) * Real.log n ≤ ρ * N
  h2 : 100 * q * Real.log n ≤ ζ * N
  P0 : M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 / (K - 2))) ≤ ρ

noncomputable def qst (M K : ℕ) (ζ υ ρ : ℝ) : ℝ :=
  (1 - ρ) * Real.exp (-(M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 * (1 - ζ - 2 * υ) / (K - 2)))))

structure Niv {V Γ : Type} [Fintype V] [Fintype Γ] (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ)
    (δ : ℝ) (M K q : ℕ) (ζ υ ρ D d0 d1 d2 d3 d4 : ℝ) (φ : V → Γ → ℕ) : Prop where
  leK : ∀ v g, φ v g ≤ K
  inS : ∀ s ∉ T, ∀ g, inn K (φ s g)
  avl : ∀ u v, u ≠ v → 3 * (M : ℝ) ≤ 2 * K * avv K φ u v
  avu : ∀ u v, u ≠ v → 2 * K * (avv K φ u v : ℝ) ≤ 5 * M
  cer : ∀ t ∈ T, |(#{g | φ t g = 0} : ℝ) - ζ * M| ≤ d0
  bor : ∀ t ∈ T, |(#{g | φ t g = 1 ∨ φ t g = K} : ℝ) - 2 * υ * M| ≤ d0
  dos : ∀ v, K * (#{g | φ v g = 2 ∨ φ v g + 1 = K} : ℝ) ≤ 5 * M
  niv : ∀ g l, inn K l → 5 * K * (#{v | φ v g = l} : ℝ) ≤ 6 * Fintype.card V
  ext : ∀ g l, l = 1 ∨ l = K → 5 * (#{t ∈ T | φ t g = l} : ℝ) ≤ 6 * υ * #T
  zer : ∀ g, |(#{t ∈ T | φ t g = 0} : ℝ) - ζ * #T| ≤ δ / 100 * (ζ * #T)
  frS : ∀ s ∉ T, ∀ g b, casi K b (φ s g) →
    |fr K φ s g b {v | G.Adj s v} - G.degree s / (2 * M)| ≤ d1
  frT : ∀ t ∈ T, ∀ g b, casi K b (φ t g) →
    |fr K φ t g b {s | s ∉ T ∧ G.Adj t s} + (1 - ρ) * fr K φ t g b {u | u ∈ T ∧ G.Adj t u ∧
      ¬ H.Adj t u ∧ ∀ g', ¬ mal K (φ t g') (φ u g')} -
      (G.degree t - D) / (2 * #{g' | inn K (φ t g')})| ≤ d2
  can : ∀ s ∉ T, ∀ g l, l = 1 ∨ l = K →
    9 * υ * (#T : ℝ) ≤ 20 * #{t ∈ T | G.Adj s t ∧ φ t g = l}
  par : ∀ s ∉ T, ∀ g g' b b', g ≠ g' → casi K b (φ s g) → casi K b' (φ s g') →
    (#T : ℝ) ≤ 3 * K ^ 2 * #{t ∈ T | G.Adj s t ∧ fit K b (φ s g) (φ t g) ∧
      fit K b' (φ s g') (φ t g')}
  juT : ∀ g g' l l', g ≠ g' → inn K l → l' = 1 ∨ l' = K →
    (#{t ∈ T | φ t g = l ∧ φ t g' = l'} : ℝ) ≤ d3
  juS : ∀ g g' l l', g ≠ g' → inn K l → l' = 2 ∨ l' + 1 = K →
    (#{s | s ∉ T ∧ φ s g = l ∧ φ s g' = l'} : ℝ) ≤ d4
  tok : ∀ g b, |∑ v with alw K b (φ v g), (a v : ℝ) / #{g' | φ v g' ≠ 0} - q| ≤ q / 100
  tok' : ∀ g g' b b', g ≠ g' →
    (Fintype.card V : ℝ) ≤ 10 * ∑ v with alw K b (φ v g) ∧ alw K b' (φ v g'), (a v : ℝ)
  res : ∀ t ∈ T, ∀ g, (1 / 2 + δ / 8) * (ζ * #T) ≤ #{z ∈ T | G.Adj t z ∧ ¬ H.Adj t z ∧
    φ z g = 0 ∧ ∀ g', g' ≠ g → ¬ mal K (φ t g') (φ z g')}

end

section

section Azar
variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J]

theorem prodE (p : I → A → ℝ) (F : I → A → ℝ) :
    ∑ ω : I → A, (∏ i, p i (ω i)) * ∏ i, F i (ω i) = ∏ i, ∑ a, p i a * F i a := by
  have h := prod_univ_sum (fun _ : I => (univ : Finset A)) fun i a => p i a * F i a
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

theorem pr_ex (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (E : J → (I → A) → Prop) (δ : ℝ)
    (h : ∀ j, pr p (E j) ≤ δ) : pr p (fun ω => ∃ j, E j ω) ≤ Fintype.card J * δ := by
  have h1 : pr p (fun ω => ∃ j, E j ω) ≤ ∑ j, pr p (E j) := by
    simp only [pr]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => h0 i _)
    split_ifs with h2
    · obtain ⟨j, hj⟩ := h2
      have := single_le_sum (f := fun j => if E j ω then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> simp) (mem_univ j)
      simpa [hj] using this
    · exact sum_nonneg fun j _ => by split_ifs <;> simp
  exact h1.trans ((sum_le_sum fun j _ => h j).trans_eq (by simp))

theorem chernoff_ind (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (W : Finset I) (X : I → A → ℝ) (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) (V D : ℝ)
    (hV : 0 < V) (hm : ∑ i ∈ W, ∑ a, p i a * X i a ≤ V) (hD : 0 ≤ D) (hDV : D ≤ 2 * V) :
    pr p (fun ω => D ≤ |∑ i ∈ W, X i (ω i) - ∑ i ∈ W, ∑ a, p i a * X i a|) ≤
      2 * Real.exp (-(D ^ 2 / (4 * V))) := by
  have e1 : ∀ ω : I → A, ∑ i, (if i ∈ W then X i (ω i) else 0) = ∑ i ∈ W, X i (ω i) := fun ω => by
    rw [← sum_filter]; simp
  have e2 : ∑ i, ∑ a, p i a * (if i ∈ W then X i a else 0) = ∑ i ∈ W, ∑ a, p i a * X i a := by
    have : ∀ i, ∑ a, p i a * (if i ∈ W then X i a else 0) =
        if i ∈ W then ∑ a, p i a * X i a else 0 := fun i => by split_ifs <;> simp
    simp only [this]
    rw [← sum_filter]; simp
  have := chernoff p h0 h1 (fun i a => if i ∈ W then X i a else 0)
    (fun i a => by split_ifs <;> simp [x0]) (fun i a => by split_ifs <;> simp [x1]) V D hV
    (by rw [e2]; exact hm) hD hDV
  simpa only [e1, e2] using this

end Azar

section Filas
variable {V Γ A : Type*} [Fintype V] [Fintype Γ] [Fintype A]

noncomputable def fil (w : V → A → ℝ) (v : V) (r : Γ → A) : ℝ := ∏ g, w v (r g)

theorem fil0 (w : V → A → ℝ) (h0 : ∀ v a, 0 ≤ w v a) (v : V) (r : Γ → A) : 0 ≤ fil w v r :=
  prod_nonneg fun _ _ => h0 _ _

theorem fil1 (w : V → A → ℝ) (h1 : ∀ v, ∑ a, w v a = 1) (v : V) :
    ∑ r : Γ → A, fil w v r = 1 := total (fun _ : Γ => w v) fun _ => h1 v

theorem fila (w : V → A → ℝ) (h1 : ∀ v, ∑ a, w v a = 1) (v : V) (Q : (Γ → A) → Prop) :
    pr (fil w) (fun ω => Q (ω v)) = pr (fun _ : Γ => w v) Q := by
  have := coord (fil w) (fun u => fil1 (Γ := Γ) w h1 u) v fun r => if Q r then 1 else 0
  exact this

theorem par_le (w : V → A → ℝ) (h0 : ∀ v a, 0 ≤ w v a) (h1 : ∀ v, ∑ a, w v a = 1) {u v : V}
    (huv : u ≠ v) (Q : (Γ → A) → (Γ → A) → Prop) (δ : ℝ)
    (h : ∀ r, pr (fun _ : Γ => w u) (Q r) ≤ δ) :
    pr (fil w) (fun ω => Q (ω v) (ω u)) ≤ δ := by
  refine cond_le (fil w) (fil0 w h0) (fil1 w h1) v _ δ fun r => ?_
  have c0 := cnd0 (fil (Γ := Γ) w) (fil0 w h0) v r
  have c1 := cnd1 (fil (Γ := Γ) w) (fil1 w h1) v r
  refine le_trans (pr_mono (p := cnd (fil w) v r) c0 (F := fun ω => Q r (ω u))
    fun ω _ hω => ?_) ?_
  · have := hω.2; rw [hω.1] at this; exact this
  · have := coord (cnd (fil w) v r) c1 u fun a => if Q r a then 1 else 0
    rw [cnd_ne _ _ _ huv] at this
    exact this.trans_le (h r)

theorem suma (w : V → A → ℝ) (h0 : ∀ v a, 0 ≤ w v a) (h1 : ∀ v, ∑ a, w v a = 1) (v : V)
    (good : (Γ → A) → Prop) (W : Finset V) (hW : v ∉ W) (f : (Γ → A) → V → (Γ → A) → ℝ)
    (f0 : ∀ r u a, 0 ≤ f r u a) (f1 : ∀ r u a, f r u a ≤ 1) (B D : ℝ) (hB : 0 < B)
    (hm : ∀ r, good r → ∑ u ∈ W, ∑ a, fil w u a * f r u a ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B) :
    pr (fil w) (fun ω => good (ω v) ∧
      D ≤ |∑ u ∈ W, f (ω v) u (ω u) - ∑ u ∈ W, ∑ a, fil w u a * f (ω v) u a|) ≤
      2 * Real.exp (-(D ^ 2 / (4 * B))) := by
  refine cond_le (fil w) (fil0 w h0) (fil1 w h1) v _ _ fun r => ?_
  have c0 := cnd0 (fil (Γ := Γ) w) (fil0 w h0) v r
  have c1 := cnd1 (fil (Γ := Γ) w) (fil1 w h1) v r
  by_cases hr : good r
  · have e : ∑ u ∈ W, ∑ a, cnd (fil w) v r u a * f r u a = ∑ u ∈ W, ∑ a, fil w u a * f r u a :=
      sum_congr rfl fun u hu => by
        rw [cnd_ne (fil w) v r (fun h => hW (h ▸ hu))]
    refine le_trans (pr_mono (p := cnd (fil w) v r) c0 fun ω _ hω => ?_)
      (chernoff_ind (cnd (fil w) v r) c0 c1 W (f r) (f0 r) (f1 r) B D hB
        (by rw [e]; exact hm r hr) hD hDB)
    have := hω.2.2; rw [hω.1] at this; rw [e]; exact this
  · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
    refine sum_eq_zero fun ω _ => ?_
    rw [ite_eq_right (by rintro ⟨h1, h2, -⟩; exact hr (h1 ▸ h2)), mul_zero]

end Filas

section Media
variable {Γ A : Type*} [Fintype Γ] [Fintype A]

theorem int_pow_one_sub (k : ℕ) : ∫ t in (0 : ℝ)..1, (1 - t) ^ k = 1 / (k + 1) := by
  have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) (1 : ℝ) (a := 0) (b := 1)
  rw [this]; simp

theorem media_int (w : A → ℝ) (c X : Γ → A → Prop) (hX : ∀ i x, X i x → c i x) (g : Γ)
    (Y : A → Prop) (hY : ∀ x, Y x → X g x) :
    ∑ r : Γ → A, (∏ i, w (r i)) * (if Y (r g) ∧ ∀ i, c i (r i) then
      1 / (#{i | X i (r i)} : ℝ) else 0) =
    (∑ x with Y x, w x) * ∫ t in (0 : ℝ)..1, ∏ i ∈ univ.erase g,
      ((∑ x with c i x, w x) - (∑ x with X i x, w x) * t) := by
  have h1 : ∀ r : Γ → A, (∏ i, w (r i)) * (if Y (r g) ∧ ∀ i, c i (r i) then
      1 / (#{i | X i (r i)} : ℝ) else 0) = ∫ t in (0 : ℝ)..1, (∏ i, w (r i)) *
        ∏ i, if i = g then (if Y (r i) then 1 else 0) else
          ((if c i (r i) then 1 else 0) - (if X i (r i) then 1 else 0) * t) := fun r => by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    by_cases h2 : Y (r g) ∧ ∀ i, c i (r i)
    · have h3 : #{i | X i (r i)} = #{i ∈ univ.erase g | X i (r i)} + 1 := by
        rw [← card_erase_add_one (a := g) (by simpa using hY _ h2.1), filter_erase]
      have h4 : ∀ t : ℝ, (∏ i, if i = g then (if Y (r i) then (1 : ℝ) else 0) else
          ((if c i (r i) then 1 else 0) - (if X i (r i) then 1 else 0) * t)) =
          (1 - t) ^ #{i ∈ univ.erase g | X i (r i)} := fun t => by
        rw [← mul_prod_erase univ _ (mem_univ g)]
        simp only [ite_true, h2.1, one_mul]
        rw [prod_congr rfl fun i (hi : i ∈ univ.erase g) => (?_ : _ =
          if X i (r i) then (1 - t) else 1), prod_ite]
        · simp
        · rw [ite_eq_right (ne_of_mem_erase hi), ite_eq_left (h2.2 i)]
          split_ifs <;> simp
      rw [ite_eq_left h2]
      simp only [h4]
      rw [int_pow_one_sub, h3]; push_cast; rfl
    · rw [ite_eq_right h2]
      have h4 : ∀ t : ℝ, (∏ i, if i = g then (if Y (r i) then (1 : ℝ) else 0) else
          ((if c i (r i) then 1 else 0) - (if X i (r i) then 1 else 0) * t)) = 0 := fun t => by
        rcases not_and_or.1 h2 with h3 | h3
        · exact prod_eq_zero (mem_univ g) (by simp [h3])
        · push Not at h3
          obtain ⟨i, hi⟩ := h3
          refine prod_eq_zero (mem_univ i) ?_
          have h5 : ¬ X i (r i) := fun h => hi (hX _ _ h)
          split_ifs with h6 h7
          · subst h6; exact absurd (hY _ h7) h5
          · rfl
          · simp
      simp only [h4]; simp
  rw [sum_congr rfl fun r _ => h1 r, ← intervalIntegral.integral_finsetSum]
  swap
  · intro r _
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    by_cases h : i = g
    · simp only [h, ite_true]; exact continuous_const
    · simp only [h, ite_false]; fun_prop
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [prodE (fun _ : Γ => w) fun i x => if i = g then (if Y x then (1 : ℝ) else 0) else
    ((if c i x then 1 else 0) - (if X i x then 1 else 0) * t),
    ← mul_prod_erase univ _ (mem_univ g)]
  congr 1
  · simp only [ite_true, mul_ite, mul_one, mul_zero]; rw [← sum_filter]
  · refine prod_congr rfl fun i hi => ?_
    simp only [ite_eq_right (ne_of_mem_erase hi), mul_sub, ← mul_assoc, sum_sub_distrib]
    rw [← sum_mul]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_filter]

theorem int_exp (μ : ℝ) (hμ : 0 < μ) :
    ∫ t in (0 : ℝ)..1, Real.exp (-(μ * t)) = (1 - Real.exp (-μ)) / μ := by
  have h : ∀ t : ℝ, Real.exp (-(μ * t)) = Real.exp (-μ * t) := fun t => by congr 1; ring
  simp only [h]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by linarith : -μ ≠ 0),
    integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp; ring

theorem int_prod (S : Finset Γ) (R F : Γ → ℝ) (e : ℝ) (he : e ≤ 1 / 4) (hR : ∀ i, 0 < R i)
    (hF : ∀ i, 0 ≤ F i) (hFR : ∀ i, F i ≤ e * R i) (μ : ℝ) (hμ : 0 < μ)
    (hs : ∑ i ∈ S, F i / R i = μ) :
    (∏ i ∈ S, R i) * ((1 - Real.exp (-μ)) / (μ * (1 + 2 * e))) ≤
      ∫ t in (0 : ℝ)..1, ∏ i ∈ S, (R i - F i * t) ∧
    ∫ t in (0 : ℝ)..1, ∏ i ∈ S, (R i - F i * t) ≤ (∏ i ∈ S, R i) * (1 / μ) := by
  have hP : 0 ≤ ∏ i ∈ S, R i := prod_nonneg fun i _ => (hR i).le
  have q0 : ∀ i, 0 ≤ F i / R i := fun i => div_nonneg (hF i) (hR i).le
  have q1 : ∀ i, F i / R i ≤ e := fun i => (div_le_iff₀ (hR i)).2 (hFR i)
  have h1 : ∀ t : ℝ, ∏ i ∈ S, (R i - F i * t) = (∏ i ∈ S, R i) * ∏ i ∈ S, (1 - F i / R i * t) :=
    fun t => by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := (hR i).ne'
      field_simp
  have c1 : Continuous fun t : ℝ => ∏ i ∈ S, (1 - F i / R i * t) :=
    continuous_finsetProd _ fun i _ => by fun_prop
  simp only [h1]
  rw [intervalIntegral.integral_const_mul]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hP
    have e0 : 0 ≤ e := by
      by_contra! h
      have : S.Nonempty := by
        rw [nonempty_iff_ne_empty]; rintro rfl; simp at hs; linarith
      obtain ⟨i, -⟩ := this
      linarith [q0 i, q1 i]
    have h2 : (1 - Real.exp (-μ)) / (μ * (1 + 2 * e)) ≤
        ∫ t in (0 : ℝ)..1, Real.exp (-(μ * (1 + 2 * e) * t)) := by
      rw [int_exp _ (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : Real.exp (-(μ * (1 + 2 * e))) ≤ Real.exp (-μ) :=
        Real.exp_le_exp.2 (by nlinarith [mul_nonneg hμ.le e0])
      linarith
    refine h2.trans (intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (c1.intervalIntegrable _ _) fun t ht => ?_)
    have h3 : Real.exp (-(μ * (1 + 2 * e) * t)) = ∏ i ∈ S, Real.exp (-(F i / R i * (1 + 2 * e) * t)) := by
      rw [← Real.exp_sum]; congr 1
      rw [← hs, sum_mul, sum_mul, sum_neg_distrib]
    rw [h3]
    refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    obtain ⟨y, hy⟩ : ∃ y, y = F i / R i * t := ⟨_, rfl⟩
    have y0 : 0 ≤ y := hy ▸ mul_nonneg (q0 i) ht.1
    have y1 : y ≤ e := by
      rw [hy]; calc _ ≤ F i / R i * 1 := mul_le_mul_of_nonneg_left ht.2 (q0 i)
        _ ≤ e := by rw [mul_one]; exact q1 i
    have h4 : F i / R i * (1 + 2 * e) * t = y * (1 + 2 * e) := by rw [hy]; ring
    rw [h4, ← hy]
    have h5 : 0 < 1 - y := by linarith
    have h6 : 1 / (1 - y) ≤ Real.exp (y * (1 + 2 * e)) := by
      have h7 : 1 / (1 - y) ≤ y * (1 + 2 * y) + 1 := by
        rw [div_le_iff₀ h5]
        nlinarith [mul_nonneg y0 y0, mul_nonneg (mul_nonneg y0 y0) y0]
      have h8 : y * (1 + 2 * y) ≤ y * (1 + 2 * e) := mul_le_mul_of_nonneg_left (by linarith) y0
      linarith [Real.add_one_le_exp (y * (1 + 2 * e))]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h5, inv_eq_one_div]
    exact h6
  · refine mul_le_mul_of_nonneg_left ?_ hP
    have h2 : ∫ t in (0 : ℝ)..1, Real.exp (-(μ * t)) ≤ 1 / μ := by
      rw [int_exp _ hμ]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-μ)]) hμ.le
    refine le_trans (intervalIntegral.integral_mono_on zero_le_one (c1.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) h2
    have h3 : Real.exp (-(μ * t)) = ∏ i ∈ S, Real.exp (-(F i / R i * t)) := by
      rw [← Real.exp_sum]; congr 1
      rw [← hs, sum_mul, sum_neg_distrib]
    rw [h3]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have : F i / R i * t ≤ e * 1 := mul_le_mul (q1 i) ht.2 ht.1 ((q0 i).trans (q1 i))
      linarith
    · linarith [Real.add_one_le_exp (-(F i / R i * t))]

end Media

end

section

noncomputable def wS (K : ℕ) (x : Fin (K + 1)) : ℝ := if inn K x then 1 / ((K : ℝ) - 2) else 0

noncomputable def wT (K : ℕ) (ζ υ : ℝ) (x : Fin (K + 1)) : ℝ :=
  if x.1 = 0 then ζ else if x.1 = 1 ∨ x.1 = K then υ else (1 - ζ - 2 * υ) / ((K : ℝ) - 2)

theorem casi_iff (K x : ℕ) (b : Bool) :
    casi K b x ↔ if b then 2 ≤ x ∧ x + 2 ≤ K else 3 ≤ x ∧ x + 1 ≤ K := by
  cases b
  · simp only [casi, fit, inn, st, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨y, h1, h2, h3⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega⟩
  · simp only [casi, fit, inn, st, ite_true]
    constructor
    · rintro ⟨y, h1, h2, h3⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x + 1, by omega⟩

theorem uno {K l : ℕ} (hl : l ≤ K) (f : Fin (K + 1) → ℝ) :
    ∑ x : Fin (K + 1) with x.1 = l, f x = f ⟨l, by omega⟩ := by
  rw [sum_filter, sum_eq_single ⟨l, by omega⟩]
  · simp
  · intro x _ hx; exact ite_eq_right fun h => hx (Fin.ext h)
  · simp

theorem card_inn {K : ℕ} (P : ℕ → Prop) : #{x : Fin (K + 1) | P x.1} = #{x ∈ range (K + 1) | P x} := by
  rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range fun x => if P x then 1 else 0]

theorem card_Ico' {K a b : ℕ} (hb : b ≤ K + 1) (P : ℕ → Prop) (hP : ∀ x ≤ K, P x ↔ a ≤ x ∧ x < b) :
    #{x : Fin (K + 1) | P x.1} = b - a := by
  rw [card_inn, ← Nat.card_Ico]
  congr 1
  ext x
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact (hP x (by omega)).1 h2
  · intro h; exact ⟨by omega, (hP x (by omega)).2 h⟩

theorem wS0 {K : ℕ} (hK : 3 ≤ K) (x : Fin (K + 1)) : 0 ≤ wS K x := by
  have : (3 : ℝ) ≤ K := by exact_mod_cast hK
  unfold wS; split_ifs
  · exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl

theorem wS1 {K : ℕ} (hK : 3 ≤ K) : ∑ x, wS K x = 1 := by
  have h : (3 : ℝ) ≤ K := by exact_mod_cast hK
  unfold wS
  rw [← sum_filter, sum_const, card_Ico' (a := 2) (b := K) (by omega) (inn K)
    (by intro x _; unfold inn; omega), nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  field_simp [show (K : ℝ) - 2 ≠ 0 by linarith]

variable {K : ℕ} {ζ υ : ℝ}

theorem wT0 (hK : 3 ≤ K) (h1 : 0 ≤ ζ) (h2 : 0 ≤ υ) (h3 : ζ + 2 * υ ≤ 1) (x : Fin (K + 1)) :
    0 ≤ wT K ζ υ x := by
  have : (3 : ℝ) ≤ K := by exact_mod_cast hK
  unfold wT; split_ifs
  · exact h1
  · exact h2
  · exact div_nonneg (by linarith) (by linarith)

theorem wT_inn {x : Fin (K + 1)} (h : inn K x) : wT K ζ υ x = (1 - ζ - 2 * υ) / ((K : ℝ) - 2) := by
  unfold inn at h; unfold wT
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem wT_split (hK : 3 ≤ K) (f : Fin (K + 1) → ℝ) :
    ∑ x, f x = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨K, by omega⟩ + ∑ x with inn K x.1, f x := by
  have h1 : ∀ x : Fin (K + 1), f x = (if x.1 = 0 then f x else 0) + (if x.1 = 1 then f x else 0) +
      (if x.1 = K then f x else 0) + if inn K x.1 then f x else 0 := fun x => by
    have := x.2
    unfold inn
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl fun x _ => h1 x]
  simp only [sum_add_distrib]
  rw [← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter, uno (by omega), uno (by omega),
    uno le_rfl]

theorem wT1 (hK : 3 ≤ K) : ∑ x, wT K ζ υ x = 1 := by
  have h : (3 : ℝ) ≤ K := by exact_mod_cast hK
  rw [wT_split hK, sum_congr rfl fun x hx => wT_inn (mem_filter.1 hx).2, sum_const,
    card_Ico' (a := 2) (b := K) (by omega) (inn K) (by intro x _; unfold inn; omega),
    nsmul_eq_mul, Nat.cast_sub (by omega)]
  have h1 : (K : ℕ) ≠ 0 := by omega
  have h2 : (K : ℕ) ≠ 1 := by omega
  simp only [wT, h1, h2, ite_true, ite_false, one_ne_zero, or_true, true_or]
  push_cast
  field_simp [show (K : ℝ) - 2 ≠ 0 by linarith]
  ring

noncomputable def cs (K x : ℕ) : ℕ := #{b | casi K b x}

theorem cs_le (K x : ℕ) : cs K x ≤ 2 := (card_le_univ _).trans (by simp)

theorem cs_eq (hK : 5 ≤ K) (x : ℕ) : cs K x + (if x = 2 ∨ x + 1 = K then 1 else 0) =
    2 * if inn K x then 1 else 0 := by
  have h : cs K x = (if casi K true x then 1 else 0) + if casi K false x then 1 else 0 := by
    rw [cs, card_filter, Fintype.sum_bool]
  have h1 : casi K true x ↔ 2 ≤ x ∧ x + 2 ≤ K := by simpa using casi_iff K x true
  have h2 : casi K false x ↔ 3 ≤ x ∧ x + 1 ≤ K := by simpa using casi_iff K x false
  rw [h]
  unfold inn
  by_cases c1 : casi K true x <;> by_cases c2 : casi K false x <;>
    simp only [c1, c2, ite_true, ite_false] <;> rw [h1] at c1 <;> rw [h2] at c2 <;>
    split_ifs <;> omega

theorem suma_fit (w : Fin (K + 1) → ℝ) (π : ℝ) (hw : ∀ x : Fin (K + 1), inn K x → w x = π) (b : Bool)
    (y : ℕ) : ∑ x : Fin (K + 1) with fit K b y x.1, w x = if casi K b y then π else 0 := by
  split_ifs with h
  · obtain ⟨z, hz⟩ := h
    have hz' := hz.2.1
    unfold inn at hz'
    have e : (univ.filter fun x : Fin (K + 1) => fit K b y x.1) = univ.filter fun x => x.1 = z := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        have h1 := hx.2.2; have h2 := hz.2.2
        cases b <;> simp [st] at h1 h2 <;> omega
      · rintro rfl; exact hz
    rw [e, uno (by omega), hw _ hz.2.1]
  · refine sum_eq_zero fun x hx => absurd ⟨x.1, (mem_filter.1 hx).2⟩ h

def vec (K y x : ℕ) : Prop := ∃ b, fit K b y x

theorem suma_cs (w : Fin (K + 1) → ℝ) (π : ℝ) (hw : ∀ x : Fin (K + 1), inn K x → w x = π) (y : ℕ) :
    ∑ x : Fin (K + 1) with vec K y x.1, w x = π * cs K y := by
  have h1 : ∀ x : Fin (K + 1), (if vec K y x.1 then w x else 0) =
      ∑ b, if fit K b y x then w x else 0 := fun x => by
    rw [Fintype.sum_bool]
    by_cases h2 : fit K true y x
    · have h3 : ¬ fit K false y x := fun h => by
        have h1 := h.2.2; have h2 := h2.2.2; simp [st] at h1 h2; omega
      rw [ite_eq_left ⟨true, h2⟩, ite_eq_left h2, ite_eq_right h3, add_zero]
    · by_cases h3 : fit K false y x
      · rw [ite_eq_left ⟨false, h3⟩, ite_eq_right h2, ite_eq_left h3, zero_add]
      · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right, add_zero]
        rintro ⟨b, hb⟩; cases b <;> contradiction
  rw [sum_filter, sum_congr rfl fun x _ => h1 x, sum_comm]
  simp only [← sum_filter]
  rw [sum_congr rfl fun b _ => suma_fit w π hw b y, ← sum_filter, sum_const, nsmul_eq_mul, cs, mul_comm]

noncomputable def Rr (K : ℕ) (ζ υ : ℝ) (y : ℕ) : ℝ :=
  if y = 0 then 1 - ζ - (2 * υ + 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2)) else
    if spe K y then 1 - ζ else 1

theorem suma_mal (hK : 5 ≤ K) (y : ℕ) :
    ∑ x : Fin (K + 1) with ¬ mal K y x.1, wT K ζ υ x = Rr K ζ υ y := by
  have h : (5 : ℝ) ≤ K := by exact_mod_cast hK
  have e1 := wT1 (ζ := ζ) (υ := υ) (show 3 ≤ K by omega)
  have e2 := sum_filter_add_sum_filter_not univ (fun x : Fin (K + 1) => ¬ mal K y x.1) (wT K ζ υ)
  simp only [not_not] at e2
  have e3 : ∑ x : Fin (K + 1) with mal K y x.1, wT K ζ υ x = 1 - Rr K ζ υ y := by
    have z0 : wT K ζ υ ⟨0, by omega⟩ = ζ := by simp [wT]
    have zi : ∀ l (h1 : 2 ≤ l) (h2 : l < K), wT K ζ υ ⟨l, by omega⟩ = (1 - ζ - 2 * υ) / ((K : ℝ) - 2) :=
      fun l h1 h2 => wT_inn (by unfold inn; exact ⟨h1, h2⟩)
    unfold Rr
    split_ifs with h1 h2
    · subst h1
      have h3 : ∀ x : Fin (K + 1), (if mal K 0 x then wT K ζ υ x else 0) =
          (if x.1 = 0 then wT K ζ υ x else 0) + (if x.1 = 1 then wT K ζ υ x else 0) +
          (if x.1 = 2 then wT K ζ υ x else 0) + (if x.1 = K - 1 then wT K ζ υ x else 0) +
          if x.1 = K then wT K ζ υ x else 0 := fun x => by
        have : mal K 0 x.1 ↔ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = K - 1 ∨ x.1 = K := by
          have hm : ∀ y : ℕ, mal K 0 y ↔ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = K - 1 ∨ y = K := fun y => by
            unfold mal spe
            constructor
            · rintro (⟨-, h | h | h | h | h⟩ | ⟨h, -⟩) <;> omega
            · rintro (h | h | h | h | h)
              · exact Or.inl ⟨rfl, Or.inl h⟩
              all_goals exact Or.inl ⟨rfl, Or.inr (by omega)⟩
          exact hm x.1
        by_cases c : mal K 0 x.1
        · rw [ite_eq_left c]; rw [this] at c
          split_ifs <;> first | omega | simp
        · rw [ite_eq_right c]; rw [this] at c
          split_ifs <;> first | omega | simp
      rw [sum_filter, sum_congr rfl fun x _ => h3 x]
      simp only [sum_add_distrib]
      simp only [← sum_filter]
      rw [uno (by omega), uno (by omega), uno (by omega), uno (by omega), uno le_rfl, z0,
        zi 2 le_rfl (by omega), zi (K - 1) (by omega) (by omega)]
      have h4 : wT K ζ υ ⟨1, by omega⟩ = υ := by simp [wT]
      have h5 : wT K ζ υ ⟨K, by omega⟩ = υ := by
        have h0 : K ≠ 0 := by omega
        simp [wT, h0]
      rw [h4, h5]; ring
    · have h3 : (univ.filter fun x : Fin (K + 1) => mal K y x.1) = univ.filter fun x => x.1 = 0 := by
        ext x; simp [mal, h1, h2]
      rw [h3, uno (by omega), z0]; ring
    · have h3 : (univ.filter fun x : Fin (K + 1) => mal K y x.1) = ∅ := by
        ext x; simp [mal, h1, h2]
      rw [h3]; simp
  linarith

end

section

noncomputable def avr {Γ : Type} [Fintype Γ] {K : ℕ} (r a : Γ → Fin (K + 1)) : ℕ := #{i | vec K (r i) (a i)}

noncomputable def ci {Γ : Type} [Fintype Γ] {K : ℕ} (r : Γ → Fin (K + 1)) : ℕ := #{i | inn K (r i)}

noncomputable def bo {Γ : Type} [Fintype Γ] {K : ℕ} (r : Γ → Fin (K + 1)) : ℕ := #{i | (r i).1 = 2 ∨ (r i).1 + 1 = K}

def bien {Γ : Type} [Fintype Γ] {K : ℕ} (M : ℕ) (r : Γ → Fin (K + 1)) : Prop :=
  97 * (M : ℝ) ≤ 100 * ci r ∧ (K : ℝ) * bo r ≤ 5 * M

variable {Γ : Type} [Fintype Γ] {M K : ℕ}

theorem ci_le (hM : Fintype.card Γ = M) (r : Γ → Fin (K + 1)) : ci r ≤ M :=
  (card_le_univ _).trans hM.le

theorem suma_ci (hK : 5 ≤ K) (r : Γ → Fin (K + 1)) : ∑ i, cs K (r i) + bo r = 2 * ci r := by
  rw [bo, ci, card_filter, card_filter, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => cs_eq hK _

theorem medE (hM : Fintype.card Γ = M) (w : Fin (K + 1) → ℝ) (π e' : ℝ) (R : Γ → ℝ) (c : Γ → Fin (K + 1) → Prop)
    (r : Γ → Fin (K + 1)) (hw : ∀ x : Fin (K + 1), inn K x → w x = π)
    (hc : ∀ i (x : Fin (K + 1)), vec K (r i) x.1 → c i x)
    (hR : ∀ i, ∑ x with c i x, w x = R i)
    (hR0 : ∀ i, 1 - e' ≤ R i) (hR1 : ∀ i, R i ≤ 1) (he0 : 0 ≤ e') (he : e' ≤ 1 / 1000)
    (hK : 10 ^ 4 ≤ K) (hKM : 10 ^ 7 * (K : ℝ) ≤ M) (hπ : 0.99 / K ≤ π) (hπ' : π ≤ 1.01 / K)
    (hx : Real.exp (-(1.9 * M / K)) ≤ 1 / K) (hr : bien M r) (g : Γ) (b : Bool)
    (hb : casi K b (r g)) :
    |∑ a : Γ → Fin (K + 1), (∏ i, w (a i)) * (if fit K b (r g) (a g) ∧ ∀ i, c i (a i) then
      1 / (avr r a : ℝ) else 0) - (∏ i, R i) / (2 * ci r)| ≤ (3 / K + e') / M := by
  have hK' : (10 : ℝ) ^ 4 ≤ K := by exact_mod_cast hK
  have K0 : (0 : ℝ) < K := by linarith
  have M0 : (0 : ℝ) < M := by nlinarith
  have π0 : 0 < π := lt_of_lt_of_le (by positivity) hπ
  have i1 : 1 / (K : ℝ) ≤ 1 / 10 ^ 4 := one_div_le_one_div_of_le (by norm_num) hK'
  have i0 : 0 < 1 / (K : ℝ) := by positivity
  have hπK : π ≤ 1.01 * (1 / K) := by rw [mul_one_div]; exact hπ'
  have hπK' : 0.99 * (1 / K) ≤ π := by rw [mul_one_div]; exact hπ
  have key := media_int w c (fun i x => vec K (r i) x) hc g (fun x => fit K b (r g) x)
    fun x h => ⟨b, h⟩
  simp only [suma_cs w π hw, suma_fit w π hw, hR, ite_eq_left hb] at key
  have key' : ∑ a : Γ → Fin (K + 1), (∏ i, w (a i)) * (if fit K b (r g) (a g) ∧
      ∀ i, c i (a i) then 1 / (avr r a : ℝ) else 0) = π * ∫ t in (0 : ℝ)..1,
        ∏ i ∈ univ.erase g, (R i - π * cs K (r i) * t) := by
    rw [← key]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : fit K b (r g) (a g) ∧ ∀ i, c i (a i)
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
  rw [key']
  have R0 : ∀ i, 0 < R i := fun i => by linarith [hR0 i]
  have cs0 : ∀ i, (0 : ℝ) ≤ cs K (r i) := fun i => Nat.cast_nonneg _
  have cs2 : ∀ i, (cs K (r i) : ℝ) ≤ 2 := fun i => by exact_mod_cast cs_le K (r i)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ i ∈ univ.erase g, (cs K (r i) : ℝ) := ⟨_, rfl⟩
  have hm1 : m + cs K (r g) + bo r = 2 * ci r := by
    rw [hm, sum_erase_add _ _ (mem_univ g)]; exact_mod_cast suma_ci (by omega) r
  obtain ⟨hr1, hr2⟩ := hr
  have cM : (ci r : ℝ) ≤ M := by exact_mod_cast ci_le hM r
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = bo r := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ci r := ⟨_, rfl⟩
  rw [← hB] at hm1 hr2
  rw [← hI] at hm1 hr1 cM ⊢
  have B0 : 0 ≤ B := hB ▸ Nat.cast_nonneg _
  have B1 : B ≤ 5 * (M * (1 / K)) := by
    rw [mul_one_div, ← mul_div_assoc, le_div_iff₀ K0]; linarith
  have B2 : (2 : ℝ) ≤ 0.001 * (M * (1 / K)) := by
    rw [mul_one_div]
    have : 10 ^ 7 ≤ (M : ℝ) / K := (le_div_iff₀ K0).2 hKM
    linarith
  have mk : (M : ℝ) * (1 / K) ≤ M / 10 ^ 4 := by
    calc _ ≤ (M : ℝ) * (1 / 10 ^ 4) := mul_le_mul_of_nonneg_left i1 M0.le
      _ = _ := by ring
  have m1 : m ≤ 2 * I := by linarith [cs0 g]
  have m2 : 2 * I - 5.001 * (M * (1 / K)) ≤ m := by linarith [cs2 g]
  have m3 : 1.93 * M ≤ m := by linarith
  have m0 : 0 < m := by linarith
  have I0 : 0 < I := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, ∑ i ∈ univ.erase g, π * cs K (r i) / R i = μ := ⟨_, rfl⟩
  have μ1 : π * m ≤ μ := by
    rw [← hμ, hm, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [le_div_iff₀ (R0 i)]
      exact mul_le_of_le_one_right (mul_nonneg π0.le (cs0 i)) (hR1 i)
  have μ2 : μ * (1 - e') ≤ π * m := by
    rw [← hμ, hm, mul_sum, sum_mul]
    exact sum_le_sum fun i _ => by
      rw [div_mul_eq_mul_div, div_le_iff₀ (R0 i)]
      exact mul_le_mul_of_nonneg_left (hR0 i) (mul_nonneg π0.le (cs0 i))
  have μ0 : 0 < μ := lt_of_lt_of_le (mul_pos π0 m0) μ1
  obtain ⟨J1, J2⟩ := int_prod (univ.erase g) R (fun i => π * cs K (r i)) (2.1 * (1 / K))
    (by linarith) R0 (fun i => mul_nonneg π0.le (cs0 i)) (fun i => by
      have h1 : π * cs K (r i) ≤ π * 2 := mul_le_mul_of_nonneg_left (cs2 i) π0.le
      have h2 : 2.1 * (1 / (K : ℝ)) * (1 - 1 / 1000) ≤ 2.1 * (1 / K) * R i :=
        mul_le_mul_of_nonneg_left (by linarith [hR0 i]) (by positivity)
      linarith) μ μ0 hμ
  obtain ⟨S, hS⟩ : ∃ S, S = ∏ i ∈ univ.erase g, R i := ⟨_, rfl⟩
  have hP : ∏ i, R i = R g * S := by rw [hS, mul_prod_erase univ _ (mem_univ g)]
  have S0 : 0 < S := hS ▸ prod_pos fun i _ => R0 i
  have S1 : S ≤ 1 := hS ▸ prod_le_one₀ (fun i _ => (R0 i).le) fun i _ => hR1 i
  rw [← hS] at J1 J2
  obtain ⟨Jt, hJ⟩ : ∃ Jt, Jt = ∫ t in (0 : ℝ)..1, ∏ i ∈ univ.erase g, (R i - π * cs K (r i) * t) :=
    ⟨_, rfl⟩
  rw [← hJ] at J1 J2 ⊢
  rw [hP]
  have ex : Real.exp (-μ) ≤ 1 / K := by
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hx
    calc (1.9 : ℝ) * M / K ≤ 0.99 * (1 / K) * (1.93 * M) := by
          rw [mul_div_assoc, ← mul_one_div (M : ℝ)]
          have : 0 < (M : ℝ) * (1 / K) := by positivity
          linarith
      _ ≤ π * m := mul_le_mul hπK' m3 (by positivity) π0.le
      _ ≤ μ := μ1
  have rg0 := hR0 g; have rg1 := hR1 g
  have I2 : 1.94 * M ≤ 2 * I := by linarith
  have fin : ∀ y : ℝ, y ≤ 5.2 * (1 / K) + e' → y * M ≤ (3 / K + e') * (2 * I) := fun y hy => by
    have h7 : 3 / (K : ℝ) = 3 * (1 / K) := by ring
    rw [h7]
    calc _ ≤ (5.2 * (1 / K) + e') * M := mul_le_mul_of_nonneg_right hy M0.le
      _ ≤ (3 * (1 / K) + e') * (1.94 * M) := by linarith [mul_pos i0 M0, mul_nonneg he0 M0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left I2 (by positivity)
  rw [abs_le]
  constructor
  · have h1 : S * (1 - 5.2 * (1 / K) - e') / (2 * I) ≤ π * Jt := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left J1 π0.le)
      rw [div_le_iff₀ (by positivity)]
      have h2 : π * (S * ((1 - Real.exp (-μ)) / (μ * (1 + 2 * (2.1 * (1 / K)))))) * (2 * I) =
          S * ((1 - Real.exp (-μ)) * (π * (2 * I)) / (μ * (1 + 2 * (2.1 * (1 / K))))) := by ring
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ S0.le
      rw [le_div_iff₀ (by positivity)]
      have h3 : μ * (1 - e') ≤ π * (2 * I) := μ2.trans (mul_le_mul_of_nonneg_left m1 π0.le)
      have h4 : (1 - 5.2 * (1 / (K : ℝ)) - e') * (1 + 2 * (2.1 * (1 / K))) ≤ (1 - 1 / K) * (1 - e') := by
        nlinarith [mul_nonneg i0.le he0, mul_nonneg i0.le i0.le]
      calc (1 - 5.2 * (1 / (K : ℝ)) - e') * (μ * (1 + 2 * (2.1 * (1 / K))))
          = μ * ((1 - 5.2 * (1 / (K : ℝ)) - e') * (1 + 2 * (2.1 * (1 / K)))) := by ring
        _ ≤ μ * ((1 - 1 / K) * (1 - e')) := mul_le_mul_of_nonneg_left h4 μ0.le
        _ = (1 - 1 / K) * (μ * (1 - e')) := by ring
        _ ≤ (1 - 1 / K) * (π * (2 * I)) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ ≤ (1 - Real.exp (-μ)) * (π * (2 * I)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : R g * S / (2 * I) - S * (1 - 5.2 * (1 / K) - e') / (2 * I) ≤ (3 / K + e') / M := by
      rw [← sub_div, div_le_div_iff₀ (by positivity) M0]
      have h6 : R g * S - S * (1 - 5.2 * (1 / K) - e') ≤ 5.2 * (1 / K) + e' := by
        calc _ = S * (R g - 1 + (5.2 * (1 / K) + e')) := by ring
          _ ≤ S * (5.2 * (1 / K) + e') := mul_le_mul_of_nonneg_left (by linarith) S0.le
          _ ≤ _ := mul_le_of_le_one_left (by positivity) S1
      exact fin _ h6
    linarith
  · have h1 : π * Jt ≤ S * (1 + 2.7 * (1 / K)) / (2 * I) := by
      refine (mul_le_mul_of_nonneg_left J2 π0.le).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have h2 : π * (S * (1 / μ)) * (2 * I) = S * (π * (2 * I) / μ) := by ring
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ S0.le
      rw [div_le_iff₀ μ0]
      have h3 : 2 * I ≤ (1 + 2.7 * (1 / K)) * m := by
        have := mul_le_mul_of_nonneg_left m3 i0.le
        linarith
      calc π * (2 * I) ≤ π * ((1 + 2.7 * (1 / K)) * m) := mul_le_mul_of_nonneg_left h3 π0.le
        _ = (1 + 2.7 * (1 / K)) * (π * m) := by ring
        _ ≤ (1 + 2.7 * (1 / K)) * μ := mul_le_mul_of_nonneg_left μ1 (by positivity)
    have h5 : S * (1 + 2.7 * (1 / K)) / (2 * I) - R g * S / (2 * I) ≤ (3 / K + e') / M := by
      rw [← sub_div, div_le_div_iff₀ (by positivity) M0]
      have h6 : S * (1 + 2.7 * (1 / K)) - R g * S ≤ 5.2 * (1 / K) + e' := by
        calc _ = S * (1 - R g + 2.7 * (1 / K)) := by ring
          _ ≤ S * (5.2 * (1 / K) + e') := mul_le_mul_of_nonneg_left (by linarith) S0.le
          _ ≤ _ := mul_le_of_le_one_left (by positivity) S1
      exact fin _ h6
    linarith

end

section

section Marg
variable {V Γ A : Type*} [Fintype V] [Fintype Γ] [Fintype A]

theorem marg1 (w : V → A → ℝ) (h1 : ∀ v, ∑ a, w v a = 1) (v : V) (g : Γ) (Q : A → Prop) :
    ∑ a : Γ → A, fil w v a * (if Q (a g) then 1 else 0) = ∑ x with Q x, w v x := by
  have := coord (fun _ : Γ => w v) (fun _ => h1 v) g fun x => if Q x then 1 else 0
  unfold fil
  rw [this, sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

theorem marg2 (w : V → A → ℝ) (h1 : ∀ v, ∑ a, w v a = 1) (v : V) {g g' : Γ} (hg : g ≠ g')
    (Q Q' : A → Prop) :
    ∑ a : Γ → A, fil w v a * (if Q (a g) ∧ Q' (a g') then 1 else 0) =
      (∑ x with Q x, w v x) * ∑ x with Q' x, w v x := by
  have h := prodE (fun _ : Γ => w v) fun i x =>
    if i = g then (if Q x then (1 : ℝ) else 0) else if i = g' then (if Q' x then 1 else 0) else 1
  have h2 : ∀ F : Γ → ℝ, (∀ i, i ≠ g → i ≠ g' → F i = 1) → ∏ i, F i = F g * F g' := fun F hF => by
    rw [← mul_prod_erase univ _ (mem_univ g), prod_eq_single g']
    · intro i hi hi'; exact hF i (ne_of_mem_erase hi) hi'
    · intro h; exact absurd (mem_erase.2 ⟨hg.symm, mem_univ _⟩) h
  rw [h2 _ fun i hi hi' => by simp [hi, hi', h1]] at h
  simp only [ite_true, hg.symm, ite_false, mul_ite, mul_one, mul_zero] at h
  rw [← sum_filter, ← sum_filter] at h
  rw [← h]
  refine sum_congr rfl fun a _ => ?_
  have h3 := h2 (fun i => if i = g then (if Q (a i) then (1 : ℝ) else 0) else
    if i = g' then (if Q' (a i) then 1 else 0) else 1) fun i hi hi' => by simp [hi, hi']
  rw [h3]
  simp only [ite_true, hg.symm, ite_false]
  unfold fil
  by_cases c1 : Q (a g) <;> by_cases c2 : Q' (a g') <;> simp [c1, c2]

end Marg

theorem chico {n : ℕ} (hn : 100 ≤ Real.log n) {c : ℕ} (hc : c ≤ 4 * n ^ 5) :
    (c : ℝ) * (2 * Real.exp (-(10 * Real.log n))) ≤ 1 / 20 := by
  have n0 : (0 : ℝ) < n := by
    by_contra! h
    have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hn; linarith
  have n1 : (100 : ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos n0; linarith
  have h1 : Real.exp (-(10 * Real.log n)) = 1 / (n : ℝ) ^ 10 := by
    rw [Real.exp_neg, show 10 * Real.log n = ((10 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log n0, one_div]
  rw [h1]
  have h2 : (c : ℝ) ≤ 4 * (n : ℝ) ^ 5 := by exact_mod_cast hc
  calc (c : ℝ) * (2 * (1 / (n : ℝ) ^ 10)) ≤ 4 * (n : ℝ) ^ 5 * (2 * (1 / (n : ℝ) ^ 10)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 8 / (n : ℝ) ^ 5 := by field_simp; norm_num
    _ ≤ 8 / 100 ^ 5 := by
        refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
        exact pow_le_pow_left₀ (by norm_num) n1 5
    _ ≤ _ := by norm_num

theorem exp10 {L B D : ℝ} (hB : 0 < B) (h : 40 * L * B ≤ D ^ 2) :
    2 * Real.exp (-(D ^ 2 / (4 * B))) ≤ 2 * Real.exp (-(10 * L)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
  rw [le_div_iff₀ (by positivity)]; linarith

section Ev
variable {V Γ A J : Type*} [Fintype V] [Fintype Γ] [Fintype A] [Fintype J] {n : ℕ}
  (hn : 100 ≤ Real.log n) (w : V → A → ℝ) (h0 : ∀ v a, 0 ≤ w v a) (h1 : ∀ v, ∑ a, w v a = 1)

theorem filC (u : A → ℝ) (u0 : ∀ a, 0 ≤ u a) (u1 : ∑ a, u a = 1) (Q : Γ → A → Prop) (μ B D L : ℝ)
    (hμ : ∑ i, ∑ x with Q i x, u x = μ) (hB : 0 < B) (hμB : μ ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B)
    (hL : 40 * L * B ≤ D ^ 2) :
    pr (fun _ : Γ => u) (fun r => D ≤ |(#{i | Q i (r i)} : ℝ) - μ|) ≤
      2 * Real.exp (-(10 * L)) := by
  have e : ∑ i, ∑ x, u x * (if Q i x then 1 else 0) = μ := by
    rw [← hμ]; exact sum_congr rfl fun i _ => by
      rw [sum_filter]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
  have := chernoff (fun _ : Γ => u) (fun _ => u0) (fun _ => u1) (fun i x => if Q i x then 1 else 0)
    (fun i x => by split_ifs <;> simp) (fun i x => by split_ifs <;> simp) B D hB
    (by rw [e]; exact hμB) hD hDB
  rw [e] at this
  simp only [sum_boole] at this
  exact this.trans (exp10 hB hL)

include hn h0 h1

theorem evF (hV : Fintype.card V ≤ n) (S : V → Prop) (Q : A → Prop) (μ : V → ℝ) (B D : ℝ)
    (hμ : ∀ v, S v → Fintype.card Γ * ∑ x with Q x, w v x = μ v) (hB : 0 < B)
    (hμB : ∀ v, S v → μ v ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B)
    (hL : 40 * Real.log n * B ≤ D ^ 2) :
    pr (fil w) (fun ω : V → Γ → A => ∃ v, S v ∧ D ≤ |(#{i | Q (ω v i)} : ℝ) - μ v|) ≤ 1 / 20 := by
  refine (pr_ex _ (fil0 w h0) _ _ fun v => ?_).trans (chico hn (c := Fintype.card V) ?_)
  · by_cases h : S v
    · refine le_trans (pr_mono (fil0 w h0) (F := fun ω => D ≤ |(#{i | Q (ω v i)} : ℝ) - μ v|)
        fun ω _ h => h.2) ?_
      rw [fila w h1 v fun r => D ≤ |(#{i | Q (r i)} : ℝ) - μ v|]
      exact filC (w v) (h0 v) (h1 v) (fun _ => Q) (μ v) B D _
        (by rw [← hμ v h]; simp) hB (hμB v h) hD hDB hL
    · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity : (0 : ℝ) ≤ _)
      rw [ite_eq_right fun h2 => h h2.1, mul_zero]
  · calc Fintype.card V ≤ n := hV
      _ ≤ n ^ 5 := Nat.le_self_pow (by norm_num) n
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)

theorem evC (hJ : Fintype.card J ≤ 4 * n ^ 5) (S : J → Prop) (W : J → Finset V)
    (X : J → V → (Γ → A) → ℝ) (X0 : ∀ j v a, 0 ≤ X j v a) (X1 : ∀ j v a, X j v a ≤ 1)
    (μ : J → ℝ) (B D : ℝ)
    (hμ : ∀ j, S j → ∑ v ∈ W j, ∑ a, fil w v a * X j v a = μ j) (hB : 0 < B)
    (hμB : ∀ j, S j → μ j ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B)
    (hL : 40 * Real.log n * B ≤ D ^ 2) :
    pr (fil w) (fun ω : V → Γ → A => ∃ j, S j ∧ D ≤ |∑ v ∈ W j, X j v (ω v) - μ j|) ≤ 1 / 20 := by
  refine (pr_ex _ (fil0 w h0) _ _ fun j => ?_).trans (chico hn hJ)
  by_cases h : S j
  · refine le_trans (pr_mono (fil0 w h0) (F := fun ω => D ≤ |∑ v ∈ W j, X j v (ω v) - μ j|)
      fun ω _ h => h.2) ?_
    have := chernoff_ind (fil w) (fil0 w h0) (fil1 w h1) (W j) (X j) (X0 j) (X1 j) B D hB
      (by rw [hμ j h]; exact hμB j h) hD hDB
    rw [hμ j h] at this
    exact this.trans (exp10 hB hL)
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity : (0 : ℝ) ≤ _)
    rw [ite_eq_right fun h2 => h h2.1, mul_zero]

theorem evS (hJ : Fintype.card J ≤ 4 * n ^ 5) (v : J → V) (good : J → (Γ → A) → Prop)
    (W : J → Finset V) (hW : ∀ j, v j ∉ W j) (f : J → (Γ → A) → V → (Γ → A) → ℝ)
    (f0 : ∀ j r u a, 0 ≤ f j r u a) (f1 : ∀ j r u a, f j r u a ≤ 1) (B D : ℝ) (hB : 0 < B)
    (hm : ∀ j r, good j r → ∑ u ∈ W j, ∑ a, fil w u a * f j r u a ≤ B) (hD : 0 ≤ D)
    (hDB : D ≤ 2 * B) (hL : 40 * Real.log n * B ≤ D ^ 2) :
    pr (fil w) (fun ω : V → Γ → A => ∃ j, good j (ω (v j)) ∧
      D ≤ |∑ u ∈ W j, f j (ω (v j)) u (ω u) -
        ∑ u ∈ W j, ∑ a, fil w u a * f j (ω (v j)) u a|) ≤ 1 / 20 := by
  refine (pr_ex _ (fil0 w h0) _ _ fun j => ?_).trans (chico hn hJ)
  exact (suma w h0 h1 (v j) (good j) (W j) (hW j) (f j) (f0 j) (f1 j) B D hB (hm j) hD hDB).trans
    (exp10 hB hL)

theorem evP (hV : Fintype.card V ≤ n) (Q : (Γ → A) → (Γ → A) → Prop)
    (h : ∀ u r, pr (fun _ : Γ => w u) (Q r) ≤ 2 * Real.exp (-(10 * Real.log n))) :
    pr (fil w) (fun ω : V → Γ → A => ∃ j : V × V, j.1 ≠ j.2 ∧ Q (ω j.2) (ω j.1)) ≤ 1 / 20 := by
  refine (pr_ex _ (fil0 w h0) _ _ fun j => ?_).trans (chico hn (c := Fintype.card (V × V)) ?_)
  · by_cases hj : j.1 ≠ j.2
    · refine le_trans (pr_mono (fil0 w h0) (F := fun ω => Q (ω j.2) (ω j.1)) fun ω _ h => h.2) ?_
      exact par_le w h0 h1 hj Q _ (h j.1)
    · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity : (0 : ℝ) ≤ _)
      rw [ite_eq_right fun h2 => hj h2.1, mul_zero]
  · have n1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · norm_num at hn
      · exact h
    rw [Fintype.card_prod]
    calc Fintype.card V * Fintype.card V ≤ n * n := Nat.mul_le_mul hV hV
      _ = n ^ 2 := (sq n).symm
      _ ≤ n ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)

end Ev

end

section

structure Dat (δ : ℝ) (n N M K q : ℕ) (ζ υ πT : ℝ) : Prop where
  K4 : (10 : ℝ) ^ 4 ≤ K
  KM : 10 ^ 7 * (K : ℝ) ≤ M
  ML : 10 ^ 5 * Real.log n ≤ (M : ℝ) / K
  ζ4 : ζ ≤ 1 / 10 ^ 4
  υ5 : υ ≤ 1 / 10 ^ 5
  s1 : 0.99 / K ≤ 1 / ((K : ℝ) - 2)
  s2 : 1 / ((K : ℝ) - 2) ≤ 1.01 / K
  t1 : 0.99 / K ≤ πT
  t2 : πT ≤ 1 / K
  t3 : 100 * πT ≤ ζ
  ex : Real.exp (-(1.9 * M / K)) ≤ 1 / K
  Mn : M ≤ n
  Kn : K + 1 ≤ n
  q1 : 1 ≤ q
  M1 : 1 ≤ M
  N0 : (0 : ℝ) < N
  n0 : (0 : ℝ) < n
  Mq : 10 * (n : ℝ) ≤ 21 * (M * q)
  Mq' : 2 * ((M : ℝ) * q) ≤ n
  υN : υ * N = 8 * (n / K)
  nKL : 10 ^ 6 * Real.log n ≤ (n : ℝ) / K
  NKL : 10 ^ 6 * Real.log n ≤ (N : ℝ) / K ^ 2

theorem Par.dat {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
    (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) :
    Dat δ n N M K q ζ υ ((1 - ζ - 2 * υ) / ((K : ℝ) - 2)) := by
  have hK : (10 : ℝ) ^ 4 ≤ K := by exact_mod_cast P.K1
  have K0 : (0 : ℝ) < K := by linarith
  have hL := P.Lg
  have K2 : (0 : ℝ) < K - 2 := by linarith
  have hζ : ζ ≤ 1 / 10 ^ 4 := by have := P.ζ1; have := P.δ1; linarith
  have hυ : υ ≤ 1 / 10 ^ 5 := by have := P.υ1; linarith
  have hML : 10 ^ 5 * Real.log n ≤ (M : ℝ) / K := (le_div_iff₀ K0).2 P.MK
  have hKM : 10 ^ 7 * (K : ℝ) ≤ M := by
    refine le_trans ?_ P.MK
    exact mul_le_mul_of_nonneg_right (by linarith) K0.le
  have M0 : (0 : ℝ) < M := by nlinarith
  have M0' : 0 < M := by exact_mod_cast M0
  have n0 : (0 : ℝ) < n := by
    by_contra! h
    have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hL; linarith
  have n0' : 0 < n := by exact_mod_cast n0
  have hq : 1 ≤ q := by
    by_contra! h
    have h1 := P.qa
    have : q = 0 := by omega
    subst this; simp at h1; omega
  have hqQ := P.qQ
  have hMqn : 2 * (M * q) ≤ n := by omega
  have hMn : M ≤ n := by nlinarith
  have hKM' : K + 1 ≤ M := by
    have : (K : ℝ) + 1 ≤ M := by linarith
    exact_mod_cast this
  have hKn : K + 1 ≤ n := hKM'.trans hMn
  have hKζ := P.Kζ
  have hυ0 := P.υ0
  refine ⟨hK, hKM, hML, hζ, hυ, ?_, ?_, ?_, ?_, ?_, ?_, hMn, hKn, hq, M0', ?_, n0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ K0 K2]; linarith
  · rw [div_le_div_iff₀ K2 K0]; linarith
  · rw [div_le_div_iff₀ K0 K2]; nlinarith
  · rw [div_le_div_iff₀ K2 K0]; nlinarith
  · rw [mul_div_assoc', div_le_iff₀ K2]; nlinarith [P.ζ0]
  · have h1 : Real.log n ≤ 1.9 * M / K := by rw [mul_div_assoc]; linarith
    calc Real.exp (-(1.9 * M / K)) ≤ Real.exp (-Real.log n) := Real.exp_le_exp.2 (neg_le_neg h1)
      _ = 1 / n := by rw [Real.exp_neg, Real.exp_log n0, one_div]
      _ ≤ 1 / K := one_div_le_one_div_of_le K0 (by exact_mod_cast (by omega : K ≤ n))
  · have h1 := P.NK
    have h2 : 0 < 10 ^ 6 * Real.log n * (K : ℝ) ^ 2 := by positivity
    linarith
  · exact_mod_cast P.qa
  · exact_mod_cast hMqn
  · rw [mul_div_assoc', eq_div_iff K0.ne']; exact P.υK
  · exact (le_div_iff₀ K0).2 P.nK
  · exact (le_div_iff₀ (by positivity)).2 P.NK

variable {Γ : Type} [Fintype Γ] {δ : ℝ} {n N M K q Q m J : ℕ}
  {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}

theorem medU (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hM : Fintype.card Γ = M)
    (w : Fin (K + 1) → ℝ) (hw : w = wS K ∨ w = wT K ζ υ) (r : Γ → Fin (K + 1)) (hr : bien M r)
    (g : Γ) (b : Bool) (hb : casi K b (r g)) :
    |∑ a : Γ → Fin (K + 1), (∏ i, w (a i)) * (if fit K b (r g) (a g) then
      1 / (avr r a : ℝ) else 0) - 1 / (2 * ci r)| ≤ 3 / K / M := by
  have d := P.dat
  have hK := P.K1
  have h1 : ∀ π : ℝ, 0.99 / K ≤ π → π ≤ 1.01 / K → (∀ x : Fin (K + 1), inn K x → w x = π) →
      ∑ x, w x = 1 → |∑ a : Γ → Fin (K + 1), (∏ i, w (a i)) * (if fit K b (r g) (a g) then
      1 / (avr r a : ℝ) else 0) - 1 / (2 * ci r)| ≤ 3 / K / M := fun π h2 h3 h4 h5 => by
    have := medE hM w π 0 (fun _ => 1) (fun _ _ => True) r h4 (fun _ _ _ => trivial)
      (fun _ => by simpa using h5) (fun _ => by norm_num) (fun _ => le_rfl) le_rfl (by norm_num) hK
      d.KM h2 h3 d.ex hr g b hb
    simpa using this
  rcases hw with rfl | rfl
  · exact h1 _ d.s1 d.s2 (fun x hx => by simp [wS, hx]) (wS1 (by omega))
  · exact h1 _ d.t1 (d.t2.trans (by gcongr; norm_num)) (fun x hx => wT_inn hx) (wT1 (by omega))

theorem Rr_lo (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (y : ℕ) :
    1 - 1.3 * ζ ≤ Rr K ζ υ y ∧ Rr K ζ υ y ≤ 1 := by
  have d := P.dat
  have h1 := P.ζ0; have h2 := P.υ0; have h3 := P.υ1; have h4 := d.t3
  have h5 : 0 ≤ (1 - ζ - 2 * υ) / ((K : ℝ) - 2) := by
    have := d.t1
    have : (0 : ℝ) ≤ 0.99 / K := by positivity
    linarith
  have h6 : 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2) = 2 * ((1 - ζ - 2 * υ) / ((K : ℝ) - 2)) := by ring
  unfold Rr
  rw [h6]
  split_ifs <;> constructor <;> linarith

theorem medM (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hM : Fintype.card Γ = M)
    (r : Γ → Fin (K + 1)) (hr : bien M r) (g : Γ) (b : Bool) (hb : casi K b (r g)) :
    |∑ a : Γ → Fin (K + 1), (∏ i, wT K ζ υ (a i)) * (if fit K b (r g) (a g) ∧
      ∀ i, ¬ mal K (r i) (a i) then 1 / (avr r a : ℝ) else 0) -
        (∏ i, Rr K ζ υ (r i)) / (2 * ci r)| ≤ (3 / K + 1.3 * ζ) / M := by
  have d := P.dat
  have hK := P.K1
  have h1 := P.ζ0
  have h2 := d.ζ4
  have hc : ∀ i (x : Fin (K + 1)), vec K (r i) x.1 → ¬ mal K (r i) x := fun i x h => by
    obtain ⟨b, h3, h4, -⟩ := h
    unfold inn at h3 h4
    unfold mal
    omega
  have key := medE hM (wT K ζ υ) _ (1.3 * ζ) (fun i => Rr K ζ υ (r i))
    (fun i x => ¬ mal K (r i) x) r (fun x hx => wT_inn hx) hc
    (fun i => by convert suma_mal (K := K) (ζ := ζ) (υ := υ) (by omega) (r i).1)
    (fun i => (Rr_lo P _).1) (fun i => (Rr_lo P _).2) (by positivity) (by linarith) hK d.KM d.t1
    (d.t2.trans (by gcongr; norm_num)) d.ex hr g b hb
  convert key

theorem un_menos {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1 / 100) (k : ℕ) :
    Real.exp (-(k * (y + y ^ 2))) ≤ (1 - y) ^ k ∧ (1 - y) ^ k ≤ Real.exp (-(k * y)) := by
  have k1 : Real.exp (-(k * (y + y ^ 2))) = Real.exp (-(y + y ^ 2)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have k2 : Real.exp (-(k * y)) = Real.exp (-y) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [k1, k2]
  refine ⟨pow_le_pow_left₀ (Real.exp_pos _).le ?_ k, pow_le_pow_left₀ (by linarith) ?_ k⟩
  · have h5 : 0 < 1 - y := by linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h5, inv_eq_one_div]
    have h7 : 0 ≤ y ^ 2 * (1 - 3 * y) := mul_nonneg (sq_nonneg _) (by linarith)
    have h8 : 1 / (1 - y) ≤ 1 + (y + y ^ 2) + y ^ 2 / 2 := by
      rw [div_le_iff₀ h5]; linarith
    have h6 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ y + y ^ 2)
    have h9 : y ^ 2 ≤ (y + y ^ 2) ^ 2 := pow_le_pow_left₀ y0 (by linarith [sq_nonneg y]) 2
    linarith
  · linarith [Real.add_one_le_exp (-y)]

theorem lip_exp {s t : ℝ} (h4 : 0 ≤ t) (h5 : t ≤ s) : Real.exp (-t) - Real.exp (-s) ≤ s - t := by
  have h6 : Real.exp (-s) = Real.exp (-t) * Real.exp (-(s - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 := Real.add_one_le_exp (-(s - t))
  have h8 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h9 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-t)).le
  have h10 : Real.exp (-t) * (s - t) ≤ 1 * (s - t) := mul_le_mul_of_nonneg_right h8 (by linarith)
  rw [h6]
  linarith

theorem Rq_num {M ζ σ υ π a b1 b2 x d0 X : ℝ} (M0 : 0 < M) (z0 : 0 < ζ) (z4 : ζ ≤ 1 / 10 ^ 4)
    (dp : 0 < d0) (x0 : 0 < x) (db : 100 * d0 ≤ ζ * M) (hσ : σ = 2 * υ + 2 * π) (σ0 : 0 < σ)
    (σ1 : σ ≤ 0.23 * ζ) (u1 : 10 * υ ≤ ζ) (a0 : 0 ≤ a) (b10 : 0 ≤ b1) (b20 : 0 ≤ b2)
    (h11 : -d0 ≤ a - ζ * M) (h12 : a - ζ * M ≤ d0) (h21 : -d0 ≤ b1 - 2 * υ * M)
    (h22 : b1 - 2 * υ * M ≤ d0) (h31 : b2 ≤ 5 * x) (πM0 : 0 ≤ π * M) (πM : π * M ≤ x)
    (l1 : Real.exp (-(a * (ζ + σ + (ζ + σ) ^ 2) + (b1 + b2) * (ζ + ζ ^ 2))) ≤ X)
    (l2 : X ≤ Real.exp (-(a * (ζ + σ) + (b1 + b2) * ζ))) :
    |X - Real.exp (-(M * (ζ ^ 2 + 2 * ζ * σ)))| ≤ 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * (ζ * x) := by
  have q1 : 0 ≤ M * (ζ ^ 2 + 2 * ζ * σ) := by positivity
  have hzz : ζ * (100 * d0) ≤ ζ * (ζ * M) := mul_le_mul_of_nonneg_left db z0.le
  have y1 : 0 < ζ * x := by positivity
  have y2 : 0 < d0 * ζ := by positivity
  have y3 : 0 < M * ζ ^ 3 := by positivity
  have e2 : a * (ζ + σ) + (b1 + b2) * ζ - M * (ζ ^ 2 + 2 * ζ * σ) = (a - ζ * M) * (ζ + σ) +
      (b1 - 2 * υ * M) * ζ + (b2 - 2 * (π * M)) * ζ := by rw [hσ]; ring
  have zσ : (ζ + σ) * d0 ≤ 1.23 * ζ * d0 := mul_le_mul_of_nonneg_right (by linarith) dp.le
  have s1 : a * (ζ + σ) + (b1 + b2) * ζ - M * (ζ ^ 2 + 2 * ζ * σ) ≤ 2.3 * d0 * ζ + 5 * (ζ * x) := by
    rw [e2]
    have f1 : (a - ζ * M) * (ζ + σ) ≤ d0 * (ζ + σ) := mul_le_mul_of_nonneg_right h12 (by positivity)
    have f2 : (b1 - 2 * υ * M) * ζ ≤ d0 * ζ := mul_le_mul_of_nonneg_right h22 z0.le
    have f3 : (b2 - 2 * (π * M)) * ζ ≤ 5 * x * ζ := mul_le_mul_of_nonneg_right (by linarith) z0.le
    linarith
  have s2 : -(2.3 * d0 * ζ + 5 * (ζ * x)) ≤
      a * (ζ + σ) + (b1 + b2) * ζ - M * (ζ ^ 2 + 2 * ζ * σ) := by
    rw [e2]
    have f1 : -d0 * (ζ + σ) ≤ (a - ζ * M) * (ζ + σ) :=
      mul_le_mul_of_nonneg_right h11 (by positivity)
    have f2 : -d0 * ζ ≤ (b1 - 2 * υ * M) * ζ := mul_le_mul_of_nonneg_right h21 z0.le
    have f3 : -(5 * x) * ζ ≤ (b2 - 2 * (π * M)) * ζ :=
      mul_le_mul_of_nonneg_right (by linarith) z0.le
    linarith
  have s3 : a * (ζ + σ) ^ 2 + (b1 + b2) * ζ ^ 2 ≤ 3 * (M * ζ ^ 3) + ζ * x := by
    have g1 : (ζ + σ) ^ 2 ≤ (1.23 * ζ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have g2 : a ≤ 1.01 * (ζ * M) := by linarith
    have uM : 10 * υ * M ≤ ζ * M := mul_le_mul_of_nonneg_right u1 M0.le
    have g3 : b1 + b2 ≤ 0.25 * (ζ * M) + 5 * x := by linarith
    have g4 : a * (ζ + σ) ^ 2 ≤ 1.01 * (ζ * M) * (1.23 * ζ) ^ 2 :=
      mul_le_mul g2 g1 (sq_nonneg _) (by positivity)
    have g5 : (b1 + b2) * ζ ^ 2 ≤ (0.25 * (ζ * M) + 5 * x) * ζ ^ 2 :=
      mul_le_mul_of_nonneg_right g3 (sq_nonneg _)
    have g6 : 5 * ζ * (ζ * x) ≤ 1 * (ζ * x) := mul_le_mul_of_nonneg_right (by linarith) y1.le
    linarith
  rw [abs_le]
  constructor
  · rcases le_total (M * (ζ ^ 2 + 2 * ζ * σ))
      (a * (ζ + σ + (ζ + σ) ^ 2) + (b1 + b2) * (ζ + ζ ^ 2)) with h | h
    · have := lip_exp q1 h
      linarith
    · have : Real.exp (-(M * (ζ ^ 2 + 2 * ζ * σ))) ≤ X :=
        (Real.exp_le_exp.2 (neg_le_neg h)).trans l1
      linarith
  · have t0 : 0 ≤ a * (ζ + σ) + (b1 + b2) * ζ := by positivity
    rcases le_total (a * (ζ + σ) + (b1 + b2) * ζ) (M * (ζ ^ 2 + 2 * ζ * σ)) with h | h
    · have := lip_exp t0 h
      linarith
    · have : X ≤ Real.exp (-(M * (ζ ^ 2 + 2 * ζ * σ))) :=
        l2.trans (Real.exp_le_exp.2 (neg_le_neg h))
      linarith

theorem Rq (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (r : Γ → Fin (K + 1))
    (h1 : |(#{i | (r i).1 = 0} : ℝ) - ζ * M| ≤ d0)
    (h2 : |(#{i | (r i).1 = 1 ∨ (r i).1 = K} : ℝ) - 2 * υ * M| ≤ d0)
    (h3 : K * (#{i | (r i).1 = 2 ∨ (r i).1 + 1 = K} : ℝ) ≤ 5 * M) :
    |(1 - ρ) * ∏ i, Rr K ζ υ (r i) - qst M K ζ υ ρ| ≤
      4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K := by
  have d := P.dat
  have hK := P.K1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have z0 := P.ζ0; have u0 := P.υ0; have u1 := P.υ1; have t3 := d.t3; have z4 := d.ζ4
  have dp := P.d0p; have db := P.d0b
  obtain ⟨π, hπ⟩ : ∃ π, π = (1 - ζ - 2 * υ) / ((K : ℝ) - 2) := ⟨_, rfl⟩
  have π0 : 0 < π := by
    rw [hπ]; exact lt_of_lt_of_le (by positivity) d.t1
  have π1 : π * K ≤ 1 := by
    have := d.t2; rw [← hπ, le_div_iff₀ K0] at this; exact this
  rw [← hπ] at t3
  have e0 : 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2) = 2 * π := by rw [hπ]; ring
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * υ + 2 * π := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have σ1 : σ ≤ 0.23 * ζ := by rw [hσ]; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = #{i | (r i).1 = 0} := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = #{i | spe K (r i).1} := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b : ℝ, b = #{i | (r i).1 = 1 ∨ (r i).1 = K} := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b : ℝ, b = #{i | (r i).1 = 2 ∨ (r i).1 + 1 = K} := ⟨_, rfl⟩
  rw [← ha] at h1
  rw [← hb1] at h2
  rw [← hb2] at h3
  have hbb : b = b1 + b2 := by
    rw [hb, hb1, hb2, ← Nat.cast_add, ← card_union_of_disjoint]
    · refine congrArg (fun z : Finset Γ => (#z : ℝ)) ?_
      ext i
      have e : spe K (r i).1 ↔ ((r i).1 = 1 ∨ (r i).1 = K) ∨ ((r i).1 = 2 ∨ (r i).1 + 1 = K) := by
        unfold spe; omega
      simp only [mem_filter, mem_union, mem_univ, true_and]
      exact e
    · rw [disjoint_filter]; intro i _ h; have := (r i).2; omega
  have a0 : 0 ≤ a := ha ▸ Nat.cast_nonneg _
  have b20 : 0 ≤ b2 := hb2 ▸ Nat.cast_nonneg _
  have b10 : 0 ≤ b1 := hb1 ▸ Nat.cast_nonneg _
  have b0 : 0 ≤ b := by linarith
  obtain ⟨h11, h12⟩ := abs_le.1 h1
  obtain ⟨h21, h22⟩ := abs_le.1 h2
  obtain ⟨x, hx⟩ : ∃ x, x = (M : ℝ) / K := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have hxK : x * K = M := by rw [hx]; field_simp
  have h31 : b2 ≤ 5 * x := by
    have : K * b2 ≤ K * (5 * x) := by linarith
    exact le_of_mul_le_mul_left this K0
  have hπM : π * M ≤ x := by
    have := mul_le_mul_of_nonneg_left π1 x0.le
    calc π * M = x * (π * K) := by rw [← hxK]; ring
      _ ≤ x := by linarith
  have hζM : 100 * π * M ≤ ζ * M := mul_le_mul_of_nonneg_right t3 M0.le
  have hprod : ∏ i, Rr K ζ υ (r i) = (1 - ζ - σ) ^ #{i | (r i).1 = 0} * (1 - ζ) ^ #{i | spe K (r i).1} := by
    unfold Rr
    rw [prod_ite, prod_const, prod_ite, prod_const, prod_const_one, mul_one, e0, ← hσ]
    refine congrArg (fun z : Finset Γ => (1 - ζ - σ) ^ #{i | (r i).1 = 0} * (1 - ζ) ^ #z) ?_
    ext i
    have e : ((¬ (r i).1 = 0) ∧ spe K (r i).1) ↔ spe K (r i).1 := by
      unfold spe; omega
    simp only [mem_filter, mem_univ, true_and]
    exact e
  obtain ⟨p1, p2⟩ := un_menos (y := ζ + σ) (by positivity) (by linarith) #{i | (r i).1 = 0}
  obtain ⟨p3, p4⟩ := un_menos z0.le (by linarith) #{i | spe K (r i).1}
  rw [← ha] at p1 p2
  rw [← hb] at p3 p4
  have e1 : 1 - (ζ + σ) = 1 - ζ - σ := by ring
  rw [e1] at p1 p2
  obtain ⟨X, hX⟩ : ∃ X, X = ∏ i, Rr K ζ υ (r i) := ⟨_, rfl⟩
  rw [← hX] at hprod ⊢
  have l1 : Real.exp (-(a * (ζ + σ + (ζ + σ) ^ 2) + b * (ζ + ζ ^ 2))) ≤ X := by
    rw [hprod, neg_add, Real.exp_add]
    exact mul_le_mul p1 p3 (Real.exp_pos _).le ((Real.exp_pos _).le.trans p1)
  have l2 : X ≤ Real.exp (-(a * (ζ + σ) + b * ζ)) := by
    rw [hprod, neg_add, Real.exp_add]
    exact mul_le_mul p2 p4 ((Real.exp_pos _).le.trans p3) (Real.exp_pos _).le
  have hq : qst M K ζ υ ρ = (1 - ρ) * Real.exp (-(M * (ζ ^ 2 + 2 * ζ * σ))) := by
    unfold qst; rw [e0, ← hσ]
  have x1 : 10 * ζ * M / K = 10 * (ζ * x) := by rw [hx]; ring
  rw [hq, ← mul_sub, abs_mul, x1]
  have ρ0 := P.ρ0; have ρ1 := P.ρ1; have := P.δ1
  refine (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg] <;> linarith)).trans ?_
  rw [hbb] at l1 l2
  exact Rq_num M0 z0 z4 dp x0 db hσ σ0 σ1 u1 a0 b10 b20 h11 h12 h21 h22 h31 (by positivity) hπM l1 l2

end

section

noncomputable def ori {V Γ : Type} [Fintype Γ] (K : ℕ) (φ : V → Γ → ℕ) (s t : V) : ℕ :=
  #{g | (φ s g = 2 ∧ φ t g = 1) ∨ (φ s g + 1 = K ∧ φ t g = K)}

structure Pes {V Γ : Type} [Fintype V] [Fintype Γ] (G : SimpleGraph V) (T : Finset V)
    (n N M K q : ℕ) (Ξ : ℝ) (φ : V → Γ → ℕ) (s : V) (y : Γ × Bool → ℕ)
    (μ : (V → Γ × Bool) → ℝ) : Prop where
  pos : ∀ f, 0 ≤ μ f
  uno : ∑ f, μ f = 1
  niv : ∀ f, μ f ≠ 0 → ∀ t ∈ T, G.Adj s t → st (f t).2 (φ s (f t).1) (φ t (f t).1)
  cta : ∀ f, μ f ≠ 0 → ∀ σ, #{t ∈ T | G.Adj s t ∧ f t = σ} + y σ = q
  med : ∀ t ∈ T, G.Adj s t → ∀ g b, fit K b (φ s g) (φ t g) →
    |∑ f with f t = (g, b), μ f - 1 / (avv K φ s t : ℝ)| ≤
      ori K φ s t * (q * K ^ 2 / (5 * n * M)) + 8 * K * Ξ / N
  ext : ∀ t ∈ T, G.Adj s t → ∀ g b, st b (φ s g) (φ t g) → ¬ inn K (φ t g) →
    ∑ f with f t = (g, b), μ f ≤ 5 * q * K / (18 * n)

structure Pap {V Γ : Type} [Fintype V] [Fintype Γ] (G H : SimpleGraph V) (T : Finset V)
    (K q m J : ℕ) (ρ d1 : ℝ) (φ : V → Γ → ℕ) (c : V → V → Γ × Option ℕ) : Prop where
  sim : ∀ u v, c u v = c v u
  nS : ∀ u v, u ∉ T → v ∉ T → G.Adj u v → ∃ g b, c u v = (g, none) ∧ fit K b (φ u g) (φ v g)
  nT : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ¬ H.Adj u v → ∀ g, c u v = (g, none) →
    ∃ b, fit K b (φ u g) (φ v g)
  res : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ¬ H.Adj u v → ∀ g, mal K (φ u g) (φ v g) →
    (∀ g', g' ≠ g → ¬ mal K (φ u g') (φ v g')) → ∃ j, c u v = (g, some j)
  frS : ∀ s ∉ T, ∀ g b, casi K b (φ s g) →
    |(#{v | v ∉ T ∧ G.Adj s v ∧ c s v = (g, none) ∧ st b (φ s g) (φ v g)} : ℝ) -
      fr K φ s g b {v | v ∉ T ∧ G.Adj s v}| ≤ d1
  frT : ∀ t ∈ T, ∀ g b, casi K b (φ t g) →
    |(#{u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧ c t u = (g, none) ∧ st b (φ t g) (φ u g)} : ℝ) -
      (1 - ρ) * fr K φ t g b {u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
        ∀ g', ¬ mal K (φ t g') (φ u g')}| ≤ d1
  hal : ∀ (g : Γ) (X : Finset (V × ℕ)), (∀ e ∈ X, e.1 ∈ T ∧ φ e.1 g ≠ 0 ∧
    e.2 < if spe K (φ e.1 g) then 2 * q else J) → #X ≤ 2 * m →
      #X ≤ #(X.biUnion fun e => {z ∈ T | G.Adj e.1 z ∧ ¬ H.Adj e.1 z ∧ φ z g = 0 ∧
        c e.1 z = (g, some e.2)})

structure Car {V Γ : Type} [Fintype V] [Fintype Γ] (G : SimpleGraph V) (T : Finset V)
    (n N M K q : ℕ) (υ d0 d1 d4 Ξ : ℝ) (φ : V → Γ → ℕ) (f : V → V → Γ × Bool) : Prop where
  med : ∀ t ∈ T, ∀ g b, casi K b (φ t g) →
    |(#{s | s ∉ T ∧ G.Adj t s ∧ f s t = (g, !b)} : ℝ) - fr K φ t g b {s | s ∉ T ∧ G.Adj t s}| ≤
      d1 + 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n)
  ext : ∀ t ∈ T, ∀ g b, ¬ inn K (φ t g) →
    2 * #{s | s ∉ T ∧ G.Adj t s ∧ f s t = (g, b)} ≤ q

end

section

structure Cifras (δ ρ c e G x L N a b θ : ℝ) : Prop where
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 10
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ δ / 100
  c0 : 0 < c
  c1 : c ≤ 1
  e0 : 0 < e
  ce : 4 * 10 ^ 21 * c = ρ * δ
  ec : 1000 * e = δ * c
  G0 : 10 ^ 27 ≤ G
  iG : 1 / G = e / 10 ^ 27
  a0 : 1 ≤ a
  aG : a ≤ G
  a1 : 10 ^ 18 ≤ e * a
  a2 : e * a ≤ 2 * 10 ^ 18
  b0 : 1 ≤ b
  bG : b ≤ G
  b1 : 10 ^ 9 ≤ e * b
  ib : 1 / b ≤ e / 10 ^ 9
  ab : 10 ^ 5 * b ≤ a
  ba : a ≤ 2 * 10 ^ 9 * b
  L0 : G ≤ L
  x0 : 1 ≤ x
  hx : ∀ i j, i ≤ 8 → j ≤ 10 → G ^ i * L ^ j ≤ x
  hN : ∀ i j k, i ≤ 8 → j ≤ 5 → k ≤ 5 → G ^ i * x ^ j * L ^ k ≤ N
  hθ : N = θ * (a * x ^ 2 * L ^ 3)
  θx : G * x ≤ θ

theorem cifras {δ ρ c e G x L N a b : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 10) (ρ0 : 0 < ρ)
    (ρ1 : ρ ≤ δ / 100) (ce : 4 * 10 ^ 21 * c = ρ * δ) (ec : 1000 * e = δ * c)
    (eG : e * G = 10 ^ 27) (a1 : 10 ^ 18 ≤ e * a) (a2 : e * a ≤ 2 * 10 ^ 18)
    (b1 : 10 ^ 9 ≤ e * b) (b2 : e * b ≤ 2 * 10 ^ 9) (hL : G ≤ L) (hx : G ^ 8 * L ^ 10 ≤ x)
    (hN : G ^ 8 * x ^ 5 * L ^ 5 ≤ N) :
    Cifras δ ρ c e G x L N a b (N / (a * x ^ 2 * L ^ 3)) := by
  have c0 : 0 < c := by nlinarith [mul_pos ρ0 δ0]
  have e0 : 0 < e := by nlinarith [mul_pos δ0 c0]
  have rd : ρ * δ ≤ 1 := by nlinarith
  have c1 : c ≤ 1 := by linarith
  have e1 : e ≤ 1 := by nlinarith [mul_le_mul δ1 c1 c0.le (by norm_num)]
  have key : ∀ {u v : ℝ}, e * u ≤ e * v → u ≤ v := fun h => le_of_mul_le_mul_left h e0
  have Gp : 0 < G := (mul_pos_iff_of_pos_left e0).1 (by rw [eG]; norm_num)
  have G0 : 10 ^ 27 ≤ G := by rw [← eG]; exact mul_le_of_le_one_left Gp.le e1
  have a0 : 1 ≤ a := key (by linarith)
  have b0 : 1 ≤ b := key (by linarith)
  have aG : a ≤ G := key (by linarith)
  have bG : b ≤ G := key (by linarith)
  have G1 : 1 ≤ G := by linarith
  have L1 : 1 ≤ L := G1.trans hL
  have hx' : ∀ i j, i ≤ 8 → j ≤ 10 → G ^ i * L ^ j ≤ x := fun i j hi hj => by
    refine le_trans ?_ hx
    gcongr
  have x0 : 1 ≤ x := by simpa using hx' 0 0 (by norm_num) (by norm_num)
  have hN' : ∀ i j k, i ≤ 8 → j ≤ 5 → k ≤ 5 → G ^ i * x ^ j * L ^ k ≤ N :=
    fun i j k hi hj hk => by
      refine le_trans ?_ hN
      gcongr
  refine ⟨δ0, δ1, ρ0, ρ1, c0, c1, e0, ce, ec, G0, ?_, a0, aG, a1, a2, b0, bG, b1, ?_,
    key (by linarith), key (by linarith), hL, x0, hx', hN', ?_, ?_⟩
  · rw [div_eq_div_iff Gp.ne' (by norm_num)]; linarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · field_simp
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (hN' 2 3 3 (by norm_num) (by norm_num) (by norm_num))
    calc G * x * (a * x ^ 2 * L ^ 3) ≤ G * x * (G * x ^ 2 * L ^ 3) := by gcongr
      _ = _ := by ring

section Cuentas
variable {δ ρ c e G x L N a b θ : ℝ}

theorem cif_d0 (h : Cifras δ ρ c e G x L N a b θ) :
    √(40 * L * (c / (x * L) * (a * x ^ 2 * L ^ 2))) ≤ x * (1 / G) := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have c0 := h.c0
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : 40 * L * (c / (x * L) * (a * x ^ 2 * L ^ 2)) = 40 * c * a * L ^ 2 * x := by
    field_simp
  rw [h1, mul_one_div, div_pow, le_div_iff₀ (by positivity)]
  have h2 : 40 * c * a * L ^ 2 * G ^ 2 ≤ x := by
    refine le_trans ?_ (h.hx 4 2 (by norm_num) (by norm_num))
    calc 40 * c * a * L ^ 2 * G ^ 2 ≤ G * 1 * G * L ^ 2 * G ^ 2 := by
          gcongr
          · linarith [h.G0]
          · exact h.c1
          · exact h.aG
      _ = _ := by ring
  calc _ = 40 * c * a * L ^ 2 * G ^ 2 * x := by ring
    _ ≤ x * x := by gcongr
    _ = _ := by ring

theorem cif_d1 (h : Cifras δ ρ c e G x L N a b θ) :
    x * (√(400 * L * (x * N) / (a * x ^ 2 * L ^ 2)) +
      100 * (x * N) / (a * x ^ 2 * L ^ 2 * (b * x ^ 2 * L))) ≤ e * θ / 10 ^ 6 := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have h1 : √(400 * L * (x * N) / (a * x ^ 2 * L ^ 2)) ≤ θ * (1 / G) / x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h2 : 400 * G ^ 2 * a * x ^ 5 * L ^ 5 ≤ N := by
      refine le_trans ?_ (h.hN 4 5 5 (by norm_num) (by norm_num) (by norm_num))
      calc 400 * G ^ 2 * a * x ^ 5 * L ^ 5 ≤ G * G ^ 2 * G * x ^ 5 * L ^ 5 := by
            gcongr
            · linarith [h.G0]
            · exact h.aG
        _ = _ := by ring
    have h3 : 400 * G ^ 2 * (x ^ 3 * L ^ 2) ≤ θ := by
      rw [h.hθ] at h2
      refine le_of_mul_le_mul_right ?_ (show 0 < a * x ^ 2 * L ^ 3 by positivity)
      linarith
    have h4 : 400 * L * (x * N) / (a * x ^ 2 * L ^ 2) = 400 * θ * x * L ^ 2 := by
      rw [h.hθ]; field_simp
    have h5 : (θ * (1 / G) / x) ^ 2 = θ ^ 2 / (G ^ 2 * x ^ 2) := by field_simp
    rw [h4, h5, le_div_iff₀ (by positivity)]
    calc _ = 400 * G ^ 2 * (x ^ 3 * L ^ 2) * θ := by ring
      _ ≤ θ * θ := by gcongr
      _ = _ := by ring
  have h6 : x * (100 * (x * N) / (a * x ^ 2 * L ^ 2 * (b * x ^ 2 * L))) = 100 * θ * (1 / b) := by
    rw [h.hθ]; field_simp
  have h7 : x * (θ * (1 / G) / x) = θ * (1 / G) := by field_simp
  have h8 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ x)
  have h9 := mul_le_mul_of_nonneg_left h.ib (by positivity : 0 ≤ 100 * θ)
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  rw [mul_add, h6]
  rw [h7, h.iG] at h8
  linarith

theorem cif_pot (h : Cifras δ ρ c e G x L N a b θ) :
    N ^ (3 / 4 : ℝ) / (a * x ^ 2 * L ^ 2) ≤ θ * (1 / G) := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = N ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have y4 : y ^ 4 = N := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]; norm_num
  have y3 : N ^ (3 / 4 : ℝ) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]; norm_num
  have h1 : G * L ≤ y := by
    refine (pow_le_pow_iff_left₀ (by positivity) y0.le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [y4]
    refine le_trans (le_of_eq ?_) (h.hN 4 0 4 (by norm_num) (by norm_num) (by norm_num))
    ring
  rw [y3, div_le_iff₀ (by positivity)]
  have h2 : θ * (1 / G) * (a * x ^ 2 * L ^ 2) = N / (G * L) := by rw [h.hθ]; field_simp
  rw [h2, le_div_iff₀ (by positivity), ← y4]
  calc y ^ 3 * (G * L) ≤ y ^ 3 * y := by gcongr
    _ = _ := by ring

theorem cif_Xi (h : Cifras δ ρ c e G x L N a b θ) (r : ℝ)
    (hr : r ≤ 1 / (2 * (a * x ^ 2 * L ^ 2))) :
    x * (r * (b * x ^ 2 * L * (3 * (8 / (b * x * L) * N / (b * x ^ 2 * L) + 40 * L)))) ≤
      e * θ / 10 ^ 7 := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity :
    0 ≤ b * x ^ 2 * L * (3 * (8 / (b * x * L) * N / (b * x ^ 2 * L) + 40 * L))))
    (by positivity : 0 ≤ x)
  refine h1.trans ?_
  have h2 : x * (1 / (2 * (a * x ^ 2 * L ^ 2)) * (b * x ^ 2 * L *
      (3 * (8 / (b * x * L) * N / (b * x ^ 2 * L) + 40 * L)))) =
      12 * θ * (1 / b) + 60 * x * (b / a) := by
    rw [h.hθ]; field_simp; ring
  have h3 : b / a ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [h.ab]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 60 * x)
  have h5 := mul_le_mul_of_nonneg_left h.ib (by positivity : 0 ≤ 12 * θ)
  have h6 : x ≤ θ * (1 / G) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith [h.θx]
  rw [h.iG] at h6
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  rw [h2]
  linarith

theorem cif_Z (h : Cifras δ ρ c e G x L N a b θ) (r d0 : ℝ) (d00 : 0 ≤ d0)
    (hd : d0 ≤ x * (1 / G)) (hr : r ≤ 1 / (2 * (a * x ^ 2 * L ^ 2))) :
    r * (2 * (8 / (b * x * L)) * (a * x ^ 2 * L ^ 2) + d0) * ((b * x ^ 2 * L) ^ 2 *
      (3 * (2 * (x * N) / (b * x ^ 2 * L) ^ 2 + 40 * L))) / (5 * (a * x ^ 2 * L ^ 2)) ≤
      e * θ / 10 ^ 7 := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have h1 : (b * x ^ 2 * L) ^ 2 * (3 * (2 * (x * N) / (b * x ^ 2 * L) ^ 2 + 40 * L)) =
      6 * (x * N) + 120 * b ^ 2 * x ^ 4 * L ^ 3 := by field_simp; ring
  have h2 : 120 * b ^ 2 * x ^ 4 * L ^ 3 ≤ x * N := by
    refine le_trans ?_ (le_mul_of_one_le_left N0.le x0)
    refine le_trans ?_ (h.hN 3 4 3 (by norm_num) (by norm_num) (by norm_num))
    calc 120 * b ^ 2 * x ^ 4 * L ^ 3 ≤ G * G ^ 2 * x ^ 4 * L ^ 3 := by
          gcongr
          · linarith [h.G0]
          · exact h.bG
      _ = _ := by ring
  have h3 : r * (2 * (8 / (b * x * L)) * (a * x ^ 2 * L ^ 2) + d0) * ((b * x ^ 2 * L) ^ 2 *
      (3 * (2 * (x * N) / (b * x ^ 2 * L) ^ 2 + 40 * L))) / (5 * (a * x ^ 2 * L ^ 2)) ≤
      1 / (2 * (a * x ^ 2 * L ^ 2)) * (2 * (8 / (b * x * L)) * (a * x ^ 2 * L ^ 2) +
        x * (1 / G)) * (7 * (x * N)) / (5 * (a * x ^ 2 * L ^ 2)) := by
    rw [h1]
    gcongr
    linarith
  refine h3.trans ?_
  have h4 : 1 / (2 * (a * x ^ 2 * L ^ 2)) * (2 * (8 / (b * x * L)) * (a * x ^ 2 * L ^ 2) +
      x * (1 / G)) * (7 * (x * N)) / (5 * (a * x ^ 2 * L ^ 2)) =
      56 / 5 * θ * (1 / b) + 7 / 10 * (θ * (1 / G)) * (1 / (a * L)) := by
    rw [h.hθ]; field_simp; ring
  have h5 : 1 / (a * L) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_mul_of_one_le_of_one_le a0 L1
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 7 / 10 * (θ * (1 / G)))
  have h7 := mul_le_mul_of_nonneg_left h.ib (by positivity : 0 ≤ 56 / 5 * θ)
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  rw [h4]
  rw [h.iG] at h6 ⊢
  linarith

theorem cif_d2 (h : Cifras δ ρ c e G x L N a b θ) (d0 : ℝ) (d00 : 0 ≤ d0)
    (hd : d0 ≤ x * (1 / G)) :
    20 * (N * (c / (x * L) + 4 * d0 * (c / (x * L)) + 4 * (a * x ^ 2 * L ^ 2) * (c / (x * L)) ^ 3 +
      10 * (c / (x * L)) * (a * x ^ 2 * L ^ 2) / (b * x ^ 2 * L)) + N ^ (3 / 4 : ℝ)) /
      (a * x ^ 2 * L ^ 2) ≤ e * θ / 10 ^ 7 := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have c0 := h.c0
  have c1 := h.c1
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have h1 : 20 * (N * (c / (x * L) + 4 * d0 * (c / (x * L)) + 4 * (a * x ^ 2 * L ^ 2) *
      (c / (x * L)) ^ 3 + 10 * (c / (x * L)) * (a * x ^ 2 * L ^ 2) / (b * x ^ 2 * L)) +
      N ^ (3 / 4 : ℝ)) / (a * x ^ 2 * L ^ 2) = 20 * (θ * (c / x) + 4 * θ * (d0 * c / x) +
      4 * θ * (a * c ^ 3 / x) + 10 * θ * (c * a * L / (b * x)) +
        N ^ (3 / 4 : ℝ) / (a * x ^ 2 * L ^ 2)) := by
    generalize N ^ (3 / 4 : ℝ) = w
    rw [h.hθ]; field_simp
  have k1 : c / x ≤ 1 / G := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := h.hx 1 0 (by norm_num) (by norm_num)
    simp only [pow_one, pow_zero, mul_one] at this
    nlinarith
  have k2 : d0 * c / x ≤ 1 / G := by
    rw [div_le_iff₀ (by positivity)]
    calc d0 * c ≤ d0 * 1 := by gcongr
      _ ≤ _ := by linarith
  have k3 : a * c ^ 3 / x ≤ 1 / G := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc a * c ^ 3 * G ≤ G * 1 ^ 3 * G := by gcongr; exact h.aG
      _ = G ^ 2 * L ^ 0 := by ring
      _ ≤ x := h.hx 2 0 (by norm_num) (by norm_num)
      _ = _ := by ring
  have k4 : c * a * L / (b * x) ≤ 1 / G := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc c * a * L * G ≤ 1 * G * L * G := by gcongr; exact h.aG
      _ = G ^ 2 * L ^ 1 := by ring
      _ ≤ x := h.hx 2 1 (by norm_num) (by norm_num)
      _ ≤ 1 * (b * x) := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left k1 t0.le
  have m2 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 4 * θ)
  have m3 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 4 * θ)
  have m4 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 10 * θ)
  have m5 := cif_pot h
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  rw [h1]
  rw [h.iG] at m1 m2 m3 m4 m5
  linarith

theorem cif_xi (h : Cifras δ ρ c e G x L N a b θ) (r : ℝ)
    (hr : r ≤ 1 / (2 * (a * x ^ 2 * L ^ 2))) :
    x * (2 * (√(400 * L * (x * N) / (a * x ^ 2 * L ^ 2)) +
      100 * (x * N) / (a * x ^ 2 * L ^ 2 * (b * x ^ 2 * L))) + 6 +
      r * (b * x ^ 2 * L * (3 * (8 / (b * x * L) * N / (b * x ^ 2 * L) + 40 * L)))) ≤
      e * θ / 10 ^ 5 := by
  have G1 : 0 < G := by linarith [h.G0]
  have t0 : 0 < θ := by nlinarith [h.θx, h.x0]
  have h1 := cif_d1 h
  have h2 := cif_Xi h r hr
  have h6 : x ≤ θ * (1 / G) := by
    rw [mul_one_div, le_div_iff₀ G1]; linarith [h.θx]
  rw [h.iG] at h6
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  rw [mul_add, mul_add]
  linarith

theorem cif_er (h : Cifras δ ρ c e G x L N a b θ) {n M K q ζ υ E d0 d1 d2 d3 d4 Ξ : ℝ}
    (hn : n = x * N) (hM : M = a * x ^ 2 * L ^ 2) (hK : K = b * x ^ 2 * L) (hζ : ζ = c / (x * L))
    (hυ : υ = 8 / (b * x * L)) (hE : E = e * N / L) (hd0 : d0 = √(40 * L * (ζ * M)))
    (hd1 : d1 = √(400 * L * n / M) + 100 * n / (M * K))
    (hd2 : d2 = d1 + 20 * (N * (ζ + 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K) +
      N ^ (3 / 4 : ℝ)) / M) (hd3 : d3 = 3 * (υ * N / K + 40 * L))
    (hd4 : d4 = 3 * (2 * n / K ^ 2 + 40 * L)) (hΞ : Ξ = 2 * d1 + 6 + q * K * d3 / n)
    (hq : M * q ≤ n / 2) :
    2 * d1 + 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) + d2 ≤
      E / (100 * M) ∧ 100 * M * Ξ ≤ N := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have n0 : 0 < n := by rw [hn]; positivity
  have M0 : 0 < M := by rw [hM]; positivity
  have K0 : 0 < K := by rw [hK]; positivity
  have hr : q / n ≤ 1 / (2 * (a * x ^ 2 * L ^ 2)) := by
    rw [← hM, div_le_div_iff₀ n0 (by positivity)]; linarith
  have h1 := cif_xi h _ hr
  have h2 := cif_Z h (q / n) d0 (hd0 ▸ Real.sqrt_nonneg _) (hd0 ▸ hζ ▸ hM ▸ cif_d0 h) hr
  have h3 := cif_d2 h d0 (hd0 ▸ Real.sqrt_nonneg _) (hd0 ▸ hζ ▸ hM ▸ cif_d0 h)
  have h4 := cif_d1 h
  rw [← hn, ← hM, ← hK, ← hd1, ← hυ, ← hd3] at h1
  rw [← hn, ← hM, ← hK, ← hυ, ← hd4] at h2
  rw [← hM, ← hK, ← hζ] at h3
  rw [← hn, ← hM, ← hK, ← hd1] at h4
  have h5 : q / n * (K * d3) = q * K * d3 / n := by ring
  rw [h5, ← hΞ] at h1
  have h6 : q / n * (2 * υ * M + d0) * (K ^ 2 * d4) / (5 * M) =
      K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) := by field_simp
  rw [h6] at h2
  have h7 : E / (100 * M) = e * θ / 100 := by
    rw [hE, hM, h.hθ]; field_simp
  have h8 : n / N = x := by rw [hn]; field_simp
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  have h11 : 0 ≤ d1 := by rw [hd1]; positivity
  have h12 : d1 ≤ x * d1 := le_mul_of_one_le_left h11 x0
  constructor
  · rw [h7, h8, hd2]
    linarith
  · by_cases hx : 0 ≤ Ξ
    · have h13 : Ξ ≤ x * Ξ := le_mul_of_one_le_left hx x0
      have h14 : M * Ξ ≤ M * (e * θ / 10 ^ 5) := by gcongr; linarith
      have h15 : M * (e * θ) ≤ N := by
        have e1 : e ≤ 1 := by nlinarith [h.ec, h.δ1, h.c1, h.δ0, h.c0]
        calc M * (e * θ) ≤ M * (1 * θ) := by gcongr
          _ = θ * (a * x ^ 2 * L ^ 2) * 1 := by rw [hM]; ring
          _ ≤ θ * (a * x ^ 2 * L ^ 2) * L := by gcongr
          _ = N := by rw [h.hθ]; ring
      linarith
    · have : 0 ≤ M * -Ξ := mul_nonneg M0.le (by linarith)
      linarith

theorem cif_er' (h : Cifras δ ρ c e G x L N a b θ) {n M K q ζ υ E d0 : ℝ}
    (hn : n = x * N) (hM : M = a * x ^ 2 * L ^ 2) (hK : K = b * x ^ 2 * L) (hζ : ζ = c / (x * L))
    (hυ : υ = 8 / (b * x * L)) (hE : E = e * N / L) (hd0 : d0 = √(40 * L * (ζ * M)))
    (hq : M * q ≤ n / 2) : 4 * υ * (M * q) + 4 * q * d0 + 10 ≤ E / 100 := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have M0 : 0 < M := by rw [hM]; positivity
  have M1 : 1 ≤ M := by
    rw [hM]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a0 (one_le_pow₀ x0))
      (one_le_pow₀ L1)
  have h1 : E = e * θ * M := by rw [hE, hM, h.hθ]; field_simp
  have h10 : 0 < e * θ := mul_pos h.e0 t0
  have h2 : υ * (M * q) ≤ e * θ * M * (4 / 10 ^ 9) := by
    have υ0 : 0 ≤ υ := by rw [hυ]; positivity
    refine (mul_le_mul_of_nonneg_left hq υ0).trans ?_
    have : υ * (n / 2) = 4 * θ * M * (1 / b) := by rw [hυ, hn, hM, h.hθ]; field_simp; ring
    rw [this]
    refine (mul_le_mul_of_nonneg_left h.ib (by positivity)).trans (le_of_eq ?_)
    ring
  have h3 : d0 ≤ x * (1 / G) := hd0 ▸ hζ ▸ hM ▸ cif_d0 h
  have d00 : 0 ≤ d0 := hd0 ▸ Real.sqrt_nonneg _
  have h4 : q * d0 ≤ e * θ * M / 10 ^ 27 := by
    have h5 : q ≤ n / 2 / M := by rw [le_div_iff₀ M0]; linarith
    have h6 : 0 ≤ n / 2 / M := by rw [hn]; positivity
    refine (mul_le_mul h5 h3 d00 h6).trans ?_
    have h7 : n / 2 / M * (x * (1 / G)) = θ * (x ^ 2 * L) / 2 * (1 / G) := by
      rw [hM, hn, h.hθ]; field_simp
    have h8 : x ^ 2 * L ≤ M := by
      rw [hM]
      calc x ^ 2 * L = 1 * x ^ 2 * L ^ 1 := by ring
        _ ≤ a * x ^ 2 * L ^ 2 := by gcongr; norm_num
    rw [h7, h.iG]
    have h9 : e * θ * (x ^ 2 * L) ≤ e * θ * M := by gcongr
    have : 0 ≤ e * θ * M := by positivity
    linarith
  have h5 : 10 ^ 27 ≤ e * θ * M := by
    have h6 : e * (G * x) ≤ e * θ := mul_le_mul_of_nonneg_left h.θx h.e0.le
    have h7 : e * G = 10 ^ 27 := by
      have := h.iG
      rw [div_eq_div_iff (by linarith) (by norm_num)] at this
      linarith
    have h8 : (10 : ℝ) ^ 27 * 1 ≤ 10 ^ 27 * x := by gcongr
    have h9 : e * θ * 1 ≤ e * θ * M := by gcongr
    have h11 : e * (G * x) = 10 ^ 27 * x := by rw [← h7]; ring
    linarith
  rw [h1]
  linarith

theorem cif_P0 (h : Cifras δ ρ c e G x L N a b θ) {M K ζ υ : ℝ}
    (hM : M = a * x ^ 2 * L ^ 2) (hK : K = b * x ^ 2 * L) (hζ : ζ = c / (x * L))
    (hυ : υ = 8 / (b * x * L)) (hK4 : 4 ≤ K) :
    M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 / (K - 2))) ≤ ρ := by
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have c0 := h.c0
  have h1 : 1 / (K - 2) ≤ 2 / K := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have ζ0 : 0 ≤ ζ := by rw [hζ]; positivity
  have h2 : M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 / (K - 2))) ≤
      a * c ^ 2 + (32 * c + 8 * c / x) * (a / b) := by
    have h3 : a * c ^ 2 + (32 * c + 8 * c / x) * (a / b) =
        M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 * (2 / K))) := by
      rw [hM, hζ, hυ, hK]; field_simp; ring
    rw [h3, show 2 / (K - 2) = 2 * (1 / (K - 2)) by ring]
    gcongr
  have h4 : a / b ≤ 2 * 10 ^ 9 := by rw [div_le_iff₀ (by linarith)]; exact h.ba
  have h5 : c / x ≤ c := div_le_self c0.le x0
  have h6 : (32 * c + 8 * c / x) * (a / b) ≤ (32 * c + 8 * c) * (2 * 10 ^ 9) := by
    gcongr
    exact div_le_self (by positivity) x0
  have h7 : a * c ^ 2 ≤ ρ / 2 := by
    refine le_of_mul_le_mul_left ?_ h.δ0
    calc δ * (a * c ^ 2) = 1000 * (e * a) * c := by linear_combination (-(a * c)) * h.ec
      _ ≤ 1000 * (2 * 10 ^ 18) * c :=
          mul_le_mul_of_nonneg_right (by linarith [h.a2]) c0.le
      _ = δ * (ρ / 2) := by linear_combination (1 / 2) * h.ce
  have h8 : ρ * δ ≤ ρ * (1 / 10) := mul_le_mul_of_nonneg_left h.δ1 h.ρ0.le
  have h9 := h.ce
  linarith [h.ρ0]

theorem cif_A (h : Cifras δ ρ c e G x L N a b θ) {n M K ζ υ E : ℝ}
    (hn : n = x * N) (hM : M = a * x ^ 2 * L ^ 2) (hK : K = b * x ^ 2 * L) (hζ : ζ = c / (x * L))
    (hυ : υ = 8 / (b * x * L)) (hE : E = e * N / L) :
    1000 * ζ ≤ δ ∧ 10 * υ ≤ ζ ∧ υ * N * K = 8 * n ∧ 10 ^ 4 ≤ K ∧ 100 ≤ ζ * K ∧
      10 ^ 5 * L * K ≤ M ∧ 10 ^ 5 * N ≤ n ∧ 10 ^ 6 * L * K ≤ n ∧ 10 ^ 6 * L * K ^ 2 ≤ N ∧
      10 ^ 7 * L ≤ δ ^ 2 * ζ * N ∧ 10 ^ 6 * L ≤ ζ * M := by
  have G0 := h.G0
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have c0 := h.c0
  have N0 : 0 < N := by
    have := h.hN 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    simp at this; linarith
  have x1 : G ≤ x := by simpa using h.hx 1 0 (by norm_num) (by norm_num)
  have x2 : G * L ≤ x := by simpa using h.hx 1 1 (by norm_num) (by norm_num)
  have ce : e ≤ c := by nlinarith [h.ec, h.δ1, h.e0, h.δ0]
  have ed : e ≤ δ := by nlinarith [h.ec, h.c1, h.δ0]
  have eG : e * G = 10 ^ 27 := by
    have := h.iG
    rw [div_eq_div_iff (by linarith) (by norm_num)] at this
    linarith
  have cb : 10 ^ 9 ≤ c * b := h.b1.trans (by gcongr)
  have ca : 10 ^ 18 ≤ c * a := h.a1.trans (by gcongr)
  have xL : 1 ≤ x * L := one_le_mul_of_one_le_of_one_le x0 L1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hζ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : e * G ≤ δ * (x * L) := mul_le_mul ed
      (x1.trans (le_mul_of_one_le_right (by linarith) L1)) (by linarith) h.δ0.le
    linarith [h.c1]
  · rw [hυ, hζ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 10 * 8 * (x * L) ≤ c * b * (x * L) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · rw [hυ, hK, hn]; field_simp
  · rw [hK]
    calc (10 : ℝ) ^ 4 ≤ G := by linarith
      _ ≤ L := h.L0
      _ = 1 * 1 ^ 2 * L := by ring
      _ ≤ b * x ^ 2 * L := by gcongr
  · have : ζ * K = c * b * x := by rw [hζ, hK]; field_simp
    rw [this]
    nlinarith
  · rw [hM, hK]
    calc 10 ^ 5 * L * (b * x ^ 2 * L) = 10 ^ 5 * b * (x ^ 2 * L ^ 2) := by ring
      _ ≤ a * (x ^ 2 * L ^ 2) := by gcongr; exact h.ab
      _ = _ := by ring
  · rw [hn]; gcongr; linarith
  · rw [hn, hK]
    refine le_trans ?_ (le_mul_of_one_le_left N0.le x0)
    refine le_trans ?_ (h.hN 2 2 2 (by norm_num) (by norm_num) (by norm_num))
    calc 10 ^ 6 * L * (b * x ^ 2 * L) ≤ G * L * (G * x ^ 2 * L) := by
          gcongr
          · linarith
          · exact h.bG
      _ = _ := by ring
  · rw [hK]
    refine le_trans ?_ (h.hN 3 4 3 (by norm_num) (by norm_num) (by norm_num))
    calc 10 ^ 6 * L * (b * x ^ 2 * L) ^ 2 ≤ G * L * (G * x ^ 2 * L) ^ 2 := by
          gcongr
          · linarith
          · exact h.bG
      _ = _ := by ring
  · have h1 : δ ^ 2 * ζ * N = δ ^ 2 * c * N / (x * L) := by rw [hζ]; field_simp
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 1 ≤ δ ^ 2 * c * G ^ 3 := by
      calc (1 : ℝ) ≤ (e * G) ^ 3 := by rw [eG]; norm_num
        _ = e ^ 2 * e * G ^ 3 := by ring
        _ ≤ δ ^ 2 * c * G ^ 3 := by
          have e0 := h.e0
          gcongr
    have h3 := h.hN 4 1 2 (by norm_num) (by norm_num) (by norm_num)
    have h0 := h.δ0
    calc 10 ^ 7 * L * (x * L) ≤ G * L * (x * L) := by gcongr; linarith
      _ = G * L ^ 2 * x * 1 := by ring
      _ ≤ G * L ^ 2 * x * (δ ^ 2 * c * G ^ 3) := by gcongr
      _ = δ ^ 2 * c * (G ^ 4 * x ^ 1 * L ^ 2) := by ring
      _ ≤ δ ^ 2 * c * N := by gcongr
  · have : ζ * M = c * a * x * L := by rw [hζ, hM]; field_simp
    rw [this]
    calc 10 ^ 6 * L = 10 ^ 6 * 1 * L := by ring
      _ ≤ c * a * x * L := by gcongr; linarith

theorem cif_M (h : Cifras δ ρ c e G x L N a b θ) {M E : ℝ} (hM : M = a * x ^ 2 * L ^ 2)
    (hE : E = e * N / L) : 10 ^ 4 * M ≤ E ∧ E ≤ e * N := by
  have G0 := h.G0
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have e0 := h.e0
  have t0 : 0 < θ := by nlinarith [h.θx]
  have N0 : 0 < N := by rw [h.hθ]; positivity
  have eG : e * G = 10 ^ 27 := by
    have := h.iG
    rw [div_eq_div_iff (by linarith) (by norm_num)] at this
    linarith
  constructor
  · have h1 : E = e * θ * M := by rw [hE, hM, h.hθ]; field_simp
    have M0 : 0 < M := by rw [hM]; positivity
    rw [h1]
    gcongr
    calc (10 : ℝ) ^ 4 ≤ e * (G * 1) := by rw [mul_one, eG]; norm_num
      _ ≤ e * (G * x) := by gcongr
      _ ≤ e * θ := by gcongr; exact h.θx
  · rw [hE]; exact div_le_self (by positivity) L1

end Cuentas

section Resto
variable {δ ρ c e G x L N a b θ : ℝ}

theorem cif_B (h : Cifras δ ρ c e G x L N a b θ) {n M K ζ υ E q Q J m : ℝ}
    (hn : n = x * N) (hM : M = a * x ^ 2 * L ^ 2) (hK : K = b * x ^ 2 * L) (hζ : ζ = c / (x * L))
    (hυ : υ = 8 / (b * x * L)) (hE : E = e * N / L) (Q1 : δ / 20 * N ≤ Q)
    (Q2 : Q ≤ δ / 20 * N + M) (q1 : Q + M * q ≤ n / 2) (q2 : n ≤ 2 * (Q + M * q) + 1)
    (J0 : 0 ≤ J) (J2 : M * J ≤ 2 * E + M) (m2 : m ≤ 22 * (n / K) + N * J / q + 1) (N1 : 1 ≤ N) :
    0 < q ∧ 10 * n ≤ 21 * (M * q) ∧ 400 * q ≤ δ * ζ * N ∧
      |2 * Q + 2 * ζ * (M * q) + E - δ / 10 * N| ≤ ρ * N ∧ 10 * (M * J) ≤ 21 * E ∧
      40 * m ≤ δ * ζ * N ∧ 200 * (M * J) * L ≤ ρ * N ∧ 100 * q * L ≤ ζ * N ∧
      Q ≤ δ / 19 * N := by
  obtain ⟨-, -, -, -, -, -, A1, -, -, A2, -⟩ := cif_A h hn hM hK hζ hυ hE
  obtain ⟨M1, M2⟩ := cif_M h hM hE
  have G1 : 1 ≤ G := by linarith [h.G0]
  have L1 : 1 ≤ L := G1.trans h.L0
  have x0 := h.x0
  have a0 := h.a0
  have b0 := h.b0
  have c0 := h.c0
  have e0 := h.e0
  have d0 := h.δ0
  have r0 := h.ρ0
  have M0 : 0 < M := by rw [hM]; positivity
  have ζ0 : 0 < ζ := by rw [hζ]; positivity
  have ce : e ≤ c := by nlinarith [h.ec, h.δ1, h.e0, h.δ0]
  have ca : 10 ^ 18 ≤ c * a := h.a1.trans (by gcongr)
  have w1 : 10 ^ 21 * (c * N) ≤ ρ * δ * N := by
    have : 10 ^ 21 * c ≤ ρ * δ := by linarith [h.ce]
    calc _ = 10 ^ 21 * c * N := by ring
      _ ≤ _ := by gcongr
  have w2 : e * N ≤ c * N := by gcongr
  have w3 : ρ * δ * N ≤ ρ * (1 / 10) * N := by gcongr; exact h.δ1
  have w4 : ρ * δ * N ≤ 1 * δ * N := by gcongr; linarith [h.ρ1, h.δ1]
  have w5 : 0 < δ * N := by positivity
  have w6 : 0 < ρ * N := by positivity
  have w7 : δ * N ≤ 1 / 10 * N := by gcongr; exact h.δ1
  have qa : 10 * n ≤ 21 * (M * q) := by linarith
  have n0 : 0 < n := by linarith
  have q0 : 0 < q := (mul_pos_iff_of_pos_left M0).1 (by linarith)
  have hJ : 10 * (M * J) ≤ 21 * E := by linarith
  have e1 : δ * ζ * N * M = 1000 * (e * a) * L * n := by
    have : δ * ζ * N * M = δ * c * a * x * L * N := by rw [hζ, hM]; field_simp
    rw [this, ← h.ec, hn]; ring
  have e2 : ζ * N * M = c * a * L * n := by rw [hζ, hM, hn]; field_simp
  have e3 : δ * ζ * N = 1000 * (e * (N / (x * L))) := by
    have : δ * ζ * N = δ * c * (N / (x * L)) := by rw [hζ]; field_simp
    rw [this, ← h.ec]; ring
  have Y0 : 0 < N / (x * L) := by positivity
  refine ⟨q0, qa, ?_, ?_, hJ, ?_, ?_, ?_, by linarith⟩
  · refine le_of_mul_le_mul_right ?_ M0
    rw [e1]
    calc 400 * q * M ≤ 1000 * 1 * 1 * n := by linarith
      _ ≤ 1000 * (e * a) * L * n := by gcongr; linarith [h.a1]
  · have h1 : ζ * (M * q) ≤ c * N := by
      calc ζ * (M * q) ≤ ζ * n := by gcongr; linarith
        _ = c * N / L := by rw [hζ, hn]; field_simp
        _ ≤ c * N := div_le_self (by positivity) L1
    have h2 : 0 ≤ ζ * (M * q) := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have h1 : n / K = N / (x * L) * (1 / b) := by rw [hn, hK]; field_simp
    have h2 := mul_le_mul_of_nonneg_left h.ib Y0.le
    have h3 : N * J / q ≤ 21 * (M * J) / (10 * x) := by
      rw [div_le_div_iff₀ q0 (by positivity)]
      calc N * J * (10 * x) = 10 * n * J := by rw [hn]; ring
        _ ≤ 21 * (M * q) * J := by gcongr
        _ = _ := by ring
    have h4 : 21 * (M * J) / (10 * x) ≤ 21 * (21 / 10 * E) / (10 * x) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h5 : 21 * (21 / 10 * E) / (10 * x) = 441 / 100 * (e * (N / (x * L))) := by
      rw [hE]; field_simp; ring
    have h6 : δ ^ 2 * ζ * N ≤ 1 * (δ * ζ * N) := by
      have : 0 ≤ δ * ζ * N := by positivity
      calc δ ^ 2 * ζ * N = δ * (δ * ζ * N) := by ring
        _ ≤ 1 * (δ * ζ * N) := by gcongr; linarith [h.δ1]
    rw [e3] at h6 ⊢
    rw [h1] at m2
    linarith
  · have h1 : E * L = e * N := by rw [hE]; field_simp
    have h2 : M * J * L ≤ 21 / 10 * E * L :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · refine le_of_mul_le_mul_right ?_ M0
    rw [e2]
    calc 100 * q * L * M = 100 * (M * q) * L := by ring
      _ ≤ 100 * n * L := by gcongr; linarith
      _ = 100 * L * n := by ring
      _ ≤ c * a * L * n := by gcongr; linarith

end Resto

theorem numeros (δ κ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) (hκ : 0 < κ) :
    ∃ Λ : ℝ, ∀ n N : ℕ, Grande Λ n N → ∃ (M K q Q m J : ℕ) (ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ),
      Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ ∧ 4 * ρ ≤ κ ∧ δ / 20 * (N : ℝ) ≤ Q ∧
        (Q : ℝ) ≤ δ / 19 * N := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min δ κ / 100 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρ1 : ρ ≤ δ / 100 := by rw [hρ]; gcongr; exact min_le_left _ _
  have ρκ : 4 * ρ ≤ κ := by rw [hρ]; linarith [min_le_right δ κ]
  obtain ⟨c, hc⟩ : ∃ c, c = ρ * δ / (4 * 10 ^ 21) := ⟨_, rfl⟩
  have ce : 4 * 10 ^ 21 * c = ρ * δ := by rw [hc]; field_simp
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = δ * c / 1000 := ⟨_, rfl⟩
  have ec : 1000 * e = δ * c := by rw [he]; field_simp
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by nlinarith
  obtain ⟨G, hG⟩ : ∃ G, G = 10 ^ 27 / e := ⟨_, rfl⟩
  have eG : e * G = 10 ^ 27 := by rw [hG]; field_simp
  have G0 : 0 < G := by rw [hG]; positivity
  have G1 : 1 ≤ G := by
    rw [hG, one_le_div e0]; exact e1.trans (by norm_num)
  refine ⟨G ^ 8, fun n N ⟨g1, g2, g3⟩ => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
  rw [← hL] at g1 g2 g3
  have L0 : G ≤ L := (le_self_pow₀ G1 (by norm_num)).trans g1
  have L1 : 1 ≤ L := G1.trans L0
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hL; simp at hL; linarith
    · exact h
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at g3
      have : 0 < G ^ 8 * (n * L) ^ 5 := by positivity
      norm_num at g3
      linarith
    · exact h
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n / N := ⟨_, rfl⟩
  have hn : (n : ℝ) = x * N := by rw [hx]; field_simp
  have x1 : G ^ 8 * L ^ 10 ≤ x := by rw [hx, le_div_iff₀ N0']; exact g2
  have x0 : 1 ≤ x := le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ G1)
    (one_le_pow₀ L1)) x1
  have hN : G ^ 8 * x ^ 5 * L ^ 5 ≤ N := by
    refine le_of_mul_le_mul_right ?_ (pow_pos N0' 5)
    calc _ = G ^ 8 * (n * L) ^ 5 := by rw [hn]; ring
      _ ≤ (N : ℝ) ^ 6 := g3
      _ = _ := by ring
  obtain ⟨k, hk⟩ : ∃ k, k = 10 ^ 9 / e * (x ^ 2 * L) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 ^ 18 / e * (x ^ 2 * L ^ 2) := ⟨_, rfl⟩
  have x2 : 1 ≤ x ^ 2 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ x0) L1
  have x3 : 1 ≤ x ^ 2 * L ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ x0) (one_le_pow₀ L1)
  have k2 : 10 ^ 9 ≤ k := by
    rw [hk]
    calc (10 : ℝ) ^ 9 = 10 ^ 9 / 1 * 1 := by norm_num
      _ ≤ 10 ^ 9 / e * (x ^ 2 * L) := by gcongr
  have μ1 : 10 ^ 18 ≤ μ := by
    rw [hμ]
    calc (10 : ℝ) ^ 18 = 10 ^ 18 / 1 * 1 := by norm_num
      _ ≤ 10 ^ 18 / e * (x ^ 2 * L ^ 2) := by gcongr
  obtain ⟨K, Kev, K1, K2⟩ : ∃ K : ℕ, Even K ∧ k ≤ K ∧ (K : ℝ) ≤ 2 * k := by
    refine ⟨2 * ⌈k / 2⌉₊, even_two_mul _, ?_, ?_⟩
    · push_cast; linarith [Nat.le_ceil (k / 2)]
    · push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ k / 2 by linarith)]
  obtain ⟨M, M1, M2⟩ : ∃ M : ℕ, μ ≤ M ∧ (M : ℝ) ≤ 2 * μ :=
    ⟨⌈μ⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ μ by linarith)]⟩
  have K0 : (0 : ℝ) < K := by linarith
  have M0 : (0 : ℝ) < M := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M / (x ^ 2 * L ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = K / (x ^ 2 * L) := ⟨_, rfl⟩
  have hM : (M : ℝ) = a * x ^ 2 * L ^ 2 := by rw [ha]; field_simp
  have hK : (K : ℝ) = b * x ^ 2 * L := by rw [hb]; field_simp
  have h := cifras h0 h1 ρ0 ρ1 ce ec eG (a := a) (b := b)
    (by
      rw [ha, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc 10 ^ 18 * (x ^ 2 * L ^ 2) = e * μ := by rw [hμ]; field_simp
        _ ≤ e * M := by gcongr)
    (by
      rw [ha, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc e * M ≤ e * (2 * μ) := by gcongr
        _ = _ := by rw [hμ]; field_simp)
    (by
      rw [hb, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc 10 ^ 9 * (x ^ 2 * L) = e * k := by rw [hk]; field_simp
        _ ≤ e * K := by gcongr)
    (by
      rw [hb, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc e * K ≤ e * (2 * k) := by gcongr
        _ = _ := by rw [hk]; field_simp) L0 x1 hN
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = c / (x * L) := ⟨_, rfl⟩
  obtain ⟨υ, hυ⟩ : ∃ υ, υ = 8 / (b * x * L) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = e * N / L := ⟨_, rfl⟩
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11⟩ := cif_A h hn hM hK hζ hυ hE
  obtain ⟨M3, M4⟩ := cif_M h hM hE
  have E0 : 0 < E := by rw [hE]; positivity
  have ζ0 : 0 < ζ := by rw [hζ]; positivity
  have b0 := h.b0
  have υ0 : 0 < υ := by rw [hυ]; positivity
  have P1 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
  have P2 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have dN : δ * N ≤ 1 / 10 * N := by gcongr
  have dN0 : 0 < δ * N := by positivity
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, (M : ℝ) * q ≤ (n / 2 : ℕ) - δ / 20 * N ∧
      ((n / 2 : ℕ) - δ / 20 * N : ℝ) ≤ M * q + M := by
    refine ⟨⌊((n / 2 : ℕ) - δ / 20 * N : ℝ) / M⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ ((n / 2 : ℕ) - δ / 20 * N : ℝ) / M from
        div_nonneg (by linarith) M0.le)
      rw [le_div_iff₀ M0] at this
      linarith
    · have := (Nat.lt_floor_add_one (((n / 2 : ℕ) - δ / 20 * N : ℝ) / M)).le
      rw [div_le_iff₀ M0] at this
      linarith
  have hq3 : M * q ≤ n / 2 := by
    have : (M : ℝ) * q ≤ (n / 2 : ℕ) := by linarith
    exact_mod_cast this
  obtain ⟨Q, hQ⟩ : ∃ Q, Q + M * q = n / 2 := ⟨n / 2 - M * q, Nat.sub_add_cancel hq3⟩
  have hQ' : (Q : ℝ) + M * q = (n / 2 : ℕ) := by exact_mod_cast hQ
  obtain ⟨J, J1, J2⟩ : ∃ J : ℕ, 2 * E ≤ M * J ∧ (M : ℝ) * J ≤ 2 * E + M := by
    refine ⟨⌈2 * E / M⌉₊, ?_, ?_⟩
    · have := Nat.le_ceil (2 * E / M)
      rw [div_le_iff₀ M0] at this
      linarith
    · have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * E / M by positivity)).le
      have := mul_le_mul_of_nonneg_left this M0.le
      rwa [mul_add, mul_div_cancel₀ _ M0.ne', mul_one] at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈22 * ((n : ℝ) / K) + N * J / q⌉₊ := ⟨_, rfl⟩
  have m1 : 22 * ((n : ℝ) / K) + N * J / q ≤ m := hm ▸ Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 22 * ((n : ℝ) / K) + N * J / q + 1 :=
    hm ▸ (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨B0, B1, B2, B3, B4, B5, B6, B7, B8⟩ := cif_B h hn hM hK hζ hυ hE (Q := Q) (q := q)
    (J := J) (m := m) (by linarith) (by linarith) (by linarith) (by linarith) (Nat.cast_nonneg _)
    J2 m2 N1
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = √(40 * L * (ζ * M)) := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = √(400 * L * n / M) + 100 * n / (M * K) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = d1 + 20 * (N * (ζ + 4 * d0 * ζ + 4 * M * ζ ^ 3 +
    10 * ζ * M / K) + (N : ℝ) ^ (3 / 4 : ℝ)) / M := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d3, d3 = 3 * (υ * N / K + 40 * L) := ⟨_, rfl⟩
  obtain ⟨d4, hd4⟩ : ∃ d4, d4 = 3 * (2 * n / (K : ℝ) ^ 2 + 40 * L) := ⟨_, rfl⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = 2 * d1 + 6 + q * K * d3 / n := ⟨_, rfl⟩
  have hq4 : (M : ℝ) * q ≤ n / 2 := by linarith
  obtain ⟨C1, C2⟩ := cif_er h hn hM hK hζ hυ hE hd0 hd1 hd2 hd3 hd4 hΞ hq4
  have C3 := cif_er' h hn hM hK hζ hυ hE hd0 hq4
  have C4 := cif_P0 h hM hK hζ hυ (by linarith)
  have L2 : (0 : ℝ) < L := by linarith
  have d00 : 0 < d0 := by rw [hd0]; positivity
  have d10 : 0 < d1 := by rw [hd1]; positivity
  have s0 : 40 * L * (ζ * M) ≤ d0 ^ 2 := by rw [hd0, Real.sq_sqrt (by positivity)]
  have s1 : √(400 * L * n / M) ≤ d1 := by rw [hd1]; exact le_add_of_nonneg_right (by positivity)
  have s2 : 100 * (n : ℝ) / (M * K) ≤ d1 := by
    rw [hd1]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have L3 : 10 ^ 27 ≤ L := h.G0.trans L0
  have s3 : 100 * d0 ≤ ζ * M := by
    have : d0 ≤ ζ * M / 100 := by
      rw [hd0, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc 40 * L * (ζ * M) ≤ ζ * M / 10000 * (ζ * M) := by gcongr; linarith
        _ = _ := by ring
    linarith
  have s4 : (M : ℝ) * d1 ≤ n := by
    have t1 : √(400 * L * n / M) ≤ n / 2 / M := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, div_le_div_iff₀ M0 (by positivity)]
      have t2 : 1600 * L * M ≤ n := by
        have : L * M ≤ n / 10 ^ 5 := by
          have u1 : L * M ≤ L * (E / 10 ^ 4) := by gcongr; linarith
          have u2 : L * E = e * N := by rw [hE]; field_simp
          have u3 : e * N ≤ 1 * N := by gcongr
          linarith
        linarith
      calc 400 * L * n * M ^ 2 = 1600 * L * M * (n / 4 * M) := by ring
        _ ≤ n * (n / 4 * M) := by gcongr
        _ = _ := by ring
    have t3 : 100 * (n : ℝ) / (M * K) ≤ n / 2 / M := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 100 * (n : ℝ) * (2 * M) = 200 * (n * M) := by ring
        _ ≤ K * (n * M) := by gcongr; linarith
        _ = _ := by ring
    calc (M : ℝ) * d1 ≤ M * (n / 2 / M + n / 2 / M) := by rw [hd1]; gcongr
      _ = n := by field_simp; norm_num
  have s5 : 400 * L * n ≤ M * d1 ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) s1 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ M0] at this
    linarith
  have s6 : 100 * (n : ℝ) ≤ M * K * d1 := by
    rw [div_le_iff₀ (by positivity)] at s2; linarith
  have s7 : 22 * ((n : ℝ) / K) * q + N * J ≤ m * (q : ℝ) := by
    have := mul_le_mul_of_nonneg_right m1 B0.le
    rwa [add_mul, div_mul_cancel₀ _ B0.ne'] at this
  subst hL
  exact ⟨M, K, q, Q, m, J, ζ, υ, ρ, E, 2 * Q + 2 * ζ * (M * q) + E, d0, d1, d2, d3, d4, Ξ,
    { δ0 := h0, δ1 := h1, ρ0 := ρ0, ρ1 := ρ1, ζ0 := ζ0, ζ1 := A1, υ0 := υ0, υ1 := A2, υK := A3
      Kev := Kev, K1 := by exact_mod_cast A4
      Kζ := A5, MK := A6, nN := by exact_mod_cast A7
      Lg := by linarith
      nK := A8, NK := A9, ζN := A10, ζM := A11, d0p := d00, d0a := s0, d0b := s3, d1p := d10
      d1a := s5, d1b := s4, d1c := s6, d2a := hd2.ge, d3a := hd3.ge, d4a := hd4.ge, qQ := hQ
      qa := by exact_mod_cast B1
      qb := B2, Da := rfl, Db := B3, Ea := M3, er := C1, er' := C3, Ξa := hΞ.ge, Ξb := C2
      ma := s7, mb := B5, Ja := J1, Jb := B4, h1 := B6, h2 := B7, P0 := C4 },
    ρκ, by linarith, B8⟩

end

section

theorem juntaE {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a)
    (h1 : ∀ i, ∑ a, p i a = 1) (l : List ((I → A) → Prop)) (h : ∀ E ∈ l, pr p E ≤ 1 / 20)
    (hl : l.length < 20) : ∃ ω, 0 < ∏ i, p i (ω i) ∧ ∀ E ∈ l, ¬ E ω := by
  obtain ⟨ω, h2, h3⟩ := exists_good p h0 h1 (fun j : Fin l.length => l.get j) (1 / 20)
    (fun j => h _ (l.get_mem j)) (by
      have : (l.length : ℝ) < 20 := by exact_mod_cast hl
      simp only [Fintype.card_fin]; linarith)
  refine ⟨ω, h2, fun E hE => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hE
  exact h3 j

section Cuenta
variable {V Γ A J : Type*} [Fintype V] [Fintype Γ] [Fintype A] [Fintype J] {n : ℕ}

theorem evN (hn : 100 ≤ Real.log n) (w : V → A → ℝ) (h0 : ∀ v a, 0 ≤ w v a)
    (h1 : ∀ v, ∑ a, w v a = 1) (hJ : Fintype.card J ≤ 4 * n ^ 5) (S : J → Prop)
    (W : J → Finset V) (Q : J → (Γ → A) → Prop) [∀ j, DecidablePred (Q j)] (μ : J → ℝ) (B D : ℝ)
    (hμ : ∀ j, S j → ∑ v ∈ W j, ∑ a, fil w v a * (if Q j a then 1 else 0) = μ j) (hB : 0 < B)
    (hμB : ∀ j, S j → μ j ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B)
    (hL : 40 * Real.log n * B ≤ D ^ 2) :
    pr (fil w) (fun ω : V → Γ → A => ∃ j, S j ∧ D ≤ |(#{v ∈ W j | Q j (ω v)} : ℝ) - μ j|) ≤
      1 / 20 := by
  have := evC hn w h0 h1 hJ S W (fun j _ a => if Q j a then 1 else 0)
    (fun j v a => by split_ifs <;> simp) (fun j v a => by split_ifs <;> simp) μ B D hμ hB hμB hD
    hDB hL
  simpa only [sum_boole] using this

theorem evG (hn : 100 ≤ Real.log n) (w : V → A → ℝ) (h0 : ∀ v a, 0 ≤ w v a)
    (h1 : ∀ v, ∑ a, w v a = 1) (hV : Fintype.card V ≤ n) (S : V → Prop) (Q : A → Prop)
    [DecidablePred Q] (μ : V → ℝ) (B D : ℝ)
    (hμ : ∀ v, S v → Fintype.card Γ * ∑ x with Q x, w v x = μ v) (hB : 0 < B)
    (hμB : ∀ v, S v → μ v ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B)
    (hL : 40 * Real.log n * B ≤ D ^ 2) :
    pr (fil w) (fun ω : V → Γ → A => ∃ v, S v ∧ D ≤ |(#{i | Q (ω v i)} : ℝ) - μ v|) ≤ 1 / 20 := by
  have := evF (Γ := Γ) hn w h0 h1 hV S Q μ B D (fun v hv => by rw [← hμ v hv]; congr!) hB hμB hD hDB hL
  convert this

theorem mar1 (w : V → A → ℝ) (h1 : ∀ v, ∑ a, w v a = 1) (v : V) (g : Γ) (Q : A → Prop)
    [DecidablePred Q] :
    ∑ a : Γ → A, fil w v a * (if Q (a g) then 1 else 0) = ∑ x with Q x, w v x := by
  convert marg1 w h1 v g Q

theorem mar2 (w : V → A → ℝ) (h1 : ∀ v, ∑ a, w v a = 1) (v : V) {g g' : Γ} (hg : g ≠ g')
    (Q Q' : A → Prop) [DecidablePred Q] [DecidablePred Q'] :
    ∑ a : Γ → A, fil w v a * (if Q (a g) ∧ Q' (a g') then 1 else 0) =
      (∑ x with Q x, w v x) * ∑ x with Q' x, w v x := by
  convert marg2 w h1 v hg Q Q'

end Cuenta

theorem uno2 {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) (hab : a ≠ b) (f : Fin (K + 1) → ℝ) :
    ∑ x : Fin (K + 1) with x.1 = a ∨ x.1 = b, f x = f ⟨a, by omega⟩ + f ⟨b, by omega⟩ := by
  rw [filter_or, sum_union, uno ha, uno hb]
  rw [disjoint_filter]; rintro x _ h1 h2; exact hab (h1.symm.trans h2)

noncomputable def ww {V : Type} (K : ℕ) (ζ υ : ℝ) (T : Finset V) (v : V) : Fin (K + 1) → ℝ :=
  if v ∈ T then wT K ζ υ else wS K

section Peso
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ} {V : Type}
  {T : Finset V}

theorem ww_o (v : V) : ww K ζ υ T v = wS K ∨ ww K ζ υ T v = wT K ζ υ := by
  unfold ww; split_ifs <;> simp

theorem ww0 (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (v : V) (x : Fin (K + 1)) :
    0 ≤ ww K ζ υ T v x := by
  have hK := P.K1; have h1 := P.ζ0; have h2 := P.υ0; have h3 := P.υ1; have h4 := P.dat.ζ4
  rcases ww_o (K := K) (ζ := ζ) (υ := υ) (T := T) v with h | h <;> rw [h]
  · exact wS0 (by omega) x
  · exact wT0 (by omega) h1.le h2.le (by linarith) x

theorem ww1 (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (v : V) :
    ∑ x, ww K ζ υ T v x = 1 := by
  have hK := P.K1
  rcases ww_o (K := K) (ζ := ζ) (υ := υ) (T := T) v with h | h <;> rw [h]
  · exact wS1 (by omega)
  · exact wT1 (by omega)

theorem ww_inn (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (v : V) :
    ∃ π : ℝ, 0.99 / K ≤ π ∧ π ≤ 1.01 / K ∧
      ∀ x : Fin (K + 1), inn K x → ww K ζ υ T v x = π := by
  have d := P.dat
  rcases ww_o (K := K) (ζ := ζ) (υ := υ) (T := T) v with h | h
  · exact ⟨_, d.s1, d.s2, fun x hx => by rw [h]; simp [wS, hx]⟩
  · exact ⟨_, d.t1, d.t2.trans (by gcongr; norm_num), fun x hx => by rw [h]; exact wT_inn hx⟩

theorem ww_T {t : V} (ht : t ∈ T) : ww K ζ υ T t = wT K ζ υ := by
  unfold ww; rw [ite_eq_left ht]

theorem ww_S {s : V} (hs : s ∉ T) : ww K ζ υ T s = wS K := by
  unfold ww; rw [ite_eq_right hs]

theorem wT_0 : wT K ζ υ ⟨0, by omega⟩ = ζ := by simp [wT]

theorem wT_b {l : ℕ} (hl : l ≤ K) (h0 : l ≠ 0) (h : l = 1 ∨ l = K) :
    wT K ζ υ ⟨l, by omega⟩ = υ := by simp [wT, h0, h]

end Peso

section Even
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
  (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V] [Fintype Γ]
  (hM : Fintype.card Γ = M) (T : Finset V) (hV : Fintype.card V = n) (hT : #T = N)

include P hM hV

theorem ev1 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ v, v ∈ T ∧
    d0 ≤ |(#{i | (ω v i).1 = 0} : ℝ) - ζ * M|) ≤ 1 / 20 := by
  have hz := P.ζ0; have hd := P.d0p; have hb := P.d0b
  have M0 : (0 : ℝ) < M := by exact_mod_cast P.dat.M1
  have zM : 0 < ζ * M := by positivity
  exact evG P.Lg _ (ww0 P) (ww1 P) hV.le (· ∈ T) (fun x => x.1 = 0) (fun _ => ζ * M) (ζ * M) d0
    (fun v hv => by rw [hM, ww_T hv, uno (Nat.zero_le _), wT_0]; ring) zM (fun _ _ => le_rfl) hd.le
    (by linarith) P.d0a

theorem ev2 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ v, v ∈ T ∧
    d0 ≤ |(#{i | (ω v i).1 = 1 ∨ (ω v i).1 = K} : ℝ) - 2 * υ * M|) ≤ 1 / 20 := by
  have hz := P.ζ0; have hd := P.d0p; have hb := P.d0b; have hK := P.K1
  have M0 : (0 : ℝ) < M := by exact_mod_cast P.dat.M1
  have zM : 0 < ζ * M := by positivity
  have uM : 10 * υ * M ≤ ζ * M := mul_le_mul_of_nonneg_right P.υ1 M0.le
  exact evG P.Lg _ (ww0 P) (ww1 P) hV.le (· ∈ T) (fun x => x.1 = 1 ∨ x.1 = K)
    (fun _ => 2 * υ * M) (ζ * M) d0
    (fun v hv => by
      rw [hM, ww_T hv, uno2 (by omega) le_rfl (by omega), wT_b (by omega) (by omega) (.inl rfl),
        wT_b le_rfl (by omega) (.inr rfl)]
      ring) zM (fun _ _ => by linarith) hd.le (by linarith) P.d0a

theorem ev3 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ v,
    5 * (M : ℝ) < K * #{i | (ω v i).1 = 2 ∨ (ω v i).1 + 1 = K}) ≤ 1 / 20 := by
  have hK := P.K1
  have d := P.dat
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have hL := P.Lg
  obtain ⟨x, hx⟩ : ∃ x, x = (M : ℝ) / K := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have hxK : K * x = M := by rw [hx]; field_simp
  have xL := d.ML
  rw [← hx] at xL
  have key : ∀ v : V, ∑ y : Fin (K + 1) with y.1 = 2 ∨ y.1 + 1 = K, ww K ζ υ T v y ≤ 2.02 / K :=
    fun v => by
    obtain ⟨π, -, h2, h3⟩ := ww_inn (T := T) P v
    have e : ∑ y : Fin (K + 1) with y.1 = 2 ∨ y.1 + 1 = K, ww K ζ υ T v y =
        ∑ y : Fin (K + 1) with y.1 = 2 ∨ y.1 = K - 1, ww K ζ υ T v y :=
      sum_congr (filter_congr fun y _ => by omega) fun _ _ => rfl
    have e2 : inn K 2 := by unfold inn; omega
    have e3 : inn K (K - 1) := by unfold inn; omega
    rw [e, uno2 (by omega) (by omega) (by omega), h3 ⟨2, by omega⟩ e2, h3 ⟨K - 1, by omega⟩ e3]
    calc π + π ≤ 1.01 / K + 1.01 / K := add_le_add h2 h2
      _ = _ := by ring
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evG P.Lg _ (ww0 P) (ww1 P) hV.le (fun _ : V => True) (fun y => y.1 = 2 ∨ y.1 + 1 = K)
      (fun v => M * ∑ y : Fin (K + 1) with y.1 = 2 ∨ y.1 + 1 = K, ww K ζ υ T v y) (2.1 * x)
      (2.5 * x) (fun v _ => by rw [hM]) (by positivity) (fun v _ => ?_) (by positivity)
      (by linarith) ?_)
  · obtain ⟨v, hv⟩ := h
    refine ⟨v, trivial, le_trans ?_ (le_abs_self _)⟩
    have h1 : M * ∑ y : Fin (K + 1) with y.1 = 2 ∨ y.1 + 1 = K, ww K ζ υ T v y ≤ 2.02 * x := by
      refine (mul_le_mul_of_nonneg_left (key v) M0.le).trans_eq ?_
      rw [hx]; ring
    have h2 : 5 * x < #{i | (ω v i).1 = 2 ∨ (ω v i).1 + 1 = K} := by
      rw [← hxK] at hv
      exact lt_of_mul_lt_mul_left (by linarith) K0.le
    linarith
  · refine (mul_le_mul_of_nonneg_left (key v) M0.le).trans ?_
    calc M * (2.02 / K) = 2.02 * x := by rw [hx]; ring
      _ ≤ _ := by linarith
  · have := mul_le_mul_of_nonneg_right xL x0.le
    nlinarith

theorem ev4 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : V × V, j.1 ≠ j.2 ∧
    bien M (ω j.2) ∧ ¬ (3 * (M : ℝ) ≤ 2 * K * avr (ω j.2) (ω j.1) ∧
      2 * K * (avr (ω j.2) (ω j.1) : ℝ) ≤ 5 * M)) ≤ 1 / 20 := by
  have hK := P.K1
  have d := P.dat
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have hL := P.Lg
  obtain ⟨x, hx⟩ : ∃ x, x = (M : ℝ) / K := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have hxK : K * x = M := by rw [hx]; field_simp
  have xL := d.ML
  rw [← hx] at xL
  refine evP P.Lg _ (ww0 P) (ww1 P) hV.le (fun r a : Γ → Fin (K + 1) => bien M r ∧
    ¬ (3 * (M : ℝ) ≤ 2 * K * avr r a ∧ 2 * K * (avr r a : ℝ) ≤ 5 * M)) fun u r => ?_
  by_cases hr : bien M r
  · obtain ⟨π, h1, h2, h3⟩ := ww_inn (T := T) P u
    have e : ∑ i, ∑ x with vec K (r i) x.1, ww K ζ υ T u x = π * (2 * ci r - bo r) := by
      have e2 := congrArg (fun z : ℕ => (z : ℝ)) (suma_ci (by omega) r)
      push_cast at e2
      rw [sum_congr rfl fun i _ => suma_cs _ π h3 _, ← mul_sum]
      congr 1; linarith
    obtain ⟨r1, r2⟩ := hr
    have c1 : (ci r : ℝ) ≤ M := by exact_mod_cast ci_le hM r
    have c0 : (0 : ℝ) ≤ bo r := Nat.cast_nonneg _
    have b1 : (bo r : ℝ) ≤ 5 * x := by
      rw [← hxK] at r2
      exact le_of_mul_le_mul_left (by linarith) K0
    have xM : 10 ^ 4 * x ≤ M := by rw [← hxK]; exact mul_le_mul_of_nonneg_right d.K4 x0.le
    have p1 : π * M ≤ 1.01 * x := by
      refine (mul_le_mul_of_nonneg_right h2 M0.le).trans_eq ?_
      rw [hx]; ring
    have p2 : 0.99 * x ≤ π * M := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 M0.le)
      rw [hx]; ring
    have π0 : 0 < π := lt_of_lt_of_le (by positivity) h1
    have m1 : π * (2 * ci r - bo r) ≤ 2.02 * x := by
      have : π * (2 * ci r - bo r) ≤ π * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) π0.le
      linarith
    have m2 : 1.91 * x ≤ π * (2 * ci r - bo r) := by
      have : π * (1.9394 * M) ≤ π * (2 * ci r - bo r) :=
        mul_le_mul_of_nonneg_left (by linarith) π0.le
      linarith
    refine le_trans (pr_mono (fun _ => ww0 P u) fun a _ h => ?_)
      (filC (ww K ζ υ T u) (ww0 P u) (ww1 P u) (fun i y => vec K (r i) y.1) _ (2.1 * x) (0.4 * x)
        (Real.log n) e (by positivity) (by linarith) (by positivity) (by linarith) ?_)
    · obtain ⟨-, h⟩ := h
      by_contra! h4
      obtain ⟨h5, h6⟩ := abs_lt.1 h4
      refine h ⟨?_, ?_⟩
      · rw [← hxK]
        have : 1.5 * x ≤ avr r a := by unfold avr; linarith
        have := mul_le_mul_of_nonneg_left this K0.le
        linarith
      · rw [← hxK]
        have : (avr r a : ℝ) ≤ 2.5 * x := by unfold avr; linarith
        have := mul_le_mul_of_nonneg_left this K0.le
        linarith
    · have := mul_le_mul_of_nonneg_right xL x0.le
      nlinarith
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity : (0 : ℝ) ≤ _)
    rw [ite_eq_right fun h2 => hr h2.1, mul_zero]

omit hV in
theorem chJ (hV : Fintype.card V = n) :
    Fintype.card (Γ × Fin (K + 1)) ≤ 4 * n ^ 5 ∧ Fintype.card Γ ≤ 4 * n ^ 5 ∧
    Fintype.card (V × Γ × Fin (K + 1)) ≤ 4 * n ^ 5 ∧ Fintype.card (V × Γ × Bool) ≤ 4 * n ^ 5 ∧
    Fintype.card (Γ × Γ × Fin (K + 1) × Fin (K + 1)) ≤ 4 * n ^ 5 ∧
    Fintype.card (V × Γ × Γ × Fin (K + 1) × Fin (K + 1)) ≤ 4 * n ^ 5 ∧
    Fintype.card (V × Γ) ≤ 4 * n ^ 5 ∧ Fintype.card (Γ × Bool) ≤ 4 * n ^ 5 ∧
    Fintype.card (Γ × Γ × Bool × Bool) ≤ 4 * n ^ 5 := by
  have d := P.dat
  have h1 := d.Mn; have h2 := d.Kn
  have h3 : 2 ≤ n := by have := P.K1; omega
  have n1 : 1 ≤ n := by omega
  have e1 : n * n ≤ 4 * n ^ 5 := by
    calc n * n = n ^ 2 := (sq n).symm
      _ ≤ n ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  have e2 : n * (n * n) ≤ 4 * n ^ 5 := by
    calc n * (n * n) = n ^ 3 := by ring
      _ ≤ n ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  have e4 : n * (n * (n * n)) ≤ 4 * n ^ 5 := by
    calc n * (n * (n * n)) = n ^ 4 := by ring
      _ ≤ n ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  have e5 : n * (n * (n * (n * n))) ≤ 4 * n ^ 5 := by
    calc n * (n * (n * (n * n))) = n ^ 5 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  have e0 : n ≤ n * n := Nat.le_mul_of_pos_left _ (by omega)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hM, hV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul h1 h2).trans e1
  · omega
  · exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1 h2)).trans e2
  · exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1 h3)).trans e2
  · exact (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2))).trans e4
  · exact (Nat.mul_le_mul le_rfl
      (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)))).trans e5
  · exact (Nat.mul_le_mul le_rfl h1).trans e1
  · exact (Nat.mul_le_mul h1 h3).trans e1
  · exact (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 (Nat.mul_le_mul h3 h3))).trans e4

theorem ev5 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : Γ × Fin (K + 1),
    inn K j.2 ∧ 6 * (n : ℝ) < 5 * K * #{v | ω v j.1 = j.2}) ≤ 1 / 20 := by
  have d := P.dat
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have n0 := d.n0
  have hL := P.Lg
  obtain ⟨x, hx⟩ : ∃ x, x = (n : ℝ) / K := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have hxK : K * x = n := by rw [hx]; field_simp
  have xL := d.nKL
  rw [← hx] at xL
  have key : ∀ j : Γ × Fin (K + 1), inn K j.2 → ∑ v ∈ (univ : Finset V), ∑ a : Γ → Fin (K + 1),
      fil (ww K ζ υ T) v a * (if a j.1 = j.2 then 1 else 0) ≤ 1.01 * x := fun j hj => by
    calc _ ≤ ∑ v ∈ (univ : Finset V), 1.01 / (K : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          obtain ⟨π, -, h2, h3⟩ := ww_inn (T := T) P v
          rw [mar1 _ (ww1 P) v j.1 fun y => y = j.2]
          rw [sum_filter, sum_ite_eq' univ j.2, ite_eq_left (mem_univ _), h3 _ hj]
          exact h2
      _ = 1.01 * x := by rw [sum_const, card_univ, hV, nsmul_eq_mul, hx]; ring
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evN P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).1 (fun j => inn K j.2) (fun _ => univ)
      (fun j a => a j.1 = j.2) _ (1.01 * x) (0.15 * x) (fun j _ => rfl) (by positivity) key
      (by positivity) (by linarith) ?_)
  · obtain ⟨j, h1, h2⟩ := h
    refine ⟨j, h1, le_trans ?_ (le_abs_self _)⟩
    have h3 := key j h1
    rw [← hxK] at h2
    have h4 : 6 / 5 * x < #{v | ω v j.1 = j.2} := lt_of_mul_lt_mul_left (by linarith) K0.le
    linarith
  · have := mul_le_mul_of_nonneg_right xL x0.le
    nlinarith

include hT

theorem ev6 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : Γ × Fin (K + 1),
    (j.2.1 = 1 ∨ j.2.1 = K) ∧ 6 * υ * (N : ℝ) < 5 * #{v ∈ T | ω v j.1 = j.2}) ≤ 1 / 20 := by
  have d := P.dat
  have N0 := d.N0; have hK := P.K1
  have hu := P.υ0
  have hL := P.Lg
  obtain ⟨x, hx⟩ : ∃ x, x = υ * N := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have xL := d.nKL
  have x8 := d.υN
  rw [← hx] at x8
  have key : ∀ j : Γ × Fin (K + 1), (j.2.1 = 1 ∨ j.2.1 = K) → ∑ v ∈ T, ∑ a : Γ → Fin (K + 1),
      fil (ww K ζ υ T) v a * (if a j.1 = j.2 then 1 else 0) = x := fun j hj => by
    calc _ = ∑ v ∈ T, υ := by
          refine sum_congr rfl fun v hv => ?_
          rw [mar1 _ (ww1 P) v j.1 fun y => y = j.2, ww_T hv]
          rw [sum_filter, sum_ite_eq' univ j.2, ite_eq_left (mem_univ _)]
          exact wT_b (Nat.lt_succ_iff.1 j.2.2) (by omega) hj
      _ = x := by rw [sum_const, hT, nsmul_eq_mul, hx]; ring
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evN P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).1 (fun j => j.2.1 = 1 ∨ j.2.1 = K) (fun _ => T)
      (fun j a => a j.1 = j.2) _ x (0.1 * x) key (by positivity) (fun _ _ => le_rfl)
      (by positivity) (by linarith) ?_)
  · obtain ⟨j, h1, h2⟩ := h
    refine ⟨j, h1, le_trans ?_ (le_abs_self _)⟩
    rw [mul_assoc, ← hx] at h2
    linarith
  · have h1 : 10 ^ 6 * Real.log n ≤ x := by linarith
    have := mul_le_mul_of_nonneg_right h1 x0.le
    nlinarith

theorem ev7 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ g : Γ,
    True ∧ δ / 100 * (ζ * N) ≤ |(#{v ∈ T | (ω v g).1 = 0} : ℝ) - ζ * N|) ≤ 1 / 20 := by
  have d := P.dat
  have N0 := d.N0
  have hz := P.ζ0; have h0 := P.δ0; have h1 := P.δ1
  have zN : 0 < ζ * N := by positivity
  refine evN P.Lg (ww K ζ υ T) (ww0 P) (ww1 P) (chJ P hM hV).2.1 (fun _ => True) (fun _ => T)
      (fun g a => (a g).1 = 0) (fun _ => ζ * N) (ζ * N) (δ / 100 * (ζ * N)) (fun g _ => ?_) zN
      (fun _ _ => le_rfl) (by positivity) ?_ ?_
  · calc _ = ∑ v ∈ T, ζ := by
          refine sum_congr rfl fun v hv => ?_
          rw [mar1 _ (ww1 P) v g fun y => y.1 = 0, ww_T hv, uno (Nat.zero_le _), wT_0]
      _ = _ := by rw [sum_const, hT, nsmul_eq_mul]; ring
  · exact mul_le_mul_of_nonneg_right (by linarith) zN.le
  · have := mul_le_mul_of_nonneg_right P.ζN zN.le
    nlinarith [P.Lg]

end Even

end

section

theorem wS_alw {K : ℕ} (hK : 4 ≤ K) (he : Even K) (b : Bool) :
    ∑ x : Fin (K + 1) with alw K b x.1, wS K x = 1 / 2 := by
  obtain ⟨k, rfl⟩ := he
  have h4 : (4 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast hK
  unfold wS
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
  have key : #{x : Fin (k + k + 1) | alw (k + k) b x.1 ∧ inn (k + k) x.1} = k - 1 := by
    cases b
    · have e := card_Ico' (K := k + k) (a := k + 1) (b := k + k) (by omega)
        (fun x => alw (k + k) false x ∧ inn (k + k) x)
        (by intro x _; simp only [alw, inn, Bool.false_eq_true, ite_false]; omega)
      have e2 : k + k - (k + 1) = k - 1 := by omega
      rw [e2] at e
      convert e
    · have e := card_Ico' (K := k + k) (a := 2) (b := k + 1) (by omega)
        (fun x => alw (k + k) true x ∧ inn (k + k) x)
        (by intro x _; simp only [alw, inn, ite_true]; omega)
      have e2 : k + 1 - 2 = k - 1 := by omega
      rw [e2] at e
      convert e
  rw [key, Nat.cast_sub (by omega)]
  push_cast at h4 ⊢
  have h5 : (k : ℝ) + k - 2 ≠ 0 := by linarith
  rw [mul_one_div, div_eq_div_iff h5 two_ne_zero]
  ring

section Even
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
  (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V] [Fintype Γ]
  (hM : Fintype.card Γ = M) (T : Finset V) (hV : Fintype.card V = n) (hT : #T = N)

include P hM hV hT

theorem ev10 (G : SimpleGraph V)
    (hG : ∀ v, (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ)) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : V × Γ × Fin (K + 1),
      (j.2.2.1 = 1 ∨ j.2.2.1 = K) ∧
        20 * (#{v ∈ {t ∈ T | G.Adj j.1 t} | ω v j.2.1 = j.2.2} : ℝ) < 9 * υ * N) ≤ 1 / 20 := by
  have d := P.dat
  have N0 := d.N0; have hK := P.K1
  have hu := P.υ0; have hd := P.δ0
  have hL := P.Lg
  obtain ⟨x, hx⟩ : ∃ x, x = υ * N := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have xL := d.nKL
  have x8 := d.υN
  rw [← hx] at x8
  have key : ∀ j : V × Γ × Fin (K + 1), (j.2.2.1 = 1 ∨ j.2.2.1 = K) →
      ∑ v ∈ T with G.Adj j.1 v, ∑ a : Γ → Fin (K + 1),
        fil (ww K ζ υ T) v a * (if a j.2.1 = j.2.2 then 1 else 0) =
          #{t ∈ T | G.Adj j.1 t} * υ := fun j hj => by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [mar1 _ (ww1 P) v j.2.1 fun y => y = j.2.2, ww_T (mem_filter.1 hv).1]
    rw [sum_filter, sum_ite_eq' univ j.2.2, ite_eq_left (mem_univ _)]
    exact wT_b (Nat.lt_succ_iff.1 j.2.2.2) (by omega) hj
  have up : ∀ v, (#{t ∈ T | G.Adj v t} : ℝ) * υ ≤ x := fun v => by
    have : (#{t ∈ T | G.Adj v t} : ℝ) ≤ N := by
      rw [← hT]; exact_mod_cast card_le_card (filter_subset _ _)
    rw [hx, mul_comm υ]; exact mul_le_mul_of_nonneg_right this hu.le
  have lo : ∀ v, 1 / 2 * x ≤ (#{t ∈ T | G.Adj v t} : ℝ) * υ := fun v => by
    have h1 : 1 / 2 * (N : ℝ) ≤ #{t ∈ T | G.Adj v t} := by
      refine le_trans ?_ (hG v)
      exact mul_le_mul_of_nonneg_right (by linarith) N0.le
    calc 1 / 2 * x = 1 / 2 * N * υ := by rw [hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hu.le
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evN P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.1 (fun j => j.2.2.1 = 1 ∨ j.2.2.1 = K)
      (fun j => {t ∈ T | G.Adj j.1 t}) (fun j a => a j.2.1 = j.2.2) _ x (0.05 * x) key
      (by positivity) (fun j _ => up j.1) (by positivity) (by linarith) ?_)
  · obtain ⟨j, h1, h2⟩ := h
    refine ⟨j, h1, le_trans ?_ (neg_le_abs _)⟩
    rw [mul_assoc, ← hx] at h2
    have := lo j.1
    linarith
  · have h1 : 10 ^ 6 * Real.log n ≤ x := by linarith
    have := mul_le_mul_of_nonneg_right h1 x0.le
    nlinarith

theorem ev11 (G : SimpleGraph V)
    (hG : ∀ v, (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ)) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) =>
      ∃ j : V × Γ × Γ × Fin (K + 1) × Fin (K + 1),
      (j.2.1 ≠ j.2.2.1 ∧ inn K j.2.2.2.1 ∧ inn K j.2.2.2.2) ∧
        3 * (K : ℝ) ^ 2 * #{v ∈ {t ∈ T | G.Adj j.1 t} | ω v j.2.1 = j.2.2.2.1 ∧
          ω v j.2.2.1 = j.2.2.2.2} < N) ≤ 1 / 20 := by
  have d := P.dat
  have N0 := d.N0
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have hd := P.δ0
  have hL := P.Lg
  obtain ⟨x, hx⟩ : ∃ x, x = (N : ℝ) / K ^ 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have hxK : K ^ 2 * x = N := by rw [hx]; field_simp
  have xL := d.NKL
  rw [← hx] at xL
  obtain ⟨π, hπ⟩ : ∃ π, π = (1 - ζ - 2 * υ) / ((K : ℝ) - 2) := ⟨_, rfl⟩
  have t1 := d.t1; have t2 := d.t2
  rw [← hπ] at t1 t2
  have π0 : 0 < π := lt_of_lt_of_le (by positivity) t1
  have key : ∀ j : V × Γ × Γ × Fin (K + 1) × Fin (K + 1),
      (j.2.1 ≠ j.2.2.1 ∧ inn K j.2.2.2.1 ∧ inn K j.2.2.2.2) →
      ∑ v ∈ T with G.Adj j.1 v, ∑ a : Γ → Fin (K + 1), fil (ww K ζ υ T) v a *
        (if a j.2.1 = j.2.2.2.1 ∧ a j.2.2.1 = j.2.2.2.2 then 1 else 0) =
          #{t ∈ T | G.Adj j.1 t} * (π * π) := fun j hj => by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [mar2 _ (ww1 P) v hj.1 (fun y => y = j.2.2.2.1) fun y => y = j.2.2.2.2,
      ww_T (mem_filter.1 hv).1]
    rw [sum_filter, sum_ite_eq' univ j.2.2.2.1, ite_eq_left (mem_univ _), sum_filter,
      sum_ite_eq' univ j.2.2.2.2, ite_eq_left (mem_univ _), wT_inn hj.2.1, wT_inn hj.2.2, hπ]
  have p1 : π * π ≤ 1 / K * (1 / K) := mul_le_mul t2 t2 π0.le (by positivity)
  have p2 : 0.99 / K * (0.99 / K) ≤ π * π := mul_le_mul t1 t1 (by positivity) π0.le
  have ππ : 0 < π * π := by positivity
  have up : ∀ v, (#{t ∈ T | G.Adj v t} : ℝ) * (π * π) ≤ x := fun v => by
    have : (#{t ∈ T | G.Adj v t} : ℝ) ≤ N := by
      rw [← hT]; exact_mod_cast card_le_card (filter_subset _ _)
    calc _ ≤ (N : ℝ) * (1 / K * (1 / K)) := mul_le_mul this p1 ππ.le N0.le
      _ = x := by rw [hx]; field_simp
  have lo : ∀ v, 0.49 * x ≤ (#{t ∈ T | G.Adj v t} : ℝ) * (π * π) := fun v => by
    have h1 : 1 / 2 * (N : ℝ) ≤ #{t ∈ T | G.Adj v t} := by
      refine le_trans ?_ (hG v)
      exact mul_le_mul_of_nonneg_right (by linarith) N0.le
    calc 0.49 * x ≤ 1 / 2 * N * (0.99 / K * (0.99 / K)) := by
          have : 1 / 2 * N * (0.99 / K * (0.99 / K)) = 0.49005 * x := by
            rw [hx]; field_simp; norm_num
          rw [this]; linarith
      _ ≤ _ := mul_le_mul h1 p2 (by positivity) (by positivity)
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evN P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.2.2.1
      (fun j => j.2.1 ≠ j.2.2.1 ∧ inn K j.2.2.2.1 ∧ inn K j.2.2.2.2)
      (fun j => {t ∈ T | G.Adj j.1 t}) (fun j a => a j.2.1 = j.2.2.2.1 ∧ a j.2.2.1 = j.2.2.2.2)
      _ x (0.1 * x) key (by positivity) (fun j _ => up j.1) (by positivity) (by linarith) ?_)
  · obtain ⟨j, h1, h2⟩ := h
    refine ⟨j, h1, le_trans ?_ (neg_le_abs _)⟩
    have h3 : (#{v ∈ {t ∈ T | G.Adj j.1 t} | ω v j.2.1 = j.2.2.2.1 ∧
        ω v j.2.2.1 = j.2.2.2.2} : ℝ) < 1 / 3 * x := by
      have : (K : ℝ) ^ 2 * #{v ∈ {t ∈ T | G.Adj j.1 t} | ω v j.2.1 = j.2.2.2.1 ∧
        ω v j.2.2.1 = j.2.2.2.2} < K ^ 2 * (1 / 3 * x) := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    have := lo j.1
    linarith
  · have := mul_le_mul_of_nonneg_right xL x0.le
    nlinarith

theorem ev12 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) =>
      ∃ j : Γ × Γ × Fin (K + 1) × Fin (K + 1),
      (j.1 ≠ j.2.1 ∧ inn K j.2.2.1 ∧ (j.2.2.2.1 = 1 ∨ j.2.2.2.1 = K)) ∧
        d3 < #{v ∈ T | ω v j.1 = j.2.2.1 ∧ ω v j.2.1 = j.2.2.2}) ≤ 1 / 20 := by
  have d := P.dat
  have N0 := d.N0; have hK := P.K1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have hL := P.Lg; have hu := P.υ0; have h3 := P.d3a
  obtain ⟨B, hB⟩ : ∃ B, B = υ * N / K + 40 * Real.log n := ⟨_, rfl⟩
  rw [← hB] at h3
  have b1 : 0 < υ * N / K := by positivity
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨π, hπ⟩ : ∃ π, π = (1 - ζ - 2 * υ) / ((K : ℝ) - 2) := ⟨_, rfl⟩
  have t1 := d.t1; have t2 := d.t2
  rw [← hπ] at t1 t2
  have π0 : 0 < π := lt_of_lt_of_le (by positivity) t1
  have key : ∀ j : Γ × Γ × Fin (K + 1) × Fin (K + 1),
      (j.1 ≠ j.2.1 ∧ inn K j.2.2.1 ∧ (j.2.2.2.1 = 1 ∨ j.2.2.2.1 = K)) →
      ∑ v ∈ T, ∑ a : Γ → Fin (K + 1), fil (ww K ζ υ T) v a *
        (if a j.1 = j.2.2.1 ∧ a j.2.1 = j.2.2.2 then 1 else 0) = N * (π * υ) := fun j hj => by
    rw [← nsmul_eq_mul, ← hT, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [mar2 _ (ww1 P) v hj.1 (fun y => y = j.2.2.1) fun y => y = j.2.2.2, ww_T hv]
    rw [sum_filter, sum_ite_eq' univ j.2.2.1, ite_eq_left (mem_univ _), sum_filter,
      sum_ite_eq' univ j.2.2.2, ite_eq_left (mem_univ _), wT_inn hj.2.1, hπ]
    congr 1
    exact wT_b (Nat.lt_succ_iff.1 j.2.2.2.2) (by omega) hj.2.2
  have up : (N : ℝ) * (π * υ) ≤ B := by
    calc (N : ℝ) * (π * υ) ≤ N * (1 / K * υ) := by gcongr
      _ = υ * N / K := by ring
      _ ≤ B := by rw [hB]; linarith
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evN P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.2.1
      (fun j => j.1 ≠ j.2.1 ∧ inn K j.2.2.1 ∧ (j.2.2.2.1 = 1 ∨ j.2.2.2.1 = K))
      (fun _ => T) (fun j a => a j.1 = j.2.2.1 ∧ a j.2.1 = j.2.2.2)
      _ B (2 * B) key B0 (fun j _ => up) (by positivity) le_rfl ?_)
  · obtain ⟨j, h1, h2⟩ := h
    refine ⟨j, h1, le_trans ?_ (le_abs_self _)⟩
    linarith
  · have h5 : 40 * Real.log n ≤ B := by rw [hB]; linarith
    have := mul_le_mul_of_nonneg_right h5 B0.le
    nlinarith

omit hT in
theorem ev13 : pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) =>
      ∃ j : Γ × Γ × Fin (K + 1) × Fin (K + 1),
      (j.1 ≠ j.2.1 ∧ inn K j.2.2.1 ∧ inn K j.2.2.2.1) ∧
        d4 < #{v ∈ {s | s ∉ T} | ω v j.1 = j.2.2.1 ∧ ω v j.2.1 = j.2.2.2}) ≤ 1 / 20 := by
  have d := P.dat
  have n0 := d.n0
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have hL := P.Lg; have h3 := P.d4a
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * n / (K : ℝ) ^ 2 + 40 * Real.log n := ⟨_, rfl⟩
  rw [← hB] at h3
  have b1 : 0 < 2 * n / (K : ℝ) ^ 2 := by positivity
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨π, hπ⟩ : ∃ π, π = 1 / ((K : ℝ) - 2) := ⟨_, rfl⟩
  have t1 := d.s1; have t2 := d.s2
  rw [← hπ] at t1 t2
  have π0 : 0 < π := lt_of_lt_of_le (by positivity) t1
  have key : ∀ j : Γ × Γ × Fin (K + 1) × Fin (K + 1),
      (j.1 ≠ j.2.1 ∧ inn K j.2.2.1 ∧ inn K j.2.2.2.1) →
      ∑ v with v ∉ T, ∑ a : Γ → Fin (K + 1), fil (ww K ζ υ T) v a *
        (if a j.1 = j.2.2.1 ∧ a j.2.1 = j.2.2.2 then 1 else 0) =
          #{s | s ∉ T} * (π * π) := fun j hj => by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [mar2 _ (ww1 P) v hj.1 (fun y => y = j.2.2.1) fun y => y = j.2.2.2,
      ww_S (mem_filter.1 hv).2]
    rw [sum_filter, sum_ite_eq' univ j.2.2.1, ite_eq_left (mem_univ _), sum_filter,
      sum_ite_eq' univ j.2.2.2, ite_eq_left (mem_univ _), wS, wS, ite_eq_left hj.2.1,
      ite_eq_left hj.2.2, hπ]
  have up : (#{s | s ∉ T} : ℝ) * (π * π) ≤ B := by
    have h5 : (#{s | s ∉ T} : ℝ) ≤ n := by rw [← hV]; exact_mod_cast card_le_univ _
    calc _ ≤ (n : ℝ) * (1.01 / K * (1.01 / K)) := by gcongr
      _ = 1.0201 * (n / (K : ℝ) ^ 2) := by field_simp; norm_num
      _ ≤ 2 * (n / (K : ℝ) ^ 2) := by gcongr; norm_num
      _ ≤ B := by rw [hB, ← mul_div_assoc]; linarith
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evN P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.2.1
      (fun j => j.1 ≠ j.2.1 ∧ inn K j.2.2.1 ∧ inn K j.2.2.2.1)
      (fun _ => {s | s ∉ T}) (fun j a => a j.1 = j.2.2.1 ∧ a j.2.1 = j.2.2.2)
      _ B (2 * B) key B0 (fun j _ => up) (by positivity) le_rfl ?_)
  · obtain ⟨j, h1, h2⟩ := h
    refine ⟨j, h1, le_trans ?_ (le_abs_self _)⟩
    linarith
  · have h5 : 40 * Real.log n ≤ B := by rw [hB]; linarith
    have := mul_le_mul_of_nonneg_right h5 B0.le
    nlinarith

omit hT in
theorem ev14 (a : V → ℕ) (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * (M * q)) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : Γ × Bool, True ∧
      (M : ℝ) * q / 600 ≤ |∑ v with v ∉ T, (if alw K j.2 (ω v j.1) then (a v : ℝ) / 3 else 0) -
        (∑ v with v ∉ T, (a v : ℝ)) / 6|) ≤ 1 / 20 := by
  have d := P.dat
  have n0 := d.n0
  have hK := P.K1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have hL := P.Lg
  have hq := d.Mq; have hKL := (le_div_iff₀ K0).1 d.nKL
  have a3 : ∀ v, (a v : ℝ) ≤ 3 := fun v => by exact_mod_cast ha v
  obtain ⟨y, hy⟩ : ∃ y, y = (M : ℝ) * q := ⟨_, rfl⟩
  rw [← hy] at hq ⊢
  have yL : 10 ^ 9 * Real.log n ≤ y := by
    have : 10 ^ 6 * Real.log n * 10 ^ 4 ≤ 10 ^ 6 * Real.log n * K :=
      mul_le_mul_of_nonneg_left d.K4 (by positivity)
    linarith
  have y0 : 0 < y := by linarith
  refine evC P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.2.2.2.2.1 (fun _ => True)
    (fun _ => {s | s ∉ T}) (fun j v r => if alw K j.2 (r j.1) then (a v : ℝ) / 3 else 0)
    (fun j v r => by split_ifs <;> positivity)
    (fun j v r => by have := a3 v; split_ifs <;> linarith) (fun _ => _) (y / 3) (y / 600)
    (fun j _ => ?_) (by positivity) (fun _ _ => ?_) (by positivity) (by linarith) ?_
  · rw [sum_div]
    refine sum_congr rfl fun v hv => ?_
    have h1 := marg1 _ (ww1 (T := T) P) v j.1 fun x : Fin (K + 1) => alw K j.2 x.1
    rw [ww_S (mem_filter.1 hv).2, wS_alw (by omega) P.Kev] at h1
    calc _ = (a v : ℝ) / 3 * ∑ r : Γ → Fin (K + 1), fil (ww K ζ υ T) v r *
          (if alw K j.2 (r j.1) then 1 else 0) := by
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = _ := by rw [h1]; ring
  · have h1 : ∑ v with v ∉ T, (a v : ℝ) ≤ ∑ v, (a v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h2 : ∑ v, (a v : ℝ) = 2 * y := by rw [hy]; exact_mod_cast has
    linarith
  · have := mul_le_mul_of_nonneg_right yL y0.le
    nlinarith

omit hT in
theorem ev15 (a : V → ℕ) (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * (M * q)) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : Γ × Γ × Bool × Bool, j.1 ≠ j.2.1 ∧
      (n : ℝ) / 100 ≤ |∑ v with v ∉ T, (if alw K j.2.2.1 (ω v j.1) ∧ alw K j.2.2.2 (ω v j.2.1) then
        (a v : ℝ) / 3 else 0) - (∑ v with v ∉ T, (a v : ℝ)) / 12|) ≤ 1 / 20 := by
  have d := P.dat
  have n0 := d.n0
  have hK := P.K1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have hL := P.Lg
  have hq := d.Mq'; have hKL := (le_div_iff₀ K0).1 d.nKL
  have a3 : ∀ v, (a v : ℝ) ≤ 3 := fun v => by exact_mod_cast ha v
  have yL : 10 ^ 9 * Real.log n ≤ n := by
    have : 10 ^ 6 * Real.log n * 10 ^ 4 ≤ 10 ^ 6 * Real.log n * K :=
      mul_le_mul_of_nonneg_left d.K4 (by positivity)
    linarith
  refine evC P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.2.2.2.2.2 (fun j => j.1 ≠ j.2.1)
    (fun _ => {s | s ∉ T}) (fun j v r => if alw K j.2.2.1 (r j.1) ∧ alw K j.2.2.2 (r j.2.1) then
      (a v : ℝ) / 3 else 0)
    (fun j v r => by split_ifs <;> positivity)
    (fun j v r => by have := a3 v; split_ifs <;> linarith) (fun _ => _) (n / 12) (n / 100)
    (fun j hj => ?_) (by positivity) (fun _ _ => ?_) (by positivity) (by linarith) ?_
  · rw [sum_div]
    refine sum_congr rfl fun v hv => ?_
    have h1 := marg2 _ (ww1 (T := T) P) v hj (fun x : Fin (K + 1) => alw K j.2.2.1 x.1)
      fun x : Fin (K + 1) => alw K j.2.2.2 x.1
    rw [ww_S (mem_filter.1 hv).2, wS_alw (by omega) P.Kev, wS_alw (by omega) P.Kev] at h1
    calc _ = (a v : ℝ) / 3 * ∑ r : Γ → Fin (K + 1), fil (ww K ζ υ T) v r *
          (if alw K j.2.2.1 (r j.1) ∧ alw K j.2.2.2 (r j.2.1) then 1 else 0) := by
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = _ := by rw [h1]; ring
  · have h1 : ∑ v with v ∉ T, (a v : ℝ) ≤ ∑ v, (a v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h2 : ∑ v, (a v : ℝ) = 2 * (M * q) := by exact_mod_cast has
    linarith
  · have := mul_le_mul_of_nonneg_right yL n0.le
    nlinarith

end Even

end

section

theorem Par.sob {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
    (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) :
    0 < E ∧ E ≤ 0.11 * δ * N ∧ 0 ≤ d3 ∧ 0 ≤ d4 ∧ 0 ≤ Ξ ∧
      2 * d1 + 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) + d2 ≤
        E / (100 * M) ∧ d2 ≤ E / (100 * M) ∧
      N * (4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K) + (N : ℝ) ^ (3 / 4 : ℝ) ≤ E / 2000 := by
  have d := P.dat
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have N0 := d.N0; have n0 := d.n0; have z0 := P.ζ0; have u0 := P.υ0
  have hd0 := P.d0p; have hd1 := P.d1p
  have hL := P.Lg; have hδ := P.δ0
  have E0 : 0 < E := lt_of_lt_of_le (by positivity) P.Ea
  have h3 : 0 ≤ d3 := le_trans (by positivity) P.d3a
  have h4 : 0 ≤ d4 := le_trans (by positivity) P.d4a
  have h5 : 0 ≤ Ξ := le_trans (by positivity) P.Ξa
  have h6 := P.er
  have h7 : d2 ≤ E / (100 * M) := by
    have a1 : 0 ≤ 10 * (n / N) * Ξ := by positivity
    have a2 : 0 ≤ K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) := by positivity
    linarith
  refine ⟨E0, ?_, h3, h4, h5, h6, h7, ?_⟩
  · have h8 := (abs_le.1 P.Db).2
    have h9 : 0 ≤ 2 * ζ * (M * q) := by positivity
    have h10 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have h11 := P.Da
    have h12 : ρ * N ≤ δ / 100 * N := mul_le_mul_of_nonneg_right P.ρ1 N0.le
    linarith
  · have h8 := P.d2a
    obtain ⟨e, he⟩ : ∃ e, e = 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K := ⟨_, rfl⟩
    have h9 : N * (ζ + 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K) = N * ζ + N * e := by
      rw [he]; ring
    rw [h9] at h8
    rw [← he]
    have h10 : 20 * (N * ζ + N * e + (N : ℝ) ^ (3 / 4 : ℝ)) / M ≤ E / (100 * M) := by linarith
    have h11 : E / (100 * M) = (E / 100) / M := by field_simp
    rw [h11, div_le_div_iff_of_pos_right M0] at h10
    have : 0 < N * ζ := by positivity
    linarith

def solo {Γ : Type} (K : ℕ) (r a : Γ → Fin (K + 1)) (g : Γ) : Prop :=
  (a g).1 = 0 ∧ ∀ g', g' ≠ g → ¬ mal K (r g') (a g')

section Medias
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
  (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V] [Fintype Γ]
  (hM : Fintype.card Γ = M) (T : Finset V)

include P

theorem Xlo (r : Γ → Fin (K + 1)) (h1 : |(#{i | (r i).1 = 0} : ℝ) - ζ * M| ≤ d0)
    (h2 : |(#{i | (r i).1 = 1 ∨ (r i).1 = K} : ℝ) - 2 * υ * M| ≤ d0)
    (h3 : K * (#{i | (r i).1 = 2 ∨ (r i).1 + 1 = K} : ℝ) ≤ 5 * M) :
    1 - 0.03 * δ ≤ ∏ i, Rr K ζ υ (r i) := by
  have d := P.dat
  have hK := d.K4
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have N0 := d.N0
  have z0 := P.ζ0; have u0 := P.υ0; have z4 := d.ζ4; have u5 := d.υ5
  have r0 := P.ρ0; have r1 := P.ρ1; have dd := P.δ1; have dp := P.δ0
  obtain ⟨X, hX⟩ : ∃ X, X = ∏ i, Rr K ζ υ (r i) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    rw [hX]; exact prod_nonneg fun i _ => by have := (Rr_lo P (r i)).1; linarith
  have h4 := (abs_le.1 (Rq P r h1 h2 h3)).1
  rw [← hX] at h4 ⊢
  obtain ⟨E0, E1, -, -, -, -, -, E2⟩ := P.sob
  obtain ⟨e, he⟩ : ∃ e, e = 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K := ⟨_, rfl⟩
  rw [← he] at h4 E2
  have e1 : e ≤ δ / 1000 := by
    have h5 : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have h7 : 0 < δ * N := by positivity
    have h6 : N * e ≤ N * (δ / 1000) := by linarith
    exact le_of_mul_le_mul_left h6 N0
  have q1 : (1 - ρ) * (1 - ρ) ≤ qst M K ζ υ ρ := by
    unfold qst
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h5 := P.P0
    have h6 : M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2))) ≤
        M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 / ((K : ℝ) - 2))) := by
      have : 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2) ≤ 2 / ((K : ℝ) - 2) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      gcongr
    linarith
  have h5 : (1 - ρ) * X ≤ X := mul_le_of_le_one_left X0 (by linarith)
  linarith [sq_nonneg ρ]

theorem Xhi (r : Γ → Fin (K + 1)) (S : Finset Γ) :
    0 ≤ ∏ i ∈ S, Rr K ζ υ (r i) ∧ ∏ i ∈ S, Rr K ζ υ (r i) ≤ 1 := by
  have z0 := P.ζ0; have z4 := P.dat.ζ4
  have h : ∀ i, 0 ≤ Rr K ζ υ (r i) := fun i => by have := (Rr_lo P (r i)).1; linarith
  exact ⟨prod_nonneg fun i _ => h i, prod_le_one₀ (fun i _ => h i) fun i _ => (Rr_lo P (r i)).2⟩

theorem medR (r : Γ → Fin (K + 1)) (g : Γ) :
    ∑ a : Γ → Fin (K + 1), (∏ i, wT K ζ υ (a i)) * (if solo K r a g then 1 else 0) =
      ζ * ∏ i ∈ univ.erase g, Rr K ζ υ (r i) := by
  have hK := P.K1
  have h := prodE (fun _ : Γ => wT K ζ υ) fun i x =>
    if i = g then (if x.1 = 0 then (1 : ℝ) else 0) else (if ¬ mal K (r i) x then 1 else 0)
  rw [← mul_prod_erase univ _ (mem_univ g)] at h
  simp only [ite_true, mul_ite, mul_one, mul_zero] at h
  rw [← sum_filter, uno (Nat.zero_le _), wT_0] at h
  have e : ∀ i ∈ univ.erase g, (∑ a : Fin (K + 1), if i = g then (if a.1 = 0 then wT K ζ υ a else 0)
      else (if ¬ mal K (r i) a then wT K ζ υ a else 0)) = Rr K ζ υ (r i) := fun i hi => by
    simp only [ite_eq_right (ne_of_mem_erase hi)]
    rw [← sum_filter]
    convert suma_mal (K := K) (ζ := ζ) (υ := υ) (by omega) (r i).1
  rw [prod_congr rfl e] at h
  rw [← h]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  by_cases h1 : solo K r a g
  · rw [ite_eq_left h1]
    refine (prod_eq_one fun i _ => ?_).symm
    by_cases h2 : i = g
    · subst h2; rw [ite_eq_left rfl, ite_eq_left h1.1]
    · rw [ite_eq_right h2, ite_eq_left (h1.2 i h2)]
  · rw [ite_eq_right h1]
    symm
    unfold solo at h1
    rcases not_and_or.1 h1 with h2 | h2
    · exact prod_eq_zero (mem_univ g) (by rw [ite_eq_left rfl, ite_eq_right h2])
    · push Not at h2
      obtain ⟨i, h3, h4⟩ := h2
      exact prod_eq_zero (mem_univ i) (by rw [ite_eq_right h3, ite_eq_right (not_not.2 h4)])

include hM

theorem ci_c (r : Γ → Fin (K + 1)) (hr : bien M r) : 0 < 1 / (2 * (ci r : ℝ)) ∧
    1 / (2 * (ci r : ℝ)) ≤ 0.52 / M := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast P.dat.M1
  have h1 := hr.1
  have c0 : (0 : ℝ) < ci r := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) M0]
  linarith

end Medias

section Even
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
  (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V] [Fintype Γ]
  (hM : Fintype.card Γ = M) (T : Finset V) (hV : Fintype.card V = n) (hT : #T = N)

noncomputable def fS (K : ℕ) (g : Γ) (b : Bool) (r a : Γ → Fin (K + 1)) : ℝ :=
  if fit K b (r g) (a g) then 1 / (avr r a : ℝ) else 0

noncomputable def fT (K : ℕ) (g : Γ) (b : Bool) (r a : Γ → Fin (K + 1)) : ℝ :=
  if fit K b (r g) (a g) ∧ ∀ i, ¬ mal K (r i) (a i) then 1 / (avr r a : ℝ) else 0

theorem uno_div (k : ℕ) : 0 ≤ 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

theorem fS01 (g : Γ) (b : Bool) (r a : Γ → Fin (K + 1)) : 0 ≤ fS K g b r a ∧ fS K g b r a ≤ 1 := by
  unfold fS; split_ifs
  · exact uno_div _
  · simp

theorem fT01 (g : Γ) (b : Bool) (r a : Γ → Fin (K + 1)) : 0 ≤ fT K g b r a ∧ fT K g b r a ≤ 1 := by
  unfold fT; split_ifs
  · exact uno_div _
  · simp

include P hM hV

theorem ev8 (G : SimpleGraph V) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : V × Γ × Bool,
      (bien M (ω j.1) ∧ ci (ω j.1) = M ∧ casi K j.2.2 (ω j.1 j.2.1)) ∧
      d1 < |∑ u with G.Adj j.1 u, fS K j.2.1 j.2.2 (ω j.1) (ω u) - (G.degree j.1 : ℝ) / (2 * M)|) ≤
        1 / 20 := by
  have d := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have n0 := d.n0
  have hd := P.d1p
  have k3 : 3 / (K : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ K0 (by norm_num)]; linarith [d.K4]
  have med : ∀ (j : V × Γ × Bool) (r : Γ → Fin (K + 1)) (u : V), bien M r → casi K j.2.2 (r j.2.1) →
      |∑ a, fil (ww K ζ υ T) u a * fS K j.2.1 j.2.2 r a - 1 / (2 * ci r)| ≤ 3 / K / M :=
    fun j r u h1 h2 => medU P hM _ (ww_o u) r h1 _ _ h2
  have cW : ∀ v, (#{u | G.Adj v u} : ℝ) ≤ n := fun v => by
    rw [← hV]; exact_mod_cast card_le_univ _
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evS P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.1 (fun j : V × Γ × Bool => j.1)
      (fun j r => bien M r ∧ casi K j.2.2 (r j.2.1)) (fun j => {u | G.Adj j.1 u})
      (fun j => by simp) (fun j r _ a => fS K j.2.1 j.2.2 r a) (fun j r _ a => (fS01 _ _ r a).1)
      (fun j r _ a => (fS01 _ _ r a).2) (n / M) (0.9 * d1) (by positivity) (fun j r hr => ?_)
      (by positivity) ?_ ?_)
  · obtain ⟨j, ⟨h1, h2, h3⟩, h4⟩ := h
    refine ⟨j, ⟨h1, h3⟩, ?_⟩
    have h5 : |∑ u with G.Adj j.1 u, ∑ a, fil (ww K ζ υ T) u a * fS K j.2.1 j.2.2 (ω j.1) a -
        (G.degree j.1 : ℝ) / (2 * M)| ≤ 0.03 * d1 := by
      have e : (G.degree j.1 : ℝ) / (2 * M) = ∑ u with G.Adj j.1 u, 1 / (2 * (M : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, mul_one_div, ← G.card_neighborFinset_eq_degree]
        congr 3; ext u; simp
      rw [e, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ u with G.Adj j.1 u, 3 / (K : ℝ) / M := sum_le_sum fun u _ => by
            have := med j (ω j.1) u h1 h3; rw [h2] at this; exact this
        _ ≤ n * (3 / K / M) := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (cW _) (by positivity)
        _ ≤ 0.03 * d1 := by
            have := P.d1c
            rw [div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
            linarith
    by_contra! h6
    obtain ⟨i1, i2⟩ := abs_le.1 h5
    obtain ⟨i3, i4⟩ := abs_lt.1 h6
    refine absurd h4 (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith
  · obtain ⟨c1, c2⟩ := ci_c P hM r hr.1
    calc _ ≤ ∑ u with G.Adj j.1 u, 1 / (M : ℝ) := sum_le_sum fun u _ => by
          have h1 := (abs_le.1 (med j r u hr.1 hr.2)).2
          have h2 : 3 / (K : ℝ) / M ≤ 1 / 1000 / M := div_le_div_of_nonneg_right k3 M0.le
          have h3 : 0.52 / (M : ℝ) + 1 / 1000 / M ≤ 1 / M := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) M0.le
          linarith
      _ ≤ n * (1 / M) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (cW _) (by positivity)
      _ = n / M := by ring
  · have : d1 ≤ n / M := by rw [le_div_iff₀ M0]; linarith [P.d1b]
    have : 0 < (n : ℝ) / M := by positivity
    linarith
  · have h1 : 400 * Real.log n * (n / M) ≤ d1 ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ M0]; linarith [P.d1a]
    nlinarith

include hT

theorem ev9 (G H : SimpleGraph V) (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T)
    (hD : ∀ t ∈ T, |(#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ) * qst M K ζ υ ρ -
      ((#{u ∈ T | G.Adj t u} : ℝ) - D)| ≤ (N : ℝ) ^ (3 / 4 : ℝ)) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : V × Γ × Bool,
      (j.1 ∈ T ∧ bien M (ω j.1) ∧ casi K j.2.2 (ω j.1 j.2.1) ∧
        |(#{i | (ω j.1 i).1 = 0} : ℝ) - ζ * M| ≤ d0 ∧
        |(#{i | (ω j.1 i).1 = 1 ∨ (ω j.1 i).1 = K} : ℝ) - 2 * υ * M| ≤ d0 ∧
        K * (#{i | (ω j.1 i).1 = 2 ∨ (ω j.1 i).1 + 1 = K} : ℝ) ≤ 5 * M) ∧
      d2 < |∑ u with G.Adj j.1 u ∧ ¬ H.Adj j.1 u, (if u ∈ T then
        (1 - ρ) * fT K j.2.1 j.2.2 (ω j.1) (ω u) else fS K j.2.1 j.2.2 (ω j.1) (ω u)) -
          ((G.degree j.1 : ℝ) - D) / (2 * ci (ω j.1))|) ≤ 1 / 20 := by
  have d := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have n0 := d.n0; have N0 := d.N0
  have hd := P.d1p; have z0 := P.ζ0; have z4 := d.ζ4
  have r0 := P.ρ0; have r1 := P.ρ1; have dd := P.δ1
  have k3 : 3 / (K : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ K0 (by norm_num)]; linarith [d.K4]
  obtain ⟨F, hF⟩ : ∃ F : V × Γ × Bool → (Γ → Fin (K + 1)) → V → (Γ → Fin (K + 1)) → ℝ,
      F = fun j r u a => if u ∈ T then (1 - ρ) * fT K j.2.1 j.2.2 r a else fS K j.2.1 j.2.2 r a :=
    ⟨_, rfl⟩
  have F01 : ∀ j r u a, 0 ≤ F j r u a ∧ F j r u a ≤ 1 := fun j r u a => by
    rw [hF]; dsimp only
    split_ifs
    · obtain ⟨h1, h2⟩ := fT01 j.2.1 j.2.2 r a
      exact ⟨mul_nonneg (by linarith) h1, (mul_le_of_le_one_left h1 (by linarith)).trans h2⟩
    · exact fS01 _ _ r a
  have med : ∀ (j : V × Γ × Bool) (r : Γ → Fin (K + 1)) (u : V), bien M r → casi K j.2.2 (r j.2.1) →
      |∑ a, fil (ww K ζ υ T) u a * F j r u a - (if u ∈ T then
        (1 - ρ) * (∏ i, Rr K ζ υ (r i)) * (1 / (2 * ci r)) else 1 / (2 * ci r))| ≤
          3 / K / M + if u ∈ T then 1.3 * ζ / M else 0 := fun j r u h1 h2 => by
    by_cases hu : u ∈ T
    · simp only [hF, ite_eq_left hu]
      have h3 := medM P hM r h1 j.2.1 j.2.2 h2
      have h4 : ∑ a, fil (ww K ζ υ T) u a * ((1 - ρ) * fT K j.2.1 j.2.2 r a) =
          (1 - ρ) * ∑ a, fil (ww K ζ υ T) u a * fT K j.2.1 j.2.2 r a := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      have h5 : ∀ a : Γ → Fin (K + 1), fil (ww K ζ υ T) u a = ∏ i, wT K ζ υ (a i) := fun a => by
        unfold fil; rw [ww_T hu]
      rw [h4, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ρ), mul_one_div]
      simp only [h5]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h3.trans_eq ?_)
      ring
    · simp only [hF, ite_eq_right hu, add_zero]
      exact medU P hM (ww K ζ υ T u) (ww_o u) r h1 j.2.1 j.2.2 h2
  have cW : ∀ v, (#{u | G.Adj v u ∧ ¬ H.Adj v u} : ℝ) ≤ n := fun v => by
    rw [← hV]; exact_mod_cast card_le_univ _
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evS P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.1 (fun j : V × Γ × Bool => j.1)
      (fun j r => bien M r ∧ casi K j.2.2 (r j.2.1)) (fun j => {u | G.Adj j.1 u ∧ ¬ H.Adj j.1 u})
      (fun j => by simp) F (fun j r u a => (F01 j r u a).1)
      (fun j r u a => (F01 j r u a).2) (n / M) (0.9 * d1) (by positivity) (fun j r hr => ?_)
      (by positivity) ?_ ?_)
  · obtain ⟨j, ⟨h0, h1, h3, c1, c2, c3⟩, h4⟩ := h
    refine ⟨j, ⟨h1, h3⟩, ?_⟩
    obtain ⟨p1, p2⟩ := ci_c P hM (ω j.1) h1
    obtain ⟨X, hX⟩ : ∃ X, X = ∏ i, Rr K ζ υ (ω j.1 i) := ⟨_, rfl⟩
    have hq := Rq P (ω j.1) c1 c2 c3
    rw [← hX] at hq
    obtain ⟨e, he⟩ : ∃ e, e = 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K := ⟨_, rfl⟩
    rw [← he] at hq
    have hDj := hD j.1 h0
    obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * (ci (ω j.1) : ℝ)) := ⟨_, rfl⟩
    rw [← hc] at p1 p2
    obtain ⟨A, hA⟩ : ∃ A : Finset V, A = ({u | G.Adj j.1 u ∧ ¬ H.Adj j.1 u} : Finset V) :=
      ⟨_, rfl⟩
    have a1 : #{u ∈ A | u ∈ T} = #{u ∈ T | G.Adj j.1 u ∧ ¬ H.Adj j.1 u} := by
      congr 1; ext u; simp only [hA, mem_filter, mem_univ, true_and]; tauto
    have a2 : #{u ∈ A | u ∉ T} + #{u ∈ T | G.Adj j.1 u} = G.degree j.1 := by
      rw [← G.card_neighborFinset_eq_degree, ← card_union_of_disjoint]
      · congr 1; ext u
        simp only [hA, mem_union, mem_filter, mem_univ, true_and, mem_neighborFinset]
        have := hHT j.1 u
        tauto
      · rw [Finset.disjoint_left]; intro u h5 h6
        exact (mem_filter.1 h5).2 (mem_filter.1 h6).1
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = #{u ∈ A | u ∈ T} := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = #{u ∈ A | u ∉ T} := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = #{u ∈ T | G.Adj j.1 u} := ⟨_, rfl⟩
    have a3 : (G.degree j.1 : ℝ) = y + z := by rw [hy, hz]; exact_mod_cast a2.symm
    rw [← a1, ← hx, ← hz] at hDj
    have x0 : 0 ≤ x := hx ▸ Nat.cast_nonneg _
    have xN : x ≤ N := by
      rw [hx, a1, ← hT]; exact_mod_cast card_le_card (filter_subset _ _)
    have h5 : |∑ u ∈ A, ∑ a, fil (ww K ζ υ T) u a * F j (ω j.1) u a -
        (x * ((1 - ρ) * X * c) + y * c)| ≤ 0.03 * d1 + N * (1.3 * ζ / M) := by
      have e1 : x * ((1 - ρ) * X * c) + y * c =
          ∑ u ∈ A, if u ∈ T then (1 - ρ) * X * c else c := by
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hx, hy]
      rw [e1, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ u ∈ A, (3 / (K : ℝ) / M + if u ∈ T then 1.3 * ζ / M else 0) :=
            sum_le_sum fun u _ => by
              have := med j (ω j.1) u h1 h3; rw [← hX, ← hc] at this; exact this
        _ = #A * (3 / K / M) + x * (1.3 * ζ / M) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, hx]
        _ ≤ n * (3 / K / M) + N * (1.3 * ζ / M) := by
            have := cW j.1
            rw [← hA] at this
            gcongr
        _ ≤ _ := by
            have h7 := P.d1c
            have : n * (3 / K / M) ≤ 0.03 * d1 := by
              rw [div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
              linarith
            linarith
    have h6 : |x * ((1 - ρ) * X * c) + y * c - ((G.degree j.1 : ℝ) - D) / (2 * ci (ω j.1))| ≤
        (N * e + (N : ℝ) ^ (3 / 4 : ℝ)) * (0.52 / M) := by
      have e1 : x * ((1 - ρ) * X * c) + y * c - ((G.degree j.1 : ℝ) - D) / (2 * ci (ω j.1)) =
          (x * ((1 - ρ) * X - qst M K ζ υ ρ) + (x * qst M K ζ υ ρ - (z - D))) * c := by
        rw [a3, div_eq_mul_one_div, ← hc]; ring
      rw [e1, abs_mul, abs_of_pos p1]
      refine mul_le_mul ?_ p2 p1.le (by
        have : 0 ≤ e := (abs_nonneg _).trans hq
        positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ hDj)
      rw [abs_mul, abs_of_nonneg x0]
      exact mul_le_mul xN hq (abs_nonneg _) N0.le
    have h8 : 0.03 * d1 + N * (1.3 * ζ / M) + (N * e + (N : ℝ) ^ (3 / 4 : ℝ)) * (0.52 / M) +
        0.9 * d1 ≤ d2 := by
      refine le_trans ?_ P.d2a
      have e2 : 20 * (N * (ζ + 4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K) +
          (N : ℝ) ^ (3 / 4 : ℝ)) / M = 20 * (N * ζ / M) + 20 * ((N * e + (N : ℝ) ^ (3 / 4 : ℝ)) / M) := by
        rw [he]; ring
      have e3 : N * (1.3 * ζ / M) = 1.3 * (N * ζ / M) := by ring
      have e4 : (N * e + (N : ℝ) ^ (3 / 4 : ℝ)) * (0.52 / M) =
        0.52 * ((N * e + (N : ℝ) ^ (3 / 4 : ℝ)) / M) := by ring
      rw [e2, e3, e4]
      have g1 : 0 < N * ζ / M := by positivity
      have g2 : 0 ≤ (N * e + (N : ℝ) ^ (3 / 4 : ℝ)) / M := by
        have : 0 ≤ e := (abs_nonneg _).trans hq
        positivity
      linarith
    rw [← hA] at h4 ⊢
    have hS : ∑ u ∈ A, (if u ∈ T then (1 - ρ) * fT K j.2.1 j.2.2 (ω j.1) (ω u) else
        fS K j.2.1 j.2.2 (ω j.1) (ω u)) = ∑ u ∈ A, F j (ω j.1) u (ω u) := by rw [hF]
    rw [hS] at h4
    by_contra! h9
    obtain ⟨i1, i2⟩ := abs_le.1 h5
    obtain ⟨i3, i4⟩ := abs_le.1 h6
    obtain ⟨i5, i6⟩ := abs_lt.1 h9
    refine absurd h4 (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith
  · obtain ⟨c1, c2⟩ := ci_c P hM r hr.1
    obtain ⟨x0, x1⟩ := Xhi P r univ
    calc _ ≤ ∑ u with G.Adj j.1 u ∧ ¬ H.Adj j.1 u, 1 / (M : ℝ) := sum_le_sum fun u _ => by
          have h1 := (abs_le.1 (med j r u hr.1 hr.2)).2
          have h2 : 3 / (K : ℝ) / M ≤ 1 / 1000 / M := div_le_div_of_nonneg_right k3 M0.le
          have h3 : 0.52 / (M : ℝ) + 1 / 1000 / M + 1 / 1000 / M ≤ 1 / M := by
            rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) M0.le
          have h4 : (if u ∈ T then (1 - ρ) * (∏ i, Rr K ζ υ (r i)) * (1 / (2 * ci r)) else
              1 / (2 * ci r)) ≤ 0.52 / (M : ℝ) := by
            split_ifs
            · refine le_trans (mul_le_of_le_one_left c1.le ?_) c2
              exact (mul_le_of_le_one_left x0 (by linarith)).trans x1
            · exact c2
          have h5 : (if u ∈ T then 1.3 * ζ / (M : ℝ) else 0) ≤ 1 / 1000 / M := by
            split_ifs
            · exact div_le_div_of_nonneg_right (by linarith) M0.le
            · positivity
          linarith
      _ ≤ n * (1 / M) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (cW _) (by positivity)
      _ = n / M := by ring
  · have : d1 ≤ n / M := by rw [le_div_iff₀ M0]; linarith [P.d1b]
    have : 0 < (n : ℝ) / M := by positivity
    linarith
  · have h1 : 400 * Real.log n * (n / M) ≤ d1 ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ M0]; linarith [P.d1a]
    nlinarith

theorem ev16 (G H : SimpleGraph V)
    (hR : ∀ t ∈ T, (1 / 2 + δ / 4) * (N : ℝ) ≤ (#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ)) :
    pr (fil (ww K ζ υ T)) (fun ω : V → Γ → Fin (K + 1) => ∃ j : V × Γ,
      (j.1 ∈ T ∧ |(#{i | (ω j.1 i).1 = 0} : ℝ) - ζ * M| ≤ d0 ∧
        |(#{i | (ω j.1 i).1 = 1 ∨ (ω j.1 i).1 = K} : ℝ) - 2 * υ * M| ≤ d0 ∧
        K * (#{i | (ω j.1 i).1 = 2 ∨ (ω j.1 i).1 + 1 = K} : ℝ) ≤ 5 * M) ∧
      (#{u ∈ {u ∈ T | G.Adj j.1 u ∧ ¬ H.Adj j.1 u} | solo K (ω j.1) (ω u) j.2} : ℝ) <
        (1 / 2 + δ / 8) * (ζ * N)) ≤ 1 / 20 := by
  have d := P.dat
  have N0 := d.N0
  have z0 := P.ζ0; have dp := P.δ0; have dd := P.δ1
  have zN : 0 < ζ * N := by positivity
  have med : ∀ (j : V × Γ) (r : Γ → Fin (K + 1)) (u : V), u ∈ T →
      ∑ a, fil (ww K ζ υ T) u a * (if solo K r a j.2 then (1 : ℝ) else 0) =
        ζ * ∏ i ∈ univ.erase j.2, Rr K ζ υ (r i) := fun j r u hu => by
    rw [← medR P r j.2]
    refine sum_congr rfl fun a _ => ?_
    unfold fil; rw [ww_T hu]
  have med' : ∀ (j : V × Γ) (r : Γ → Fin (K + 1)),
      ∑ u ∈ T with G.Adj j.1 u ∧ ¬ H.Adj j.1 u, ∑ a, fil (ww K ζ υ T) u a *
        (if solo K r a j.2 then (1 : ℝ) else 0) = #{u ∈ T | G.Adj j.1 u ∧ ¬ H.Adj j.1 u} *
          (ζ * ∏ i ∈ univ.erase j.2, Rr K ζ υ (r i)) := fun j r => by
    rw [sum_congr rfl fun u hu => med j r u (mem_filter.1 hu).1, sum_const, nsmul_eq_mul]
  refine le_trans (pr_mono (fil0 _ (ww0 P)) fun ω _ h => ?_)
    (evS P.Lg _ (ww0 P) (ww1 P) (chJ P hM hV).2.2.2.2.2.2.1 (fun j : V × Γ => j.1)
      (fun _ _ => True) (fun j => {u ∈ T | G.Adj j.1 u ∧ ¬ H.Adj j.1 u})
      (fun j => by simp) (fun j r _ a => if solo K r a j.2 then (1 : ℝ) else 0)
      (fun j r u a => by split_ifs <;> simp) (fun j r u a => by split_ifs <;> simp) (ζ * N)
      (0.1 * δ * (ζ * N)) zN (fun j r _ => ?_) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) zN.le) ?_)
  · obtain ⟨j, ⟨h0, c1, c2, c3⟩, h4⟩ := h
    refine ⟨j, trivial, le_trans ?_ (neg_le_abs _)⟩
    rw [med', sum_boole]
    have hX := Xlo P (ω j.1) c1 c2 c3
    have h5 : ∏ i, Rr K ζ υ (ω j.1 i) ≤ ∏ i ∈ univ.erase j.2, Rr K ζ υ (ω j.1 i) := by
      rw [← mul_prod_erase univ _ (mem_univ j.2)]
      exact mul_le_of_le_one_left (Xhi P _ _).1 (Rr_lo P _).2
    have h6 : (1 / 2 + δ / 4) * N * (ζ * (1 - 0.03 * δ)) ≤
        #{u ∈ T | G.Adj j.1 u ∧ ¬ H.Adj j.1 u} *
          (ζ * ∏ i ∈ univ.erase j.2, Rr K ζ υ (ω j.1 i)) :=
      mul_le_mul (hR j.1 h0) (mul_le_mul_of_nonneg_left (hX.trans h5) z0.le)
        (mul_nonneg z0.le (by linarith)) (Nat.cast_nonneg _)
    have h7 : (1 / 2 + 0.23 * δ) * (ζ * N) ≤ (1 / 2 + δ / 4) * N * (ζ * (1 - 0.03 * δ)) := by
      have : 1 / 2 + 0.23 * δ ≤ (1 / 2 + δ / 4) * (1 - 0.03 * δ) := by nlinarith
      calc _ ≤ (1 / 2 + δ / 4) * (1 - 0.03 * δ) * (ζ * N) := mul_le_mul_of_nonneg_right this zN.le
        _ = _ := by ring
    have h8 : 0 < δ * (ζ * N) := by positivity
    linarith
  · rw [med']
    have h1 : (#{u ∈ T | G.Adj j.1 u ∧ ¬ H.Adj j.1 u} : ℝ) ≤ N := by
      rw [← hT]; exact_mod_cast card_le_card (filter_subset _ _)
    obtain ⟨h2, h3⟩ := Xhi P r (univ.erase j.2)
    calc _ ≤ (N : ℝ) * (ζ * 1) := by gcongr
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_right P.ζN zN.le
    nlinarith [P.Lg]

end Even

end

section

theorem suma_l {I A : Type*} [Fintype I] [Fintype A] {p : I → A → ℝ} {E : (I → A) → Prop}
    {l : List ((I → A) → Prop)} (h : pr p E ≤ 1 / 20) (hl : ∀ F ∈ l, pr p F ≤ 1 / 20) :
    ∀ F ∈ E :: l, pr p F ≤ 1 / 20 := List.forall_mem_cons.2 ⟨h, hl⟩

theorem avv_avr {V Γ : Type} [Fintype Γ] {K : ℕ} (ω : V → Γ → Fin (K + 1)) (u v : V) :
    avv K (fun v g => (ω v g).1) u v = avr (ω u) (ω v) := by
  unfold avv avr
  refine congrArg card (filter_congr fun g _ => ?_)
  rfl

theorem fr_eq {V Γ : Type} [Fintype Γ] {K : ℕ} (ω : V → Γ → Fin (K + 1)) (v : V) (g : Γ) (b : Bool)
    (W : Finset V) : fr K (fun v g => (ω v g).1) v g b W = ∑ u ∈ W, fS K g b (ω v) (ω u) := by
  unfold fr fS
  rw [sum_filter]
  simp only [avv_avr]

theorem fr_eqT {V Γ : Type} [Fintype V] [Fintype Γ] {K : ℕ} (ω : V → Γ → Fin (K + 1)) (v : V)
    (g : Γ) (b : Bool) (T : Finset V) (R : V → Prop) :
    fr K (fun v g => (ω v g).1) v g b
      {u | u ∈ T ∧ R u ∧ ∀ g', ¬ mal K (ω v g') (ω u g')} =
      ∑ u ∈ T with R u, fT K g b (ω v) (ω u) := by
  unfold fr fT
  rw [← sum_filter]
  simp only [avv_avr]
  refine sum_congr ?_ fun _ _ => rfl
  ext u; simp only [mem_filter, mem_univ, true_and]; tauto

section Tok
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
  (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V] [Fintype Γ]
  (T : Finset V) (hT : #T = N) (a : V → ℕ) (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * (M * q))

include P hT ha has

theorem masa : 2 * ((M : ℝ) * q) - 3 * N ≤ ∑ v with v ∉ T, (a v : ℝ) ∧
    ∑ v with v ∉ T, (a v : ℝ) ≤ 2 * (M * q) ∧ 40000 * (N : ℝ) ≤ M * q := by
  have h1 : ∑ v, (a v : ℝ) = 2 * (M * q) := by exact_mod_cast has
  have h2 := sum_filter_add_sum_filter_not univ (fun v => v ∈ T) fun v => (a v : ℝ)
  have h3 : ∑ v with v ∈ T, (a v : ℝ) ≤ 3 * N := by
    calc _ ≤ ∑ v with v ∈ T, (3 : ℝ) := sum_le_sum fun v _ => by exact_mod_cast ha v
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, ← hT, mul_comm]
        congr 3; ext v; simp
  have h4 : 0 ≤ ∑ v with v ∈ T, (a v : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h5 := P.dat.Mq; have h7 := P.dat.N0
  have h6 : (10 : ℝ) ^ 5 * N ≤ n := by exact_mod_cast P.nN
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem tok_a (φ : V → Γ → ℕ) (hS : ∀ s ∉ T, #{g | φ s g ≠ 0} = M)
    (hS' : ∀ v, 97 * (M : ℝ) ≤ 100 * #{g | φ v g ≠ 0}) (g : Γ) (b : Bool)
    (h : |∑ v with v ∉ T, (if alw K b (φ v g) then (a v : ℝ) / 3 else 0) -
      (∑ v with v ∉ T, (a v : ℝ)) / 6| ≤ (M : ℝ) * q / 600) :
    |∑ v with alw K b (φ v g), (a v : ℝ) / #{g' | φ v g' ≠ 0} - q| ≤ q / 100 := by
  obtain ⟨m1, m2, m3⟩ := masa P T hT a ha has
  have M0 : (0 : ℝ) < M := by exact_mod_cast P.dat.M1
  have N0 := P.dat.N0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ v with v ∉ T, (if alw K b (φ v g) then (a v : ℝ) / 3 else 0) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS2⟩ : ∃ S, S = ∑ v with v ∉ T, (a v : ℝ) := ⟨_, rfl⟩
  rw [← hY, ← hS2] at h
  rw [← hS2] at m1 m2
  have e1 : ∑ v with alw K b (φ v g), (a v : ℝ) / #{g' | φ v g' ≠ 0} =
      ∑ v with v ∈ T, (if alw K b (φ v g) then (a v : ℝ) / #{g' | φ v g' ≠ 0} else 0) +
        3 * Y / M := by
    rw [sum_filter, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ T)]
    congr 1
    rw [hY, mul_sum, sum_div]
    refine sum_congr rfl fun v hv => ?_
    rw [hS v (mem_filter.1 hv).2]
    split_ifs <;> ring
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ v with v ∈ T,
    (if alw K b (φ v g) then (a v : ℝ) / #{g' | φ v g' ≠ 0} else 0) := ⟨_, rfl⟩
  have x0 : 0 ≤ X := by
    rw [hX]; exact sum_nonneg fun v _ => by split_ifs <;> positivity
  have x1 : X ≤ 3.1 * N / M := by
    rw [hX]
    calc _ ≤ ∑ v with v ∈ T, 3.1 / (M : ℝ) := sum_le_sum fun v _ => by
          have h2 := hS' v
          have h1 : (a v : ℝ) ≤ 3 := by exact_mod_cast ha v
          have h3 : (0 : ℝ) < #{g' | φ v g' ≠ 0} := by linarith
          split_ifs
          · rw [div_le_div_iff₀ h3 M0]
            calc (a v : ℝ) * M ≤ 3 * M := mul_le_mul_of_nonneg_right h1 M0.le
              _ ≤ _ := by linarith
          · positivity
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, ← hT]
        have : #{v | v ∈ T} = #T := by congr 1; ext v; simp
        rw [this]; ring
  rw [e1, ← hX]
  obtain ⟨i1, i2⟩ := abs_le.1 h
  have x2 : X * M ≤ 3.1 * N := (le_div_iff₀ M0).1 x1
  have x3 : 0 ≤ X * M := mul_nonneg x0 M0.le
  have e2 : X + 3 * Y / M - q = (X * M + 3 * Y - M * q) / M := by field_simp
  rw [e2, abs_div, abs_of_pos M0, div_le_iff₀ M0, abs_le]
  constructor <;> linarith

theorem tok_b (hV : Fintype.card V = n) (φ : V → Γ → ℕ) (g g' : Γ) (b b' : Bool)
    (h : |∑ v with v ∉ T, (if alw K b (φ v g) ∧ alw K b' (φ v g') then (a v : ℝ) / 3 else 0) -
      (∑ v with v ∉ T, (a v : ℝ)) / 12| ≤ (n : ℝ) / 100) :
    (Fintype.card V : ℝ) ≤ 10 * ∑ v with alw K b (φ v g) ∧ alw K b' (φ v g'), (a v : ℝ) := by
  obtain ⟨m1, m2, m3⟩ := masa P T hT a ha has
  have n0 := P.dat.n0; have h5 := P.dat.Mq
  have h1 := (abs_le.1 h).1
  have h2 : 3 * ∑ v with v ∉ T, (if alw K b (φ v g) ∧ alw K b' (φ v g') then (a v : ℝ) / 3 else 0) ≤
      ∑ v with alw K b (φ v g) ∧ alw K b' (φ v g'), (a v : ℝ) := by
    rw [sum_filter (fun v => alw K b (φ v g) ∧ alw K b' (φ v g')), mul_sum]
    refine le_trans (sum_le_sum fun v _ => ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun v _ _ => ?_)
    · split_ifs <;> linarith
    · split_ifs <;> simp
  rw [hV]
  linarith

end Tok

variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}

set_option maxHeartbeats 1000000 in
theorem niveles (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T)
    (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * (M * q))
    (hG : ∀ v, (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ))
    (hR : ∀ t ∈ T, (1 / 2 + δ / 4) * (N : ℝ) ≤ (#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ))
    (hD : ∀ t ∈ T, |(#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ) * qst M K ζ υ ρ -
      ((#{u ∈ T | G.Adj t u} : ℝ) - D)| ≤ (N : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ φ : V → Γ → ℕ, Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ := by
  have hK := P.K1
  have M0 : (0 : ℝ) < M := by exact_mod_cast P.dat.M1
  obtain ⟨ω, hω, hE⟩ := juntaE _ (fil0 (Γ := Γ) _ (ww0 (T := T) P)) (fil1 _ (ww1 P)) _
    (suma_l (ev1 P hM T hV) <| suma_l (ev2 P hM T hV) <| suma_l (ev3 P hM T hV) <|
    suma_l (ev4 P hM T hV) <| suma_l (ev5 P hM T hV) <| suma_l (ev6 P hM T hV hT) <|
    suma_l (ev7 P hM T hV hT) <| suma_l (ev8 P hM T hV G) <| suma_l (ev9 P hM T hV hT G H hHT hD) <|
    suma_l (ev10 P hM T hV hT G hG) <| suma_l (ev11 P hM T hV hT G hG) <|
    suma_l (ev12 P hM T hV hT) <| suma_l (ev13 P hM T hV) <| suma_l (ev14 P hM T hV a ha has) <|
    suma_l (ev15 P hM T hV a ha has) <| suma_l (ev16 P hM T hV hT G H hR) <|
    List.forall_mem_nil _) (by simp)
  simp only [List.forall_mem_cons] at hE
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, -⟩ := hE
  push Not at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16
  have c1 : ∀ t ∈ T, |(#{i | (ω t i).1 = 0} : ℝ) - ζ * M| ≤ d0 := fun t ht => (n1 t ht).le
  have c2 : ∀ t ∈ T, |(#{i | (ω t i).1 = 1 ∨ (ω t i).1 = K} : ℝ) - 2 * υ * M| ≤ d0 :=
    fun t ht => (n2 t ht).le
  have cS : ∀ s ∉ T, ∀ g, inn K (ω s g) := fun s hs g => by
    have h1 := (prod_ne_zero_iff.1 hω.ne') s (mem_univ s)
    have h2 := (prod_ne_zero_iff.1 h1) g (mem_univ g)
    rw [ww_S hs] at h2
    by_contra h3
    exact h2 (by unfold wS; rw [ite_eq_right h3])
  have ciS : ∀ s ∉ T, ci (ω s) = M := fun s hs => by
    unfold ci; rw [filter_true_of_mem fun g _ => cS s hs g, card_univ, hM]
  have hbien : ∀ v, bien M (ω v) := fun v => by
    refine ⟨?_, n3 v⟩
    by_cases hv : v ∈ T
    · have h1 : M ≤ #{i | (ω v i).1 = 0} + #{i | (ω v i).1 = 1 ∨ (ω v i).1 = K} + ci (ω v) := by
        rw [← hM, ← card_univ]
        refine le_trans (card_le_card (t := (({i | (ω v i).1 = 0} : Finset Γ) ∪
          ({i | (ω v i).1 = 1 ∨ (ω v i).1 = K} : Finset Γ)) ∪
            ({i | inn K (ω v i)} : Finset Γ)) fun i _ => ?_) ?_
        · by_cases h : inn K (ω v i).1
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
          · refine mem_union_left _ (mem_union.2 ?_)
            simp only [mem_filter, mem_univ, true_and]
            have := (ω v i).2
            unfold inn at h
            omega
        · exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have h2 : (M : ℝ) ≤ #{i | (ω v i).1 = 0} + #{i | (ω v i).1 = 1 ∨ (ω v i).1 = K} +
        ci (ω v) := by exact_mod_cast h1
      have h3 := (abs_le.1 (c1 v hv)).2
      have h4 := (abs_le.1 (c2 v hv)).2
      have h5 := P.d0b
      have h6 : ζ * M ≤ 1 / 10 ^ 4 * M := mul_le_mul_of_nonneg_right P.dat.ζ4 M0.le
      have h7 : υ * M ≤ 1 / 10 ^ 5 * M := mul_le_mul_of_nonneg_right P.dat.υ5 M0.le
      linarith
    · rw [ciS v hv]; linarith
  have nz : ∀ v, 97 * (M : ℝ) ≤ 100 * #{g | (ω v g).1 ≠ 0} := fun v => by
    refine (hbien v).1.trans ?_
    have : ci (ω v) ≤ #{g | (ω v g).1 ≠ 0} := card_le_card fun g hg => by
      have := (mem_filter.1 hg).2
      unfold inn at this
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have : (ci (ω v) : ℝ) ≤ #{g | (ω v g).1 ≠ 0} := by exact_mod_cast this
    linarith
  have nzS : ∀ s ∉ T, #{g | (ω s g).1 ≠ 0} = M := fun s hs => by
    rw [filter_true_of_mem fun g _ => ?_, card_univ, hM]
    have := cS s hs g
    unfold inn at this
    omega
  refine ⟨fun v g => (ω v g).1, ?_⟩
  constructor
  · exact fun v g => Nat.lt_succ_iff.1 (ω v g).2
  · exact cS
  · intro u v h; rw [avv_avr]; exact (n4 (v, u) h.symm (hbien u)).1
  · intro u v h; rw [avv_avr]; exact (n4 (v, u) h.symm (hbien u)).2
  · exact c1
  · exact c2
  · exact fun v => n3 v
  · intro g l hl
    have hl' : l < K + 1 := by unfold inn at hl; omega
    have h1 := n5 (g, ⟨l, hl'⟩) hl
    have e : #{v | (ω v g).1 = l} = #{v | ω v g = ⟨l, hl'⟩} :=
      congrArg card (filter_congr fun v _ => by simp [Fin.ext_iff])
    rw [e, hV]; exact h1
  · intro g l hl
    have hl' : l < K + 1 := by omega
    have h1 := n6 (g, ⟨l, hl'⟩) hl
    have e : #{v ∈ T | (ω v g).1 = l} = #{v ∈ T | ω v g = ⟨l, hl'⟩} :=
      congrArg card (filter_congr fun v _ => by simp [Fin.ext_iff])
    rw [e, hT]; exact h1
  · intro g; rw [hT]; exact (n7 g trivial).le
  · intro s hs g b hb
    rw [fr_eq ω]
    exact n8 (s, g, b) ⟨hbien s, ciS s hs, hb⟩
  · intro t ht g b hb
    have h1 := n9 (t, g, b) ⟨ht, hbien t, hb, c1 t ht, c2 t ht, n3 t⟩
    have e : fr K (fun v g => (ω v g).1) t g b {u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
        ∀ g', ¬ mal K (ω t g') (ω u g')} = ∑ u ∈ T with G.Adj t u ∧ ¬ H.Adj t u,
          fT K g b (ω t) (ω u) := by
      refine Eq.trans ?_ ((fr_eqT ω t g b T fun u => G.Adj t u ∧ ¬ H.Adj t u).trans ?_)
      · congr 1; ext u; simp only [mem_filter, mem_univ, true_and]; tauto
      · refine sum_congr ?_ fun _ _ => rfl
        ext u; simp only [mem_filter]
    have e2 : fr K (fun v g => (ω v g).1) t g b {s | s ∉ T ∧ G.Adj t s} + (1 - ρ) *
        fr K (fun v g => (ω v g).1) t g b {u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
          ∀ g', ¬ mal K (ω t g') (ω u g')} = ∑ u with G.Adj t u ∧ ¬ H.Adj t u, (if u ∈ T then
        (1 - ρ) * fT K g b (ω t) (ω u) else fS K g b (ω t) (ω u)) := by
      rw [e, fr_eq ω, sum_ite, mul_sum, add_comm]
      congr 1
      · refine sum_congr ?_ fun _ _ => rfl
        ext u; simp only [mem_filter, mem_univ, true_and]; tauto
      · refine sum_congr ?_ fun _ _ => rfl
        ext u; simp only [mem_filter, mem_univ, true_and]
        have := hHT t u
        tauto
    rw [e2]
    exact h1
  · intro s hs g l hl
    have hl' : l < K + 1 := by omega
    have h1 := n10 (s, g, ⟨l, hl'⟩) hl
    have e : #{t ∈ T | G.Adj s t ∧ (ω t g).1 = l} =
        #{v ∈ {t ∈ T | G.Adj s t} | ω v g = ⟨l, hl'⟩} := by
      congr 1; ext v; simp [Fin.ext_iff, and_assoc]
    rw [e, hT]; exact h1
  · intro s hs g g' b b' hg h1 h2
    obtain ⟨l, hl⟩ := h1
    obtain ⟨l', hl'⟩ := h2
    have i1 : l < K + 1 := by have := hl.2.1; unfold inn at this; omega
    have i2 : l' < K + 1 := by have := hl'.2.1; unfold inn at this; omega
    have h3 := n11 (s, g, g', ⟨l, i1⟩, ⟨l', i2⟩) ⟨hg, hl.2.1, hl'.2.1⟩
    have h4 : #{v ∈ {t ∈ T | G.Adj s t} | ω v g = ⟨l, i1⟩ ∧ ω v g' = ⟨l', i2⟩} ≤
        #{t ∈ T | G.Adj s t ∧ fit K b (ω s g) (ω t g) ∧ fit K b' (ω s g') (ω t g')} := by
      refine card_le_card fun v hv => ?_
      obtain ⟨hv, v3, v4⟩ := mem_filter.1 hv
      obtain ⟨v1, v2⟩ := mem_filter.1 hv
      have v5 : (ω v g).1 = l := congrArg Fin.val v3
      have v6 : (ω v g').1 = l' := congrArg Fin.val v4
      refine mem_filter.2 ⟨v1, v2, ?_, ?_⟩
      · rw [v5]; exact hl
      · rw [v6]; exact hl'
    have h5 : (#{v ∈ {t ∈ T | G.Adj s t} | ω v g = ⟨l, i1⟩ ∧ ω v g' = ⟨l', i2⟩} : ℝ) ≤
        #{t ∈ T | G.Adj s t ∧ fit K b (ω s g) (ω t g) ∧ fit K b' (ω s g') (ω t g')} :=
      Nat.cast_le.2 h4
    have h6 : (0 : ℝ) ≤ 3 * (K : ℝ) ^ 2 := by positivity
    rw [hT]
    exact h3.trans (mul_le_mul_of_nonneg_left h5 h6)
  · intro g g' l l' hg h1 h2
    have i1 : l < K + 1 := by unfold inn at h1; omega
    have i2 : l' < K + 1 := by omega
    have h3 := n12 (g, g', ⟨l, i1⟩, ⟨l', i2⟩) ⟨hg, h1, h2⟩
    have e : #{t ∈ T | (ω t g).1 = l ∧ (ω t g').1 = l'} =
        #{v ∈ T | ω v g = ⟨l, i1⟩ ∧ ω v g' = ⟨l', i2⟩} :=
      congrArg card (filter_congr fun v _ => by simp [Fin.ext_iff])
    rw [e]; exact h3
  · intro g g' l l' hg h1 h2
    have i1 : l < K + 1 := by unfold inn at h1; omega
    have i2 : l' < K + 1 := by omega
    have i3 : inn K l' := by unfold inn; omega
    have h3 := n13 (g, g', ⟨l, i1⟩, ⟨l', i2⟩) ⟨hg, h1, i3⟩
    have e : #{s | s ∉ T ∧ (ω s g).1 = l ∧ (ω s g').1 = l'} =
        #{v ∈ {s | s ∉ T} | ω v g = ⟨l, i1⟩ ∧ ω v g' = ⟨l', i2⟩} := by
      congr 1; ext v; simp [Fin.ext_iff]
    rw [e]; exact h3
  · intro g b
    exact tok_a P T hT a ha has (fun v g => (ω v g).1) nzS nz g b (n14 (g, b) trivial).le
  · intro g g' b b' hg
    exact tok_b P T hT a ha has hV (fun v g => (ω v g).1) g g' b b' (n15 (g, g', b, b') hg).le
  · intro t ht g
    have h1 := n16 (t, g) ⟨ht, c1 t ht, c2 t ht, n3 t⟩
    rw [hT]
    refine h1.trans (Nat.cast_le.2 (card_le_card fun v hv => ?_))
    simp only [mem_filter, solo] at hv ⊢
    obtain ⟨⟨v1, v2, v3⟩, v4, v5⟩ := hv
    exact ⟨v1, v2, v3, v4, v5⟩

end

section

theorem empuja {Ω Φ : Type*} [Fintype Ω] [Fintype Φ] [DecidableEq Φ] (p : Ω → ℝ)
    (F : Ω → Φ) (Q : Φ → Prop) [DecidablePred Q] :
    ∑ f with Q f, ∑ ω with F ω = f, p ω = ∑ ω with Q (F ω), p ω := by
  have : ∀ f, (if Q f then ∑ ω with F ω = f, p ω else 0) =
      ∑ ω, if F ω = f then (if Q (F ω) then p ω else 0) else 0 := fun f => by
    by_cases h : Q f
    · rw [ite_eq_left h, sum_filter]
      exact sum_congr rfl fun ω _ => by
        by_cases k : F ω = f
        · rw [ite_eq_left k, ite_eq_left k, k, ite_eq_left h]
        · rw [ite_eq_right k, ite_eq_right k]
    · rw [ite_eq_right h]
      refine (sum_eq_zero fun ω _ => ?_).symm
      by_cases k : F ω = f
      · rw [ite_eq_left k, k, ite_eq_right h]
      · rw [ite_eq_right k]
  rw [sum_filter, sum_congr rfl fun f _ => this f, sum_comm, sum_filter]
  exact sum_congr rfl fun ω _ => by simp

theorem reparte {V B : Type} [Fintype V] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (w : V → B → ℝ) (x : B → ℕ) (h0 : ∀ t ∈ S, ∀ b, 0 ≤ w t b) (h1 : ∀ t ∈ S, ∑ b, w t b = 1)
    (h2 : ∀ b, ∑ t ∈ S, w t b = x b) :
    ∃ μ : (V → B) → ℝ, (∀ f, 0 ≤ μ f) ∧ ∑ f, μ f = 1 ∧
      (∀ f, μ f ≠ 0 → (∀ t ∈ S, w t (f t) ≠ 0) ∧ ∀ b, #{t ∈ S | f t = b} = x b) ∧
      ∀ t ∈ S, ∀ b, ∑ f with f t = b, μ f = w t b := by
  have hc : Fintype.card S = Fintype.card (Σ b, Fin (x b)) := by
    have : ((#S : ℕ) : ℝ) = ((∑ b, x b : ℕ) : ℝ) := by
      push_cast
      rw [sum_congr rfl fun b _ => (h2 b).symm, sum_comm, sum_congr rfl h1]; simp
    simpa using Nat.cast_injective this
  obtain ⟨e⟩ := Fintype.card_eq.1 hc
  have z : ∀ t ∈ S, ∀ b, x b = 0 → w t b = 0 := fun t ht b hb =>
    (sum_eq_zero_iff_of_nonneg fun t ht => h0 t ht b).1 (by rw [h2 b, hb]; simp) t ht
  have cu : ∀ b, #{u : S | (e u).1 = b} = x b := by
    intro b
    refine Eq.trans ?_ (Finset.card_fin (x b))
    rw [← card_map e.toEmbedding, ← card_map (Function.Embedding.sigmaMk (β := fun b => Fin (x b)) b)]
    congr 1
    ext ⟨c, i⟩
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding,
      Function.Embedding.sigmaMk_apply]
    constructor
    · rintro ⟨u, hu, h⟩
      rw [h] at hu
      subst hu
      exact ⟨i, rfl⟩
    · rintro ⟨j, h⟩
      exact ⟨e.symm ⟨c, i⟩, by rw [e.apply_symm_apply, ← h], by simp⟩
  have fib : ∀ t ∈ S, ∀ b, ∑ u : S with (e u).1 = b, w t (e u).1 / x (e u).1 = w t b := by
    intro t ht b
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, nsmul_eq_mul, cu]
    by_cases hb : x b = 0
    · rw [z t ht b hb, hb]; simp
    · field_simp
  obtain ⟨P, hP⟩ : ∃ P : Matrix S S ℝ, ∀ t u, P t u = w t (e u).1 / x (e u).1 :=
    ⟨Matrix.of fun t u => w t (e u).1 / x (e u).1, fun _ _ => rfl⟩
  have dob : P ∈ doublyStochastic ℝ S := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun t u => ?_, fun t => ?_, fun u => ?_⟩
    · rw [hP]; exact div_nonneg (h0 _ t.2 _) (by positivity)
    · rw [← h1 t t.2, ← sum_congr rfl fun b _ => fib t t.2 b, sum_congr rfl fun u _ => hP t u]
      exact (sum_fiberwise _ _ _).symm
    · rw [sum_congr rfl fun t _ => hP t u, ← sum_div, sum_coe_sort S fun t => w t (e u).1, h2]
      refine div_self ?_
      have := (e u).2.pos
      positivity
  obtain ⟨p, p0, p1, p2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic dob
  have p3 : ∀ t u : S, ∑ σ with σ t = u, p σ = w t (e u).1 / x (e u).1 := by
    intro t u
    rw [← hP, ← p2, Matrix.sum_apply, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  obtain ⟨F, hF⟩ : ∃ F : Equiv.Perm S → V → B, ∀ σ, ∀ t : S, F σ t = (e (σ t)).1 :=
    ⟨fun σ t => if h : t ∈ S then (e (σ ⟨t, h⟩)).1 else Classical.arbitrary B,
      fun σ t => by simp⟩
  refine ⟨fun f => ∑ σ with F σ = f, p σ, fun f => sum_nonneg fun σ _ => p0 σ, ?_, ?_, ?_⟩
  · rw [← p1]; exact sum_fiberwise _ _ _
  · intro f hf
    obtain ⟨σ, hσ, hp⟩ := exists_ne_zero_of_sum_ne_zero hf
    have hσ : F σ = f := (mem_filter.1 hσ).2
    subst hσ
    refine ⟨fun t ht h => hp ?_, fun b => ?_⟩
    · rw [hF σ ⟨t, ht⟩] at h
      refine (sum_eq_zero_iff_of_nonneg fun τ _ => p0 τ).1
        ((p3 ⟨t, ht⟩ (σ ⟨t, ht⟩)).trans (by simp only [h, zero_div])) σ (by simp)
    · rw [← cu b]
      refine (card_bij (fun u _ => ((σ.symm u : S) : V)) (fun u hu => ?_) (fun u _ v _ h => ?_)
        fun t ht => ?_).symm
      · have := hF σ (σ.symm u)
        rw [σ.apply_symm_apply, (mem_filter.1 hu).2] at this
        exact mem_filter.2 ⟨(σ.symm u).2, this⟩
      · exact σ.symm.injective (Subtype.ext h)
      · obtain ⟨h1, h2⟩ := mem_filter.1 ht
        exact ⟨σ ⟨t, h1⟩, by rw [mem_filter, ← hF σ ⟨t, h1⟩]; exact ⟨mem_univ _, h2⟩, by simp⟩
  · intro t ht b
    refine (empuja p F fun f => f t = b).trans ?_
    rw [← fib t ht b, sum_congr rfl fun u _ => (p3 ⟨t, ht⟩ u).symm]
    refine Eq.trans ?_ (empuja p (fun σ => σ ⟨t, ht⟩) fun u => (e u).1 = b).symm
    exact sum_congr (by ext σ; simp [hF σ ⟨t, ht⟩]) fun _ _ => rfl

theorem flujo {Γ V : Type} [Fintype Γ] (I : Finset (Γ × Bool)) (S : Finset V)
    (A : V → Γ × Bool → Prop) (hA : ∀ t σ, A t σ → σ ∈ I) (ξ : Γ × Bool → ℝ) {c Ξ B : ℝ}
    (c0 : 0 < c) (hc : ∀ σ ∈ I, ∀ σ' ∈ I, σ.1 ≠ σ'.1 → c ≤ #{t ∈ S | A t σ ∧ A t σ'})
    (hξ : ∀ σ ∈ I, |ξ σ| ≤ Ξ) (h0 : ∑ σ ∈ I, ξ σ = 0) (B0 : 0 < B) (hB : B + 2 ≤ #I) :
    ∃ u : V → Γ × Bool → ℝ, (∀ t σ, ¬ A t σ → u t σ = 0) ∧ (∀ t, ∑ σ, u t σ = 0) ∧
      (∀ σ ∈ I, ∑ t ∈ S, u t σ = ξ σ) ∧
      ∀ t σ, |u t σ| ≤ #{σ' | A t σ'} * (2 * ((Ξ + 2 * Ξ / B) / B) / c) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = #I := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Γ → ℝ, ∀ g, X g = ∑ σ ∈ I with σ.1 = g, ξ σ := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Γ → ℝ, ∀ g, k g = #{σ ∈ I | σ.1 = g} := ⟨_, fun _ => rfl⟩
  rw [← hm] at hB
  have Ξ0 : 0 ≤ Ξ := by
    have : I.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hm
      linarith
    obtain ⟨σ, hσ⟩ := this
    exact (abs_nonneg _).trans (hξ σ hσ)
  have k2 : ∀ g, #{σ ∈ I | σ.1 = g} ≤ 2 := fun g =>
    (card_le_card (t := univ.image fun b => (g, b)) fun σ hσ =>
      mem_image.2 ⟨σ.2, mem_univ _, by rw [← (mem_filter.1 hσ).2]⟩).trans
      (card_image_le.trans (by simp))
  have k3 : ∀ g, k g ≤ 2 := fun g => by rw [hk]; exact_mod_cast k2 g
  have k0 : ∀ g, 0 ≤ k g := fun g => by rw [hk]; positivity
  have mk : ∀ g, B ≤ m - k g := fun g => by linarith [k3 g]
  have m0 : 0 < m := by linarith
  obtain ⟨f, hf⟩ : ∃ f : Γ × Bool → ℝ, ∀ σ, f σ = (ξ σ - X σ.1 / m) / (m - k σ.1) :=
    ⟨_, fun _ => rfl⟩
  have fg : ∀ g, ∑ σ ∈ I with σ.1 = g, f σ = X g / m := by
    intro g
    have h1 : m - k g ≠ 0 := by linarith [mk g]
    rw [sum_congr rfl fun σ hσ => (by rw [hf, (mem_filter.1 hσ).2] :
      f σ = (ξ σ - X g / m) / (m - k g)), ← sum_div, sum_sub_distrib, ← hX, sum_const,
      nsmul_eq_mul, ← hk, div_eq_iff h1]
    field_simp
  have f0 : ∑ σ ∈ I, f σ = 0 := by
    rw [← sum_fiberwise I Prod.fst f, sum_congr rfl fun g _ => fg g, ← sum_div,
      sum_congr rfl fun g _ => hX g, sum_fiberwise I Prod.fst ξ, h0, zero_div]
  have fΞ : ∀ σ ∈ I, |f σ| ≤ (Ξ + 2 * Ξ / B) / B := by
    intro σ hσ
    have h1 : |X σ.1| ≤ 2 * Ξ := by
      rw [hX]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ Ξ fun τ hτ =>
        hξ τ (mem_of_mem_filter _ hτ)).trans ?_)
      rw [nsmul_eq_mul, ← hk]
      exact mul_le_mul_of_nonneg_right (k3 _) Ξ0
    have h2 : 0 < m - k σ.1 := B0.trans_le (mk _)
    rw [hf, abs_div, abs_of_pos h2]
    refine div_le_div₀ (by positivity) ?_ B0 (mk _)
    have h3 := abs_add_le (ξ σ) (-(X σ.1 / m))
    rw [abs_neg, ← sub_eq_add_neg] at h3
    refine h3.trans (add_le_add (hξ σ hσ) ?_)
    rw [abs_div, abs_of_pos m0]
    exact div_le_div₀ (by positivity) h1 B0 (by linarith)
  obtain ⟨F, hF⟩ : ∃ F, F = (Ξ + 2 * Ξ / B) / B := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; positivity
  rw [← hF] at fΞ ⊢
  obtain ⟨T, hT⟩ : ∃ T : Γ × Bool → Γ × Bool → ℝ, ∀ σ σ', T σ σ' = #{t ∈ S | A t σ ∧ A t σ'} :=
    ⟨_, fun _ _ => rfl⟩
  have Ts : ∀ σ σ', T σ σ' = T σ' σ := fun σ σ' => by
    rw [hT, hT]; simp only [and_comm]
  obtain ⟨e, he⟩ : ∃ e : Γ × Bool → Γ × Bool → ℝ, ∀ σ σ', e σ σ' =
    if σ.1 = σ'.1 then 0 else (f σ - f σ') / T σ σ' := ⟨_, fun _ _ => rfl⟩
  have es : ∀ σ σ', e σ σ' = -e σ' σ := fun σ σ' => by
    rw [he, he]
    by_cases h : σ.1 = σ'.1
    · rw [ite_eq_left h, ite_eq_left h.symm, neg_zero]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Ts, ← neg_div, neg_sub]
  refine ⟨fun t σ => ∑ σ', if A t σ ∧ A t σ' then e σ σ' else 0, fun t σ h => ?_, fun t => ?_,
    fun σ hσ => ?_, fun t σ => ?_⟩
  · exact sum_eq_zero fun σ' _ => ite_eq_right fun h1 => h h1.1
  · have h : ∑ σ, ∑ σ', (if A t σ ∧ A t σ' then e σ σ' else 0) =
        -∑ σ, ∑ σ', (if A t σ ∧ A t σ' then e σ σ' else 0) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun σ' _ => ?_
      by_cases h : A t σ ∧ A t σ'
      · rw [ite_eq_left h, ite_eq_left h.symm, es]
      · rw [ite_eq_right h, ite_eq_right fun h1 => h h1.symm, neg_zero]
    linarith
  · rw [sum_comm]
    have h1 : ∀ σ', ∑ t ∈ S, (if A t σ ∧ A t σ' then e σ σ' else 0) =
        if σ' ∈ I then (if σ'.1 = σ.1 then 0 else f σ - f σ') else 0 := by
      intro σ'
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← hT]
      by_cases h : σ' ∈ I
      · rw [ite_eq_left h, he]
        by_cases h2 : σ.1 = σ'.1
        · rw [ite_eq_left h2, ite_eq_left h2.symm, mul_zero]
        · rw [ite_eq_right h2, ite_eq_right (Ne.symm h2)]
          refine mul_div_cancel₀ _ ?_
          have := hc σ hσ σ' h h2
          rw [← hT] at this
          linarith
      · rw [ite_eq_right h, hT, filter_false_of_mem fun t _ h1 => h (hA t σ' h1.2)]
        simp
    rw [sum_congr rfl fun σ' _ => h1 σ', ← sum_filter, filter_mem_eq_inter, univ_inter]
    have h2 : ∑ σ' ∈ I, (if σ'.1 = σ.1 then 0 else f σ - f σ') =
        ∑ σ' ∈ I, (f σ - f σ') - ∑ σ' ∈ I with σ'.1 = σ.1, (f σ - f σ') := by
      rw [sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun σ' _ => ?_
      by_cases h : σ'.1 = σ.1
      · rw [ite_eq_left h, ite_eq_left h, sub_self]
      · rw [ite_eq_right h, ite_eq_right h, sub_zero]
    rw [h2, sum_sub_distrib, sum_sub_distrib, f0, fg, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, ← hk, ← hm]
    have h3 : m - k σ.1 ≠ 0 := by linarith [mk σ.1]
    have h4 : (m - k σ.1) * f σ = ξ σ - X σ.1 / m := by rw [hf]; field_simp
    linarith
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun σ' _ => ?_
    have h9 : 0 ≤ 2 * F / c := by positivity
    by_cases h : A t σ ∧ A t σ'
    · rw [ite_eq_left h, ite_eq_left h.2, he]
      by_cases h2 : σ.1 = σ'.1
      · rw [ite_eq_left h2, abs_zero]; exact h9
      · have h3 := hc σ (hA t σ h.1) σ' (hA t σ' h.2) h2
        rw [← hT] at h3
        have h4 : 0 < T σ σ' := c0.trans_le h3
        rw [ite_eq_right h2, abs_div, abs_of_pos h4]
        refine div_le_div₀ (by positivity) ?_ c0 h3
        have h5 := abs_le.1 (fΞ σ (hA t σ h.1))
        have h6 := abs_le.1 (fΞ σ' (hA t σ' h.2))
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [ite_eq_right h, abs_zero]
      split_ifs
      · exact h9
      · exact le_rfl

theorem fit_uno {K x y : ℕ} {b b' : Bool} (h : fit K b x y) (h' : fit K b' x y) : b = b' := by
  obtain ⟨_, _, h1⟩ := h
  obtain ⟨_, _, h2⟩ := h'
  cases b <;> cases b' <;> simp [st] at h1 h2 ⊢ <;> omega

theorem avv_card {V Γ : Type} [Fintype Γ] (K : ℕ) (φ : V → Γ → ℕ) (s t : V) :
    #{σ : Γ × Bool | fit K σ.2 (φ s σ.1) (φ t σ.1)} = avv K φ s t := by
  refine card_bij (fun σ _ => σ.1) (fun σ hσ => ?_) (fun σ hσ σ' hσ' h => ?_) fun g hg => ?_
  · exact mem_filter.2 ⟨mem_univ _, σ.2, (mem_filter.1 hσ).2⟩
  · have h1 := (mem_filter.1 hσ).2
    have h2 := (mem_filter.1 hσ').2
    rw [← h] at h2
    exact Prod.ext h (fit_uno h1 h2)
  · obtain ⟨b, hb⟩ := (mem_filter.1 hg).2
    exact ⟨(g, b), mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩

def orilla (K : ℕ) (b : Bool) : ℕ := if b then K else 1

theorem no_casi {K x : ℕ} {b : Bool} (hx : inn K x) (h : ¬ casi K b x) :
    (b = true ∧ x + 1 = K) ∨ (b = false ∧ x = 2) := by
  obtain ⟨h1, h2⟩ := hx
  cases b
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra h3
    exact h ⟨x - 1, ⟨h1, h2⟩, ⟨by omega, by omega⟩, by simp only [st]; simp; omega⟩
  · refine Or.inl ⟨rfl, ?_⟩
    by_contra h3
    exact h ⟨x + 1, ⟨h1, h2⟩, ⟨by omega, by omega⟩, by simp [st]⟩

theorem st_orilla {K x : ℕ} {b : Bool} (hx : inn K x) (h : ¬ casi K b x) :
    st b x (orilla K b) := by
  rcases no_casi hx h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · simp [st, orilla, h1]
  · simp [st, orilla, h1]

theorem orilla_st {K x y : ℕ} {b : Bool} (hx : inn K x) (h : st b x y) (hy : ¬ inn K y) :
    ¬ casi K b x ∧ y = orilla K b := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : ¬ (2 ≤ y ∧ y + 1 ≤ K) := hy
  cases b
  · have h4 : x = y + 1 := by simpa [st] using h
    refine ⟨?_, by simp only [orilla]; simp; omega⟩
    rintro ⟨z, _, ⟨h5, _⟩, h6⟩
    have h7 : x = z + 1 := by simpa [st] using h6
    omega
  · have h4 : y = x + 1 := by simpa [st] using h
    refine ⟨?_, by simp only [orilla]; simp; omega⟩
    rintro ⟨z, _, ⟨_, h5⟩, h6⟩
    have h7 : z = x + 1 := by simpa [st] using h6
    omega

theorem parejas {V S : Type} [Fintype V] [Fintype S] (a : V → ℕ) (q : ℕ) (A : V → S → Prop)
    (has : ∑ v, a v = Fintype.card S * q)
    (key : ∀ D : Finset V, ∑ v ∈ D, a v ≤ q * #{σ | ∃ v ∈ D, A v σ}) :
    ∃ τ : V → S → ℕ, (∀ v, ∑ σ, τ v σ = a v) ∧ (∀ σ, ∑ v, τ v σ = q) ∧
      ∀ v σ, τ v σ ≠ 0 → A v σ := by
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun x : Σ v, Fin (a v) => ({y | A x.1 y.1} : Finset (S × Fin q))).1 fun s => by
      have h1 : #s ≤ ∑ v ∈ s.image Sigma.fst, a v := by
        refine (card_le_card (t := (s.image Sigma.fst).sigma fun v => univ) fun x hx => ?_).trans ?_
        · exact mem_sigma.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩
        · rw [card_sigma]; simp
      refine (h1.trans (key _)).trans ?_
      have h2 : q * #{σ | ∃ v ∈ s.image Sigma.fst, A v σ} =
          #(({σ | ∃ v ∈ s.image Sigma.fst, A v σ} : Finset S) ×ˢ (univ : Finset (Fin q))) := by
        rw [card_product, card_univ, Fintype.card_fin, mul_comm]
      rw [h2]
      refine card_le_card fun y hy => ?_
      obtain ⟨v, hv, hA⟩ := (mem_filter.1 (mem_product.1 hy).1).2
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hA⟩⟩
  have hb : f.Bijective := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [has]⟩
  refine ⟨fun v σ => #{i : Fin (a v) | (f ⟨v, i⟩).1 = σ}, fun v => ?_, fun σ => ?_,
    fun v σ hv => ?_⟩
  · refine (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (a v)))) (t := univ)
      (f := fun i => (f ⟨v, i⟩).1) fun _ _ => mem_univ _).symm.trans (by simp)
  · have h1 : ∑ v, #{i : Fin (a v) | (f ⟨v, i⟩).1 = σ} = #{x | (f x).1 = σ} := by
      simp only [card_filter]
      exact (Fintype.sum_sigma fun x : Σ v, Fin (a v) => if (f x).1 = σ then 1 else 0).symm
    refine h1.trans ?_
    rw [card_equiv (t := ({σ} : Finset S) ×ˢ (univ : Finset (Fin q))) (Equiv.ofBijective f hb)
      fun x => by
        rw [mem_product, mem_singleton, mem_filter]
        exact ⟨fun h => ⟨h.2, mem_univ _⟩, fun h => ⟨mem_univ _, h.1⟩⟩]
    simp
  · obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hv)
    have h1 := (mem_filter.1 (h ⟨v, i⟩)).2
    rw [(mem_filter.1 hi).2] at h1
    exact h1

theorem alw_or {K x : ℕ} (h : x ≠ 0) : ∃ b, alw K b x ∧ ¬ alw K (!b) x := by
  by_cases h1 : 2 * x ≤ K
  · refine ⟨true, ?_⟩
    simp only [alw, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    omega
  · refine ⟨false, ?_⟩
    simp only [alw, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    omega

theorem alw_zero {K : ℕ} (b : Bool) : ¬ alw K b 0 := by
  cases b <;> simp [alw]

theorem alw_card {Γ : Type} [Fintype Γ] {K : ℕ} (φ : Γ → ℕ) (c : ℝ) :
    ∑ σ : Γ × Bool, (if alw K σ.2 (φ σ.1) then c else 0) = #{g | φ g ≠ 0} * c := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : φ g = 0
  · simp only [h, alw_zero]; simp
  · obtain ⟨b, h1, h2⟩ := alw_or (K := K) h
    cases b <;> simp_all

variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}

theorem tokens (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * (M * q))
    (φ : V → Γ → ℕ) (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) :
    ∃ τ : V → Γ × Bool → ℕ, (∀ v, ∑ σ, τ v σ = a v) ∧ (∀ σ, ∑ v, τ v σ = q) ∧
      ∀ v σ, τ v σ ≠ 0 → alw K σ.2 (φ v σ.1) := by
  have R := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast R.M1
  have q0 : (0 : ℝ) < q := by exact_mod_cast R.q1
  have M2 : 2 ≤ M := by
    have h1 := R.KM; have h2 := R.K4
    have : (2 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  obtain ⟨A, hA⟩ : ∃ A : V → ℕ, ∀ v, A v = #{g' | φ v g' ≠ 0} := ⟨_, fun _ => rfl⟩
  have A1 : ∀ v, (0 : ℝ) < A v := by
    intro v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by have := R.Kn; have := P.K1; omega)
    obtain ⟨u, hu⟩ := exists_ne v
    have h1 := hφ.avl u v hu
    have h2 : avv K φ u v ≠ 0 := fun h => by rw [h] at h1; simp at h1; linarith
    obtain ⟨g, hg⟩ := card_pos.1 (Nat.pos_of_ne_zero h2)
    obtain ⟨b, h3, h4, h5⟩ := (mem_filter.1 hg).2
    have : 0 < A v := by
      rw [hA]
      exact card_pos.2 ⟨g, mem_filter.2 ⟨mem_univ _, by have := h4.1; omega⟩⟩
    exact_mod_cast this
  have AM : ∀ v, (A v : ℝ) ≤ M := fun v => by
    have : A v ≤ M := by rw [hA, ← hM]; exact card_le_univ _
    exact_mod_cast this
  obtain ⟨W, hW⟩ : ∃ W : V → Γ × Bool → ℝ, ∀ v σ, W v σ =
    if alw K σ.2 (φ v σ.1) then (a v : ℝ) / A v else 0 := ⟨_, fun _ _ => rfl⟩
  have W0 : ∀ v σ, 0 ≤ W v σ := fun v σ => by
    rw [hW]; split_ifs
    · have := A1 v; positivity
    · exact le_rfl
  have row : ∀ v, ∑ σ, W v σ = a v := fun v => by
    rw [sum_congr rfl fun σ _ => hW v σ, alw_card, ← hA]
    have := A1 v
    field_simp
  have col : ∀ σ, ∑ v, W v σ ≤ 1.01 * q := fun σ => by
    have h1 := (abs_le.1 (hφ.tok σ.1 σ.2)).2
    simp only [← hA] at h1
    rw [sum_congr rfl fun v _ => hW v σ, ← sum_filter]
    linarith
  have lo : ∀ (D : Finset V) (σ σ' : Γ × Bool), σ.1 ≠ σ'.1 →
      (∀ v ∈ D, ¬ alw K σ'.2 (φ v σ'.1)) → ∑ v ∈ D, W v σ ≤ 0.82 * q := by
    intro D σ σ' hσ hD
    have h1 := hφ.tok' σ.1 σ'.1 σ.2 σ'.2 hσ
    rw [hV] at h1
    have h2 : ∑ v ∈ D, W v σ ≤ ∑ v, (W v σ -
        if alw K σ.2 (φ v σ.1) ∧ alw K σ'.2 (φ v σ'.1) then (a v : ℝ) / M else 0) := by
      have h3 : ∀ v, 0 ≤ W v σ -
          if alw K σ.2 (φ v σ.1) ∧ alw K σ'.2 (φ v σ'.1) then (a v : ℝ) / M else 0 := fun v => by
        by_cases h : alw K σ.2 (φ v σ.1) ∧ alw K σ'.2 (φ v σ'.1)
        · rw [ite_eq_left h, hW, ite_eq_left h.1, sub_nonneg]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (A1 v) (AM v)
        · rw [ite_eq_right h, sub_zero]; exact W0 v σ
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ D) fun v _ _ => h3 v)
      refine sum_congr rfl fun v hv => ?_
      rw [ite_eq_right fun h => hD v hv h.2, sub_zero]
    rw [sum_sub_distrib, ← sum_filter, ← sum_div] at h2
    have h4 := col σ
    have h5 : (q : ℝ) / 5 ≤ (∑ v with alw K σ.2 (φ v σ.1) ∧ alw K σ'.2 (φ v σ'.1), (a v : ℝ)) / M := by
      rw [le_div_iff₀ M0]
      have := R.Mq'
      linarith
    linarith
  refine parejas a q (fun v (σ : Γ × Bool) => alw K σ.2 (φ v σ.1))
    (by rw [has, Fintype.card_prod, hM, Fintype.card_bool]; ring) fun D => ?_
  obtain ⟨X, hX⟩ : ∃ X : Finset (Γ × Bool), X =
    ({σ | ∃ v ∈ D, alw K σ.2 (φ v σ.1)} : Finset (Γ × Bool)) := ⟨_, rfl⟩
  rw [← hX]
  have hX' : ∀ σ ∉ X, ∀ v ∈ D, ¬ alw K σ.2 (φ v σ.1) := fun σ hσ v hv h =>
    hσ (by rw [hX]; exact mem_filter.2 ⟨mem_univ _, v, hv, h⟩)
  by_cases hu : X = univ
  · refine (sum_le_sum_of_subset (subset_univ D)).trans ?_
    rw [has, hu, card_univ, Fintype.card_prod, hM, Fintype.card_bool]
    exact le_of_eq (by ring)
  obtain ⟨σ0, h0⟩ : ∃ σ0, σ0 ∉ X := by
    by_contra! h
    exact hu (eq_univ_iff_forall.2 h)
  have tot : ∑ v ∈ D, (a v : ℝ) = ∑ σ ∈ X, ∑ v ∈ D, W v σ := by
    rw [sum_congr rfl fun v _ => (row v).symm, sum_comm]
    refine (sum_subset (subset_univ X) fun σ _ hσ => sum_eq_zero fun v hv => ?_).symm
    rw [hW, ite_eq_right (hX' σ hσ v hv)]
  obtain ⟨σ1, h1⟩ : ∃ σ1 : Γ × Bool, σ1 = (σ0.1, !σ0.2) := ⟨_, rfl⟩
  have ot : ∀ σ ∈ X, σ ≠ σ1 → σ.1 ≠ σ0.1 := by
    rintro ⟨g, b⟩ hσ h2 (h3 : g = σ0.1)
    subst h3
    apply h2
    rw [h1]
    have : b ≠ σ0.2 := fun h => h0 ((show (σ0.1, b) = σ0 from Prod.ext rfl h) ▸ hσ)
    rw [Bool.eq_not_of_ne this]
  have fin : ∑ σ ∈ X, ∑ v ∈ D, W v σ ≤ q * #X := by
    by_cases h2 : σ1 ∈ X
    · by_cases h3 : ∃ σ2 ∈ X, σ2 ≠ σ1
      · obtain ⟨σ2, h4, h5⟩ := h3
        have h6 : 2 ≤ #X := by
          rw [← card_pair h5]
          exact card_le_card (by simp [insert_subset_iff, h2, h4])
        have h7 : ((#(X.erase σ1) : ℕ) : ℝ) = #X - 1 := by
          rw [card_erase_of_mem h2, Nat.cast_sub (by omega)]; simp
        have h8 : (2 : ℝ) ≤ #X := by exact_mod_cast h6
        rw [← add_sum_erase X _ h2]
        have h9 : ∑ σ ∈ X.erase σ1, ∑ v ∈ D, W v σ ≤ ∑ σ ∈ X.erase σ1, 0.82 * (q : ℝ) :=
          sum_le_sum fun σ hσ => lo D σ σ0
            (ot σ (mem_of_mem_erase hσ) (ne_of_mem_erase hσ)) (hX' σ0 h0)
        rw [sum_const, nsmul_eq_mul, h7] at h9
        have h10 : ∑ v ∈ D, W v σ1 ≤ 1.01 * q :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ D) fun v _ _ => W0 v σ1).trans (col σ1)
        nlinarith
      · push Not at h3
        have h4 : X = {σ1} := by
          ext σ; rw [mem_singleton]
          exact ⟨h3 σ, fun h => h ▸ h2⟩
        obtain ⟨g, hg⟩ : ∃ g : Γ, g ≠ σ1.1 := by
          have : Nontrivial Γ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
          exact exists_ne _
        have h5 := lo D σ1 (g, true) hg.symm (hX' _ (by
          rw [h4, mem_singleton]
          rintro rfl
          exact hg rfl))
        rw [h4, sum_singleton, card_singleton]
        push_cast
        linarith
    · have h9 : ∑ σ ∈ X, ∑ v ∈ D, W v σ ≤ ∑ σ ∈ X, (q : ℝ) :=
        sum_le_sum fun σ hσ => (lo D σ σ0
          (ot σ hσ fun h => h2 (h ▸ hσ)) (hX' σ0 h0)).trans (by linarith)
      rw [sum_const, nsmul_eq_mul] at h9
      linarith
  rw [← tot] at fin
  exact_mod_cast fin

theorem corr_num {K M N Ξ B v : ℝ} (hK : 10 ^ 4 ≤ K) (hKM : 10 ^ 7 * K ≤ M) (N0 : 0 < N)
    (Ξ0 : 0 ≤ Ξ) (hB : B = 1.99 * M) (hv : 2 * K * v ≤ 5 * M) :
    v * (2 * ((Ξ + 2 * Ξ / B) / B) / (N / (3 * K ^ 2))) ≤ 8 * K * Ξ / N := by
  have K0 : 0 < K := by linarith
  have M0 : 0 < M := by linarith
  have B0 : 0 < B := by rw [hB]; linarith
  have h1 : 2 * Ξ / B ≤ 0.001 * Ξ := by
    rw [div_le_iff₀ B0]
    have : 2000 ≤ B := by rw [hB]; linarith
    nlinarith
  have h2 : (Ξ + 2 * Ξ / B) / B ≤ 1.001 * Ξ / B := by gcongr; linarith
  have h3 : v ≤ 5 * M / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc v * (2 * ((Ξ + 2 * Ξ / B) / B) / (N / (3 * K ^ 2)))
      ≤ 5 * M / (2 * K) * (2 * (1.001 * Ξ / B) / (N / (3 * K ^ 2))) := by gcongr
    _ = 15.015 / 1.99 * (K * Ξ / N) := by rw [hB]; field_simp; ring
    _ ≤ 8 * (K * Ξ / N) := by
        have : 0 ≤ K * Ξ / N := by positivity
        refine mul_le_mul_of_nonneg_right ?_ this
        norm_num
    _ = _ := by ring

theorem pos_num {K M N Ξ v r : ℝ} (N0 : 0 < N) (hΞ : 100 * M * Ξ ≤ N)
    (Ξ0 : 0 ≤ Ξ) (hv : 2 * K * v ≤ 5 * M) (v0 : 0 < v) (hr : 11 / 36 ≤ r) :
    8 * K * Ξ / N ≤ r / v := by
  rw [div_le_div_iff₀ N0 v0]
  have h1 : 8 * K * Ξ * v ≤ 4 * Ξ * (5 * M) := by nlinarith
  nlinarith

theorem borde_num {K n q υ N c x : ℝ} (n0 : 0 < n) (q0 : 0 < q) (K0 : 0 < K)
    (hυ : υ * N * K = 8 * n) (c0 : 0 < c) (hc : 9 * υ * N ≤ 20 * c) (hx : x ≤ q) :
    x / c ≤ 5 * q * K / (18 * n) := by
  refine (div_le_div_of_nonneg_right hx c0.le).trans ?_
  rw [div_le_div_iff₀ c0 (by positivity)]
  have h1 : 9 * υ * N * K ≤ 20 * c * K := by gcongr
  have h2 : 18 * n ≤ 5 * (K * c) := by linarith
  nlinarith

theorem fr_parte {V Γ : Type} [Fintype V] [Fintype Γ] (G : SimpleGraph V) (T : Finset V) (K : ℕ)
    (φ : V → Γ → ℕ) (s : V) (g : Γ) (b : Bool) :
    fr K φ s g b {v | G.Adj s v} =
      fr K φ s g b {v | v ∉ T ∧ G.Adj s v} + fr K φ s g b {t ∈ T | G.Adj s t} := by
  unfold fr
  rw [← sum_filter_add_sum_filter_not (filter _ (filter (fun v => G.Adj s v) univ)) (· ∉ T)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext v; simp only [mem_filter, mem_univ, true_and]; tauto
  · refine sum_congr ?_ fun _ _ => rfl
    ext v; simp only [mem_filter, mem_univ, true_and, not_not]; tauto

section
variable {V Γ : Type} [Fintype Γ]

theorem fuera_card {K M : ℕ} (hK : 4 ≤ K) (φ : V → Γ → ℕ) (s : V) (hin : ∀ g, inn K (φ s g))
    (h : K * (#{g | φ s g = 2 ∨ φ s g + 1 = K} : ℝ) ≤ 5 * M) :
    K * (#{σ : Γ × Bool | ¬ casi K σ.2 (φ s σ.1)} : ℝ) ≤ 5 * M := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun σ => σ.1) (fun σ hσ => ?_) fun σ hσ σ' hσ' h => ?_)
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rcases no_casi (hin _) (mem_filter.1 (mem_coe.1 hσ)).2 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  · have h1 := no_casi (hin _) (mem_filter.1 (mem_coe.1 hσ)).2
    have h2 := no_casi (hin _) (mem_filter.1 (mem_coe.1 hσ')).2
    replace h : σ.1 = σ'.1 := h
    rw [← h] at h2
    refine Prod.ext h ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1.1, h2.1]
    · omega
    · omega
    · rw [h1.1, h2.1]

theorem ori_card {K : ℕ} (hK : 4 ≤ K) (φ : V → Γ → ℕ) (s t : V) (hin : ∀ g, inn K (φ s g)) :
    #{σ : Γ × Bool | ¬ casi K σ.2 (φ s σ.1) ∧ φ t σ.1 = orilla K σ.2} ≤ ori K φ s t := by
  refine card_le_card_of_injOn (fun σ => σ.1) (fun σ hσ => ?_) fun σ hσ σ' hσ' h => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 hσ)).2
    rcases no_casi (hin _) h1 with h | h
    · rw [h.1] at h2; exact Or.inr ⟨h.2, by simpa [orilla] using h2⟩
    · rw [h.1] at h2; exact Or.inl ⟨h.2, by simpa [orilla] using h2⟩
  · have h1 := no_casi (hin _) (mem_filter.1 (mem_coe.1 hσ)).2.1
    have h2 := no_casi (hin _) (mem_filter.1 (mem_coe.1 hσ')).2.1
    replace h : σ.1 = σ'.1 := h
    rw [← h] at h2
    refine Prod.ext h ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1.1, h2.1]
    · omega
    · omega
    · rw [h1.1, h2.1]

end

theorem pesosS (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (φ : V → Γ → ℕ)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (s : V) (hs : s ∉ T) (k : ℕ)
    (ha : a s ≤ 3) (hd : G.degree s + a s + 2 * k = 2 * (M * q))
    (hG : (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj s t} : ℝ))
    (τ L : Γ × Bool → ℕ) (hτ : ∑ σ, τ σ = a s) (hτ' : ∀ σ, τ σ ≠ 0 → alw K σ.2 (φ s σ.1))
    (kk : Γ → ℕ) (hk : ∑ g, kk g = k) (hkq : ∀ g, kk g ≤ q)
    (hkM : ∀ g, |(kk g : ℝ) - k / M| ≤ 1) (hL : ∑ σ, L σ = #{v | v ∉ T ∧ G.Adj s v})
    (hL0 : ∀ σ, ¬ casi K σ.2 (φ s σ.1) → L σ = 0)
    (hL1 : ∀ g b, casi K b (φ s g) →
      |(L (g, b) : ℝ) - fr K φ s g b {v | v ∉ T ∧ G.Adj s v}| ≤ d1) :
    ∃ μ : (V → Γ × Bool) → ℝ,
      Pes G T n N M K q Ξ φ s (fun σ => L σ + τ σ + kk σ.1) μ := by
  have R := P.dat
  have hin := hφ.inS s hs
  have hK := P.K1
  have K4 := R.K4
  have hKM := R.KM
  have K0 : (0 : ℝ) < K := by linarith
  have M0 : (0 : ℝ) < M := by linarith
  have q0 : (0 : ℝ) < q := by exact_mod_cast R.q1
  have N0 := R.N0
  have n0 := R.n0
  have d30 : 0 ≤ d3 := by
    have h1 := P.d3a
    have h2 := P.Lg
    have h3 := P.υ0
    have h4 : 0 ≤ υ * N / K := by positivity
    linarith
  have Ξ0 : 0 ≤ Ξ := by
    have h1 := P.Ξa
    have h2 := P.d1p
    have h4 : 0 ≤ q * K * d3 / n := by positivity
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = {t ∈ T | G.Adj s t} := ⟨_, rfl⟩
  have Sne : ∀ t ∈ S, s ≠ t := fun t ht h => by
    rw [hS, ← h] at ht; exact hs (mem_filter.1 ht).1
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 5 * q * K / (18 * n) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  obtain ⟨x, hx⟩ : ∃ x : Γ × Bool → ℝ, ∀ σ, x σ = q - (L σ + τ σ + kk σ.1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Γ × Bool → ℝ, ∀ σ, c σ = #{t ∈ S | φ t σ.1 = orilla K σ.2} :=
    ⟨_, fun _ => rfl⟩
  have xo : ∀ σ : Γ × Bool, ¬ casi K σ.2 (φ s σ.1) → 0 ≤ x σ ∧ x σ ≤ q := by
    intro σ h
    have h1 : τ σ = 0 := by
      by_contra h1
      have h2 := hτ' σ h1
      rcases no_casi (hin σ.1) h with h3 | h3
      · rw [h3.1] at h2
        have h4 : 1 ≤ φ s σ.1 ∧ 2 * φ s σ.1 ≤ K := by simpa [alw] using h2
        omega
      · rw [h3.1] at h2
        have h4 : K < 2 * φ s σ.1 := by simpa [alw] using h2
        omega
    have h2 : (kk σ.1 : ℝ) ≤ q := by exact_mod_cast hkq σ.1
    have h3 : (0 : ℝ) ≤ kk σ.1 := Nat.cast_nonneg _
    rw [hx, hL0 σ h, h1]
    push_cast
    constructor <;> linarith
  have co : ∀ σ : Γ × Bool, 9 * υ * N ≤ 20 * c σ := by
    intro σ
    have h1 := hφ.can s hs σ.1 (orilla K σ.2) (by cases σ.2 <;> simp [orilla])
    rw [hT] at h1
    rwa [hc, hS, filter_filter]
  have c0 : ∀ σ : Γ × Bool, 0 < c σ := fun σ => by
    have h1 := co σ
    have h2 : 0 < 9 * υ * N := by have := P.υ0; positivity
    linarith
  obtain ⟨o, ho⟩ : ∃ o : V → Γ × Bool → ℝ, ∀ t σ, o t σ =
    if ¬ casi K σ.2 (φ s σ.1) ∧ φ t σ.1 = orilla K σ.2 then x σ / c σ else 0 := ⟨_, fun _ _ => rfl⟩
  have o0 : ∀ t σ, 0 ≤ o t σ := fun t σ => by
    rw [ho]; split_ifs with h
    · exact div_nonneg (xo σ h.1).1 (c0 σ).le
    · exact le_rfl
  have oe : ∀ t σ, o t σ ≤ if ¬ casi K σ.2 (φ s σ.1) ∧ φ t σ.1 = orilla K σ.2 then e else 0 :=
      fun t σ => by
    rw [ho]; split_ifs with h
    · rw [he]; exact borde_num n0 q0 K0 P.υK (c0 σ) (co σ) (xo σ h.1).2
    · exact le_rfl
  obtain ⟨U, hU⟩ : ∃ U : Finset (Γ × Bool),
    U = ({σ | ¬ casi K σ.2 (φ s σ.1)} : Finset (Γ × Bool)) := ⟨_, rfl⟩
  have U5 : K * (#U : ℝ) ≤ 5 * M := by
    rw [hU]; exact fuera_card (by omega) φ s hin (hφ.dos s)
  have mU : ∀ σ, σ ∈ U ↔ ¬ casi K σ.2 (φ s σ.1) := fun σ => by rw [hU]; simp
  have ot : ∀ t, ∑ σ, o t σ ≤ ori K φ s t * e := fun t => by
    refine (sum_le_sum fun σ _ => oe t σ).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ori_card (by omega) φ s t hin)) e0
  have ot' : ∀ t, ∑ σ, o t σ ≤ 25 / 36 := fun t => by
    refine (sum_le_sum fun σ _ => oe t σ).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h1 : (#{σ : Γ × Bool | ¬ casi K σ.2 (φ s σ.1) ∧ φ t σ.1 = orilla K σ.2} : ℝ) ≤ #U := by
      rw [hU]
      exact Nat.cast_le.2 (card_le_card fun σ hσ => mem_filter.2
        ⟨mem_univ _, (mem_filter.1 hσ).2.1⟩)
    refine (mul_le_mul_of_nonneg_right h1 e0).trans ?_
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 := mul_le_mul_of_nonneg_right U5 q0.le
    have h3 := R.Mq'
    linarith
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ t, r t = 1 - ∑ σ, o t σ := ⟨_, fun _ => rfl⟩
  have r1 : ∀ t, 11 / 36 ≤ r t := fun t => by rw [hr]; linarith [ot' t]
  have v1 : ∀ t ∈ S, 3 * (M : ℝ) ≤ 2 * K * avv K φ s t := fun t ht => hφ.avl s t (Sne t ht)
  have v2 : ∀ t ∈ S, 2 * K * (avv K φ s t : ℝ) ≤ 5 * M := fun t ht => hφ.avu s t (Sne t ht)
  have v0 : ∀ t ∈ S, (0 : ℝ) < avv K φ s t := fun t ht => by
    by_contra! h
    have h1 := v1 t ht
    have h2 : 2 * K * (avv K φ s t : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have v3 : ∀ t ∈ S, 1 / (avv K φ s t : ℝ) ≤ 2 * K / (3 * M) := fun t ht => by
    rw [div_le_div_iff₀ (v0 t ht) (by positivity)]
    linarith [v1 t ht]
  obtain ⟨A, hA⟩ : ∃ A : V → Γ × Bool → Prop, ∀ t σ, A t σ ↔ fit K σ.2 (φ s σ.1) (φ t σ.1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have Acard : ∀ t, #{σ | A t σ} = avv K φ s t := fun t => by
    rw [← avv_card]; simp only [hA]
  have Aca : ∀ t σ, A t σ → casi K σ.2 (φ s σ.1) := fun t σ h => ⟨_, (hA t σ).1 h⟩
  obtain ⟨i, hi⟩ : ∃ i : V → Γ × Bool → ℝ, ∀ t σ, i t σ =
    if A t σ then r t / avv K φ s t else 0 := ⟨_, fun _ _ => rfl⟩
  have irow : ∀ t ∈ S, ∑ σ, i t σ = r t := fun t ht => by
    rw [sum_congr rfl fun σ _ => hi t σ, ← sum_filter, sum_const, nsmul_eq_mul, Acard]
    exact mul_div_cancel₀ _ (v0 t ht).ne'
  obtain ⟨I, hI⟩ : ∃ I : Finset (Γ × Bool), I = Uᶜ := ⟨_, rfl⟩
  have mI : ∀ σ, σ ∈ I ↔ casi K σ.2 (φ s σ.1) := fun σ => by
    rw [hI, mem_compl, mU, not_not]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Γ × Bool → ℝ, ∀ σ, ξ σ = x σ - ∑ t ∈ S, i t σ := ⟨_, fun _ => rfl⟩
  have ocol : ∀ σ ∈ U, ∑ t ∈ S, o t σ = x σ := by
    intro σ hσ
    have h1 : ∀ t, o t σ = if φ t σ.1 = orilla K σ.2 then x σ / c σ else 0 := fun t => by
      rw [ho]; simp only [(mU σ).1 hσ, not_false_eq_true, true_and]
    rw [sum_congr rfl fun t _ => h1 t, ← sum_filter, sum_const, nsmul_eq_mul, ← hc]
    exact mul_div_cancel₀ _ (c0 σ).ne'
  have xsum : ∑ σ, x σ = #S := by
    have h1 : ∑ σ : Γ × Bool, kk σ.1 = 2 * k := by
      rw [Fintype.sum_prod_type, ← hk, mul_sum]
      exact sum_congr rfl fun g _ => by rw [Fintype.sum_bool]; ring
    have h2 : G.degree s = #{v | v ∉ T ∧ G.Adj s v} + #S := by
      rw [← card_neighborFinset_eq_degree, hS,
        ← card_filter_add_card_filter_not (s := G.neighborFinset s) (· ∉ T)]
      congr 2
      · ext v; simp [and_comm]
      · ext v; simp [and_comm]
    have h3 : (∑ σ, L σ + ∑ σ, τ σ + ∑ σ : Γ × Bool, kk σ.1) + #S = 2 * (M * q) := by
      rw [hL, hτ, h1]; omega
    have h4 : ((∑ σ, L σ + ∑ σ, τ σ + ∑ σ : Γ × Bool, kk σ.1 + #S : ℕ) : ℝ) = 2 * (M * q) := by
      rw [h3]; push_cast; ring
    push_cast at h4
    rw [sum_congr rfl fun σ _ => hx σ, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      sum_const, card_univ, Fintype.card_prod, hM, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    linarith
  have ξ0 : ∑ σ ∈ I, ξ σ = 0 := by
    have h1 : ∑ σ ∈ I, ∑ t ∈ S, i t σ = ∑ t ∈ S, r t := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [← irow t ht]
      refine sum_subset (subset_univ I) fun σ _ hσ => ?_
      rw [hi, ite_eq_right fun h => hσ ((mI σ).2 (Aca t σ h))]
    have h2 : ∑ t ∈ S, ∑ σ, o t σ = ∑ σ ∈ U, x σ := by
      rw [sum_comm, ← sum_congr rfl ocol]
      refine (sum_subset (subset_univ U) fun σ _ hσ => sum_eq_zero fun t _ => ?_).symm
      rw [ho, ite_eq_right fun h => hσ ((mU σ).2 h.1)]
    have h3 := sum_add_sum_compl U x
    rw [← hI, xsum] at h3
    rw [sum_congr rfl fun σ _ => hξ σ, sum_sub_distrib, h1, sum_congr rfl fun t _ => hr t,
      sum_sub_distrib, h2, sum_const, nsmul_eq_mul]
    linarith
  have ξΞ : ∀ σ ∈ I, |ξ σ| ≤ Ξ := by
    rintro ⟨g, b⟩ hσ
    have hca : casi K b (φ s g) := (mI _).1 hσ
    obtain ⟨l, hl⟩ : ∃ l, l = ∑ t ∈ S with A t (g, b), (∑ σ, o t σ) * (1 / (avv K φ s t : ℝ)) :=
      ⟨_, rfl⟩
    have h4 : ∑ t ∈ S, i t (g, b) = fr K φ s g b S - l := by
      unfold fr
      rw [sum_congr rfl fun t _ => hi t (g, b), ← sum_filter, hl,
        ← filter_congr fun t _ => hA t (g, b), ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [hr]; ring
    have h5 : 0 ≤ l := by
      rw [hl]
      refine sum_nonneg fun t ht => mul_nonneg (sum_nonneg fun σ _ => o0 t σ) ?_
      have := v0 t (mem_filter.1 ht).1
      positivity
    have h6 : l ≤ q * K * d3 / n := by
      have k1 : l ≤ (∑ σ, ∑ t ∈ S with A t (g, b), o t σ) * (2 * K / (3 * M)) := by
        rw [hl, sum_comm, sum_mul]
        exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (v3 t (mem_filter.1 ht).1)
          (sum_nonneg fun σ _ => o0 t σ)
      have k2 : ∀ σ, ∑ t ∈ S with A t (g, b), o t σ ≤ if σ ∈ U then d3 * e else 0 := by
        intro σ
        by_cases h : σ ∈ U
        · rw [ite_eq_left h]
          have k3 : ∑ t ∈ S with A t (g, b), o t σ ≤
              ∑ t ∈ S with A t (g, b), if φ t σ.1 = orilla K σ.2 then e else 0 := by
            refine sum_le_sum fun t _ => (oe t σ).trans (le_of_eq ?_)
            simp only [(mU σ).1 h, not_false_eq_true, true_and]
          refine k3.trans ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ e0
          by_cases h1 : g = σ.1
          · rw [filter_false_of_mem]
            · simpa using d30
            · intro t ht h2
              have h3 := ((hA t (g, b)).1 (mem_filter.1 ht).2).2.1
              dsimp only at h3
              rw [h1, h2] at h3
              obtain ⟨k4, k5⟩ := h3
              cases h7 : σ.2 <;> rw [h7] at k4 k5 <;> simp [orilla] at k4 k5
          · obtain ⟨y, hy⟩ := hca
            refine le_trans (Nat.cast_le.2 (card_le_card fun t ht => ?_))
              (hφ.juT g σ.1 y (orilla K σ.2) h1 hy.2.1 (by cases σ.2 <;> simp [orilla]))
            obtain ⟨k4, k5⟩ := mem_filter.1 ht
            obtain ⟨k6, k7⟩ := mem_filter.1 k4
            rw [hS] at k6
            refine mem_filter.2 ⟨(mem_filter.1 k6).1, ?_, k5⟩
            have k8 := ((hA t (g, b)).1 k7).2.2
            have k9 := hy.2.2
            cases b <;> simp [st] at k8 k9 <;> omega
        · rw [ite_eq_right h]
          refine le_of_eq (sum_eq_zero fun t _ => ?_)
          rw [ho, ite_eq_right fun h2 => h ((mU σ).2 h2.1)]
      have k3 := sum_le_sum fun σ (_ : σ ∈ univ) => k2 σ
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at k3
      refine k1.trans ((mul_le_mul_of_nonneg_right k3 (by positivity)).trans ?_)
      have k4 : (#U : ℝ) * (d3 * e) * (2 * K / (3 * M)) =
          K * #U * (2 * (d3 * e) / (3 * M)) := by ring
      rw [k4]
      refine (mul_le_mul_of_nonneg_right U5 (by positivity)).trans ?_
      have k5 : 5 * M * (2 * (d3 * e) / (3 * M)) = 25 / 27 * (q * K * d3 / n) := by
        rw [he]; field_simp; ring
      have k6 : 0 ≤ q * K * d3 / n := by positivity
      rw [k5]
      linarith
    have h1 := hφ.frS s hs g b hca
    rw [fr_parte G T, ← hS] at h1
    have h1 := abs_le.1 h1
    have h2 := abs_le.1 (hL1 g b hca)
    have h3 := abs_le.1 (hkM g)
    have h7 : (q : ℝ) = G.degree s / (2 * M) + a s / (2 * M) + k / M := by
      have : ((G.degree s + a s + 2 * k : ℕ) : ℝ) = ((2 * (M * q) : ℕ) : ℝ) := by rw [hd]
      push_cast at this
      field_simp
      linarith
    have h8 : (a s : ℝ) ≤ 3 := by exact_mod_cast ha
    have h9 : (τ (g, b) : ℝ) ≤ a s := by
      rw [← hτ]; exact_mod_cast single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (g, b))
    have h10 : (0 : ℝ) ≤ τ (g, b) := Nat.cast_nonneg _
    have h11 : (a s : ℝ) / (2 * M) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h12 : 0 ≤ (a s : ℝ) / (2 * M) := by positivity
    have h13 := P.Ξa
    rw [hξ, h4, hx, abs_le]
    dsimp only
    constructor <;> linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1.99 * M := ⟨_, rfl⟩
  have Ic : B + 2 ≤ #I := by
    have h1 : ((#U + #I : ℕ) : ℝ) = M * 2 := by
      rw [hI, card_add_card_compl, Fintype.card_prod, hM, Fintype.card_bool]; push_cast; rfl
    push_cast at h1
    have h2 : (10 : ℝ) ^ 4 * #U ≤ 5 * M :=
      (mul_le_mul_of_nonneg_right K4 (Nat.cast_nonneg _)).trans U5
    rw [hB]; linarith
  obtain ⟨u, u1, u2, u3, u4⟩ := flujo (c := N / (3 * K ^ 2)) (Ξ := Ξ) (B := B) I S A
    (fun t σ h => (mI σ).2 (Aca t σ h)) ξ (by positivity) (fun σ hσ σ' hσ' h => by
      have h1 := hφ.par s hs σ.1 σ'.1 σ.2 σ'.2 h ((mI σ).1 hσ) ((mI σ').1 hσ')
      rw [hT] at h1
      rw [div_le_iff₀ (by positivity), hS, filter_filter]
      simp only [hA]
      linarith) ξΞ ξ0 (by rw [hB]; linarith) Ic
  have u5 : ∀ t ∈ S, ∀ σ, |u t σ| ≤ 8 * K * Ξ / N := fun t ht σ => by
    refine (u4 t σ).trans ?_
    rw [Acard]
    exact corr_num K4 hKM N0 Ξ0 hB (v2 t ht)
  obtain ⟨w, hw⟩ : ∃ w : V → Γ × Bool → ℝ, ∀ t σ, w t σ = o t σ + i t σ + u t σ :=
    ⟨_, fun _ _ => rfl⟩
  have w0 : ∀ t ∈ S, ∀ σ, 0 ≤ w t σ := fun t ht σ => by
    rw [hw]
    have h1 := o0 t σ
    by_cases h : A t σ
    · rw [hi, ite_eq_left h]
      have h2 := pos_num N0 P.Ξb Ξ0 (v2 t ht) (v0 t ht) (r1 t)
      have h3 := (abs_le.1 (u5 t ht σ)).1
      linarith
    · rw [hi, ite_eq_right h, u1 t σ h]; linarith
  have wrow : ∀ t ∈ S, ∑ σ, w t σ = 1 := fun t ht => by
    rw [sum_congr rfl fun σ _ => hw t σ, sum_add_distrib, sum_add_distrib, irow t ht, u2, hr]
    ring
  have wcol : ∀ σ, ∑ t ∈ S, w t σ = x σ := fun σ => by
    rw [sum_congr rfl fun t _ => hw t σ, sum_add_distrib, sum_add_distrib]
    by_cases h : σ ∈ U
    · have h1 : ∀ t, ¬ A t σ := fun t h1 => (mU σ).1 h (Aca t σ h1)
      rw [ocol σ h, sum_eq_zero fun t _ => by rw [hi, ite_eq_right (h1 t)],
        sum_eq_zero fun t _ => u1 t σ (h1 t)]
      ring
    · have h1 : σ ∈ I := by rw [hI]; exact mem_compl.2 h
      rw [u3 σ h1, hξ, sum_eq_zero fun t _ => by
        rw [ho, ite_eq_right fun h2 => h ((mU σ).2 h2.1)]]
      ring
  have yq : ∀ σ : Γ × Bool, L σ + τ σ + kk σ.1 ≤ q := fun σ => by
    have h1 : 0 ≤ x σ := by rw [← wcol]; exact sum_nonneg fun t ht => w0 t ht σ
    rw [hx] at h1
    have : ((L σ + τ σ + kk σ.1 : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have : Nonempty Γ := Fintype.card_pos_iff.1 (by rw [hM]; exact R.M1)
  obtain ⟨μ, m1, m2, m3, m4⟩ := reparte S w (fun σ => q - (L σ + τ σ + kk σ.1)) w0 wrow
    fun σ => by rw [wcol, hx, Nat.cast_sub (yq σ)]; push_cast; ring
  refine ⟨μ, m1, m2, fun f hf t ht hst => ?_, fun f hf σ => ?_, fun t ht hst g b h => ?_,
    fun t ht hst g b h h' => ?_⟩
  · have h1 := (m3 f hf).1 t (by rw [hS]; exact mem_filter.2 ⟨ht, hst⟩)
    by_cases h : A t (f t)
    · exact ((hA _ _).1 h).2.2
    · by_cases h2 : ¬ casi K (f t).2 (φ s (f t).1) ∧ φ t (f t).1 = orilla K (f t).2
      · rw [h2.2]; exact st_orilla (hin _) h2.1
      · exact absurd (by rw [hw, ho, hi, ite_eq_right h, ite_eq_right h2, u1 _ _ h]; ring) h1
  · have h1 := (m3 f hf).2 σ
    rw [hS, filter_filter] at h1
    rw [h1]
    exact Nat.sub_add_cancel (yq σ)
  · have ht' : t ∈ S := by rw [hS]; exact mem_filter.2 ⟨ht, hst⟩
    have h1 : A t (g, b) := (hA _ _).2 h
    rw [m4 t ht', hw, ho, hi, ite_eq_left h1, ite_eq_right fun h2 => h2.1 (Aca t _ h1)]
    have h2 := abs_le.1 (u5 t ht' (g, b))
    have h3 : r t / (avv K φ s t : ℝ) =
        1 / avv K φ s t - (∑ σ, o t σ) * (1 / avv K φ s t) := by rw [hr]; ring
    have h4 : (∑ σ, o t σ) * (1 / (avv K φ s t : ℝ)) ≤
        ori K φ s t * (q * K ^ 2 / (5 * n * M)) := by
      refine (mul_le_mul (ot t) (v3 t ht') (by have := v0 t ht'; positivity)
        (by positivity)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [he, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ q * K ^ 2 * (n * M : ℝ) := by positivity
      linarith
    have h5 : 0 ≤ (∑ σ, o t σ) * (1 / (avv K φ s t : ℝ)) :=
      mul_nonneg (sum_nonneg fun σ _ => o0 t σ) (by have := v0 t ht'; positivity)
    rw [h3, abs_le]
    constructor <;> linarith
  · have ht' : t ∈ S := by rw [hS]; exact mem_filter.2 ⟨ht, hst⟩
    have h1 : ¬ A t (g, b) := fun h1 => h' ((hA _ _).1 h1).2.1
    have h2 := orilla_st (hin g) h h'
    rw [m4 t ht', hw, hi, ite_eq_right h1, u1 _ _ h1, add_zero, add_zero, ← he]
    refine (oe t (g, b)).trans (le_of_eq ?_)
    exact ite_eq_left h2

end

section

section Cg

theorem cg_pr {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ) (B : Prop)
    (E : (I → A) → Prop) (ε : ℝ) (hε : 0 ≤ ε) (h : B → pr p E ≤ ε) :
    pr p (fun ω => B ∧ E ω) ≤ ε := by
  by_cases hB : B
  · simpa only [hB, true_and] using h hB
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) hε
    rw [ite_eq_right fun h2 => hB h2.1, mul_zero]

variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}

theorem Par.cg (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) :
    480 * Real.log n ≤ q ∧ 0 ≤ Ξ ∧ 0 ≤ d4 ∧ E ≤ N ∧
      0 ≤ 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) ∧
      M * (10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n)) ≤ n := by
  have d := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have n0 := d.n0
  have N0 := d.N0
  have hL := P.Lg
  have z0 := P.ζ0
  have u0 := P.υ0
  have dp := P.d0p
  have d1p := P.d1p
  have hd3 : 0 ≤ d3 := le_trans (by positivity) P.d3a
  have hd4 : 0 ≤ d4 := le_trans (by positivity) P.d4a
  have hΞ : 0 ≤ Ξ := le_trans (by positivity) P.Ξa
  have hd2 : d1 ≤ d2 := le_trans (le_add_of_nonneg_right (by positivity)) P.d2a
  have hE : E ≤ N := by
    have h1 := (abs_le.1 P.Db).2
    have h2 := P.Da
    have h4 : 0 ≤ 2 * ζ * (M * q) := by positivity
    have h5 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have h3 : (δ / 10 + ρ) * N ≤ 1 * N :=
      mul_le_mul_of_nonneg_right (by linarith [P.δ1, P.ρ1]) N0.le
    linarith
  have her := P.er
  obtain ⟨A, hA⟩ : ∃ A, A = 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) :=
    ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have h1 : 2 * d1 + A + d2 ≤ E / (100 * M) := by rw [hA]; linarith
  have h2 : (2 * d1 + A + d2) * (100 * M) ≤ E := (le_div_iff₀ (by positivity)).1 h1
  have h2' : 200 * (M * d1) + 100 * (M * A) + 100 * (M * d2) ≤ E := by linarith
  have k1 : 0 ≤ M * A := by positivity
  have k2 : 0 ≤ M * d1 := by positivity
  have k3 : 0 ≤ M * d2 := mul_nonneg M0.le (d1p.le.trans hd2)
  have h3 : 10 ^ 5 * (N : ℝ) ≤ n := by exact_mod_cast P.nN
  have h4 : M * d1 ≤ n / 10 ^ 7 := by linarith
  have h6 : M * (400 * Real.log n) * n ≤ (M * d1) * (M * d1) := by
    have := mul_le_mul_of_nonneg_left P.d1a M0.le
    linarith
  have h7 : (M * d1) * (M * d1) ≤ (n / 10 ^ 7) * (n / 10 ^ 7) := mul_le_mul h4 h4 k2 (by positivity)
  have h8 : M * (400 * Real.log n) ≤ n / 10 ^ 14 := by
    refine le_of_mul_le_mul_right (h6.trans (h7.trans (le_of_eq ?_))) n0
    ring
  have h9 : M * (480 * Real.log n) ≤ M * q := by
    have := d.Mq
    linarith
  rw [← hA]
  exact ⟨le_of_mul_le_mul_left h9 M0, hΞ, hd4, hE, A0, by linarith⟩

theorem cg_st {b : Bool} {x y y' : ℕ} (h : st b x y) (h' : st b x y') : y = y' := by
  cases b <;> simp [st] at h h' <;> omega

theorem cg_sti {b : Bool} {x y : ℕ} : st b x y ↔ st (!b) y x := by
  cases b <;> simp [st]

theorem cg_fit {b : Bool} {x y : ℕ} : fit K b x y ↔ fit K (!b) y x := by
  unfold fit
  rw [cg_sti]
  tauto

variable {V Γ : Type} [Fintype V] [Fintype Γ]

theorem cg_avv (φ : V → Γ → ℕ) (u v : V) : avv K φ u v = avv K φ v u := by
  unfold avv
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨b, h⟩; exact ⟨_, cg_fit.1 h⟩
  · rintro ⟨b, h⟩; exact ⟨_, cg_fit.1 h⟩

variable {G H : SimpleGraph V} {T : Finset V} {a : V → ℕ} {φ : V → Γ → ℕ}

theorem cg_niv (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (x : ℕ) (g : Γ) (b : Bool) :
    5 * K * (#{u | fit K b x (φ u g)} : ℝ) ≤ 6 * Fintype.card V := by
  rcases (univ.filter fun u => fit K b x (φ u g)).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h]; simp
  · have hu' := (mem_filter.1 hu).2
    refine le_trans ?_ (hφ.niv g (φ u g) hu'.2.1)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (univ.filter fun u => fit K b x (φ u g)) ⊆ univ.filter fun v => φ v g = φ u g :=
      fun v hv => mem_filter.2 ⟨mem_univ _, cg_st (mem_filter.1 hv).2.2.2 hu'.2.2⟩
    exact_mod_cast card_le_card h1

theorem cg_fr (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hV : Fintype.card V = n)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (v : V) (g : Γ) (b : Bool) (W : Finset V)
    (hW : v ∉ W) : 0 ≤ fr K φ v g b W ∧ M * fr K φ v g b W ≤ n := by
  have d := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  refine ⟨sum_nonneg fun u _ => by positivity, ?_⟩
  have h1 : fr K φ v g b W ≤
      ∑ u ∈ W with fit K b (φ v g) (φ u g), 2 * (K : ℝ) / (3 * M) := by
    refine sum_le_sum fun u hu => ?_
    have hne : v ≠ u := fun h => hW (h ▸ (mem_filter.1 hu).1)
    have h2 := hφ.avl v u hne
    have h3 : (0 : ℝ) < avv K φ v u := by
      by_contra! h
      have : (2 : ℝ) * K * avv K φ v u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    rw [div_le_div_iff₀ h3 (by positivity)]
    linarith
  have h2 : (#{u ∈ W | fit K b (φ v g) (φ u g)} : ℝ) ≤ #{u | fit K b (φ v g) (φ u g)} := by
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
  have h3 := cg_niv hφ (φ v g) g b
  rw [hV] at h3
  rw [sum_const, nsmul_eq_mul] at h1
  have h4 : M * (#{u ∈ W | fit K b (φ v g) (φ u g)} * (2 * K / (3 * M)) : ℝ) =
      2 / 3 * (K * #{u ∈ W | fit K b (φ v g) (φ u g)}) := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h1 M0.le
  rw [h4] at h5
  have h6 := mul_le_mul_of_nonneg_left h2 K0.le
  have := d.n0
  linarith

theorem cg_ori (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) {t : V} (ht : t ∈ T) (g : Γ) (b : Bool)
    (hi : inn K (φ t g)) :
    ∑ s with (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g), (ori K φ s t : ℝ) ≤
      (2 * υ * M + d0) * d4 := by
  have hK := P.K1
  have hd4 := P.cg.2.2.1
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = univ.filter fun s =>
    (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g) := ⟨_, rfl⟩
  rw [← hS]
  have h1 : ∑ s ∈ S, (ori K φ s t : ℝ) = ∑ g', (#{s ∈ S | (φ s g' = 2 ∧ φ t g' = 1) ∨
      (φ s g' + 1 = K ∧ φ t g' = K)} : ℝ) := by
    simp only [ori, card_filter, Nat.cast_sum]
    exact sum_comm
  have h2 : ∀ g', (#{s ∈ S | (φ s g' = 2 ∧ φ t g' = 1) ∨ (φ s g' + 1 = K ∧ φ t g' = K)} : ℝ) ≤
      if φ t g' = 1 ∨ φ t g' = K then d4 else 0 := fun g' => by
    split_ifs with h
    · rcases S.eq_empty_or_nonempty with h0 | ⟨s0, hs0⟩
      · rw [h0]; simpa using hd4
      rw [hS] at hs0
      have hf := (mem_filter.1 hs0).2.2
      have hg : g ≠ g' := by rintro rfl; unfold inn at hi; omega
      have h3 : ∀ l', (l' = 2 ∨ l' + 1 = K) → (∀ s, (φ s g' = 2 ∧ φ t g' = 1) ∨
          (φ s g' + 1 = K ∧ φ t g' = K) → φ s g' = l') → (#{s ∈ S | (φ s g' = 2 ∧ φ t g' = 1) ∨
          (φ s g' + 1 = K ∧ φ t g' = K)} : ℝ) ≤ d4 := fun l' hl hl' => by
        refine le_trans ?_ (hφ.juS g g' (φ s0 g) l' hg hf.2.1 hl)
        exact_mod_cast card_le_card fun s hs => by
          obtain ⟨h4, h5⟩ := mem_filter.1 hs
          rw [hS] at h4
          have h6 := (mem_filter.1 h4).2
          exact mem_filter.2 ⟨mem_univ _, h6.1.1, cg_st h6.2.2.2 hf.2.2, hl' s h5⟩
      rcases h with h | h
      · exact h3 2 (Or.inl rfl) fun s hs => by omega
      · exact h3 (K - 1) (Or.inr (by omega)) fun s hs => by omega
    · rw [filter_eq_empty_iff.2 fun s _ h3 => h (by tauto)]
      simp
  have h3 := (abs_le.1 (hφ.bor t ht)).2
  rw [h1]
  refine (sum_le_sum fun g' _ => h2 g').trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hd4

theorem cargas (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (φ : V → Γ → ℕ)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (y : V → Γ × Bool → ℕ)
    (μ : V → (V → Γ × Bool) → ℝ) (hμ : ∀ s ∉ T, Pes G T n N M K q Ξ φ s (y s) (μ s)) :
    ∃ f : V → V → Γ × Bool, (∀ s ∉ T, μ s (f s) ≠ 0) ∧
      Car G T n N M K q υ d0 d1 d4 Ξ φ f := by
  have d := P.dat
  obtain ⟨hq, hΞ, hd4, -, A0, A1⟩ := P.cg
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have K0 : (0 : ℝ) < K := by linarith [d.K4]
  have n0 := d.n0
  have N0 := d.N0
  have hL := P.Lg
  have q0 : (0 : ℝ) < q := by linarith
  have hK := P.K1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 * Real.exp (-(10 * Real.log n)) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have hΓ : Nonempty Γ := Fintype.card_pos_iff.1 (by rw [hM]; exact d.M1)
  obtain ⟨g₀⟩ := hΓ
  obtain ⟨p, hp⟩ : ∃ p : V → (V → Γ × Bool) → ℝ, p = fun s f =>
      if s ∈ T then (if f = fun _ => (g₀, true) then 1 else 0) else μ s f := ⟨_, rfl⟩
  have p0 : ∀ s f, 0 ≤ p s f := fun s f => by
    rw [hp]; dsimp only; split_ifs with h1 h2
    · exact zero_le_one
    · exact le_rfl
    · exact (hμ s h1).pos f
  have p1 : ∀ s, ∑ f, p s f = 1 := fun s => by
    rw [hp]; dsimp only; split_ifs with h1
    · simp
    · exact (hμ s h1).uno
  have pS : ∀ s ∉ T, p s = μ s := fun s hs => by
    rw [hp]; funext f; dsimp only; rw [ite_eq_right hs]
  obtain ⟨W, hW⟩ : ∃ W : V → Finset V, W = fun t => univ.filter fun s => s ∉ T ∧ G.Adj t s :=
    ⟨_, rfl⟩
  have hWS : ∀ t, ∀ s ∈ W t, s ∉ T ∧ G.Adj t s := fun t s hs => by
    rw [hW] at hs; exact (mem_filter.1 hs).2
  obtain ⟨X, hX⟩ : ∃ X : V → Γ → Bool → V → (V → Γ × Bool) → ℝ, X = fun t g b _ f =>
      if f t = (g, b) then 1 else 0 := ⟨_, rfl⟩
  have X0 : ∀ t g b s f, 0 ≤ X t g b s f := fun t g b s f => by
    rw [hX]; dsimp only; split_ifs <;> simp
  have X1 : ∀ t g b s f, X t g b s f ≤ 1 := fun t g b s f => by
    rw [hX]; dsimp only; split_ifs <;> simp
  have hsum : ∀ t g b (ω : V → V → Γ × Bool), ∑ s ∈ W t, X t g b s (ω s) =
      #{s | s ∉ T ∧ G.Adj t s ∧ ω s t = (g, b)} := fun t g b ω => by
    rw [hX, hW]; dsimp only
    rw [sum_boole, filter_filter]
    simp only [and_assoc]
  have hmed : ∀ t g b, ∀ s ∈ W t, ∑ f, p s f * X t g b s f = ∑ f with f t = (g, b), μ s f :=
    fun t g b s hs => by
      rw [hX, pS s (hWS t s hs).1, sum_filter]
      exact sum_congr rfl fun f _ => by dsimp only; split_ifs <;> simp
  obtain ⟨m, hm⟩ : ∃ m : V → Γ → Bool → ℝ, m = fun t g b =>
      ∑ s ∈ W t, ∑ f, p s f * X t g b s f := ⟨_, rfl⟩
  have hm' : ∀ t g b, m t g b = ∑ s ∈ W t, ∑ f with f t = (g, b), μ s f := fun t g b => by
    rw [hm]; exact sum_congr rfl fun s hs => hmed t g b s hs
  have cero : ∀ t ∈ T, ∀ g b, ∀ s ∈ W t, ¬ st b (φ s g) (φ t g) →
      ∑ f with f t = (g, b), μ s f = 0 := fun t ht g b s hs h => by
    refine sum_eq_zero fun f hf => ?_
    by_contra h1
    have h2 := (hμ s (hWS t s hs).1).niv f h1 t ht (hWS t s hs).2.symm
    rw [(mem_filter.1 hf).2] at h2
    exact h h2
  obtain ⟨A, hA⟩ : ∃ A, A = 10 * (n / N) * Ξ + K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) :=
    ⟨_, rfl⟩
  rw [← hA] at A0 A1
  have m1 : ∀ t ∈ T, ∀ g b, casi K b (φ t g) →
      |m t g (!b) - fr K φ t g b (W t)| ≤ A := fun t ht g b hb => by
    have hi : inn K (φ t g) := hb.choose_spec.1
    rw [hm', fr, sum_filter, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ s ∈ W t, |∑ f with f t = (g, !b), μ s f - (if fit K b (φ t g) (φ s g) then
        1 / (avv K φ t s : ℝ) else 0)| ≤ if fit K b (φ t g) (φ s g) then
        ori K φ s t * (q * K ^ 2 / (5 * n * M)) + 8 * K * Ξ / N else 0 := fun s hs => by
      split_ifs with h
      · have := (hμ s (hWS t s hs).1).med t ht (hWS t s hs).2.symm g (!b) (cg_fit.1 h)
        rwa [cg_avv φ s t] at this
      · rw [cero t ht g (!b) s hs fun h2 => h ⟨hi, hφ.inS s (hWS t s hs).1 g, cg_sti.2 h2⟩]
        simp
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    have h2 : (W t).filter (fun s => fit K b (φ t g) (φ s g)) =
        univ.filter fun s => (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g) := by
      rw [hW, filter_filter]
    have h3 := cg_ori P hφ ht g b hi
    rw [h2]
    have h4 : (#{s | (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g)} : ℝ) ≤
        #{s | fit K b (φ t g) (φ s g)} := by
      have h5 : (univ.filter fun s => (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g)) ⊆
          univ.filter fun s => fit K b (φ t g) (φ s g) :=
        fun s hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2.2⟩
      exact_mod_cast card_le_card h5
    have h5 := cg_niv hφ (φ t g) g b
    rw [hV] at h5
    have h6 : (#{s | (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g)} : ℝ) * (8 * K * Ξ / N) ≤
        10 * (n / N) * Ξ := by
      have h7 : K * (#{s | (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g)} : ℝ) ≤ 6 / 5 * n := by
        have := mul_le_mul_of_nonneg_left h4 K0.le
        linarith
      calc _ = K * (#{s | (s ∉ T ∧ G.Adj t s) ∧ fit K b (φ t g) (φ s g)} : ℝ) * (8 * Ξ / N) := by
            ring
        _ ≤ 6 / 5 * n * (8 * Ξ / N) := mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = 9.6 * (n / N * Ξ) := by ring
        _ ≤ 10 * (n / N * Ξ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    have h8 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ q * (K : ℝ) ^ 2 / (5 * n * M) by positivity)
    have h9 : (2 * υ * M + d0) * d4 * (q * (K : ℝ) ^ 2 / (5 * n * M)) =
        K ^ 2 * q * (2 * υ * M + d0) * d4 / (5 * M * n) := by
      rw [show (5 : ℝ) * n * M = 5 * M * n by ring]; ring
    rw [h9] at h8
    rw [hA]
    linarith
  have m2 : ∀ t ∈ T, ∀ g b, ¬ inn K (φ t g) → m t g b ≤ q / 3 := fun t ht g b hi => by
    rw [hm']
    have h1 : ∀ s ∈ W t, ∑ f with f t = (g, b), μ s f ≤ if st b (φ s g) (φ t g) then
        5 * (q : ℝ) * K / (18 * n) else 0 := fun s hs => by
      split_ifs with h
      · exact (hμ s (hWS t s hs).1).ext t ht (hWS t s hs).2.symm g b h hi
      · exact (cero t ht g b s hs h).le
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : 5 * K * (#{s ∈ W t | st b (φ s g) (φ t g)} : ℝ) ≤ 6 * n := by
      rcases ((W t).filter fun s => st b (φ s g) (φ t g)).eq_empty_or_nonempty with h | ⟨u, hu⟩
      · rw [h]; simp
      · obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
        refine le_trans ?_ ((hφ.niv g (φ u g) (hφ.inS u (hWS t u hu1).1 g)).trans_eq (by rw [hV]))
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast card_le_card fun v hv =>
          mem_filter.2 ⟨mem_univ _, cg_st (cg_sti.1 (mem_filter.1 hv).2) (cg_sti.1 hu2)⟩
    calc (#{s ∈ W t | st b (φ s g) (φ t g)} : ℝ) * (5 * q * K / (18 * n)) =
          5 * K * (#{s ∈ W t | st b (φ s g) (φ t g)} : ℝ) * (q / (18 * n)) := by ring
      _ ≤ 6 * n * (q / (18 * n)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = q / 3 := by field_simp; norm_num
  obtain ⟨ω, hω, hbad⟩ := exists_good p p0 p1 (J := (V × Γ × Bool) × Bool) (fun j ω =>
      if j.2 then (j.1.1 ∈ T ∧ casi K j.1.2.2 (φ j.1.1 j.1.2.1)) ∧
        d1 ≤ |∑ s ∈ W j.1.1, X j.1.1 j.1.2.1 (!j.1.2.2) s (ω s) - m j.1.1 j.1.2.1 (!j.1.2.2)|
      else (j.1.1 ∈ T ∧ ¬ inn K (φ j.1.1 j.1.2.1)) ∧
        (q : ℝ) / 6 ≤ |∑ s ∈ W j.1.1, X j.1.1 j.1.2.1 j.1.2.2 s (ω s) - m j.1.1 j.1.2.1 j.1.2.2|)
      ε (fun ⟨⟨t, g, b⟩, c⟩ => by
        cases c
        · simp only [Bool.false_eq_true, ite_false]
          refine cg_pr p _ _ ε ε0 fun h => ?_
          have h1 := chernoff_ind p p0 p1 (W t) (X t g b) (X0 t g b) (X1 t g b) (q / 3) (q / 6)
            (by positivity) (by have := m2 t h.1 g b h.2; rw [hm] at this; exact this)
            (by positivity) (by linarith)
          rw [hm]
          refine h1.trans ((exp10 (L := Real.log n) (by positivity) ?_).trans_eq hε.symm)
          have : q * (480 * Real.log n) ≤ q * (q : ℝ) := mul_le_mul_of_nonneg_left hq q0.le
          linarith
        · simp only [ite_true]
          refine cg_pr p _ _ ε ε0 fun h => ?_
          have h2 := (abs_le.1 (m1 t h.1 g b h.2)).2
          have h3 := (cg_fr P hV hφ t g b (W t) fun h3 => (hWS t t h3).1 h.1).2
          have h4 : m t g (!b) ≤ 10 * n / M := by
            rw [le_div_iff₀ M0]
            have := mul_le_mul_of_nonneg_left h2 M0.le
            linarith
          have h1 := chernoff_ind p p0 p1 (W t) (X t g (!b)) (X0 t g _) (X1 t g _) (10 * n / M) d1
            (by positivity) (by rw [hm] at h4; exact h4) P.d1p.le (by
              rw [mul_div_assoc', le_div_iff₀ M0]
              have := P.d1b
              linarith)
          rw [hm]
          refine h1.trans ((exp10 (L := Real.log n) (by positivity) ?_).trans_eq hε.symm)
          rw [mul_div_assoc', div_le_iff₀ M0]
          have := P.d1a
          linarith)
      (by
        rw [hε]
        refine lt_of_le_of_lt (chico hL (c := Fintype.card ((V × Γ × Bool) × Bool)) ?_) (by norm_num)
        have n1 : 1 ≤ n := by exact_mod_cast n0
        simp only [Fintype.card_prod, Fintype.card_bool, hV, hM]
        calc n * (M * 2) * 2 ≤ n * (n * 2) * 2 := by gcongr; exact d.Mn
          _ = 4 * n ^ 2 := by ring
          _ ≤ 4 * n ^ 5 := by gcongr <;> norm_num [n1])
  refine ⟨ω, fun s hs h => ?_, ⟨fun t ht g b hb => ?_, fun t ht g b hi => ?_⟩⟩
  · refine hω.ne' (prod_eq_zero (mem_univ s) ?_)
    rw [pS s hs, h]
  · have h1 := hbad ((t, g, b), true)
    simp only [ite_true, not_and, not_le] at h1
    have h2 := h1 ⟨ht, hb⟩
    rw [hsum] at h2
    have h3 := m1 t ht g b hb
    rw [hW] at h3
    rw [hA] at h3
    have h4 := abs_sub_le (#{s | s ∉ T ∧ G.Adj t s ∧ ω s t = (g, !b)} : ℝ) (m t g (!b))
      (fr K φ t g b {s | s ∉ T ∧ G.Adj t s})
    linarith
  · have h1 := hbad ((t, g, b), false)
    simp only [Bool.false_eq_true, ite_false, not_and, not_le] at h1
    have h2 := h1 ⟨ht, hi⟩
    rw [hsum] at h2
    have h3 := m2 t ht g b hi
    have h4 := (abs_lt.1 h2).2
    have h5 : (2 * #{s | s ∉ T ∧ G.Adj t s ∧ ω s t = (g, b)} : ℝ) ≤ q := by linarith
    exact_mod_cast h5

end Cg

end

section

section Pa

noncomputable def pa_un {A : Type*} (B : Finset A) (a : A) : ℝ := if a ∈ B then 1 / (#B : ℝ) else 0

theorem pa_un0 {A : Type*} (B : Finset A) (a : A) : 0 ≤ pa_un B a := by
  unfold pa_un; split_ifs
  · positivity
  · exact le_rfl

theorem pa_un1 {A : Type*} [Fintype A] {B : Finset A} (h : B.Nonempty) : ∑ a, pa_un B a = 1 := by
  have h1 : (#B : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  unfold pa_un
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  field_simp

theorem pa_uns {A : Type*} {B : Finset A} {a : A} (h : pa_un B a ≠ 0) : a ∈ B := by
  by_contra h1; exact h (ite_eq_right h1)

noncomputable def pa_tk (R k : ℕ) : Finset (Option (Fin R)) :=
  (univ.filter fun j : Fin R => j.1 < k).map Function.Embedding.some

theorem pa_mem {R k : ℕ} {o : Option (Fin R)} :
    o ∈ pa_tk R k ↔ ∃ j : Fin R, j.1 < k ∧ o = some j := by
  unfold pa_tk
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.some_apply]
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h1, h2.symm⟩
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h1, h2.symm⟩

theorem pa_card {R k : ℕ} (h : k ≤ R) : #(pa_tk R k) = k := by
  unfold pa_tk
  rw [card_map, card_filter, Fin.sum_univ_eq_sum_range fun x => if x < k then 1 else 0,
    ← card_filter]
  conv_rhs => rw [← card_range k]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  omega

noncomputable def pa_ley {Γ : Type*} (R k J : ℕ) (ρ : ℝ) (tt : Prop) (Ma Fi Lu : Finset Γ)
    (a : Γ × Option (Fin R)) : ℝ :=
  if tt then (if h : Ma.Nonempty then pa_un ({h.choose} ×ˢ pa_tk R k) a else
    (1 - ρ) * pa_un (Fi ×ˢ {none}) a + ρ * pa_un (Lu ×ˢ pa_tk R J) a)
  else pa_un (Fi ×ˢ {none}) a

theorem pa_all {I A Z : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a)
    (h1 : ∀ i, ∑ a, p i a = 1) (F : Finset Z) (f : Z → I) (hf : Set.InjOn f F)
    (B : Z → A → Prop) :
    pr p (fun ω => ∀ z ∈ F, ¬ B z (ω (f z))) ≤
      Real.exp (-∑ z ∈ F, ∑ a with B z a, p (f z) a) := by
  have e1 : pr p (fun ω => ∀ z ∈ F, ¬ B z (ω (f z))) =
      ∏ i, ∑ a, p i a * ∏ z ∈ F with f z = i, if B z a then 0 else 1 := by
    rw [← prodE, pr]
    refine sum_congr rfl fun ω _ => ?_
    congr 1
    have e2 : ∏ i, ∏ z ∈ F with f z = i, (if B z (ω i) then (0 : ℝ) else 1) =
        ∏ z ∈ F, if B z (ω (f z)) then 0 else 1 := by
      rw [← prod_fiberwise F f fun z => if B z (ω (f z)) then (0 : ℝ) else 1]
      refine prod_congr rfl fun i _ => prod_congr rfl fun z hz => ?_
      rw [(mem_filter.1 hz).2]
    rw [e2]
    split_ifs with h
    · exact (prod_eq_one fun z hz => ite_eq_right (h z hz)).symm
    · push Not at h
      obtain ⟨z, hz, h⟩ := h
      refine (prod_eq_zero hz ?_).symm
      exact ite_eq_left h
  rw [e1, ← sum_neg_distrib, Real.exp_sum, ← prod_fiberwise F f]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (h0 i a)
    (prod_nonneg fun z _ => by split_ifs <;> simp)) fun i _ => ?_
  rcases (F.filter fun z => f z = i).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; simp [h1]
  · have h2 : F.filter (fun z => f z = i) = {z} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hz, fun y hy => ?_⟩
      rw [mem_filter] at hz hy
      exact hf hy.1 hz.1 (hy.2.trans hz.2.symm)
    rw [h2]
    simp only [prod_singleton]
    have h3 := (mem_filter.1 hz).2
    rw [h3]
    have h4 : ∑ a, p i a * (if B z a then 0 else 1) = 1 - ∑ a with B z a, p i a := by
      have h5 : ∑ a, p i a * (if B z a then 0 else 1) =
          ∑ a, (p i a - if B z a then p i a else 0) :=
        sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [h5, sum_sub_distrib, h1, sum_filter]
    rw [h4]
    linarith [Real.add_one_le_exp (-∑ a with B z a, p i a)]

section W
variable {V Γ : Type} [Fintype V] [Fintype Γ] (K R k J : ℕ) (ρ : ℝ) (φ : V → Γ → ℕ) (T : Finset V)

noncomputable def pa_w (u v : V) : Γ × Option (Fin R) → ℝ :=
  pa_ley R k J ρ (u ∈ T ∧ v ∈ T) (univ.filter fun g => mal K (φ u g) (φ v g))
    (univ.filter fun g => ∃ b, fit K b (φ u g) (φ v g))
    (univ.filter fun g => ¬ (φ u g = 0 ↔ φ v g = 0))

theorem pa_sim (u v : V) : pa_w K R k J ρ φ T u v = pa_w K R k J ρ φ T v u := by
  unfold pa_w
  have h1 : (u ∈ T ∧ v ∈ T) = (v ∈ T ∧ u ∈ T) := propext and_comm
  have h2 : (univ.filter fun g => mal K (φ u g) (φ v g)) =
      univ.filter fun g => mal K (φ v g) (φ u g) := by
    ext g; simp only [mem_filter, mem_univ, true_and]; unfold mal; tauto
  have h3 : (univ.filter fun g => ∃ b, fit K b (φ u g) (φ v g)) =
      univ.filter fun g => ∃ b, fit K b (φ v g) (φ u g) := by
    ext g; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨b, h⟩ => ⟨_, cg_fit.1 h⟩, fun ⟨b, h⟩ => ⟨_, cg_fit.1 h⟩⟩
  have h4 : (univ.filter fun g => ¬ (φ u g = 0 ↔ φ v g = 0)) =
      univ.filter fun g => ¬ (φ v g = 0 ↔ φ u g = 0) := by
    ext g; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [h1, h2, h3, h4]

variable {K R k J ρ φ T}

theorem pa_w0 (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (u v : V) (a : Γ × Option (Fin R)) :
    0 ≤ pa_w K R k J ρ φ T u v a := by
  unfold pa_w pa_ley
  split_ifs
  · exact pa_un0 _ _
  · exact add_nonneg (mul_nonneg (by linarith) (pa_un0 _ _)) (mul_nonneg r0 (pa_un0 _ _))
  · exact pa_un0 _ _

theorem pa_w1 (hk : 0 < k) (hkR : k ≤ R) (hJ : 0 < J) (hJR : J ≤ R) {u v : V}
    (h1 : 0 < avv K φ u v) (h2 : u ∈ T → v ∈ T → (∀ g, ¬ mal K (φ u g) (φ v g)) →
      ∃ g, ¬ (φ u g = 0 ↔ φ v g = 0)) : ∑ a, pa_w K R k J ρ φ T u v a = 1 := by
  have t1 : ∀ j, 0 < j → j ≤ R → (pa_tk R j).Nonempty := fun j h h' => by
    rw [← card_pos, pa_card h']; exact h
  have hF := (card_pos.1 h1).product (singleton_nonempty (none : Option (Fin R)))
  unfold pa_w pa_ley
  split_ifs with h3 h4
  · exact pa_un1 ((singleton_nonempty _).product (t1 k hk hkR))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, pa_un1 hF, pa_un1]
    · ring
    · refine Nonempty.product ?_ (t1 J hJ hJR)
      obtain ⟨g, hg⟩ := h2 h3.1 h3.2 fun g hg => h4 ⟨g, mem_filter.2 ⟨mem_univ _, hg⟩⟩
      exact ⟨g, mem_filter.2 ⟨mem_univ _, hg⟩⟩
  · exact pa_un1 hF

theorem pa_uF (u v : V) (g : Γ) : pa_un ((univ.filter fun g => ∃ b, fit K b (φ u g) (φ v g)) ×ˢ
    ({none} : Finset (Option (Fin R)))) (g, none) =
      if ∃ b, fit K b (φ u g) (φ v g) then 1 / (avv K φ u v : ℝ) else 0 := by
  unfold pa_un
  rw [card_product, card_singleton, mul_one]
  simp only [mem_product, mem_filter, mem_univ, true_and, mem_singleton, and_true]
  rfl

theorem pa_fue {u v : V} (h : ¬ (u ∈ T ∧ v ∈ T)) (g : Γ) : pa_w K R k J ρ φ T u v (g, none) =
    if ∃ b, fit K b (φ u g) (φ v g) then 1 / (avv K φ u v : ℝ) else 0 := by
  rw [← pa_uF (R := R)]
  unfold pa_w pa_ley
  rw [ite_eq_right h]

theorem pa_den {u v : V} (hu : u ∈ T) (hv : v ∈ T) (g : Γ) : pa_w K R k J ρ φ T u v (g, none) =
    if ∀ g', ¬ mal K (φ u g') (φ v g') then (1 - ρ) *
      (if ∃ b, fit K b (φ u g) (φ v g) then 1 / (avv K φ u v : ℝ) else 0) else 0 := by
  have t1 : ∀ (S : Finset Γ) (j : ℕ), pa_un (S ×ˢ pa_tk R j) (g, none) = 0 := fun S j => by
    refine ite_eq_right fun h => ?_
    obtain ⟨i, -, h⟩ := pa_mem.1 (mem_product.1 h).2
    exact absurd h (by simp)
  unfold pa_w pa_ley
  rw [ite_eq_left ⟨hu, hv⟩]
  by_cases h1 : (univ.filter fun g => mal K (φ u g) (φ v g)).Nonempty
  · have h2 : ¬ ∀ g', ¬ mal K (φ u g') (φ v g') := fun h => by
      obtain ⟨g', h3⟩ := h1
      exact h g' (mem_filter.1 h3).2
    rw [dite_eq_left h1, ite_eq_right h2, t1]
  · have h2 : ∀ g', ¬ mal K (φ u g') (φ v g') :=
      fun g' h => h1 ⟨g', mem_filter.2 ⟨mem_univ _, h⟩⟩
    rw [dite_eq_right h1, ite_eq_left h2, pa_uF, t1, mul_zero, add_zero]

theorem pa_sop {u v : V} {a : Γ × Option (Fin R)} (h : pa_w K R k J ρ φ T u v a ≠ 0) :
    (a.2 = none → ∃ b, fit K b (φ u a.1) (φ v a.1)) ∧
      (¬ (u ∈ T ∧ v ∈ T) → a.2 = none) ∧
      (u ∈ T ∧ v ∈ T → (∃ g, mal K (φ u g) (φ v g)) → mal K (φ u a.1) (φ v a.1) ∧ a.2 ≠ none) := by
  have f1 : ∀ a : Γ × Option (Fin R), a ∈ (univ.filter fun g => ∃ b, fit K b (φ u g) (φ v g)) ×ˢ
      ({none} : Finset (Option (Fin R))) → (∃ b, fit K b (φ u a.1) (φ v a.1)) ∧ a.2 = none :=
    fun a h => by
      obtain ⟨h1, h2⟩ := mem_product.1 h
      exact ⟨(mem_filter.1 h1).2, mem_singleton.1 h2⟩
  have f2 : ∀ (S : Finset Γ) (j : ℕ), a ∈ S ×ˢ pa_tk R j → a.2 ≠ none := fun S j h => by
    obtain ⟨i, -, h⟩ := pa_mem.1 (mem_product.1 h).2
    rw [h]; simp
  unfold pa_w pa_ley at h
  split_ifs at h with h1 h2
  · have h3 := pa_uns h
    have h4 := f2 _ _ h3
    refine ⟨fun h => absurd h h4, fun h => absurd h1 h, fun _ _ => ⟨?_, h4⟩⟩
    rw [mem_singleton.1 (mem_product.1 h3).1]
    exact (mem_filter.1 h2.choose_spec).2
  · refine ⟨fun h3 => ?_, fun h => absurd h1 h, fun _ ⟨g, hg⟩ =>
      absurd ⟨g, mem_filter.2 ⟨mem_univ _, hg⟩⟩ h2⟩
    by_cases h4 : a ∈ (univ.filter fun g => ∃ b, fit K b (φ u g) (φ v g)) ×ˢ
      ({none} : Finset (Option (Fin R)))
    · exact (f1 a h4).1
    · refine absurd ?_ h
      rw [pa_un, ite_eq_right h4, pa_un, ite_eq_right fun h5 => f2 _ _ h5 h3]
      ring
  · have h3 := f1 a (pa_uns h)
    exact ⟨fun _ => h3.1, fun _ => h3.2, fun h => absurd h h1⟩

theorem pa_esp {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hkR : k ≤ R) {g : Γ} (hv0 : φ v g = 0)
    (hs : spe K (φ u g)) (hm : ∀ g', g' ≠ g → ¬ mal K (φ u g') (φ v g')) {j : Fin R}
    (hj : j.1 < k) : pa_w K R k J ρ φ T u v (g, some j) = 1 / (k : ℝ) := by
  have h1 : (univ.filter fun g => mal K (φ u g) (φ v g)).Nonempty :=
    ⟨g, mem_filter.2 ⟨mem_univ _, Or.inr ⟨hv0, hs⟩⟩⟩
  have h2 : h1.choose = g := by
    by_contra h; exact hm _ h (mem_filter.1 h1.choose_spec).2
  unfold pa_w pa_ley
  have h3 : (g, some j) ∈ ({g} : Finset Γ) ×ˢ pa_tk R k :=
    mem_product.2 ⟨mem_singleton_self _, pa_mem.2 ⟨j, hj, rfl⟩⟩
  rw [ite_eq_left ⟨hu, hv⟩, dite_eq_left h1, h2, pa_un, ite_eq_left h3, card_product,
    card_singleton, one_mul, pa_card hkR]

theorem pa_ord {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hJR : J ≤ R) {g : Γ} (hv0 : φ v g = 0)
    (hu0 : φ u g ≠ 0) (hs : ¬ spe K (φ u g)) (hm : ∀ g', g' ≠ g → ¬ mal K (φ u g') (φ v g'))
    {j : Fin R} (hj : j.1 < J) : pa_w K R k J ρ φ T u v (g, some j) =
      ρ * (1 / ((#(univ.filter fun g => ¬ (φ u g = 0 ↔ φ v g = 0)) * J : ℕ) : ℝ)) := by
  have h1 : ¬ (univ.filter fun g => mal K (φ u g) (φ v g)).Nonempty := by
    rintro ⟨g', h⟩
    have h2 := (mem_filter.1 h).2
    by_cases h3 : g' = g
    · subst h3
      rcases h2 with h2 | h2
      · exact hu0 h2.1
      · exact hs h2.2
    · exact hm g' h3 h2
  unfold pa_w pa_ley
  rw [ite_eq_left ⟨hu, hv⟩, dite_eq_right h1, pa_un, ite_eq_right fun h => by
    simpa using (mem_product.1 h).2, pa_un, ite_eq_left (mem_product.2
      ⟨mem_filter.2 ⟨mem_univ _, fun h => hu0 (h.2 hv0)⟩, pa_mem.2 ⟨j, hj, rfl⟩⟩), card_product,
    pa_card hJR]
  ring

end W

theorem pa_ex {I A J : Type*} [Fintype I] [Fintype A] [Fintype J] (p : I → A → ℝ)
    (h0 : ∀ i a, 0 ≤ p i a) (E : J → (I → A) → Prop) :
    pr p (fun ω => ∃ j, E j ω) ≤ ∑ j, pr p (E j) := by
  simp only [pr]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => h0 i _)
  split_ifs with h2
  · obtain ⟨j, hj⟩ := h2
    have := single_le_sum (f := fun j => if E j ω then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> simp) (mem_univ j)
    simpa [hj] using this
  · exact sum_nonneg fun j _ => by split_ifs <;> simp

theorem pa_pot {A : Type*} [Fintype A] (x : ℝ) :
    ∑ X : Finset A, x ^ #X = (1 + x) ^ Fintype.card A := by
  have h := Fintype.sum_pow_mul_eq_add_pow A x 1
  simp only [one_pow, mul_one] at h
  rw [h, add_comm]

theorem pa_tot {Γ A B : Type*} [Fintype Γ] [Fintype A] [Fintype B] {n : ℕ}
    (hn : 100 ≤ Real.log n) (h1 : Fintype.card Γ ≤ n) (h2 : Fintype.card A ≤ n ^ 3)
    (h3 : Fintype.card B ≤ n) :
    ∑ j : Γ × Finset A × Finset B, (if #j.2.2 < #j.2.1 then
      Real.exp (-(20 * Real.log n * #j.2.1)) else 0) ≤ 1 / 20 := by
  have n0 : (0 : ℝ) < n := by
    by_contra! h
    have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hn; linarith
  have n1 : (100 : ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos n0; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / (n : ℝ) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ 1 / 100 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) n1
  have nx : n * x = 1 := by rw [hx]; field_simp
  have ex : ∀ k : ℕ, Real.exp (-(20 * Real.log n * k)) = x ^ (20 * k) := fun k => by
    have : Real.exp (-Real.log n) = x := by rw [Real.exp_neg, Real.exp_log n0, hx, one_div]
    rw [← this, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have t1 : ∀ j : Γ × Finset A × Finset B, (if #j.2.2 < #j.2.1 then
      Real.exp (-(20 * Real.log n * #j.2.1)) else 0) ≤ x ^ 16 * ((x ^ 3) ^ #j.2.1 * x ^ #j.2.2) :=
    fun j => by
      split_ifs with h
      · rw [ex, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_of_le_one x0.le (by linarith) (by omega)
      · positivity
  have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have t2 : ∀ (y : ℝ) (c : ℕ), 0 ≤ y → c * y ≤ 1 → (1 + y) ^ c ≤ 3 := fun y c y0 h => by
    calc (1 + y) ^ c ≤ Real.exp y ^ c :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) c
      _ = Real.exp (c * y) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
      _ ≤ 3 := e3
  refine (sum_le_sum fun j _ => t1 j).trans ?_
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [← mul_sum, ← sum_mul]
  rw [pa_pot, pa_pot]
  have h2' : (Fintype.card A : ℝ) ≤ n ^ 3 := by exact_mod_cast h2
  have h3' : (Fintype.card B : ℝ) ≤ n := by exact_mod_cast h3
  have h1' : (Fintype.card Γ : ℝ) ≤ n := by exact_mod_cast h1
  have a1 := t2 (x ^ 3) (Fintype.card A) (by positivity) (by
    calc (Fintype.card A : ℝ) * x ^ 3 ≤ n ^ 3 * x ^ 3 :=
          mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = (n * x) ^ 3 := by ring
      _ ≤ 1 := by rw [nx]; norm_num)
  have a2 := t2 x (Fintype.card B) x0.le (by
    rw [← nx]; exact mul_le_mul_of_nonneg_right h3' x0.le)
  calc x ^ 16 * ((Fintype.card Γ : ℝ) * ((1 + x ^ 3) ^ Fintype.card A * (1 + x) ^ Fintype.card B))
      ≤ x ^ 16 * (n * (3 * 3)) := by gcongr
    _ = 9 * (n * x) * x ^ 15 := by ring
    _ ≤ 9 * 1 * x ^ 2 := by
        rw [nx]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
    _ ≤ 9 * 1 * (1 / 100) ^ 2 := by gcongr
    _ ≤ 1 / 20 := by norm_num

section Q
variable {V Γ : Type} [Fintype V] [Fintype Γ]

theorem pa_che {R : ℕ} (p : Sym2 V → Γ × Option (Fin R) → ℝ) (h0 : ∀ i a, 0 ≤ p i a)
    (h1 : ∀ i, ∑ a, p i a = 1) (t : V) (W : Finset V) (a : Γ × Option (Fin R)) (B d L : ℝ)
    (hB : 0 < B) (hm : ∑ v ∈ W, p s(t, v) a ≤ B) (hd : 0 ≤ d) (hd2 : d ≤ 2 * B)
    (hL : 40 * L * B ≤ d ^ 2) :
    pr p (fun ω => d ≤ |(#{v ∈ W | ω s(t, v) = a} : ℝ) - ∑ v ∈ W, p s(t, v) a|) ≤
      2 * Real.exp (-(10 * L)) := by
  have hi : Set.InjOn (fun v => s(t, v)) (W : Set V) := fun u _ v _ h => Sym2.congr_right.1 h
  have e1 : ∀ i, ∑ b, p i b * (if b = a then 1 else 0) = p i a := fun i => by simp
  have h2 := chernoff_ind p h0 h1 (W.image fun v => s(t, v)) (fun _ b => if b = a then 1 else 0)
    (fun _ _ => by split_ifs <;> simp) (fun _ _ => by split_ifs <;> simp) B d hB
    (by rw [sum_image hi]; simpa only [e1] using hm) hd hd2
  refine le_trans (le_of_eq ?_) (h2.trans (exp10 hB hL))
  congr 1
  funext ω
  rw [sum_image hi, sum_image hi, sum_boole]
  simp only [e1]

theorem pa_fr {K : ℕ} {φ : V → Γ → ℕ} (w : V → ℝ) (t : V) (g : Γ) (b : Bool) (W : Finset V)
    (hw : ∀ v ∈ W, w v = if ∃ b, fit K b (φ t g) (φ v g) then 1 / (avv K φ t v : ℝ) else 0) :
    ∑ v ∈ W with st b (φ t g) (φ v g), w v = fr K φ t g b W := by
  unfold fr
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  rw [hw v hv]
  by_cases h : st b (φ t g) (φ v g)
  · rw [ite_eq_left h]
    by_cases h2 : fit K b (φ t g) (φ v g)
    · rw [ite_eq_left ⟨b, h2⟩, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right]
      rintro ⟨b', h3⟩
      exact h2 ⟨h3.1, h3.2.1, h⟩
  · rw [ite_eq_right h, ite_eq_right fun h2 => h h2.2.2]

theorem pa_fib {R : ℕ} (w : Γ × Option (Fin R) → ℝ) (X : Finset (V × Fin R)) (g : Γ) (t : V) :
    ∑ e ∈ X with e.1 = t, w (g, some e.2) =
      ∑ a with ∃ j, (t, j) ∈ X ∧ a = (g, some j), w a := by
  refine sum_nbij (fun e => (g, some e.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨t', j⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    dsimp only at h2
    subst h2
    exact mem_filter.2 ⟨mem_univ _, j, h1, rfl⟩
  · rintro ⟨t1, j1⟩ h ⟨t2, j2⟩ h' he
    have e1 : t1 = t := (mem_filter.1 (mem_coe.1 h)).2
    have e2 : t2 = t := (mem_filter.1 (mem_coe.1 h')).2
    have e3 : j1 = j2 := by simpa using he
    rw [e1, e2, e3]
  · rintro a ha
    obtain ⟨j, hj, rfl⟩ := (mem_filter.1 (mem_coe.1 ha)).2
    exact ⟨(t, j), mem_coe.2 (mem_filter.2 ⟨hj, rfl⟩), rfl⟩

noncomputable def pa_p (K R k J : ℕ) (ρ : ℝ) (φ : V → Γ → ℕ) (T : Finset V) (g₀ : Γ) :
    Sym2 V → Γ × Option (Fin R) → ℝ :=
  Sym2.lift ⟨fun u v => if u = v then (fun a => if a = (g₀, none) then 1 else 0) else
    pa_w K R k J ρ φ T u v, fun u v => by
      by_cases h : u = v
      · subst h; rfl
      · dsimp only
        rw [ite_eq_right h, ite_eq_right (Ne.symm h), pa_sim]⟩

theorem pa_pv {K R k J : ℕ} {ρ : ℝ} {φ : V → Γ → ℕ} {T : Finset V} {g₀ : Γ} {u v : V}
    (h : u ≠ v) : pa_p K R k J ρ φ T g₀ s(u, v) = pa_w K R k J ρ φ T u v := by
  unfold pa_p
  rw [Sym2.lift_mk]
  exact ite_eq_right h

theorem pa_pd {K R k J : ℕ} {ρ : ℝ} {φ : V → Γ → ℕ} {T : Finset V} {g₀ : Γ} (u : V) :
    pa_p K R k J ρ φ T g₀ s(u, u) = fun a => if a = (g₀, none) then 1 else 0 := by
  unfold pa_p
  rw [Sym2.lift_mk]
  exact ite_eq_left rfl

variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
  {G H : SimpleGraph V} {T : Finset V} {a : V → ℕ} {φ : V → Γ → ℕ}

theorem pa_key (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hT : #T = N)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ)
    (p : Sym2 V → Γ × Option (Fin (2 * q + J)) → ℝ) (p0 : ∀ i a, 0 ≤ p i a)
    (hp : ∀ u v, u ≠ v → p s(u, v) = pa_w K (2 * q + J) (2 * q) J ρ φ T u v) (g : Γ)
    (Y : Finset V) (hY : #Y ≤ 2 * m) (t : V) (j : Fin (2 * q + J)) (ht : t ∈ T) (h0 : φ t g ≠ 0)
    (hj : j.1 < if spe K (φ t g) then 2 * q else J) :
    20 * Real.log n ≤ ∑ z ∈ T with (z ∉ Y ∧ G.Adj t z ∧ ¬ H.Adj t z ∧ φ z g = 0),
      p s(t, z) (g, some j) := by
  have d := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have q0 : (0 : ℝ) < q := by exact_mod_cast d.q1
  have N0 := d.N0
  have z0 := P.ζ0
  have r0 := P.ρ0
  have hL : 0 < Real.log n := by linarith [P.Lg]
  have J0 : (0 : ℝ) < J := by
    have h1 := P.Ja
    have h2 := P.Ea
    by_contra! h
    have : (M : ℝ) * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos M0.le h
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = univ.filter fun z => z ∈ T ∧ G.Adj t z ∧ ¬ H.Adj t z ∧
    φ z g = 0 ∧ ∀ g', g' ≠ g → ¬ mal K (φ t g') (φ z g') := ⟨_, rfl⟩
  have hS1 : ∀ z ∈ S, z ∈ T ∧ G.Adj t z ∧ ¬ H.Adj t z ∧
    φ z g = 0 ∧ ∀ g', g' ≠ g → ¬ mal K (φ t g') (φ z g') := fun z hz => by
      rw [hS] at hz; exact (mem_filter.1 hz).2
  have h1 : (1 / 2 + δ / 8) * (ζ * N) ≤ #S := by
    have := hφ.res t ht g
    rw [hT] at this
    rw [hS]
    convert this using 3
    ext z
    simp
  have h2 : (#S : ℝ) ≤ #(S \ Y) + #Y := by exact_mod_cast card_le_card_sdiff_add_card
  have h3 : ζ * N / 2 ≤ #(S \ Y) := by
    have h4 : (#Y : ℝ) ≤ 2 * m := by exact_mod_cast hY
    have h5 := P.mb
    have h6 : 0 ≤ δ * ζ * N := by have := P.δ0; positivity
    linarith
  have h4 : ∀ w : ℝ, 0 ≤ w → (∀ z ∈ S \ Y, w ≤ p s(t, z) (g, some j)) →
      20 * Real.log n ≤ ζ * N / 2 * w → 20 * Real.log n ≤
        ∑ z ∈ T with (z ∉ Y ∧ G.Adj t z ∧ ¬ H.Adj t z ∧ φ z g = 0), p s(t, z) (g, some j) :=
    fun w w0 hw h => by
      calc 20 * Real.log n ≤ ζ * N / 2 * w := h
        _ ≤ #(S \ Y) * w := mul_le_mul_of_nonneg_right h3 w0
        _ = ∑ z ∈ S \ Y, w := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S \ Y, p s(t, z) (g, some j) := sum_le_sum hw
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun z hz => by
            obtain ⟨h5, h6⟩ := mem_sdiff.1 hz
            have h7 := hS1 z h5
            exact mem_filter.2 ⟨h7.1, h6, h7.2.1, h7.2.2.1, h7.2.2.2.1⟩) fun _ _ _ => p0 _ _
  by_cases hs : spe K (φ t g)
  · rw [ite_eq_left hs] at hj
    refine h4 (1 / ((2 * q : ℕ) : ℝ)) (by positivity) (fun z hz => ?_) ?_
    · have h7 := hS1 z (mem_sdiff.1 hz).1
      rw [hp t z h7.2.1.ne, pa_esp ht h7.1 (by omega) h7.2.2.2.1 hs h7.2.2.2.2 hj]
    · have h8 := P.h2
      push_cast
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have : 0 < q * Real.log n := by positivity
      linarith
  · rw [ite_eq_right hs] at hj
    refine h4 (ρ * (1 / (2.02 * (ζ * M) * J))) (by positivity) (fun z hz => ?_) ?_
    · have h7 := hS1 z (mem_sdiff.1 hz).1
      rw [hp t z h7.2.1.ne, pa_ord ht h7.1 (by omega) h7.2.2.2.1 h0 hs h7.2.2.2.2 hj]
      refine mul_le_mul_of_nonneg_left ?_ r0.le
      have h8 : (#(univ.filter fun g => ¬ (φ t g = 0 ↔ φ z g = 0)) : ℝ) ≤ 2.02 * (ζ * M) := by
        have h9 : (univ.filter fun g => ¬ (φ t g = 0 ↔ φ z g = 0)) ⊆
            (univ.filter fun g => φ t g = 0) ∪ univ.filter fun g => φ z g = 0 := fun g hg => by
          have := (mem_filter.1 hg).2
          simp only [mem_union, mem_filter, mem_univ, true_and]
          tauto
        have h10 : (#(univ.filter fun g => ¬ (φ t g = 0 ↔ φ z g = 0)) : ℝ) ≤
            #(univ.filter fun g => φ t g = 0) + #(univ.filter fun g => φ z g = 0) := by
          exact_mod_cast (card_le_card h9).trans (card_union_le _ _)
        have h11 := (abs_le.1 (hφ.cer t ht)).2
        have h12 := (abs_le.1 (hφ.cer z h7.1)).2
        have h13 := P.d0b
        linarith
      have h14 : 0 < #(univ.filter fun g => ¬ (φ t g = 0 ↔ φ z g = 0)) :=
        card_pos.2 ⟨g, mem_filter.2 ⟨mem_univ _, fun h => h0 (h.2 h7.2.2.2.1)⟩⟩
      have h15 : (0 : ℝ) < #(univ.filter fun g => ¬ (φ t g = 0 ↔ φ z g = 0)) := by
        exact_mod_cast h14
      push_cast
      exact one_div_le_one_div_of_le (mul_pos h15 J0) (mul_le_mul_of_nonneg_right h8 J0.le)
    · have h8 := P.h1
      have e : ζ * N / 2 * (ρ * (1 / (2.02 * (ζ * M) * J))) = ρ * N / (4.04 * (M * J)) := by
        field_simp
        norm_num
      rw [e, le_div_iff₀ (by positivity)]
      have : 0 < M * J * Real.log n := by positivity
      linarith

theorem pa_hal (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hT : #T = N)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ)
    (p : Sym2 V → Γ × Option (Fin (2 * q + J)) → ℝ) (p0 : ∀ i a, 0 ≤ p i a)
    (p1 : ∀ i, ∑ a, p i a = 1)
    (hp : ∀ u v, u ≠ v → p s(u, v) = pa_w K (2 * q + J) (2 * q) J ρ φ T u v) (g : Γ)
    (X : Finset (V × Fin (2 * q + J))) (Y : Finset V) (h1 : #Y ≤ 2 * m)
    (h3 : ∀ e ∈ X, e.1 ∈ T ∧ φ e.1 g ≠ 0 ∧ e.2.1 < if spe K (φ e.1 g) then 2 * q else J) :
    pr p (fun ω => ∀ e ∈ X, ∀ z ∈ T, G.Adj e.1 z → ¬ H.Adj e.1 z → φ z g = 0 →
      ω s(e.1, z) = (g, some e.2) → z ∈ Y) ≤ Real.exp (-(20 * Real.log n * #X)) := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (V × V), F = (X.image Prod.fst ×ˢ T).filter fun x =>
    x.2 ∉ Y ∧ G.Adj x.1 x.2 ∧ ¬ H.Adj x.1 x.2 ∧ φ x.2 g = 0 := ⟨_, rfl⟩
  have hF1 : ∀ x ∈ F, x.2 ∈ T ∧ φ x.1 g ≠ 0 ∧
      x.2 ∉ Y ∧ G.Adj x.1 x.2 ∧ ¬ H.Adj x.1 x.2 ∧ φ x.2 g = 0 := fun x hx => by
    rw [hF] at hx
    obtain ⟨h4, h5⟩ := mem_filter.1 hx
    obtain ⟨h6, h7⟩ := mem_product.1 h4
    obtain ⟨e, he, h8⟩ := mem_image.1 h6
    exact ⟨h7, h8 ▸ (h3 e he).2.1, h5⟩
  have hinj : Set.InjOn (fun x : V × V => s(x.1, x.2)) (F : Set (V × V)) := by
    rintro ⟨t, z⟩ h ⟨t', z'⟩ h' he
    have h4 := hF1 _ (mem_coe.1 h)
    have h5 := hF1 _ (mem_coe.1 h')
    dsimp only at h4 h5 he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h5.2.2.2.2.2 h4.2.1
  have h := pa_all p p0 p1 F (fun x => s(x.1, x.2)) hinj
    (fun x a => ∃ j, (x.1, j) ∈ X ∧ a = (g, some j))
  refine (pr_mono p0 ?_).trans (h.trans (Real.exp_le_exp.2 (neg_le_neg ?_)))
  · rintro ω - hω x hx ⟨j, hj, ha⟩
    have h4 := hF1 x hx
    exact h4.2.2.1 (hω _ hj x.2 h4.1 h4.2.2.2.1 h4.2.2.2.2.1 h4.2.2.2.2.2 ha)
  · calc 20 * Real.log n * #X = ∑ e ∈ X, 20 * Real.log n := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ X, ∑ z ∈ T with (z ∉ Y ∧ G.Adj e.1 z ∧ ¬ H.Adj e.1 z ∧ φ z g = 0),
          p s(e.1, z) (g, some e.2) := sum_le_sum fun e he =>
            pa_key P hT hφ p p0 hp g Y h1 e.1 e.2 (h3 e he).1 (h3 e he).2.1 (h3 e he).2.2
      _ = ∑ t ∈ X.image Prod.fst, ∑ e ∈ X with e.1 = t,
          ∑ z ∈ T with (z ∉ Y ∧ G.Adj e.1 z ∧ ¬ H.Adj e.1 z ∧ φ z g = 0),
            p s(e.1, z) (g, some e.2) :=
          (sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem _ he) _).symm
      _ = ∑ x ∈ F, ∑ a with ∃ j, (x.1, j) ∈ X ∧ a = (g, some j), p s(x.1, x.2) a := by
          rw [hF, sum_filter, sum_product]
          refine sum_congr rfl fun t _ => ?_
          have h4 : ∑ e ∈ X with e.1 = t,
              ∑ z ∈ T with (z ∉ Y ∧ G.Adj e.1 z ∧ ¬ H.Adj e.1 z ∧ φ z g = 0),
                p s(e.1, z) (g, some e.2) = ∑ e ∈ X with e.1 = t,
              ∑ z ∈ T with (z ∉ Y ∧ G.Adj t z ∧ ¬ H.Adj t z ∧ φ z g = 0),
                p s(t, z) (g, some e.2) := sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
          rw [h4, sum_comm, sum_filter]
          refine sum_congr rfl fun z _ => ?_
          dsimp only
          rw [pa_fib (p s(t, z)) X g t]
    exact le_of_eq (sum_congr rfl fun x _ => by congr!)

end Q

theorem papeles {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}
    (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (φ : V → Γ → ℕ)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) :
    ∃ c : V → V → Γ × Option ℕ, Pap G H T K q m J ρ d1 φ c := by
  have d := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have n0 := d.n0
  have N0 := d.N0
  have hL := P.Lg
  have z0 := P.ζ0
  have r0 := P.ρ0
  have r1 : ρ ≤ 1 := by linarith [P.ρ1, P.δ1]
  have hq1 := d.q1
  have M1 := d.M1
  have hJ : 0 < J := by
    have h1 := P.Ja
    have h2 := P.Ea
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h] at h1; push_cast at h1; linarith
    · exact h
  have hΓ : Nonempty Γ := Fintype.card_pos_iff.1 (by rw [hM]; exact d.M1)
  obtain ⟨g₀⟩ := hΓ
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * q + J := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p : Sym2 V → Γ × Option (Fin R) → ℝ,
    p = pa_p K R (2 * q) J ρ φ T g₀ := ⟨_, rfl⟩
  have hp : ∀ u v, u ≠ v → p s(u, v) = pa_w K R (2 * q) J ρ φ T u v := fun u v h => by
    rw [hpd, pa_pv h]
  have p0 : ∀ i a, 0 ≤ p i a := fun i => by
    induction i using Sym2.ind with
    | _ u v =>
      intro a
      by_cases h : u = v
      · subst h
        rw [hpd, pa_pd]
        dsimp only
        split_ifs <;> simp
      · rw [hp u v h]; exact pa_w0 r0.le r1 u v a
  have p1 : ∀ i, ∑ a, p i a = 1 := fun i => by
    induction i using Sym2.ind with
    | _ u v =>
      by_cases h : u = v
      · subst h
        rw [hpd, pa_pd]
        simp
      · rw [hp u v h]
        refine pa_w1 (by omega) (by omega) hJ (by omega) ?_ fun hu hv hm => ?_
        · have h1 := hφ.avl u v h
          rcases Nat.eq_zero_or_pos (avv K φ u v) with h2 | h2
          · rw [h2] at h1; push_cast at h1; linarith
          · exact h2
        · have h1 := (abs_le.1 (hφ.cer u hu)).1
          have h2 := P.d0b
          have h3 : 0 < ζ * M := by positivity
          have h4 : (0 : ℝ) < #(univ.filter fun g => φ u g = 0) := by linarith
          obtain ⟨g, hg⟩ := card_pos.1 (by exact_mod_cast h4)
          have hg := (mem_filter.1 hg).2
          exact ⟨g, fun h5 => hm g (Or.inl ⟨hg, Or.inl (h5.1 hg)⟩)⟩
  obtain ⟨W, hW⟩ : ∃ W : V → Finset V, W = fun t => univ.filter fun v =>
    if t ∈ T then v ∈ T ∧ G.Adj t v ∧ ¬ H.Adj t v else v ∉ T ∧ G.Adj t v := ⟨_, rfl⟩
  have WS : ∀ t ∉ T, W t = univ.filter fun v => v ∉ T ∧ G.Adj t v := fun t ht => by
    rw [hW]; dsimp only; simp only [ht, ite_false]
  have WT : ∀ t ∈ T, W t = univ.filter fun v => v ∈ T ∧ G.Adj t v ∧ ¬ H.Adj t v := fun t ht => by
    rw [hW]; dsimp only; simp only [ht, ite_true]
  have sS : ∀ t ∉ T, ∀ g b, ∑ v ∈ W t with st b (φ t g) (φ v g), p s(t, v) (g, none) =
      fr K φ t g b (univ.filter fun v => v ∉ T ∧ G.Adj t v) := fun t ht g b => by
    rw [WS t ht]
    refine pa_fr (fun v => p s(t, v) (g, none)) t g b _ fun v hv => ?_
    have h1 := (mem_filter.1 hv).2
    rw [hp t v h1.2.ne, pa_fue fun h => ht h.1]
  have sT : ∀ t ∈ T, ∀ g b, ∑ v ∈ W t with st b (φ t g) (φ v g), p s(t, v) (g, none) =
      (1 - ρ) * fr K φ t g b (univ.filter fun u => u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
        ∀ g', ¬ mal K (φ t g') (φ u g')) := fun t ht g b => by
    have h2 : (univ.filter fun u => u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
        ∀ g', ¬ mal K (φ t g') (φ u g')) =
          (W t).filter fun u => ∀ g', ¬ mal K (φ t g') (φ u g') := by
      rw [WT t ht, filter_filter]
      simp only [and_assoc]
    have h3 : ∀ v ∈ (W t).filter fun v => st b (φ t g) (φ v g), p s(t, v) (g, none) =
        if ∀ g', ¬ mal K (φ t g') (φ v g') then (1 - ρ) *
          (if ∃ b, fit K b (φ t g) (φ v g) then 1 / (avv K φ t v : ℝ) else 0) else 0 :=
      fun v hv => by
        have h4 := (mem_filter.1 hv).1
        rw [WT t ht] at h4
        have h1 := (mem_filter.1 h4).2
        rw [hp t v h1.2.1.ne, pa_den ht h1.1]
    rw [sum_congr rfl h3, ← sum_filter, filter_comm, ← mul_sum, h2]
    congr 1
    exact pa_fr _ t g b _ fun v _ => rfl
  have cota : ∀ t g b, ∑ v ∈ W t with st b (φ t g) (φ v g), p s(t, v) (g, none) ≤ n / M :=
    fun t g b => by
      rw [le_div_iff₀ M0]
      by_cases ht : t ∈ T
      · rw [sT t ht]
        have h1 := cg_fr P hV hφ t g b (univ.filter fun u => u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
          ∀ g', ¬ mal K (φ t g') (φ u g')) fun h => (mem_filter.1 h).2.2.1.ne rfl
        have h2 := mul_le_of_le_one_left h1.1 (by linarith : 1 - ρ ≤ 1)
        have h3 := mul_le_mul_of_nonneg_right h2 M0.le
        linarith [h1.2]
      · rw [sS t ht]
        have h1 := cg_fr P hV hφ t g b (univ.filter fun v => v ∉ T ∧ G.Adj t v)
          fun h => (mem_filter.1 h).2.2.ne rfl
        linarith [h1.2]
  have n1 : 1 ≤ n := by exact_mod_cast n0
  have hRn : R ≤ 2 * n := by
    have h1 : 2 * q ≤ n := by
      have h2 := d.Mq'
      have h3 : (1 : ℝ) * q ≤ M * q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast M1) (Nat.cast_nonneg _)
      have h4 : (2 : ℝ) * q ≤ n := by linarith
      exact_mod_cast h4
    have h5 : J ≤ n := by
      have h2 := P.Jb
      have h3 := P.cg.2.2.2.1
      have h4 : 10 ^ 5 * (N : ℝ) ≤ n := by exact_mod_cast P.nN
      have h6 : (1 : ℝ) * J ≤ M * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast M1) (Nat.cast_nonneg _)
      have h7 : (J : ℝ) ≤ n := by linarith
      exact_mod_cast h7
    omega
  have n2 : 2 ≤ n := by
    have := Real.log_le_sub_one_of_pos n0
    have h1 : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast h1
  obtain ⟨ω, hω, hbad⟩ := exists_good p p0 p1 (J := Bool) (fun c ω => if c then
      ∃ j : V × Γ × Bool, d1 ≤ |(#{v ∈ (W j.1).filter fun v => st j.2.2 (φ j.1 j.2.1) (φ v j.2.1) |
        ω s(j.1, v) = (j.2.1, none)} : ℝ) -
          ∑ v ∈ W j.1 with st j.2.2 (φ j.1 j.2.1) (φ v j.2.1), p s(j.1, v) (j.2.1, none)|
      else ∃ j : Γ × Finset (V × Fin R) × Finset V, (#j.2.2 < #j.2.1 ∧ #j.2.1 ≤ 2 * m ∧
        ∀ e ∈ j.2.1, e.1 ∈ T ∧ φ e.1 j.1 ≠ 0 ∧ e.2.1 < if spe K (φ e.1 j.1) then 2 * q else J) ∧
          ∀ e ∈ j.2.1, ∀ z ∈ T, G.Adj e.1 z → ¬ H.Adj e.1 z → φ z j.1 = 0 →
            ω s(e.1, z) = (j.1, some e.2) → z ∈ j.2.2)
      (1 / 20) (fun c => by
        cases c
        · simp only [Bool.false_eq_true, ite_false]
          refine (pa_ex p p0 _).trans (le_trans (sum_le_sum fun j _ => ?_)
            (pa_tot (Γ := Γ) (A := V × Fin R) (B := V) hL (by rw [hM]; exact d.Mn) ?_ hV.le))
          · by_cases h : #j.2.2 < #j.2.1 ∧ #j.2.1 ≤ 2 * m ∧ ∀ e ∈ j.2.1, e.1 ∈ T ∧
              φ e.1 j.1 ≠ 0 ∧ e.2.1 < if spe K (φ e.1 j.1) then 2 * q else J
            · rw [ite_eq_left h.1]
              refine cg_pr p _ _ _ (Real.exp_pos _).le fun _ => ?_
              subst hR
              exact pa_hal P hT hφ p p0 p1 hp j.1 j.2.1 j.2.2 (by omega) h.2.2
            · refine cg_pr p _ _ _ (by split_ifs <;> positivity) fun h2 => absurd h2 h
          · rw [Fintype.card_prod, Fintype.card_fin, hV]
            calc n * R ≤ n * (2 * n) := Nat.mul_le_mul_left _ hRn
              _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ n2)
              _ = n ^ 3 := by ring
        · simp only [ite_true]
          refine (pr_ex p p0 _ (2 * Real.exp (-(10 * Real.log n))) fun j => ?_).trans
            (chico hL ?_)
          · refine pa_che p p0 p1 j.1 _ (j.2.1, none) (n / M) d1 (Real.log n) (by positivity)
              (cota _ _ _) P.d1p.le ?_ ?_
            · rw [mul_div_assoc', le_div_iff₀ M0]
              linarith [P.d1b]
            · rw [mul_div_assoc', div_le_iff₀ M0]
              have h1 := P.d1a
              have h2 : 0 < Real.log n * n := by positivity
              linarith
          · simp only [Fintype.card_prod, Fintype.card_bool, hV, hM]
            calc n * (M * 2) ≤ n * (n * 2) := by gcongr; exact d.Mn
              _ = 2 * n ^ 2 := by ring
              _ ≤ 4 * n ^ 5 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right n1 (by norm_num)))
      (by rw [Fintype.card_bool]; norm_num)
  have b1 := hbad true
  have b2 := hbad false
  simp only [ite_true, not_exists, not_le] at b1
  simp only [Bool.false_eq_true, ite_false, not_exists] at b2
  have sop : ∀ u v, u ≠ v → pa_w K R (2 * q) J ρ φ T u v (ω s(u, v)) ≠ 0 := fun u v h h1 => by
    rw [← hp u v h] at h1
    exact hω.ne' (prod_eq_zero (mem_univ s(u, v)) h1)
  have c0 : ∀ (x : Γ × Option (Fin R)) (g : Γ), (x.1, x.2.map Fin.val) = (g, none) ↔
      x = (g, none) := by
    rintro ⟨g', _ | j⟩ g <;> simp
  have c1 : ∀ (x : Γ × Option (Fin R)) (g : Γ) (j : Fin R),
      x = (g, some j) → (x.1, x.2.map Fin.val) = (g, some j.1) := by
    rintro _ g j rfl; rfl
  refine ⟨fun u v => ((ω s(u, v)).1, (ω s(u, v)).2.map Fin.val), ⟨fun u v => ?_,
    fun u v hu hv h => ?_, fun u hu v hv h _ g hg => ?_, fun u hu v hv h _ g hg hu' => ?_,
    fun s hs g b hb => ?_, fun t ht g b hb => ?_, fun g X hX hXm => ?_⟩⟩
  · rw [Sym2.eq_swap]
  · have h1 := pa_sop (sop u v h.ne)
    have h2 := h1.2.1 fun h3 => hu h3.1
    obtain ⟨b, h3⟩ := h1.1 h2
    exact ⟨_, b, by rw [h2]; rfl, h3⟩
  · have h1 := pa_sop (sop u v h.ne)
    rw [(c0 _ _).1 hg] at h1
    exact h1.1 rfl
  · have h1 := (pa_sop (sop u v h.ne)).2.2 ⟨hu, hv⟩ ⟨g, hg⟩
    have h2 : (ω s(u, v)).1 = g := by
      by_contra h3; exact hu' _ h3 h1.1
    obtain ⟨j, h3⟩ := Option.ne_none_iff_exists'.1 h1.2
    exact ⟨j.1, by rw [h2, h3]; rfl⟩
  · have h1 := b1 (s, g, b)
    dsimp only at h1
    rw [sS s hs] at h1
    refine le_trans (le_of_eq ?_) h1.le
    congr 3
    refine congrArg card ?_
    rw [WS s hs]
    ext v
    simp only [mem_filter, mem_univ, true_and, c0]
    tauto
  · have h1 := b1 (t, g, b)
    dsimp only at h1
    rw [sT t ht] at h1
    refine le_trans (le_of_eq ?_) h1.le
    congr 3
    refine congrArg card ?_
    rw [WT t ht]
    ext v
    simp only [mem_filter, mem_univ, true_and, c0]
    tauto
  · by_contra! h1
    obtain ⟨X', hX'⟩ : ∃ X' : Finset (V × Fin R), X' = univ.filter fun e => (e.1, e.2.1) ∈ X :=
      ⟨_, rfl⟩
    have h2 : ∀ e, e ∈ X' ↔ (e.1, e.2.1) ∈ X := fun e => by rw [hX']; simp
    have h3 : X = X'.image fun e => (e.1, e.2.1) := by
      ext ⟨t, j⟩
      rw [mem_image]
      constructor
      · intro h
        have h4 := (hX _ h).2.2
        have h5 : j < R := by
          dsimp only at h4
          split_ifs at h4 <;> omega
        exact ⟨(t, ⟨j, h5⟩), (h2 _).2 h, rfl⟩
      · rintro ⟨e, he, h4⟩
        rw [← h4]; exact (h2 e).1 he
    have h4 : #X' = #X := by
      conv_rhs => rw [h3]
      refine (card_image_of_injective _ ?_).symm
      rintro ⟨t, j⟩ ⟨t', j'⟩ h
      have h5 := Prod.mk.inj h
      exact Prod.ext h5.1 (Fin.ext h5.2)
    refine b2 (g, X', _) ⟨⟨by rw [h4]; exact h1, by rw [h4]; exact hXm,
      fun e he => hX _ ((h2 e).1 he)⟩, fun e he z hz h5 h6 h7 h8 => ?_⟩
    exact mem_biUnion.2 ⟨_, (h2 e).1 he, mem_filter.2 ⟨by first | exact hz | exact mem_univ _,
      by first | exact ⟨h5, h6, h7, c1 _ _ _ h8⟩ | exact ⟨hz, h5, h6, h7, c1 _ _ _ h8⟩⟩⟩

end Pa

end

section

section Grupo
variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}

theorem gr_num (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {I w k d l : ℝ}
    (hI : |(M : ℝ) - I - ζ * M - 2 * υ * M| ≤ 2 * d0) (hIM : I ≤ M)
    (hd : |d + 2 * k - 2 * (n / 2 : ℕ)| ≤ 4) (hl : |l - (d - D) / (2 * I)| ≤ E / (100 * M))
    (hw : |w - k / I| ≤ 1) : l + w + 3 ≤ q ∧ (q : ℝ) ≤ l + w + E / M := by
  have dd := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast dd.M1
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h1 : ζ * M ≤ 1 / 10 ^ 4 * M := mul_le_mul_of_nonneg_right dd.ζ4 M0.le
  have h2 : υ * M ≤ 1 / 10 ^ 5 * M := mul_le_mul_of_nonneg_right dd.υ5 M0.le
  have h3 := P.d0b
  have h4 := abs_le.1 hI
  have h5 : 9 / 10 * M ≤ I := by linarith
  have I0 : 0 < I := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (M : ℝ) - I - ζ * M - 2 * υ * M := ⟨_, rfl⟩
  rw [← hs] at h4
  obtain ⟨u, hu⟩ : ∃ u, u = (d - D) / (2 * I) + k / I - q := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = E / M := ⟨_, rfl⟩
  have hE : E = z * M := by rw [hz]; field_simp
  have z0 : 10 ^ 4 ≤ z := by rw [hz, le_div_iff₀ M0]; exact P.Ea
  have h6 : E / (100 * M) = z / 100 := by rw [hE]; field_simp
  have h7 : ((n / 2 : ℕ) : ℝ) = Q + M * q := by rw [← P.qQ]; push_cast; ring
  have h8 : 2 * I * u = d + 2 * k - D - 2 * I * q := by
    rw [hu]; field_simp; ring
  have h9 : 2 * I * u = 4 * υ * (M * q) + 2 * (q * s) - E + (d + 2 * k - 2 * (Q + M * q)) := by
    rw [h8, P.Da, hs]; ring
  rw [h7] at hd
  have h10 := abs_le.1 hd
  have h11 := mul_le_mul_of_nonneg_left h4.1 q0
  have h12 := mul_le_mul_of_nonneg_left h4.2 q0
  have h13 := P.er'
  have υ0 := P.υ0
  have h14 : 0 ≤ υ * (M * q) := by positivity
  have h15 := abs_le.1 hl
  have h16 := abs_le.1 hw
  have up : u ≤ -(99 / 200) * z := by
    have a1 : 2 * I * u ≤ -(99 / 100) * E := by linarith
    have a2 : u ≤ 0 := by
      by_contra! h
      have := mul_pos I0 h
      nlinarith
    have a3 : M * u ≤ I * u := mul_le_mul_of_nonpos_right hIM a2
    refine le_of_mul_le_mul_left ?_ M0
    rw [hE] at a1
    linarith
  have lo : -(3 / 5) * z ≤ u := by
    have a1 : -(101 / 100) * E ≤ 2 * I * u := by linarith
    by_cases h : 0 ≤ u
    · linarith
    · have a3 : I * u ≤ 9 / 10 * M * u := mul_le_mul_of_nonpos_right h5 (not_le.1 h).le
      refine le_of_mul_le_mul_left ?_ M0
      rw [hE] at a1
      have : 0 ≤ z * M := by positivity
      linarith
  rw [h6] at h15
  rw [← hz]
  constructor <;> linarith

theorem gr_b {b b' : Bool} {x y : ℕ} (h : st b x y) (h' : st b' x y) : b = b' := by
  cases b <;> cases b' <;> simp [st] at h h' <;> first | rfl | omega

theorem gr_ca {x : ℕ} (hK : 10 ≤ K) (h : inn K x) :
    (casi K true x ∨ casi K false x) ∧ (¬ spe K x → ∀ b, casi K b x) := by
  have h1 : x + 2 ≤ K → casi K true x := fun h2 =>
    ⟨x + 1, h, by unfold inn at h ⊢; omega, by simp [st]⟩
  have h2 : 3 ≤ x → casi K false x := fun h2 =>
    ⟨x - 1, h, by unfold inn at h ⊢; omega, by simp [st]; omega⟩
  unfold inn at h
  refine ⟨?_, fun h3 b => ?_⟩
  · by_cases h3 : 3 ≤ x
    · exact .inr (h2 h3)
    · exact .inl (h1 (by omega))
  · unfold spe at h3
    cases b
    · exact h2 (by omega)
    · exact h1 (by omega)

variable {V Γ : Type} [Fintype V] [Fintype Γ] {G H : SimpleGraph V} {T : Finset V} {a : V → ℕ}
  {φ : V → Γ → ℕ} {c : V → V → Γ × Option ℕ} {f : V → V → Γ × Bool}

theorem gr_I (hK : 10 ≤ K) (hM : Fintype.card Γ = M)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) {t : V} (ht : t ∈ T) :
    |(M : ℝ) - #{g | inn K (φ t g)} - ζ * M - 2 * υ * M| ≤ 2 * d0 ∧
      (#{g | inn K (φ t g)} : ℝ) ≤ M := by
  have h1 : #{g | inn K (φ t g)} + #{g | φ t g = 0} + #{g | φ t g = 1 ∨ φ t g = K} = M := by
    rw [← hM, ← card_univ, ← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1; ext g
      have := hφ.leK t g
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      unfold inn
      omega
    · rw [Finset.disjoint_left]; intro g hg
      simp only [mem_union, mem_filter, mem_univ, true_and] at hg ⊢
      unfold inn at hg
      omega
    · rw [Finset.disjoint_left]; intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      unfold inn at hg
      omega
  have h2 : (#{g | inn K (φ t g)} : ℝ) + #{g | φ t g = 0} + #{g | φ t g = 1 ∨ φ t g = K} = M := by
    exact_mod_cast h1
  have h3 := abs_le.1 (hφ.cer t ht)
  have h4 := abs_le.1 (hφ.bor t ht)
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h5 : (0 : ℝ) ≤ #{g | φ t g = 0} := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ #{g | φ t g = 1 ∨ φ t g = K} := Nat.cast_nonneg _
  linarith

def Eg (G H : SimpleGraph V) (T : Finset V) (φ : V → Γ → ℕ) (c : V → V → Γ × Option ℕ)
    (f : V → V → Γ × Bool) (g : Γ) (b : Bool) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ H.Adj u v ∧ st b (φ u g) (φ v g) ∧
    if u ∈ T then (if v ∈ T then c u v = (g, none) else (f v u).1 = g)
    else if v ∈ T then (f u v).1 = g else c u v = (g, none)

theorem gr_sym (hc : ∀ u v, c u v = c v u) (g : Γ) (b : Bool) (u v : V) :
    Eg G H T φ c f g b u v ↔ Eg G H T φ c f g (!b) v u := by
  unfold Eg
  rw [G.adj_comm, H.adj_comm, cg_sti, hc u v]
  by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T <;> simp [h1, h2]

theorem gr_S (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T)
    (hf : ∀ s ∉ T, ∀ t ∈ T, G.Adj s t → st (f s t).2 (φ s (f s t).1) (φ t (f s t).1))
    (g : Γ) (b : Bool) {s : V} (hs : s ∉ T) : #{u | Eg G H T φ c f g b s u} =
      #{t ∈ T | G.Adj s t ∧ f s t = (g, b)} +
        #{v | v ∉ T ∧ G.Adj s v ∧ c s v = (g, none) ∧ st b (φ s g) (φ v g)} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext u
    simp only [mem_union, mem_filter, mem_univ, true_and]
    have h1 : ¬ H.Adj s u := fun h => hs (hHT _ _ h).1
    by_cases h2 : u ∈ T
    · simp only [Eg, hs, h2, h1, ite_true, ite_false, not_true, not_false_iff, true_and, false_and,
        or_false]
      constructor
      · rintro ⟨h3, h4, h5⟩
        have := hf s hs u h2 h3
        rw [h5] at this
        exact ⟨h3, Prod.ext h5 (gr_b this h4)⟩
      · rintro ⟨h3, h4⟩
        have := hf s hs u h2 h3
        rw [h4] at this
        exact ⟨h3, this, by rw [h4]⟩
    · simp only [Eg, hs, h2, h1, ite_false, not_false_iff, true_and, false_and, false_or]
      tauto
  · rw [Finset.disjoint_left]; intro u hu hu'
    exact (mem_filter.1 hu').2.1 (mem_filter.1 hu).1

theorem gr_T (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T)
    (hf : ∀ s ∉ T, ∀ t ∈ T, G.Adj s t → st (f s t).2 (φ s (f s t).1) (φ t (f s t).1))
    (g : Γ) (b : Bool) {t : V} (ht : t ∈ T) : #{u | Eg G H T φ c f g b t u} =
      #{s | s ∉ T ∧ G.Adj t s ∧ f s t = (g, !b)} +
        #{u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧ c t u = (g, none) ∧ st b (φ t g) (φ u g)} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext u
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h2 : u ∈ T
    · simp only [Eg, ht, h2, ite_true, not_true, true_and, false_and, false_or]
      tauto
    · have h1 : ¬ H.Adj t u := fun h => h2 (hHT _ _ h).2
      simp only [Eg, ht, h2, h1, ite_true, ite_false, not_false_iff, true_and, false_and, or_false]
      constructor
      · rintro ⟨h3, h4, h5⟩
        have := hf u h2 t ht h3.symm
        rw [h5] at this
        exact ⟨h3, Prod.ext h5 (gr_b this (cg_sti.1 h4))⟩
      · rintro ⟨h3, h4⟩
        have := hf u h2 t ht h3.symm
        rw [h4] at this
        exact ⟨h3, cg_sti.2 this, by rw [h4]⟩
  · rw [Finset.disjoint_left]; intro u hu hu'
    exact (mem_filter.1 hu).2.1 (mem_filter.1 hu').2.1

theorem gr_fit (hS : ∀ s ∉ T, ∀ g, inn K (φ s g)) (hc : Pap G H T K q m J ρ d1 φ c) {g : Γ}
    {b : Bool} {u v : V} (h : Eg G H T φ c f g b u v) :
    (u ∈ T → v ∈ T → fit K b (φ u g) (φ v g)) ∧
      (inn K (φ u g) ∨ inn K (φ v g)) ∧ φ u g ≠ 0 ∧ φ v g ≠ 0 ∧
        (v ∉ T → inn K (φ u g) → fit K b (φ u g) (φ v g)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : u ∈ T → v ∈ T → fit K b (φ u g) (φ v g) := fun hu hv => by
    simp only [hu, hv, ite_true] at h4
    obtain ⟨b', h6⟩ := hc.nT u hu v hv h1 h2 g h4
    exact ⟨h6.1, h6.2.1, h3⟩
  have h6 : inn K (φ u g) ∨ inn K (φ v g) := by
    by_cases hu : u ∈ T
    · by_cases hv : v ∈ T
      · exact .inl (h5 hu hv).1
      · exact .inr (hS v hv g)
    · exact .inl (hS u hu g)
  refine ⟨h5, h6, ?_, ?_, fun hv hu => ⟨hu, hS v hv g, h3⟩⟩
  all_goals
    unfold inn at h6
    cases b <;> simp only [st, ite_true, Bool.false_eq_true, ite_false] at h3 <;> omega

theorem gr_med (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (hc : Pap G H T K q m J ρ d1 φ c)
    (hC : Car G T n N M K q υ d0 d1 d4 Ξ φ f) {t : V} (ht : t ∈ T) (g : Γ) (b : Bool)
    (hb : casi K b (φ t g)) :
    |((#{s | s ∉ T ∧ G.Adj t s ∧ f s t = (g, !b)} + #{u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧
      c t u = (g, none) ∧ st b (φ t g) (φ u g)} : ℕ) : ℝ) -
        (G.degree t - D) / (2 * #{g' | inn K (φ t g')})| ≤ E / (100 * M) := by
  have h1 := abs_le.1 (hC.med t ht g b hb)
  have h2 := abs_le.1 (hc.frT t ht g b hb)
  have h3 := abs_le.1 (hφ.frT t ht g b hb)
  have h4 := P.er
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem gr_key (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hM : Fintype.card Γ = M)
    (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T) {k : V → ℕ}
    (hd : ∀ t ∈ T, |(G.degree t : ℝ) + 2 * k t - 2 * (n / 2 : ℕ)| ≤ 4)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) {τ : V → Γ × Bool → ℕ}
    (hτ : ∀ v σ, τ v σ ≤ 3) (hc : Pap G H T K q m J ρ d1 φ c) {kk : V → Γ → ℕ}
    (hk0 : ∀ t ∈ T, ∀ g, ¬ inn K (φ t g) → kk t g = 0)
    (hk1 : ∀ t ∈ T, ∀ g, inn K (φ t g) →
      |(kk t g : ℝ) - k t / #{g' | inn K (φ t g')}| ≤ 1)
    (hf : ∀ s ∉ T, ∀ t ∈ T, G.Adj s t → st (f s t).2 (φ s (f s t).1) (φ t (f s t).1))
    (hC : Car G T n N M K q υ d0 d1 d4 Ξ φ f) {t : V} (ht : t ∈ T) (g : Γ) (h0 : φ t g ≠ 0) :
    (∀ b, #{u | Eg G H T φ c f g b t u} + τ t (g, b) + kk t g ≤ q) ∧
      (¬ spe K (φ t g) → ∀ b,
        (q : ℝ) ≤ #{u | Eg G H T φ c f g b t u} + kk t g + E / M) := by
  have hK : 10 ≤ K := le_trans (by norm_num) P.K1
  have hS := hφ.inS
  by_cases hi : inn K (φ t g)
  · obtain ⟨i1, i2⟩ := gr_I hK hM hφ ht
    have h1 : ∀ b, casi K b (φ t g) → (#{u | Eg G H T φ c f g b t u} : ℝ) + kk t g + 3 ≤ q ∧
        (q : ℝ) ≤ #{u | Eg G H T φ c f g b t u} + kk t g + E / M := fun b hb => by
      refine gr_num P i1 i2 (hd t ht) ?_ (hk1 t ht g hi)
      rw [gr_T hHT hf g b ht]
      exact gr_med P hφ hc hC ht g b hb
    refine ⟨fun b => ?_, fun h2 b => (h1 b ((gr_ca hK hi).2 h2 b)).2⟩
    have h2 := hτ t (g, b)
    by_cases hb : casi K b (φ t g)
    · have h3 : #{u | Eg G H T φ c f g b t u} + kk t g + 3 ≤ q := by exact_mod_cast (h1 b hb).1
      omega
    · have h3 : #{u | Eg G H T φ c f g b t u} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro u _ hu
        have h4 := gr_fit hS hc hu
        by_cases h5 : u ∈ T
        · exact hb ⟨_, h4.1 ht h5⟩
        · exact hb ⟨_, h4.2.2.2.2 h5 hi⟩
      have h4 : kk t g + 3 ≤ q := by
        rcases (gr_ca hK hi).1 with h5 | h5 <;> have h6 := (h1 _ h5).1
        · have : #{u | Eg G H T φ c f g true t u} + kk t g + 3 ≤ q := by exact_mod_cast h6
          omega
        · have : #{u | Eg G H T φ c f g false t u} + kk t g + 3 ≤ q := by exact_mod_cast h6
          omega
      omega
  · refine ⟨fun b => ?_, fun h2 => ?_⟩
    · have h1 : #{u | u ∈ T ∧ G.Adj t u ∧ ¬ H.Adj t u ∧ c t u = (g, none) ∧
          st b (φ t g) (φ u g)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro u - ⟨h2, h3, h4, h5, -⟩
        obtain ⟨b', h6⟩ := hc.nT t ht u h2 h3 h4 g h5
        exact hi h6.1
      have h2 : 2 * #{s | s ∉ T ∧ G.Adj t s ∧ f s t = (g, !b)} ≤ q := by
        exact_mod_cast hC.ext t ht g (!b) hi
      have h3 := hτ t (g, b)
      have h4 : 6 ≤ q := by
        have := P.cg.1
        have h5 := P.Lg
        have : (6 : ℝ) ≤ q := by linarith
        exact_mod_cast this
      rw [gr_T hHT hf g b ht, h1, hk0 t ht g hi]
      omega
    · have := hφ.leK t g
      unfold spe at h2
      unfold inn at hi
      omega

theorem gr_spe (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (hV : Fintype.card V = n)
    (hT : #T = N) (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (g : Γ) :
    (#{t ∈ T | spe K (φ t g)} : ℝ) ≤ 22 * (n / K) := by
  have dd := P.dat
  have K1 := P.K1
  have K0 : (0 : ℝ) < K := by linarith [dd.K4]
  have h1 : ({t ∈ T | spe K (φ t g)} : Finset V) ⊆ (({t ∈ T | φ t g = 1} : Finset V) ∪
      ({t ∈ T | φ t g = K} : Finset V)) ∪ (univ.filter (fun v => φ v g = 2) ∪
        univ.filter fun v => φ v g = K - 1) := fun t ht => by
    simp only [mem_filter, mem_union, mem_univ, true_and] at ht ⊢
    have := ht.1
    have h2 := ht.2
    unfold spe at h2
    rcases h2 with h | h | h | h
    · exact .inl (.inl ⟨this, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (by omega))
    · exact .inl (.inr ⟨this, h⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h3 : (#{t ∈ T | spe K (φ t g)} : ℝ) ≤ (#{t ∈ T | φ t g = 1} + #{t ∈ T | φ t g = K}) +
      (#{v | φ v g = 2} + #{v | φ v g = K - 1}) := by exact_mod_cast h2
  have h4 := hφ.ext g 1 (.inl rfl)
  have h5 := hφ.ext g K (.inr rfl)
  have h6 := hφ.niv g 2 (by unfold inn; omega)
  have h7 := hφ.niv g (K - 1) (by unfold inn; omega)
  rw [hT, mul_assoc, dd.υN] at h4 h5
  rw [hV] at h6 h7
  have h8 : ∀ y : ℝ, 5 * K * y ≤ 6 * n → 5 * y ≤ 6 * (n / K) := fun y hy => by
    rw [← mul_div_assoc, le_div_iff₀ K0]; linarith
  have h9 := h8 _ h6
  have h10 := h8 _ h7
  have h11 : (0 : ℝ) ≤ n / K := by positivity
  linarith

theorem grupo (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a k : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T)
    (hG : ∀ v, (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ)) (ha : ∀ v, a v ≤ 3)
    (hd : ∀ t ∈ T, |(G.degree t : ℝ) + 2 * k t - 2 * (n / 2 : ℕ)| ≤ 4) (φ : V → Γ → ℕ)
    (hφ : Niv G H T a δ M K q ζ υ ρ D d0 d1 d2 d3 d4 φ) (τ : V → Γ × Bool → ℕ)
    (hτ : ∀ v, ∑ σ, τ v σ = a v) (hτ' : ∀ σ, ∑ v, τ v σ = q)
    (hτ'' : ∀ v σ, τ v σ ≠ 0 → alw K σ.2 (φ v σ.1)) (c : V → V → Γ × Option ℕ)
    (hc : Pap G H T K q m J ρ d1 φ c) (kk : V → Γ → ℕ)
    (hk0 : ∀ t ∈ T, ∀ g, ¬ inn K (φ t g) → kk t g = 0)
    (hk1 : ∀ t ∈ T, ∀ g, inn K (φ t g) →
      |(kk t g : ℝ) - k t / #{g' | inn K (φ t g')}| ≤ 1) (f : V → V → Γ × Bool)
    (hf : ∀ s ∉ T, ∀ t ∈ T, G.Adj s t → st (f s t).2 (φ s (f s t).1) (φ t (f s t).1))
    (hf' : ∀ s ∉ T, ∀ σ : Γ × Bool, #{t ∈ T | G.Adj s t ∧ f s t = σ} +
      (#{v | v ∉ T ∧ G.Adj s v ∧ c s v = (σ.1, none) ∧ st σ.2 (φ s σ.1) (φ v σ.1)} + τ s σ +
        kk s σ.1) = q)
    (hC : Car G T n N M K q υ d0 d1 d4 Ξ φ f) (g : Γ) :
    ∃ L : Fin q → List V, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) ∧
      (∀ v, ∑ i, (L i).count v + kk v g = q) ∧
      (∀ v, ∑ i, en (some v) (L i) = τ v (g, true) + τ v (g, false)) ∧
      (∀ u ∉ T, ∀ v, ∑ i, ed s(u, v) (L i) =
        if G.Adj u v ∧ (if v ∈ T then (f u v).1 else (c u v).1) = g then 1 else 0) ∧
      ∀ u ∈ T, ∀ v ∈ T, ∑ i, ed s(u, v) (L i) ≤
        if G.Adj u v ∧ ¬ H.Adj u v ∧ (c u v).1 = g then 1 else 0 := by
  have hS := hφ.inS
  have K1 := P.K1
  have dd := P.dat
  have M0 : (0 : ℝ) < M := by exact_mod_cast dd.M1
  have hτ3 : ∀ v σ, τ v σ ≤ 3 := fun v σ =>
    ((single_le_sum (f := τ v) (fun _ _ => Nat.zero_le _) (mem_univ σ)).trans (hτ v).le).trans
      (ha v)
  have key := fun {t : V} (ht : t ∈ T) => gr_key P hM hHT hd hφ hτ3 hc hk0 hk1 hf hC ht g
  have Je : E / M ≤ J / 2 := by
    rw [div_le_iff₀ M0]; linarith [P.Ja]
  have sy := gr_sym (G := G) (H := H) (T := T) (φ := φ) (f := f) hc.sim g
  have inF : ∀ v, #{u | Eg G H T φ c f g true u v} = #{u | Eg G H T φ c f g false v u} :=
    fun v => by congr 1; ext u; simp only [mem_filter, mem_univ, true_and]; exact sy true u v
  have hal : ∀ {x : ℕ} {b : Bool}, alw K b x → x ≠ 0 := fun {x b} h => by
    cases b <;> simp only [alw, ite_true, Bool.false_eq_true, ite_false] at h <;> omega
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset V, ∀ v, v ∈ Z ↔ v ∈ T ∧ φ v g = 0 :=
    ⟨{t ∈ T | φ t g = 0}, fun v => mem_filter⟩
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ u v, R u v ↔ G.Adj u v ∧ ¬ H.Adj u v ∧
    ∃ j, c u v = (g, some j) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : V → ℕ → Finset V, ∀ t j z, z ∈ Λ t j ↔ z ∈ T ∧ G.Adj t z ∧
      ¬ H.Adj t z ∧ φ z g = 0 ∧ c t z = (g, some j) :=
    ⟨fun t j => {z ∈ T | G.Adj t z ∧ ¬ H.Adj t z ∧ φ z g = 0 ∧ c t z = (g, some j)},
      fun t j z => mem_filter⟩
  have q0 : 0 < q := dd.q1
  obtain ⟨L, L1, L2, L3, L4, L5, L6⟩ := cierre T Z (fun v hv => ((hZ v).1 hv).1) (φ · g) (K / 2) q m
    q0 (Eg G H T φ c f g true) (fun u v h => by
      obtain ⟨-, -, h1, h2, -⟩ := gr_fit hS hc h
      have h3 := h.2.2.1
      simp only [st, ite_true] at h3
      exact ⟨by omega, fun h => h1 ((hZ u).1 h).2, fun h => h2 ((hZ v).1 h).2⟩) (kk · g)
    (fun v => τ v (g, true)) (fun v => τ v (g, false)) (fun v => if spe K (φ v g) then 2 * q else J)
    (hτ' _) (hτ' _) (fun v h => by
      have := hτ'' v _ h
      simp only [alw, ite_true] at this
      omega) (fun v h => by
      have := hτ'' v _ h
      simp only [alw, Bool.false_eq_true, ite_false] at this
      omega) (fun v hv => by
      obtain ⟨h1, h2⟩ := (hZ v).1 hv
      refine ⟨hk0 v h1 g (by unfold inn; omega), ?_, ?_⟩
      · by_contra h; exact hal (hτ'' v _ h) h2
      · by_contra h; exact hal (hτ'' v _ h) h2) (fun s hs => by
      rw [inF, gr_S hHT hf g true hs, gr_S hHT hf g false hs]
      have h1 := hf' s hs (g, true)
      have h2 := hf' s hs (g, false)
      simp only at h1 h2
      omega) (fun t ht htZ => by
      have h0 : φ t g ≠ 0 := fun h => htZ ((hZ t).2 ⟨ht, h⟩)
      obtain ⟨h1, h2⟩ := key ht h0
      rw [inF]
      refine ⟨h1 true, h1 false, ?_⟩
      split_ifs with h3
      · omega
      · have h4 := h2 h3 true
        have h5 := h2 h3 false
        have h6 : (2 * q : ℝ) ≤ #{u | Eg G H T φ c f g true t u} + kk t g +
          (#{u | Eg G H T φ c f g false t u} + kk t g) + J := by linarith
        have h7 : 2 * q ≤ #{u | Eg G H T φ c f g true t u} + kk t g +
          (#{u | Eg G H T φ c f g false t u} + kk t g) + J := by exact_mod_cast h6
        omega) (by
      have h1 : ∀ v ∈ T \ Z, q - (#{u | Eg G H T φ c f g true u v} + τ v (g, false) + kk v g) ≤
          (if spe K (φ v g) then q else 0) + J := fun v hv => by
        obtain ⟨ht, htZ⟩ := mem_sdiff.1 hv
        have h0 : φ v g ≠ 0 := fun h => htZ ((hZ v).2 ⟨ht, h⟩)
        obtain ⟨-, h2⟩ := key ht h0
        rw [inF]
        split_ifs with h3
        · omega
        · have h5 := h2 h3 false
          have h8 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
          have h6 : (q : ℝ) ≤ #{u | Eg G H T φ c f g false v u} + kk v g + J := by linarith
          have h7 : q ≤ #{u | Eg G H T φ c f g false v u} + kk v g + J := by exact_mod_cast h6
          omega
      refine (sum_le_sum h1).trans ?_
      refine (sum_le_sum_of_subset sdiff_subset).trans ?_
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hT]
      have h2 := gr_spe P hV hT hφ g
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg q)
      have h4 : (#{t ∈ T | spe K (φ t g)} : ℝ) * q + N * J ≤ m * q := by linarith [P.ma]
      exact_mod_cast h4)
    Λ (fun v j z hz => (hZ z).2 (by
      have := (hΛ v j z).1 hz
      exact ⟨this.1, this.2.2.2.1⟩)) (fun v j j' hj => by
      rw [Finset.disjoint_left]; intro z hz hz'
      have h1 := ((hΛ v j z).1 hz).2.2.2.2
      rw [((hΛ v j' z).1 hz').2.2.2.2] at h1
      simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h1
      exact hj h1.symm) (fun X hX hX2 => by
      refine (hc.hal g X (fun e he => ?_) hX2).trans (le_of_eq ?_)
      · obtain ⟨h1, h2, h3⟩ := hX e he
        exact ⟨h1, fun h => h2 ((hZ _).2 ⟨h1, h⟩), h3⟩
      · congr 1
        refine biUnion_congr rfl fun e _ => ?_
        ext z
        rw [hΛ, mem_filter]) R (fun u v h => by
      obtain ⟨h1, h2, j, h3⟩ := (hR u v).1 h
      exact (hR v u).2 ⟨h1.symm, fun h => h2 h.symm, j, by rw [hc.sim, h3]⟩) (fun z hz => by
      obtain ⟨zT, z0⟩ := (hZ z).1 hz
      have h1 := hφ.res z zT g
      have h2 := (abs_le.1 (hφ.zer g)).2
      have h3 : #{w ∈ T | G.Adj z w ∧ ¬ H.Adj z w ∧ φ w g = 0 ∧
          ∀ g', g' ≠ g → ¬ mal K (φ z g') (φ w g')} ≤ #{w ∈ Z | w ≠ z ∧ R z w} := by
        refine card_le_card fun w hw => ?_
        obtain ⟨h4, h5, h6, h7, h8⟩ := mem_filter.1 hw
        refine mem_filter.2 ⟨(hZ w).2 ⟨h4, h7⟩, h5.ne', (hR z w).2 ⟨h5, h6, ?_⟩⟩
        exact hc.res z zT w h4 h5 h6 g (.inl ⟨z0, .inl h7⟩) h8
      have h4 : #Z = #{t ∈ T | φ t g = 0} := by
        congr 1; ext v; rw [hZ, mem_filter]
      have h5 : (#{w ∈ T | G.Adj z w ∧ ¬ H.Adj z w ∧ φ w g = 0 ∧
          ∀ g', g' ≠ g → ¬ mal K (φ z g') (φ w g')} : ℝ) ≤ #{w ∈ Z | w ≠ z ∧ R z w} := by
        exact_mod_cast h3
      rw [← h4, hT] at h2
      rw [hT] at h1
      have h6 := P.qb
      have h7 := P.mb
      have h8 : 10 ^ 4 ≤ δ * ζ * N := by
        have a1 := P.ζN
        have a2 := P.Lg
        have a3 : 0 ≤ δ * ζ * N := by have := P.δ0; have := P.ζ0; positivity
        have a4 : δ * (δ * ζ * N) ≤ 1 * (δ * ζ * N) :=
          mul_le_mul_of_nonneg_right (by linarith [P.δ1]) a3
        linarith
      have h9 : (#Z : ℝ) + 4 * q + 2 * m + 4 ≤ 2 * #{w ∈ Z | w ≠ z ∧ R z w} := by linarith
      exact_mod_cast h9)
  have ty : ∀ {u v}, Eg G H T φ c f g true u v → u ∉ T →
      G.Adj u v ∧ (if v ∈ T then (f u v).1 else (c u v).1) = g := fun {u v} h hu => by
    obtain ⟨h1, -, -, h4⟩ := h
    simp only [hu, ite_false] at h4
    refine ⟨h1, ?_⟩
    split_ifs with hv
    · simpa [hv] using h4
    · simp only [hv, ite_false] at h4; rw [h4]
  have ty' : ∀ {u v}, Eg G H T φ c f g true v u → u ∉ T →
      G.Adj u v ∧ (if v ∈ T then (f u v).1 else (c u v).1) = g := fun {u v} h hu => by
    obtain ⟨h1, -, -, h4⟩ := h
    simp only [hu, ite_false] at h4
    refine ⟨h1.symm, ?_⟩
    split_ifs with hv
    · simpa [hv] using h4
    · simp only [hv, ite_false] at h4; rw [hc.sim, h4]
  have all : ∀ {b u v}, Eg G H T φ c f g b u v → ∑ i, ed s(u, v) (L i) = 1 := fun {b u v} h => by
    cases b
    · rw [sy] at h
      rw [Sym2.eq_swap]
      exact L4 v u h
    · exact L4 u v h
  refine ⟨L, L1, L2, L3, fun u hu v => ?_, fun u hu v hv => ?_⟩
  · by_cases h : G.Adj u v ∧ (if v ∈ T then (f u v).1 else (c u v).1) = g
    · rw [ite_eq_left h]
      obtain ⟨h1, h2⟩ := h
      have h3 : ¬ H.Adj u v := fun h => hu (hHT _ _ h).1
      by_cases hv : v ∈ T
      · simp only [hv, ite_true] at h2
        refine all (b := (f u v).2) ⟨h1, h3, ?_, by simp only [hu, hv, ite_true, ite_false, h2]⟩
        have := hf u hu v hv h1
        rwa [h2] at this
      · simp only [hv, ite_false] at h2
        obtain ⟨g', b, h4, h5⟩ := hc.nS u v hu hv h1
        rw [h4] at h2
        obtain rfl : g' = g := h2
        exact all (b := b) ⟨h1, h3, h5.2.2, by simp only [hu, hv, ite_false, h4]⟩
    · rw [ite_eq_right h]
      by_contra h1
      rcases L6 u v h1 with h2 | h2 | h2 | h2 | h2
      · exact h (ty h2 hu)
      · exact h (ty' h2 hu)
      · exact hu ((hZ u).1 h2.1).1
      · exact hu h2.1
      · obtain ⟨-, -, j, -, h3⟩ := h2
        exact hu ((hΛ v j u).1 h3).1
  · split_ifs with h
    · exact L5 u v
    · refine le_of_eq ?_
      by_contra h1
      rcases L6 u v h1 with h2 | h2 | h2 | h2 | h2
      · obtain ⟨h3, h4, -, h5⟩ := h2
        simp only [hu, hv, ite_true] at h5
        exact h ⟨h3, h4, by rw [h5]⟩
      · obtain ⟨h3, h4, -, h5⟩ := h2
        simp only [hu, hv, ite_true] at h5
        exact h ⟨h3.symm, fun h' => h4 h'.symm, by rw [hc.sim, h5]⟩
      · obtain ⟨h3, h4, j, h5⟩ := (hR u v).1 h2.2.2.2
        exact h ⟨h3, h4, by rw [h5]⟩
      · obtain ⟨-, -, j, -, h3⟩ := h2
        obtain ⟨-, h4, h5, -, h6⟩ := (hΛ u j v).1 h3
        exact h ⟨h4, h5, by rw [h6]⟩
      · obtain ⟨-, -, j, -, h3⟩ := h2
        obtain ⟨-, h4, h5, -, h6⟩ := (hΛ v j u).1 h3
        exact h ⟨h4.symm, fun h' => h5 h'.symm, by rw [hc.sim, h6]⟩

end Grupo

end

section

theorem suma_uno {A B : Type*} [Fintype B] (W : Finset A) (R : A → B → Prop)
    (h : ∀ v ∈ W, ∃! s, R v s) : ∑ s, #{v ∈ W | R v s} = #W := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨s, h1, h2⟩ := h v hv
  rw [sum_eq_single s (fun t _ ht => ite_eq_right fun h3 => ht (h2 t h3))
    fun h3 => absurd (mem_univ s) h3, ite_eq_left h1]

theorem suma_g {Γ : Type*} [Fintype Γ] (R : Prop) (x : Γ) :
    ∑ g, (if R ∧ x = g then 1 else 0) = if R then 1 else 0 := by
  by_cases h : R
  · simp [h]
  · simp [h]

theorem reparto {Γ : Type*} [Fintype Γ] (S : Finset Γ) (hS : 0 < #S) (k : ℕ) :
    ∃ f : Γ → ℕ, ∑ g, f g = k ∧ (∀ g ∉ S, f g = 0) ∧ (∀ g ∈ S, f g ≤ k / #S + 1) ∧
      ∀ g ∈ S, |(f g : ℝ) - (k : ℝ) / #S| ≤ 1 := by
  obtain ⟨f, h1, h2⟩ := even_split (Γ := S) k (by simpa using hS)
  simp only [Fintype.card_coe] at h2
  refine ⟨fun g => if h : g ∈ S then f ⟨g, h⟩ else 0, ?_, fun g hg => dif_neg hg, fun g hg => ?_,
    fun g hg => ?_⟩
  · rw [← h1, ← sum_subset (subset_univ S) fun g _ hg => dif_neg hg, ← sum_coe_sort S]
    exact sum_congr rfl fun g _ => dif_pos g.2
  · simp only [dif_pos hg]; exact (h2 ⟨g, hg⟩).2
  · simp only [dif_pos hg]
    obtain ⟨h3, h4⟩ := h2 ⟨g, hg⟩
    have s0 : (0 : ℝ) < #S := by exact_mod_cast hS
    have h5 : ((k / #S : ℕ) : ℝ) ≤ f ⟨g, hg⟩ := by exact_mod_cast h3
    have h6 : (f ⟨g, hg⟩ : ℝ) ≤ (k / #S : ℕ) + 1 := by exact_mod_cast h4
    have h7 : ((k / #S : ℕ) : ℝ) ≤ (k : ℝ) / #S := Nat.cast_div_le
    have h8 : (k : ℝ) / #S ≤ (k / #S : ℕ) + 1 := by
      rw [div_le_iff₀ s0]
      have := Nat.lt_div_mul_add (a := k) hS
      have : k ≤ (k / #S + 1) * #S := by rw [Nat.add_mul, one_mul]; exact this.le
      exact_mod_cast this
    rw [abs_le]; constructor <;> linarith

variable {δ : ℝ} {n N M K q Q m J : ℕ} {ζ υ ρ E D d0 d1 d2 d3 d4 Ξ : ℝ}

theorem qst_b (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) :
    1 - 2 * ρ ≤ qst M K ζ υ ρ ∧ qst M K ζ υ ρ ≤ 1 := by
  have d := P.dat
  have hK := d.K4
  have M0 : (0 : ℝ) < M := by exact_mod_cast d.M1
  have z0 := P.ζ0; have u0 := P.υ0; have z4 := d.ζ4; have u5 := d.υ5
  have r0 := P.ρ0; have r1 := P.ρ1; have dd := P.δ1; have dp := P.δ0
  have t0 : 0 ≤ 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
  unfold qst
  constructor
  · have h5 := P.P0
    have h6 : M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2))) ≤
        M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 / ((K : ℝ) - 2))) := by
      have : 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2) ≤ 2 / ((K : ℝ) - 2) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      gcongr
    have h7 := Real.add_one_le_exp
      (-(M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2)))))
    have h8 : (1 - ρ) * (1 - ρ) ≤ (1 - ρ) * Real.exp
        (-(M * (ζ ^ 2 + 2 * ζ * (2 * υ + 2 * (1 - ζ - 2 * υ) / ((K : ℝ) - 2))))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [sq_nonneg ρ]
  · refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)).trans ?_
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
    positivity

theorem h_med (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) (x : ℝ) (x0 : 0 ≤ x)
    (xN : x ≤ N) : |x - (x - D) / qst M K ζ υ ρ - δ / 10 * N| ≤ 3.1 * ρ * N ∧
      (x - (x - (x - D) / qst M K ζ υ ρ)) * qst M K ζ υ ρ = x - D := by
  obtain ⟨q1, q2⟩ := qst_b P
  obtain ⟨s, hs⟩ : ∃ s, s = qst M K ζ υ ρ := ⟨_, rfl⟩
  rw [← hs] at q1 q2 ⊢
  have N0 := P.dat.N0
  have r0 := P.ρ0; have r1 := P.ρ1; have dd := P.δ1; have dp := P.δ0
  have s0 : 0 < s := by linarith
  have rN : 0 < ρ * N := by positivity
  refine ⟨?_, by field_simp; ring⟩
  have h1 := P.Db
  have h2 : ρ * N ≤ 1 / 1000 * N := mul_le_mul_of_nonneg_right (by linarith) N0.le
  have h3 : δ / 10 * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right (by linarith) N0.le
  have h4 : 0 ≤ δ / 10 * N := by positivity
  have h5 : ρ * N ≤ δ / 10 * N := mul_le_mul_of_nonneg_right (by linarith) N0.le
  obtain ⟨i1, i2⟩ := abs_le.1 h1
  have h6 : |x - D| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have e : x - (x - D) / s - δ / 10 * N = (D - δ / 10 * N) - (x - D) * ((1 - s) / s) := by
    field_simp; ring
  have h7 : (1 - s) / s ≤ 2.1 * ρ := by
    rw [div_le_iff₀ s0]
    have : 2.1 * ρ * (1 - 2 * ρ) ≤ 2.1 * ρ * s := mul_le_mul_of_nonneg_left q1 (by positivity)
    have h9 : ρ * ρ ≤ 1 / 1000 * ρ := mul_le_mul_of_nonneg_right (by linarith) r0.le
    linarith
  have h8 : 0 ≤ (1 - s) / s := div_nonneg (by linarith) s0.le
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h8]
  have : |x - D| * ((1 - s) / s) ≤ N * (2.1 * ρ) := mul_le_mul h6 h7 h8 N0.le
  linarith

theorem medio0 (P : Par δ n N M K q Q m J ζ υ ρ E D d0 d1 d2 d3 d4 Ξ) {V Γ : Type} [Fintype V]
    [Fintype Γ] (hM : Fintype.card Γ = M) (G H : SimpleGraph V) (T : Finset V) (a k : V → ℕ)
    (hV : Fintype.card V = n) (hT : #T = N) (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * (M * q))
    (hdS : ∀ v ∉ T, G.degree v + a v + 2 * k v = 2 * (M * q))
    (hdT : ∀ t ∈ T, |(G.degree t : ℝ) + 2 * k t - 2 * (n / 2 : ℕ)| ≤ 4)
    (hG : ∀ v, (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ))
    (hHT : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T)
    (hR : ∀ t ∈ T, (1 / 2 + δ / 4) * (N : ℝ) ≤ (#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ))
    (hD : ∀ t ∈ T, |(#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ) * qst M K ζ υ ρ -
      ((#{u ∈ T | G.Adj t u} : ℝ) - D)| ≤ (N : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ L : Γ × Fin q → List V, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) ∧
      (∀ v, ∑ i, (L i).count v + k v = M * q) ∧ (∀ v, ∑ i, en (some v) (L i) = a v) ∧
      (∀ u v, u ∉ T → ∑ i, ed s(u, v) (L i) = if G.Adj u v then 1 else 0) ∧
      ∀ u v, ∑ i, ed s(u, v) (L i) ≤ if G.Adj u v ∧ ¬ H.Adj u v then 1 else 0 := by
  have d := P.dat
  have M1 := d.M1; have N0 := d.N0
  obtain ⟨φ, hφ⟩ := niveles P hM G H T a hV hT hHT ha has hG hR hD
  obtain ⟨τ, t1, t2, t3⟩ := tokens P hM G H T a hV hT ha has φ hφ
  obtain ⟨c, hc⟩ := papeles P hM G H T a hV hT φ hφ
  have kS : ∀ s ∉ T, k s < M * q := fun s hs => by
    have h1 := hdS s hs
    have h2 : 0 < #{t ∈ T | G.Adj s t} := by
      have h3 := hG s
      have h4 : 0 < (1 / 2 + δ / 2) * (N : ℝ) := mul_pos (by linarith [P.δ0]) N0
      exact_mod_cast h4.trans_le h3
    have h5 : #{t ∈ T | G.Adj s t} ≤ G.degree s := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_le_card fun t ht => by simpa using (mem_filter.1 ht).2
    omega
  have hinn : ∀ t : V, 0 < #{g | inn K (φ t g)} := fun t => by
    obtain ⟨u, hu⟩ : ∃ u, u ≠ t := by
      have : 1 < Fintype.card V := by rw [hV]; have := d.Kn; have := P.K1; omega
      exact Fintype.exists_ne_of_one_lt_card this t
    have h1 := hφ.avl t u hu.symm
    have h2 : 0 < avv K φ t u := by
      by_contra! h3
      have h4 : avv K φ t u = 0 := by omega
      rw [h4] at h1
      have : (0 : ℝ) < M := by exact_mod_cast M1
      simp at h1; linarith
    obtain ⟨g, hg⟩ := card_pos.1 h2
    obtain ⟨b, hb⟩ := (mem_filter.1 hg).2
    exact card_pos.2 ⟨g, mem_filter.2 ⟨mem_univ _, hb.1⟩⟩
  have hkk : ∀ v, ∃ f : Γ → ℕ, ∑ g, f g = k v ∧
      (v ∉ T → (∀ g, f g ≤ q) ∧ ∀ g, |(f g : ℝ) - k v / M| ≤ 1) ∧
      (v ∈ T → (∀ g, ¬ inn K (φ v g) → f g = 0) ∧ ∀ g, inn K (φ v g) →
        |(f g : ℝ) - k v / #{g' | inn K (φ v g')}| ≤ 1) := fun v => by
    by_cases hv : v ∈ T
    · obtain ⟨f, f1, f2, -, f4⟩ := reparto ({g | inn K (φ v g)} : Finset Γ) (hinn v) (k v)
      refine ⟨f, f1, fun h => absurd hv h, fun _ => ⟨fun g hg => f2 g (by simp [hg]),
        fun g hg => f4 g (by simp [hg])⟩⟩
    · obtain ⟨f, f1, -, f3, f4⟩ := reparto (univ : Finset Γ) (by rw [card_univ, hM]; exact M1) (k v)
      rw [card_univ, hM] at f3 f4
      refine ⟨f, f1, fun _ => ⟨fun g => ?_, fun g => f4 g (mem_univ g)⟩, fun h => absurd h hv⟩
      have h1 := f3 g (mem_univ g)
      have h2 : k v / M < q := Nat.div_lt_of_lt_mul (kS v hv)
      omega
  choose kk k1 k2 k3 using hkk
  have stu : ∀ {b b' : Bool} {x y : ℕ}, st b x y → st b' x y → b = b' := fun {b b' x y} h1 h2 => by
    cases b <;> cases b' <;> simp only [st, ite_true, Bool.false_eq_true, ite_false] at h1 h2 <;>
      first | rfl | omega
  have hμ : ∀ s, ∃ μ : (V → Γ × Bool) → ℝ, s ∉ T → Pes G T n N M K q Ξ φ s (fun σ : Γ × Bool =>
      #{v | v ∉ T ∧ G.Adj s v ∧ c s v = (σ.1, none) ∧ st σ.2 (φ s σ.1) (φ v σ.1)} + τ s σ +
        kk s σ.1) μ := fun s => by
    by_cases hs : s ∈ T
    · exact ⟨fun _ => 0, fun h => absurd hs h⟩
    obtain ⟨μ, hμ⟩ := pesosS P hM G H T a hV hT φ hφ s hs (k s) (ha s) (hdS s hs) (hG s) (τ s)
      (fun σ : Γ × Bool =>
        #{v | v ∉ T ∧ G.Adj s v ∧ c s v = (σ.1, none) ∧ st σ.2 (φ s σ.1) (φ v σ.1)})
      (t1 s) (t3 s) (kk s) (k1 s) ((k2 s hs).1) ((k2 s hs).2) (by
        rw [← suma_uno ({v | v ∉ T ∧ G.Adj s v} : Finset V) fun v (σ : Γ × Bool) =>
          c s v = (σ.1, none) ∧ st σ.2 (φ s σ.1) (φ v σ.1)]
        · refine sum_congr rfl fun σ _ => ?_
          rw [filter_filter]
          congr 1; ext v; simp only [mem_filter, mem_univ, true_and, and_assoc]
        · intro v hv
          obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
          obtain ⟨g, b, h3, h4⟩ := hc.nS s v hs h1 h2
          refine ⟨(g, b), ⟨h3, h4.2.2⟩, ?_⟩
          rintro ⟨g', b'⟩ ⟨h5, h6⟩
          dsimp only at h5 h6
          rw [h3] at h5
          have h7 : g = g' := (Prod.ext_iff.1 h5).1
          subst h7
          rw [stu h4.2.2 h6]) (fun σ hσ => by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro v - ⟨h1, h2, h3, h4⟩
        obtain ⟨g, b, h5, h6⟩ := hc.nS s v hs h1 h2
        rw [h3] at h5
        have h7 : σ.1 = g := (Prod.ext_iff.1 h5).1
        subst h7
        rw [← stu h4 h6.2.2] at h6
        exact hσ ⟨_, h6⟩) (fun g b hb => hc.frS s hs g b hb)
    exact ⟨μ, fun _ => hμ⟩
  choose μ hμ using hμ
  obtain ⟨f, f1, f2⟩ := cargas P hM G H T a hV hT φ hφ _ μ hμ
  have hgr := grupo P hM G H T a k hV hT hHT hG ha hdT φ hφ τ t1 t2 t3 c hc kk
    (fun t ht => (k3 t ht).1) (fun t ht => (k3 t ht).2) f
    (fun s hs t ht h => (hμ s hs).niv _ (f1 s hs) t ht h) (fun s hs σ => (hμ s hs).cta _ (f1 s hs) σ)
    f2
  choose L l1 l2 l3 l4 l5 using hgr
  have e1 : ∀ u v, u ∉ T → ∑ i : Γ × Fin q, ed s(u, v) (L i.1 i.2) = if G.Adj u v then 1 else 0 :=
    fun u v hu => by
      rw [Fintype.sum_prod_type, sum_congr rfl fun g _ => l4 g u hu v]
      exact suma_g _ _
  refine ⟨fun i => L i.1 i.2, fun i => l1 i.1 i.2, fun v => ?_, fun v => ?_, e1, fun u v => ?_⟩
  · rw [Fintype.sum_prod_type, ← k1 v, ← sum_add_distrib, sum_congr rfl fun g _ => l2 g v, sum_const,
      card_univ, hM, smul_eq_mul]
  · rw [Fintype.sum_prod_type, sum_congr rfl fun g _ => l3 g v, ← t1 v, Fintype.sum_prod_type]
    exact sum_congr rfl fun g _ => (Fintype.sum_bool fun y => τ v (g, y)).symm
  · by_cases hu : u ∈ T
    · by_cases hv : v ∈ T
      · rw [Fintype.sum_prod_type]
        refine (sum_le_sum fun g _ => l5 g u hu v hv).trans (le_of_eq ?_)
        by_cases h1 : G.Adj u v <;> by_cases h2 : H.Adj u v <;> simp [h1, h2]
      · rw [Sym2.eq_swap, e1 v u hv]
        have h1 : ¬ H.Adj u v := fun h => hv (hHT u v h).2
        by_cases h2 : G.Adj u v
        · simp [h1, h2, h2.symm]
        · have : ¬ G.Adj v u := fun h => h2 h.symm
          simp [h2, this]
    · rw [e1 u v hu]
      have h1 : ¬ H.Adj u v := fun h => hu (hHT u v h).1
      by_cases h2 : G.Adj u v <;> simp [h1, h2]

theorem medio (δ κ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) (hκ : 0 < κ) :
    ∃ Λ : ℝ, ∀ n N : ℕ, Grande Λ n N → ∃ M q Q : ℕ, Q + M * q = n / 2 ∧ δ / 20 * (N : ℝ) ≤ Q ∧
      (Q : ℝ) ≤ δ / 19 * N ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Finset V) (a k : V → ℕ),
        Fintype.card V = n → #T = N → (∀ v, a v ≤ 3) → ∑ v, a v = 2 * (M * q) →
        (∀ v ∉ T, G.degree v + a v + 2 * k v = 2 * (M * q)) →
        (∀ t ∈ T, |(G.degree t : ℝ) + 2 * k t - 2 * (n / 2 : ℕ)| ≤ 4) →
        (∀ v, (1 / 2 + δ / 2) * (N : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ)) →
        ∃ h : V → ℝ, (∀ t ∈ T, |h t - δ / 10 * N| ≤ κ * N) ∧
          ∀ H : SimpleGraph V, H ≤ G → (∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T) →
            (∀ t ∈ T, |(H.degree t : ℝ) - h t| ≤ (N : ℝ) ^ (3 / 4 : ℝ)) →
            ∃ L : Fin M × Fin q → List V, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) ∧
              (∀ v, ∑ i, (L i).count v + k v = M * q) ∧ (∀ v, ∑ i, en (some v) (L i) = a v) ∧
              (∀ u v, u ∉ T → ∑ i, ed s(u, v) (L i) = if G.Adj u v then 1 else 0) ∧
              ∀ u v, ∑ i, ed s(u, v) (L i) ≤ if G.Adj u v ∧ ¬ H.Adj u v then 1 else 0 := by
  obtain ⟨Λ, hΛ⟩ := numeros δ κ h0 h1 hκ
  refine ⟨Λ, fun n N hg => ?_⟩
  obtain ⟨M, K, q, Q, m, J, ζ, υ, ρ, E, D, d0, d1, d2, d3, d4, Ξ, P, hρ, q1, q2⟩ := hΛ n N hg
  have N0 := P.dat.N0
  refine ⟨M, q, Q, P.qQ, q1, q2, fun V _ G T a k hV hT ha has hdS hdT hG => ?_⟩
  have xN : ∀ t, (#{u ∈ T | G.Adj t u} : ℝ) ≤ N := fun t => by
    rw [← hT]; exact_mod_cast card_le_card (filter_subset _ _)
  have key := fun t => h_med P _ (Nat.cast_nonneg #{u ∈ T | G.Adj t u}) (xN t)
  refine ⟨fun t => (#{u ∈ T | G.Adj t u} : ℝ) - ((#{u ∈ T | G.Adj t u} : ℝ) - D) / qst M K ζ υ ρ,
    fun t _ => (key t).1.trans (mul_le_mul_of_nonneg_right (by linarith [P.ρ0]) N0.le),
    fun H hHG hHT hH => ?_⟩
  have cH : ∀ t ∈ T, (#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ) =
      #{u ∈ T | G.Adj t u} - H.degree t := fun t _ => by
    have e : #{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} + H.degree t = #{u ∈ T | G.Adj t u} := by
      rw [← H.card_neighborFinset_eq_degree, ← card_union_of_disjoint]
      · congr 1; ext u
        simp only [mem_union, mem_filter, mem_neighborFinset]
        have h2 := hHT t u
        have h3 : H.Adj t u → G.Adj t u := fun h => hHG h
        tauto
      · rw [Finset.disjoint_left]; intro u h2 h3
        exact (mem_filter.1 h2).2.2 (by simpa using h3)
    have e2 : (#{u ∈ T | G.Adj t u ∧ ¬ H.Adj t u} : ℝ) + H.degree t = #{u ∈ T | G.Adj t u} := by
      exact_mod_cast e
    linarith
  obtain ⟨s1, s2⟩ := qst_b P
  refine medio0 P (Fintype.card_fin M) G H T a k hV hT ha has hdS hdT hG hHT (fun t ht => ?_)
    fun t ht => ?_
  · rw [cH t ht]
    have h2 := (abs_le.1 (hH t ht)).2
    have h3 := (abs_le.1 (key t).1).2
    have h4 := hG t
    obtain ⟨E0, E1, -, -, -, -, -, E2⟩ := P.sob
    have h5 : 0 ≤ N * (4 * d0 * ζ + 4 * M * ζ ^ 3 + 10 * ζ * M / K) := by
      have := P.d0p; have := P.ζ0; positivity
    have h6 : 3.1 * ρ * N ≤ 3.1 * (δ / 100) * N :=
      mul_le_mul_of_nonneg_right (by linarith [P.ρ1]) N0.le
    have h7 : 0 < δ * N := by positivity
    linarith
  · rw [cH t ht]
    have h2 := (key t).2
    have h3 := hH t ht
    beta_reduce at h3
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = #{u ∈ T | G.Adj t u} := ⟨_, rfl⟩
    rw [← hx] at h2 h3 ⊢
    have e : (x - H.degree t) * qst M K ζ υ ρ - (x - D) =
        -(((H.degree t : ℝ) - (x - (x - D) / qst M K ζ υ ρ)) * qst M K ζ υ ρ) := by
      linear_combination h2
    rw [e, abs_neg, abs_mul]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) h3
    rw [abs_of_nonneg (by linarith [P.ρ1, P.δ1])]; exact s2

end

section

section Elige

theorem crece (c L : ℝ) (k : ℕ) (h0 : 0 ≤ L) (h : c * ((k + 1).factorial : ℝ) ≤ L) :
    c * L ^ k ≤ Real.exp L := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp L h0 (k + 1))
  rw [le_div_iff₀ (by positivity), pow_succ]
  calc c * L ^ k * ((k + 1).factorial : ℝ) = L ^ k * (c * ((k + 1).factorial : ℝ)) := by ring
    _ ≤ L ^ k * L := mul_le_mul_of_nonneg_left h (by positivity)

theorem muestra {V : Type} [Fintype V] (G : SimpleGraph V) (A : Finset V) (δ N : ℝ) (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 10) (hn : 2 ≤ Fintype.card V) (hN : 0 < N) (hNA : N ≤ #A)
    (hL : 3 * Real.log (Fintype.card V) ≤ δ ^ 2 * N / 400)
    (hG : ∀ v, (1 / 2 + δ) * (#A : ℝ) ≤ (#{a ∈ A | G.Adj v a} : ℝ)) :
    ∃ T ⊆ A, (1 - δ / 10) * N ≤ #T ∧ (#T : ℝ) ≤ (1 + δ / 10) * N ∧
      ∀ v, (1 / 2 + 2 * δ / 3) * (#T : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ) := by
  have hA0 : (0 : ℝ) < #A := hN.trans_le hNA
  obtain ⟨q, hq⟩ : ∃ q, q = N / #A := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 1 := by rw [hq]; exact (div_le_one hA0).2 hNA
  have qA : q * #A = N := by rw [hq]; field_simp
  let W : Option V → V → Prop := fun j u => ∀ v, j = some v → G.Adj v u
  let P : V → Bool → ℝ := fun u b => if u ∈ A then (if b then q else 1 - q) else if b then 0 else 1
  let X : Option V → V → Bool → ℝ := fun j u b => if b = true ∧ W j u then 1 else 0
  have mean : ∀ j, ∑ u, ∑ b, P u b * X j u b = q * #{u ∈ A | W j u} := fun j => by
    rw [card_filter, Nat.cast_sum, mul_sum, ← sum_subset (subset_univ A)]
    · refine sum_congr rfl fun u hu => ?_
      simp only [P, X, Fintype.sum_bool, hu, ite_true]
      by_cases h : W j u <;> simp [h]
    · intro u _ hu
      simp [P, X, hu]
  have hP0 : ∀ u b, 0 ≤ P u b := fun u b => by
    simp only [P]; split_ifs <;> linarith
  have hP1 : ∀ u, ∑ b, P u b = 1 := fun u => by
    simp only [P, Fintype.sum_bool]; split_ifs <;> simp_all
  have hle : ∀ j, q * (#{u ∈ A | W j u} : ℝ) ≤ N := fun j => by
    rw [← qA]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) q0
  obtain ⟨ω, w1, w2⟩ := exists_good P hP0 hP1 (J := Option V)
    (fun j ω => δ / 10 * N ≤ |∑ u, X j u (ω u) - ∑ u, ∑ b, P u b * X j u b|)
    (2 * Real.exp (-((δ / 10 * N) ^ 2 / (4 * N)))) (fun j =>
      chernoff P hP0 hP1 (X j) (fun u b => by simp only [X]; split_ifs <;> simp)
        (fun u b => by simp only [X]; split_ifs <;> simp) N (δ / 10 * N) hN
        ((mean j).trans_le (hle j)) (by positivity) (by nlinarith)) (by
      have n2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      have e1 : (δ / 10 * N) ^ 2 / (4 * N) = δ ^ 2 * N / 400 := by field_simp; ring
      rw [e1, Fintype.card_option]
      push_cast
      set n : ℝ := ((Fintype.card V : ℕ) : ℝ)
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(δ ^ 2 * N / 400)) := ⟨_, rfl⟩
      have E0 : 0 < E := hE ▸ Real.exp_pos _
      have e2 : E * n ^ 3 ≤ 1 := by
        have e3 : n ^ 3 = Real.exp (3 * Real.log n) := by
          rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
            Real.exp_log (by linarith)]
        rw [hE, e3, ← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by linarith)
      rw [← hE]
      have e4 : 2 * n + 2 < n ^ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ n) (by nlinarith : 0 ≤ n ^ 2 - 4)]
      nlinarith)
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = ({u | ω u = true} : Finset V) := ⟨_, rfl⟩
  have hTA : T ⊆ A := fun u hu => by
    by_contra h
    have h2 : ω u = true := by simpa [hT] using hu
    have : P u (ω u) = 0 := by simp [P, h, h2]
    rw [prod_eq_zero (mem_univ u) this] at w1
    exact lt_irrefl _ w1
  have hX : ∀ j, ∑ u, X j u (ω u) = #{u ∈ T | W j u} := fun j => by
    rw [hT, filter_filter, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [X]; split_ifs <;> simp
  have key : ∀ j, |(#{u ∈ T | W j u} : ℝ) - q * #{u ∈ A | W j u}| < δ / 10 * N := fun j => by
    have := w2 j
    rw [hX, mean, not_le] at this
    exact this
  have hall : ∀ S : Finset V, ({u ∈ S | W none u} : Finset V) = S := fun S =>
    filter_true_of_mem fun u _ v h => by simp at h
  have hsome : ∀ (S : Finset V) v, ({u ∈ S | W (some v) u} : Finset V) = {u ∈ S | G.Adj v u} :=
    fun S v => filter_congr fun u _ => by simp [W]
  have k0 := key none
  rw [hall, hall, qA, abs_lt] at k0
  refine ⟨T, hTA, by linarith [k0.1], by linarith [k0.2], fun v => ?_⟩
  have k1 := key (some v)
  rw [hsome, hsome, abs_lt] at k1
  have k2 := mul_le_mul_of_nonneg_left (hG v) q0
  have k3 : (1 / 2 + 2 * δ / 3) * (#T : ℝ) ≤ (1 / 2 + 2 * δ / 3) * ((1 + δ / 10) * N) :=
    mul_le_mul_of_nonneg_left (by linarith [k0.2]) (by positivity)
  have k4 : q * ((1 / 2 + δ) * (#A : ℝ)) = (1 / 2 + δ) * N := by rw [← qA]; ring
  rw [k4] at k2
  have k5 : (1 / 2 + 2 * δ / 3) * ((1 + δ / 10) * N) ≤ (1 / 2 + δ - δ / 10) * N := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    nlinarith
  linarith [k1.1]

theorem elige (δ Λ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A : Finset V),
      2 ≤ Fintype.card V →
      C * ((Fintype.card V : ℝ) * Real.log (Fintype.card V)) ^ (5 / 6 : ℝ) ≤ (#A : ℝ) →
      (∀ v, (1 / 2 + δ) * (#A : ℝ) ≤ (#{a ∈ A | G.Adj v a} : ℝ)) →
      ∃ T ⊆ A, (8 : ℝ) * #T ≤ δ * #A ∧ Grande Λ (Fintype.card V) #T ∧
        ∀ v, (1 / 2 + 2 * δ / 3) * (#T : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ) := by
  have l1 := le_abs_self Λ
  have l0 := abs_nonneg Λ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 * (|Λ| + 1) := ⟨_, rfl⟩
  have c0 : 2 ≤ C₀ := by rw [hC₀]; linarith
  obtain ⟨K, k1, k2, k3, k4⟩ : ∃ K : ℝ, 1 ≤ K ∧ |Λ| ≤ K ∧
      (2 * |Λ| * C₀) ^ 6 * ((65 + 1).factorial : ℝ) ≤ K ∧
      (1200 / δ ^ 2) ^ 6 * ((6 + 1).factorial : ℝ) ≤ K := by
    have a1 : 0 ≤ (2 * |Λ| * C₀) ^ 6 * ((65 + 1).factorial : ℝ) :=
      mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have a2 : 0 ≤ (1200 / δ ^ 2) ^ 6 * ((6 + 1).factorial : ℝ) :=
      mul_nonneg (by positivity) (Nat.cast_nonneg _)
    generalize (2 * |Λ| * C₀) ^ 6 * ((65 + 1).factorial : ℝ) = u at a1 ⊢
    generalize (1200 / δ ^ 2) ^ 6 * ((6 + 1).factorial : ℝ) = w at a2 ⊢
    exact ⟨1 + |Λ| + u + w, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 10 * C₀ / δ + 2 + Real.exp K := ⟨_, rfl⟩
  have eK := Real.exp_pos K
  have c1 : 0 < 10 * C₀ / δ := by positivity
  refine ⟨C, by rw [hC]; positivity, fun V _ G A hn hA hG => ?_⟩
  have n2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hAn : (#A : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (n * L) ^ (5 / 6 : ℝ) := ⟨_, rfl⟩
  rw [← hn'] at n2 hAn
  rw [← hn', ← hL, ← hs] at hA
  have n0 : 0 < n := by linarith
  have L0 : 1 / 2 ≤ L := by
    have := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num) n2
    rw [hL]; linarith
  have nL : 0 < n * L := by positivity
  have s0 : 0 < s := by rw [hs]; positivity
  have s6 : s ^ 6 = (n * L) ^ 5 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul nL.le, ← Real.rpow_natCast]; norm_num
  have eL : Real.exp L = n := by rw [hL, Real.exp_log n0]
  have hCn : Real.exp K ≤ n := by
    have a1 : (C * s) ^ 6 ≤ n ^ 6 := pow_le_pow_left₀ (by rw [hC]; positivity) (hA.trans hAn) 6
    rw [mul_pow, s6, mul_pow] at a1
    have a2 : C ^ 6 * L ^ 5 ≤ n := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < n ^ 5)
      calc C ^ 6 * L ^ 5 * n ^ 5 = C ^ 6 * (n ^ 5 * L ^ 5) := by ring
        _ ≤ n ^ 6 := a1
        _ = n * n ^ 5 := by ring
    have a3 : (1 / 2 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) L0 5
    have a4 : 2 ≤ C := by rw [hC]; linarith
    have a5 : (2 : ℝ) ^ 5 ≤ C ^ 5 := pow_le_pow_left₀ (by norm_num) a4 5
    have a6 : 1 ≤ C ^ 5 * L ^ 5 := by
      calc (1 : ℝ) = 2 ^ 5 * (1 / 2) ^ 5 := by norm_num
        _ ≤ C ^ 5 * L ^ 5 := mul_le_mul a5 a3 (by positivity) (by positivity)
    calc Real.exp K ≤ C := by rw [hC]; linarith
      _ ≤ C * (C ^ 5 * L ^ 5) := le_mul_of_one_le_right (by linarith) a6
      _ = C ^ 6 * L ^ 5 := by ring
      _ ≤ n := a2
  have KL : K ≤ L := by
    rw [hL, ← Real.log_exp K]; exact Real.log_le_log eK hCn
  have L1 : 1 ≤ L := k1.trans KL
  have b1 := crece _ L 65 (by linarith) (k3.trans KL)
  have b2 := crece _ L 6 (by linarith) (k4.trans KL)
  rw [eL] at b1 b2
  have b3 : 1200 / δ ^ 2 * L ≤ s := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) s0.le ?_
    rw [mul_pow, s6]
    refine b2.trans ?_
    calc n = n * 1 := (mul_one n).symm
      _ ≤ (n * L) * (n * L) ^ 4 := by
        have a1 : 1 ≤ n * L := by nlinarith
        exact mul_le_mul (le_mul_of_one_le_right n0.le L1) (one_le_pow₀ a1) zero_le_one nL.le
      _ = (n * L) ^ 5 := by ring
  have b4 : 2 * |Λ| * C₀ * L ^ 10 * s ≤ n := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) n0.le ?_
    calc (2 * |Λ| * C₀ * L ^ 10 * s) ^ 6 = (2 * |Λ| * C₀) ^ 6 * L ^ 60 * s ^ 6 := by ring
      _ = (2 * |Λ| * C₀) ^ 6 * L ^ 65 * n ^ 5 := by rw [s6]; ring
      _ ≤ n * n ^ 5 := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = n ^ 6 := by ring
  have b5 : 10 * (C₀ * s) ≤ δ * #A := by
    have a1 : 10 * C₀ / δ * s ≤ #A := (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) s0.le).trans hA
    calc 10 * (C₀ * s) = δ * (10 * C₀ / δ * s) := by field_simp
      _ ≤ δ * #A := mul_le_mul_of_nonneg_left a1 h0.le
  have N0 : 0 < C₀ * s := by positivity
  obtain ⟨T, t1, t2, t3, t4⟩ := muestra G A δ (C₀ * s) h0 h1 hn N0
    (by have : δ * #A ≤ 1 * #A := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith) (by
      rw [← hn', ← hL]
      have a1 : 1200 * L ≤ δ ^ 2 * s := by
        calc 1200 * L = δ ^ 2 * (1200 / δ ^ 2 * L) := by field_simp
          _ ≤ δ ^ 2 * s := mul_le_mul_of_nonneg_left b3 (by positivity)
      have a2 : δ ^ 2 * s ≤ δ ^ 2 * (C₀ * s) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left s0.le (by linarith)) (by positivity)
      linarith) hG
  have t5 : (#T : ℝ) ≤ 2 * (C₀ * s) :=
    t3.trans (mul_le_mul_of_nonneg_right (by linarith) N0.le)
  have t6 : (|Λ| + 1) * s ≤ #T := by
    refine le_trans ?_ t2
    have a1 : (1 / 2 : ℝ) * (C₀ * s) ≤ (1 - δ / 10) * (C₀ * s) :=
      mul_le_mul_of_nonneg_right (by linarith) N0.le
    have a2 : (|Λ| + 1) * s = 1 / 2 * (C₀ * s) := by rw [hC₀]; ring
    linarith
  refine ⟨T, t1, ?_, ⟨?_, ?_, ?_⟩, t4⟩
  · have : (1 + δ / 10) * (C₀ * s) ≤ 5 / 4 * (C₀ * s) :=
      mul_le_mul_of_nonneg_right (by linarith) N0.le
    linarith
  · rw [← hn', ← hL]; linarith
  · rw [← hn', ← hL]
    calc Λ * L ^ 10 * #T ≤ |Λ| * L ^ 10 * (2 * (C₀ * s)) := by gcongr
      _ = 2 * |Λ| * C₀ * L ^ 10 * s := by ring
      _ ≤ n := b4
  · rw [← hn', ← hL, ← s6]
    have a1 : |Λ| + 1 ≤ (|Λ| + 1) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    calc Λ * s ^ 6 ≤ (|Λ| + 1) ^ 6 * s ^ 6 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((|Λ| + 1) * s) ^ 6 := by ring
      _ ≤ (#T : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) t6 6

end Elige

section Pegado
variable {V : Type} [Fintype V]

theorem grado (G : SimpleGraph V) (v : V) : G.degree v = ∑ u, if G.Adj v u then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_filter]; congr 1; ext; simp

theorem tamano (Λ : ℝ) (n N : ℕ) (h1 : 1 ≤ Λ) (h : Grande Λ n N) : Λ ≤ N := by
  obtain ⟨a1, -, a3⟩ := h
  have n0 : 1 < n := by
    by_contra h2
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast not_lt.1 h2)
    linarith
  have n0' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a4 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos n0').trans (by linarith)
  have a5 : Λ ≤ n * Real.log n := by nlinarith
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (Nat.cast_nonneg _) (le_trans ?_ a3)
  calc Λ ^ 6 = Λ * Λ ^ 5 := by ring
    _ ≤ Λ * ((n : ℝ) * Real.log n) ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) a5 5) (by linarith)

theorem baja (Λ Λ' : ℝ) (n N : ℕ) (h1 : 1 ≤ Λ) (h2 : Λ' ≤ Λ) (h : Grande Λ n N) :
    Grande Λ' n N := by
  obtain ⟨a1, a2, a3⟩ := h
  have a4 : 0 ≤ Real.log n := by linarith
  exact ⟨h2.trans a1, le_trans (by gcongr) a2, le_trans (by gcongr) a3⟩

theorem junta (G : SimpleGraph V) (T : Finset V) (Q m : ℕ) (y y' : V) (hy : y ∉ T)
    (hy' : y' ∉ T) (A B W : Fin Q → List V)
    (hAB : ∀ i, (A i ++ B i).Nodup ∧ (∀ v ∈ A i ++ B i, v ∉ T) ∧ 2 ≤ (A i).length ∧
      2 ≤ (B i).length ∧ (A i).getLast? = some y ∧ (B i).getLast? = some y') (U U' : Finset V)
    (hT : T.Nonempty) (hW : ∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i ↔ v ∈ T)
    (hW1 : ∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0)
    (hW2 : ∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0)
    {ι : Type} [Fintype ι] (L : ι → List V) (hL : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length)
    (hm : Q + Fintype.card ι = m)
    (hsum : ∀ u v, ∑ i, (ed s(u, v) (A i) + ed s(u, v) (B i)) +
      ((if u = y ∧ v ∈ U then 1 else 0) + (if v = y ∧ u ∈ U then 1 else 0) +
        (if u = y' ∧ v ∈ U' then 1 else 0) + if v = y' ∧ u ∈ U' then 1 else 0) +
      (∑ i, ed s(u, v) (W i) + ∑ i, ed s(u, v) (L i)) = if G.Adj u v then 1 else 0) :
    Splits G m := by
  let e : Fin m ≃ Fin Q ⊕ ι := Fintype.equivOfCardEq (by simp [hm])
  have hne : ∀ i, W i ≠ [] := fun i h => by
    obtain ⟨t, ht⟩ := hT
    have := ((hW i).2 t).2 ht
    simp [h] at this
  have hh : ∀ i, (W i).head? = some ((W i).head (hne i)) := fun i => List.head?_eq_some_head _
  have hl : ∀ i, (W i).getLast? = some ((W i).getLast (hne i)) := fun i =>
    List.getLast?_eq_some_getLast _
  have hed : ∀ i u v, ed s(u, v) (A i ++ (W i ++ (B i).reverse)) =
      ed s(u, v) (A i) + ed s(u, v) (B i) + ed s(u, v) (W i) +
        ((if u = y ∧ (W i).head? = some v then 1 else 0) +
          (if v = y ∧ (W i).head? = some u then 1 else 0) +
        (if u = y' ∧ (W i).getLast? = some v then 1 else 0) +
          if v = y' ∧ (W i).getLast? = some u then 1 else 0) := fun i u v => by
    obtain ⟨-, -, -, -, b5, b6⟩ := hAB i
    rw [ed_join b5 (y := (W i).head (hne i)) (by rw [List.head?_append, hh i]; rfl),
      ed_join (hl i) (y := y') (by simpa using b6), ed_reverse, hh i, hl i]
    have hhT := ((hW i).2 _).1 (List.head_mem (hne i))
    have hlT := ((hW i).2 _).1 (List.getLast_mem (hne i))
    generalize (W i).head (hne i) = w at hhT
    generalize (W i).getLast (hne i) = w' at hlT
    have e1 : (if s(y, w) = s(u, v) then 1 else 0) =
        (if u = y ∧ some w = some v then 1 else 0) + if v = y ∧ some w = some u then 1 else 0 := by
      by_cases c1 : u = y ∧ w = v
      · obtain ⟨rfl, rfl⟩ := c1
        have : w ≠ u := by rintro rfl; exact hy hhT
        simp [this]
      · by_cases c2 : v = y ∧ w = u
        · obtain ⟨rfl, rfl⟩ := c2
          have : w ≠ v := by rintro rfl; exact hy hhT
          simp [this, Sym2.eq_swap]
        · have : ¬ s(y, w) = s(u, v) := fun h => by
            rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact c1 ⟨h1.symm, h2⟩
            · exact c2 ⟨h1.symm, h2⟩
          simp only [Option.some.injEq, c1, c2, this, ite_false]
    have e2 : (if s(w', y') = s(u, v) then 1 else 0) =
        (if u = y' ∧ some w' = some v then 1 else 0) +
          if v = y' ∧ some w' = some u then 1 else 0 := by
      by_cases c1 : u = y' ∧ w' = v
      · obtain ⟨rfl, rfl⟩ := c1
        have : w' ≠ u := by rintro rfl; exact hy' hlT
        simp [this, Sym2.eq_swap]
      · by_cases c2 : v = y' ∧ w' = u
        · obtain ⟨rfl, rfl⟩ := c2
          have : w' ≠ v := by rintro rfl; exact hy' hlT
          simp [this]
        · have : ¬ s(w', y') = s(u, v) := fun h => by
            rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact c2 ⟨h2.symm, h1⟩
            · exact c1 ⟨h2.symm, h1⟩
          simp only [Option.some.injEq, c1, c2, this, ite_false]
    rw [e1, e2]; ring
  have hs : ∀ (z : V) (p : Prop) (f : Fin Q → Option V) (X : Finset V),
      (∑ i, (if f i = some z then 1 else 0) = if z ∈ X then 1 else 0) →
      ∑ i, (if p ∧ f i = some z then 1 else 0) = if p ∧ z ∈ X then 1 else 0 := fun z p f X h => by
    by_cases hp : p
    · simpa only [hp, true_and] using h
    · simp [hp]
  refine splits_of_lists G (fun i => Sum.elim (fun i => A i ++ (W i ++ (B i).reverse)) L (e i))
    (fun i => ?_) fun u v => ?_
  · rcases e i with i | i
    · obtain ⟨b1, b2, b3, b4, -, -⟩ := hAB i
      obtain ⟨d1, d2, d3⟩ := List.nodup_append.1 b1
      refine ⟨?_, by simp only [Sum.elim_inl, List.length_append]; omega⟩
      simp only [Sum.elim_inl]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨d1, ⟨(hW i).1, List.nodup_reverse.2 d2, fun a ha b hb hab => ?_⟩,
        fun a ha b hb hab => ?_⟩
      · subst hab
        exact b2 a (List.mem_append.2 (.inr (List.mem_reverse.1 hb))) (((hW i).2 a).1 ha)
      · subst hab
        rcases List.mem_append.1 hb with hb | hb
        · exact b2 a (List.mem_append.2 (.inl ha)) (((hW i).2 a).1 hb)
        · exact d3 a ha a (List.mem_reverse.1 hb) rfl
    · exact hL i
  · rw [e.sum_comp fun j => ed s(u, v) (Sum.elim (fun i => A i ++ (W i ++ (B i).reverse)) L j),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hed]
    rw [← hsum u v]
    simp only [sum_add_distrib]
    rw [hs v (u = y) _ U (hW1 v), hs u (v = y) _ U (hW1 u), hs v (u = y') _ U' (hW2 v),
      hs u (v = y') _ U' (hW2 u)]
    ring

end Pegado

theorem pegado (hKO : KuhnOsthus) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    ∃ Λ : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T A : Finset V) (a k : V → ℕ),
      (∀ v, a v ≤ 3) → ∑ v, a v = 2 * (Fintype.card V / 2) →
      (∀ v, G.degree v + a v + 2 * k v = 2 * (Fintype.card V / 2)) →
      (∀ v, (1 / 2 + δ) * (#A : ℝ) ≤ (#{u ∈ A | G.Adj v u} : ℝ)) →
      (8 : ℝ) * #T ≤ δ * #A →
      (∀ v, (1 / 2 + 2 * δ / 3) * (#T : ℝ) ≤ (#{t ∈ T | G.Adj v t} : ℝ)) →
      Grande Λ (Fintype.card V) #T → Splits G (Fintype.card V / 2) := by
  obtain ⟨κ, hκ, N₀, hcola⟩ := cola hKO δ h0 h1
  obtain ⟨Λ₁, hmedio⟩ := medio δ κ h0 h1 hκ
  have p1 : 0 < 2000 / δ := by positivity
  obtain ⟨Λ, g1, g2, g3, g4⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ Λ₁ ≤ Λ ∧ (N₀ : ℝ) ≤ Λ ∧ 2000 / δ ≤ Λ :=
    ⟨1 + |Λ₁| + N₀ + 2000 / δ, by have := abs_nonneg Λ₁; have := Nat.cast_nonneg (α := ℝ) N₀; linarith,
      by have := le_abs_self Λ₁; have := Nat.cast_nonneg (α := ℝ) N₀; linarith,
      by have := abs_nonneg Λ₁; linarith,
      by have := abs_nonneg Λ₁; have := Nat.cast_nonneg (α := ℝ) N₀; linarith⟩
  refine ⟨Λ, fun V _ G T A a k ha hs hd hA hTA hT hG => ?_⟩
  have hN := tamano Λ _ _ g1 hG
  obtain ⟨M, q, Q, q1, q2, q3, hm⟩ := hmedio _ _ (baja Λ Λ₁ _ _ g1 g2 hG)
  have r0 : (0 : ℝ) < #T := by linarith
  have r1 : 2000 ≤ δ * #T := by
    have := mul_le_mul_of_nonneg_left (g4.trans hN) h0.le
    rwa [mul_div_cancel₀ _ h0.ne'] at this
  have r2 : δ * #T ≤ 1 / 10 * #T := mul_le_mul_of_nonneg_right h1 r0.le
  have hQ : 100 ≤ Q := by
    have : (100 : ℝ) ≤ Q := by linarith
    exact_mod_cast this
  have hQT : 50 * Q ≤ #T := by
    have : (50 * Q : ℝ) ≤ #T := by linarith
    exact_mod_cast this
  obtain ⟨y, y', A₁, B₁, hyy, hy, hy', hAB, hhead, hedge, hcov⟩ :=
    tramo G T A a k Q δ h0 h1 ha hs hd hA hTA hQ hQT
  have half : ∀ v, #T ≤ 2 * #{t ∈ T | G.Adj v t} := fun v => by
    have h2 := hT v
    have h3 : (#T : ℝ) ≤ 2 * #{t ∈ T | G.Adj v t} := by nlinarith
    exact_mod_cast h3
  obtain ⟨U, u1, u2⟩ := exists_subset_card_eq (s := {t ∈ T | G.Adj y t}) (n := Q)
    (by have := half y; omega)
  obtain ⟨U', u1', u2'⟩ := exists_subset_card_eq (s := {t ∈ T | G.Adj y' t} \ U) (n := Q) (by
    have := half y'
    have := le_card_sdiff U {t ∈ T | G.Adj y' t}
    omega)
  have hUT : U ⊆ T := u1.trans (filter_subset _ _)
  have hUT' : U' ⊆ T := (u1'.trans sdiff_subset).trans (filter_subset _ _)
  have hUG : ∀ t ∈ U, G.Adj y t := fun t ht => (mem_filter.1 (u1 ht)).2
  have hUG' : ∀ t ∈ U', G.Adj y' t := fun t ht => (mem_filter.1 (mem_sdiff.1 (u1' ht)).1).2
  have hUU : Disjoint U U' := by
    rw [Finset.disjoint_left]; exact fun t h2 h3 => (mem_sdiff.1 (u1' h3)).2 h2
  obtain ⟨S, hS⟩ : ∃ S : V → V → ℕ, ∀ u v, S u v =
      ∑ i, (ed s(u, v) (A₁ i) + ed s(u, v) (B₁ i)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd'⟩ : ∃ d : V → V → ℕ, ∀ u v, d u v = (if u = y ∧ v ∈ U then 1 else 0) +
      (if v = y ∧ u ∈ U then 1 else 0) + (if u = y' ∧ v ∈ U' then 1 else 0) +
      if v = y' ∧ u ∈ U' then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have Ssymm : ∀ u v, S u v = S v u := fun u v => by simp only [hS, Sym2.eq_swap (a := u)]
  have dsymm : ∀ u v, d u v = d v u := fun u v => by simp only [hd']; ring
  have ST : ∀ u v, S u v ≠ 0 → u ∉ T := fun u v h => by
    rw [hS] at h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    refine (hAB i).2.1 u (List.mem_append.2 ?_)
    by_cases h2 : ed s(u, v) (A₁ i) = 0
    · exact .inr (ed_ne_zero (by omega : ed s(u, v) (B₁ i) ≠ 0)).1
    · exact .inl (ed_ne_zero h2).1
  have dT : ∀ u v, d u v ≠ 0 → u ∈ T ∨ v ∈ T := fun u v h => by
    by_contra! h2
    have a1 : v ∉ U := fun h => h2.2 (hUT h)
    have a2 : u ∉ U := fun h => h2.1 (hUT h)
    have a3 : v ∉ U' := fun h => h2.2 (hUT' h)
    have a4 : u ∉ U' := fun h => h2.1 (hUT' h)
    exact h (by simp [hd', a1, a2, a3, a4])
  have dle : ∀ u v, d u v ≤ if G.Adj u v then 1 else 0 := fun u v => by
    rw [hd']
    have b1 : u = y ∧ v ∈ U → G.Adj u v := by rintro ⟨rfl, h⟩; exact hUG v h
    have b2 : v = y ∧ u ∈ U → G.Adj u v := by rintro ⟨rfl, h⟩; exact (hUG u h).symm
    have b3 : u = y' ∧ v ∈ U' → G.Adj u v := by rintro ⟨rfl, h⟩; exact hUG' v h
    have b4 : v = y' ∧ u ∈ U' → G.Adj u v := by rintro ⟨rfl, h⟩; exact (hUG' u h).symm
    have n12 : u = y ∧ v ∈ U → ¬ (v = y ∧ u ∈ U) := by rintro ⟨rfl, h⟩ ⟨-, h2⟩; exact hy (hUT h2)
    have n13 : u = y ∧ v ∈ U → ¬ (u = y' ∧ v ∈ U') := by rintro ⟨rfl, h⟩ ⟨h2, -⟩; exact hyy h2
    have n14 : u = y ∧ v ∈ U → ¬ (v = y' ∧ u ∈ U') := by rintro ⟨rfl, h⟩ ⟨-, h2⟩; exact hy (hUT' h2)
    have n23 : v = y ∧ u ∈ U → ¬ (u = y' ∧ v ∈ U') := by rintro ⟨rfl, h⟩ ⟨-, h2⟩; exact hy (hUT' h2)
    have n24 : v = y ∧ u ∈ U → ¬ (v = y' ∧ u ∈ U') := by rintro ⟨rfl, h⟩ ⟨h2, -⟩; exact hyy h2
    have n34 : u = y' ∧ v ∈ U' → ¬ (v = y' ∧ u ∈ U') := by
      rintro ⟨rfl, h⟩ ⟨-, h2⟩; exact hy' (hUT' h2)
    by_cases c1 : u = y ∧ v ∈ U
    · rw [ite_eq_left c1, ite_eq_right (n12 c1), ite_eq_right (n13 c1), ite_eq_right (n14 c1),
        ite_eq_left (b1 c1)]
    by_cases c2 : v = y ∧ u ∈ U
    · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (n23 c2), ite_eq_right (n24 c2),
        ite_eq_left (b2 c2)]
    by_cases c3 : u = y' ∧ v ∈ U'
    · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, ite_eq_right (n34 c3),
        ite_eq_left (b3 c3)]
    by_cases c4 : v = y' ∧ u ∈ U'
    · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4, ite_eq_left (b4 c4)]
    · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]; exact Nat.zero_le _
  have Sle : ∀ u v, S u v ≤ if G.Adj u v then 1 else 0 := fun u v => by rw [hS]; exact hedge u v
  have Sd : ∀ u v, S u v ≠ 0 → d u v = 0 := fun u v h => by
    by_contra h2
    rcases dT u v h2 with h3 | h3
    · exact ST u v h h3
    · exact ST v u (Ssymm u v ▸ h) h3
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph V, ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ S u v + d u v = 0 :=
    ⟨⟨fun u v => G.Adj u v ∧ S u v + d u v = 0,
      ⟨fun u v h => ⟨h.1.symm, by rw [Ssymm, dsymm]; exact h.2⟩⟩, ⟨fun v h => G.irrefl h.1⟩⟩,
      fun _ _ => Iff.rfl⟩
  have tres : ∀ u v, S u v + d u v + (if G'.Adj u v then 1 else 0) = if G.Adj u v then 1 else 0 :=
    fun u v => by
      have e1 := Sle u v
      have e2 := dle u v
      have e3 := Sd u v
      by_cases h2 : G.Adj u v
      · rw [ite_eq_left h2] at e1 e2 ⊢
        by_cases h3 : S u v + d u v = 0
        · rw [ite_eq_left ((hG' u v).2 ⟨h2, h3⟩), h3]
        · rw [ite_eq_right fun h => h3 ((hG' u v).1 h).2]
          by_cases h4 : S u v = 0
          · omega
          · have := e3 h4; omega
      · rw [ite_eq_right h2] at e1 e2 ⊢
        rw [ite_eq_right fun h => h2 ((hG' u v).1 h).1]; omega
  obtain ⟨c, hc⟩ : ∃ c : V → ℕ, ∀ v, c v = ∑ i, (A₁ i ++ B₁ i).count v := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : V → ℕ, ∀ v, e v = ∑ i, ((if (A₁ i).head? = some v then 1 else 0) +
      if (B₁ i).head? = some v then 1 else 0) := ⟨_, fun _ => rfl⟩
  have ele : ∀ v, e v ≤ a v := fun v => by rw [he]; exact hhead v
  have cQ : ∀ v, c v ≤ Q := fun v => by
    rw [hc]
    refine (sum_le_sum fun i _ => List.nodup_iff_count_le_one.1 (hAB i).1 v).trans ?_
    simp
  have cT : ∀ v ∈ T, c v = 0 := fun v hv => by
    rw [hc]
    exact sum_eq_zero fun i _ => List.count_eq_zero.2 fun h => (hAB i).2.1 v h hv
  have cc : ∀ v ∉ T, k v < Q → c v = Q := fun v hv hk => by
    rw [hc, sum_congr rfl fun i _ => List.count_eq_one_of_mem (hAB i).1 (hcov v hv hk i)]
    simp
  have eT : ∀ v ∈ T, e v = 0 := fun v hv => by
    rw [he]
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right fun h => (hAB i).2.1 v (List.mem_append.2 (.inl (List.mem_of_head? h))) hv,
      ite_eq_right fun h => (hAB i).2.1 v (List.mem_append.2 (.inr (List.mem_of_head? h))) hv,
      add_zero]
  have esum : ∑ v, e v = 2 * Q := by
    simp only [he]
    rw [sum_comm, sum_congr rfl fun i _ => (?_ : _ = 2)]
    · simp [mul_comm]
    · obtain ⟨-, -, b3, b4, -, -⟩ := hAB i
      rw [sum_add_distrib]
      rcases hAi : A₁ i with _ | ⟨x, l⟩
      · simp [hAi] at b3
      rcases hBi : B₁ i with _ | ⟨x', l'⟩
      · simp [hBi] at b4
      simp
  have Ssum : ∀ v, ∑ u, S v u + e v + (if v = y then Q else 0) + (if v = y' then Q else 0) =
      2 * c v := fun v => by
    simp only [hS, he, hc]
    rw [sum_comm, mul_sum]
    have h2 : ∀ (w : V), (if v = w then Q else 0) = ∑ _i : Fin Q, if v = w then 1 else 0 :=
      fun w => by split_ifs <;> simp
    rw [h2, h2, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨b1, -, -, -, b5, b6⟩ := hAB i
    obtain ⟨d1, d2, -⟩ := List.nodup_append.1 b1
    have h3 := deg_list v d1
    have h4 := deg_list v d2
    simp only [en, b5, b6, Option.some.injEq, eq_comm (a := y), eq_comm (a := y')] at h3 h4
    rw [sum_add_distrib, List.count_append]
    omega
  have dsum : ∀ v, ∑ u, d v u = (if v = y then Q else 0) + (if v ∈ U then 1 else 0) +
      (if v = y' then Q else 0) + if v ∈ U' then 1 else 0 := fun v => by
    simp only [hd', sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        · by_cases h : v = y <;> simp [h, u2]
        · by_cases h : v ∈ U <;> simp [h]
      · by_cases h : v = y' <;> simp [h, u2']
    · by_cases h : v ∈ U' <;> simp [h]
  have degG : ∀ v, G'.degree v + 2 * c v + (if v ∈ U then 1 else 0) + (if v ∈ U' then 1 else 0) =
      G.degree v + e v := fun v => by
    have h2 := sum_congr (rfl : (univ : Finset V) = univ) fun u _ => tres v u
    rw [sum_add_distrib, sum_add_distrib, ← grado, ← grado, dsum] at h2
    have h3 := Ssum v
    omega
  obtain ⟨k', kT, kS⟩ : ∃ k' : V → ℕ, (∀ v ∈ T, k' v = k v) ∧ ∀ v ∉ T, k' v + Q = k v + c v := by
    refine ⟨fun v => if v ∈ T then k v else k v - (Q - c v), fun v hv => by simp [hv],
      fun v hv => ?_⟩
    have h2 := cQ v
    have h3 := cc v hv
    simp only [hv, ite_false]
    by_cases h4 : k v < Q
    · have := h3 h4; omega
    · omega
  have UUle : ∀ v, (if v ∈ U then 1 else 0) + (if v ∈ U' then 1 else 0) =
      if v ∈ U ∨ v ∈ U' then 1 else 0 := fun v => by
    by_cases h2 : v ∈ U
    · have h3 := Finset.disjoint_left.1 hUU h2; simp [h2, h3]
    · simp [h2]
  have hmin : ∀ v, (1 / 2 + δ / 2) * (#T : ℝ) ≤ (#{t ∈ T | G'.Adj v t} : ℝ) := fun v => by
    have h2 : ({t ∈ T | G.Adj v t} : Finset V) ⊆ ({t ∈ T | G'.Adj v t} : Finset V) ∪ (U ∪ U') := by
      intro t ht
      obtain ⟨h3, h4⟩ := mem_filter.1 ht
      by_cases h5 : G'.Adj v t
      · exact mem_union_left _ (mem_filter.2 ⟨h3, h5⟩)
      · refine mem_union_right _ ?_
        by_contra h6
        rw [mem_union, not_or] at h6
        refine h5 ((hG' v t).2 ⟨h4, ?_⟩)
        have h7 : S v t = 0 := by
          by_contra h7; exact ST t v (Ssymm v t ▸ h7) h3
        have h8 : t ≠ y := by rintro rfl; exact hy h3
        have h9 : t ≠ y' := by rintro rfl; exact hy' h3
        rw [h7, hd']; simp [h6, h8, h9]
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [u2, u2'] at h3
    have h4 : (#{t ∈ T | G.Adj v t} : ℝ) ≤ #{t ∈ T | G'.Adj v t} + (Q + Q) := by exact_mod_cast h3
    have h5 := hT v
    nlinarith
  obtain ⟨h, hh1, hh2⟩ := hm V G' T (fun v => a v - e v) k' rfl rfl
    (fun v => (Nat.sub_le _ _).trans (ha v))
    (by
      have h2 : ∑ v, (a v - e v) + ∑ v, e v = ∑ v, a v := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => Nat.sub_add_cancel (ele v)
      rw [esum, hs] at h2; omega)
    (fun v hv => by
      have h2 := degG v
      have h3 := kS v hv
      have h4 := hd v
      have h5 := ele v
      rw [ite_eq_right fun h => hv (hUT h), ite_eq_right fun h => hv (hUT' h)] at h2
      omega)
    (fun t ht => by
      have h2 := degG t
      have h3 := kT t ht
      have h4 := hd t
      have h5 := ha t
      have h6 := UUle t
      rw [cT t ht, eT t ht, add_assoc, h6] at h2
      obtain ⟨r, hr⟩ : ∃ r, r = (if t ∈ U ∨ t ∈ U' then 1 else 0) + a t := ⟨_, rfl⟩
      have h7 : r ≤ 4 := by rw [hr]; split_ifs <;> omega
      have h8 : G'.degree t + 2 * k' t + r = 2 * (Fintype.card V / 2) := by omega
      have h9 : (G'.degree t : ℝ) + 2 * k' t + r = 2 * (Fintype.card V / 2 : ℕ) := by
        exact_mod_cast h8
      have h10 : (r : ℝ) ≤ 4 := by exact_mod_cast h7
      have h11 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith) hmin
  obtain ⟨H, H1, H2, H3, H4⟩ := hcola V G' T (by exact_mod_cast g3.trans hN)
    (fun t _ => hmin t) h hh1
  obtain ⟨L, L1, L2, L3, L4, L5⟩ := hh2 H H1 H2 H3
  obtain ⟨R, hR⟩ : ∃ R : SimpleGraph V, ∀ u v, R.Adj u v ↔
      (u ∈ T ∧ v ∈ T) ∧ G'.Adj u v ∧ ∑ i, ed s(u, v) (L i) = 0 :=
    ⟨⟨fun u v => (u ∈ T ∧ v ∈ T) ∧ G'.Adj u v ∧ ∑ i, ed s(u, v) (L i) = 0,
      ⟨fun u v h => ⟨h.1.symm, h.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2⟩⟩,
      ⟨fun v h => G'.irrefl h.2.1⟩⟩, fun _ _ => Iff.rfl⟩
  have dos : ∀ u v, (if R.Adj u v then 1 else 0) + ∑ i, ed s(u, v) (L i) =
      if G'.Adj u v then 1 else 0 := fun u v => by
    by_cases h2 : u ∈ T
    · by_cases h3 : v ∈ T
      · have h4 := L5 u v
        by_cases h5 : G'.Adj u v
        · rw [ite_eq_left h5]
          by_cases h6 : ∑ i, ed s(u, v) (L i) = 0
          · rw [ite_eq_left ((hR u v).2 ⟨⟨h2, h3⟩, h5, h6⟩), h6]
          · rw [ite_eq_right fun h => h6 ((hR u v).1 h).2.2]
            have : (if G'.Adj u v ∧ ¬ H.Adj u v then 1 else 0) ≤ 1 := by split_ifs <;> simp
            omega
        · rw [ite_eq_right fun h => h5 h.1] at h4
          rw [ite_eq_right h5, ite_eq_right fun h => h5 ((hR u v).1 h).2.1]; omega
      · rw [ite_eq_right fun h => h3 ((hR u v).1 h).1.2, zero_add, Sym2.eq_swap, L4 v u h3]
        simp only [G'.adj_comm]
    · rw [ite_eq_right fun h => h2 ((hR u v).1 h).1.1, zero_add, L4 u v h2]
  obtain ⟨W, W1, W2, W3, W4⟩ := H4 Q U U' R q2 (by linarith) hUT hUT' hUU u2 u2'
    (fun u v h => (hR u v).2 ⟨H2 u v h, H1 h, by
      have := L5 u v
      rw [ite_eq_right fun h' => h'.2 h] at this; omega⟩)
    (fun u v h => ((hR u v).1 h).2.1) (fun u v h => ((hR u v).1 h).1) fun t ht => by
      have h2 := sum_congr (rfl : (univ : Finset V) = univ) fun u _ => dos t u
      rw [sum_add_distrib, ← grado, ← grado, sum_comm] at h2
      have h3 := sum_congr (rfl : (univ : Finset (Fin M × Fin q)) = univ) fun i _ =>
        deg_list t (L1 i).1
      rw [sum_add_distrib, L3, ← mul_sum] at h3
      have h4 := L2 t
      have h5 := degG t
      have h6 := UUle t
      have h7 := kT t ht
      have h8 := hd t
      rw [cT t ht, eT t ht, add_assoc, h6] at h5
      rw [eT t ht] at h3
      omega
  refine junta G T Q _ y y' hy hy' A₁ B₁ W hAB U U'
    (card_pos.1 (by omega)) W1 W2 W3 L L1 (by simpa using q1) fun u v => ?_
  rw [← hS, ← hd', W4, dos, tres]

end

theorem half_of_small_set (hKO : KuhnOsthus) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A : Finset V),
      2 ≤ Fintype.card V →
      C * ((Fintype.card V : ℝ) * Real.log (Fintype.card V)) ^ (5 / 6 : ℝ) ≤ (#A : ℝ) →
      (∀ v, (1 / 2 + δ) * (#A : ℝ) ≤ (#{a ∈ A | G.Adj v a} : ℝ)) →
        (p G ≤ Fintype.card V / 2 ↔
          #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1)) := by
  intro δ hδ
  obtain ⟨d, hd⟩ : ∃ d, d = min δ (1 / 10) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : d ≤ 1 / 10 := hd ▸ min_le_right _ _
  have d2 : d ≤ δ := hd ▸ min_le_left _ _
  obtain ⟨Λ, hΛ⟩ := pegado hKO d d0 d1
  obtain ⟨C, C0, hC⟩ := elige d Λ d0 d1
  refine ⟨C, C0, fun V _ G A h2 hA hG => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨j, h3, h4⟩ := (p_le G _).1 h
    exact (splits_card G h4).trans (Nat.mul_le_mul_right _ h3)
  · rcases ends G h with h3 | ⟨a, h3, h4⟩
    · exact h3
    have hG' : ∀ v, (1 / 2 + d) * (#A : ℝ) ≤ (#{a ∈ A | G.Adj v a} : ℝ) := fun v =>
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (hG v)
    obtain ⟨T, -, t1, t2, t3⟩ := hC V G A h2 hA hG'
    refine (p_le G _).2 ⟨_, le_rfl, hΛ V G T A a
      (fun v => (2 * (Fintype.card V / 2) - G.degree v - a v) / 2) (fun v => (h3 v).1) h4
      (fun v => ?_) hG' t1 t3 t2⟩
    have := h3 v
    omega

end Erdos583.SmallDenseSet
