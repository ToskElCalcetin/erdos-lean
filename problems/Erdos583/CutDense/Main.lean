import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open Finset SimpleGraph
open scoped Classical

namespace Erdos583.CutDense

section

def Splits {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (w : ∀ i, G.Walk (a i) (b i)),
    (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ ∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges

noncomputable def p {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Splits G k}

def KuhnOsthusOriented : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (D : V → V → Prop) (r : ℕ),
    n₀ ≤ Fintype.card V → (∀ u v, D u v → ¬ D v u) →
    (∀ v, #{u : V | D v u} = r ∧ #{u : V | D u v} = r) →
    (3 / 8 + ε) * Fintype.card V ≤ (r : ℝ) →
      ∃ σ : Fin r → Equiv.Perm V, (∀ i, (σ i).IsCycle ∧ (σ i).support = univ) ∧
        (∀ i u, D u (σ i u)) ∧ ∀ u v, D u v → ∃! i, σ i u = v

end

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

end

section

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

end

section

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

noncomputable def ch (σ : S ⊕ A → (S ⊕ Bool) ⊕ D) : ℕ → (S ⊕ Bool) ⊕ D → List S × Option Bool
  | _, .inr _ => ([], none)
  | _, .inl (.inr b) => ([], some b)
  | 0, .inl (.inl _) => ([], none)
  | n + 1, .inl (.inl s) => if σ (.inl s) = .inl (.inl s) then ([], none) else
      (s :: (ch σ n (σ (.inl s))).1, (ch σ n (σ (.inl s))).2)

theorem ch_stable (σ : S ⊕ A → (S ⊕ Bool) ⊕ D) (φ : S → ℕ) (K : ℕ) (hK : ∀ s, φ s < K)
    (h : ∀ s s', σ (.inl s) = .inl (.inl s') → s' = s ∨ φ s < φ s') (n : ℕ) (s : S)
    (hn : K ≤ n + φ s) : ch σ n (.inl (.inl s)) = ch σ (n + 1) (.inl (.inl s)) := by
  induction n generalizing s with
  | zero => have := hK s; omega
  | succ n ih =>
    rw [ch, ch]
    split_ifs with h1
    · rfl
    · have : ch σ n (σ (.inl s)) = ch σ (n + 1) (σ (.inl s)) := by
        rcases h2 : σ (.inl s) with (s' | b) | d
        · refine ih s' ?_
          rcases h s s' h2 with rfl | h3
          · exact absurd h2 h1
          · omega
        · simp [ch]
        · simp [ch]
      rw [this]

variable [Fintype S] [Fintype A] [Fintype D]

theorem tele {σ : S ⊕ A → (S ⊕ Bool) ⊕ D} (hσ : σ.Bijective) (G : (S ⊕ Bool) ⊕ D → ℕ) (δ : S → ℕ)
    (h : ∀ s, G (.inl (.inl s)) = G (σ (.inl s)) + δ s) :
    ∑ a, G (σ (.inr a)) = ∑ s, δ s + (∑ b, G (.inl (.inr b)) + ∑ d, G (.inr d)) := by
  have := hσ.sum_comp G
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    sum_congr rfl fun s _ => h s, sum_add_distrib] at this
  omega

theorem chains (σ : S ⊕ A → (S ⊕ Bool) ⊕ D) (hσ : σ.Bijective) (φ : S → ℕ) (K : ℕ)
    (hK : ∀ s, φ s < K) (h : ∀ s s', σ (.inl s) = .inl (.inl s') → s' = s ∨ φ s < φ s')
    (f : S → X) (hf : f.Injective) (w : X) (hw : ∀ s, f s ≠ w) :
    ∃ M : Multiset (List X), M.card + 1 = Fintype.card A ∧
      (∀ x, (∀ s, f s ≠ x) → x ≠ w → tot (List.count x) M = 0) ∧
      (∀ s, tot (List.count (f s)) M ≤ 1) ∧ tot (List.count w) M = 1 ∧
      (∀ s, tot (en (some (f s))) M = ∑ a, (if σ (.inr a) = .inl (.inl s) then 1 else 0) +
        ∑ d, if σ (.inl s) = .inr d then 1 else 0) ∧
      tot (en (some w)) M = ∑ b, ∑ a, (if σ (.inr a) = .inl (.inr b) then 1 else 0) ∧
      ∀ x y, tot (ed s(f x, f y)) M = if x = y then 0 else
        (if σ (.inl x) = .inl (.inl y) then 1 else 0) +
          if σ (.inl y) = .inl (.inl x) then 1 else 0 := by
  obtain ⟨T, t1, t2, t3, t4⟩ : ∃ T : (S ⊕ Bool) ⊕ D → List S × Option Bool,
      (∀ d, T (.inr d) = ([], none)) ∧ (∀ b, T (.inl (.inr b)) = ([], some b)) ∧
      (∀ s, σ (.inl s) = .inl (.inl s) → T (.inl (.inl s)) = ([], none)) ∧
      ∀ s, σ (.inl s) ≠ .inl (.inl s) →
        T (.inl (.inl s)) = (s :: (T (σ (.inl s))).1, (T (σ (.inl s))).2) := by
    refine ⟨ch σ K, fun d => by simp [ch], fun b => by simp [ch], fun s hs => ?_, fun s hs => ?_⟩
    · rw [ch_stable σ φ K hK h K s (by omega), ch, ite_eq_left hs]
    · rw [ch_stable σ φ K hK h K s (by omega), ch, ite_eq_right hs]
  have nil : ∀ s v, σ (.inl s) ≠ .inl (.inl s) → v = σ (.inl s) → (T v).1 = [] →
      ∀ s', v ≠ .inl (.inl s') := by
    rintro s v h1 h2 h3 s' rfl
    by_cases h4 : σ (.inl s') = .inl (.inl s')
    · have := hσ.1 (h4.trans h2); simp at this; subst this; exact h1 h2.symm
    · rw [t4 s' h4] at h3; simp at h3
  have hd : ∀ v s, (T v).1.head? = some s ↔ v = .inl (.inl s) ∧ σ (.inl s) ≠ .inl (.inl s) := by
    rintro ((s' | b) | d) s
    · by_cases h4 : σ (.inl s') = .inl (.inl s')
      · rw [t3 s' h4]; simp; rintro rfl; exact h4
      · rw [t4 s' h4]; simp; rintro rfl; exact h4
    · simp [t2]
    · simp [t1]
  have uniq : ∀ b, ∃ a, ∀ a', (T (σ (.inr a'))).2 = some b ↔ a' = a := fun b => by
    have := tele hσ (fun v => if (T v).2 = some b then 1 else 0) (fun _ => 0) fun s => by
      by_cases h4 : σ (.inl s) = .inl (.inl s)
      · rw [h4, add_zero]
      · simp only [t4 s h4, add_zero]
    simp only [t1, t2, Option.some.injEq] at this
    simp at this
    obtain ⟨a, ha⟩ := card_eq_one.1 this
    exact ⟨a, fun a' => by simpa using Finset.ext_iff.1 ha a'⟩
  choose e he using uniq
  have hne : e false ≠ e true := fun h' => by
    have h1 := (he false _).2 rfl
    have h2 := (he true _).2 rfl
    rw [h', h2] at h1; simp at h1
  let l : A → List X := fun a => (T (σ (.inr a))).1.map f
  let M' : Multiset (List X) := ((univ.erase (e false)).erase (e true)).val.map l
  have hM : ∀ g, tot g (l (e false) ::ₘ l (e true) ::ₘ M') = ∑ a, g (l a) := fun g => by
    rw [tot_cons, tot_cons, ← add_sum_erase univ _ (mem_univ (e false)),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ (e true)⟩)]
    simp [tot, M', Finset.sum]
  have hlw : ∀ a, w ∉ l a := fun a h' => by
    obtain ⟨s, -, h1⟩ := List.mem_map.1 h'; exact hw s h1
  have hsplit : ∀ g : A → ℕ, ∑ a, g a = ∑ a, (if (T (σ (.inr a))).2 = none then g a else 0) +
      (g (e false) + g (e true)) := fun g => by
    have h1 : ∀ b, g (e b) = ∑ a, if (T (σ (.inr a))).2 = some b then g a else 0 := fun b => by
      simp [he]
    rw [h1, h1, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases (T (σ (.inr a))).2 with _ | _ | _ <;> simp
  obtain ⟨M, m0, m1, m2, m3⟩ := join (z := (l (e false)).getLast?) (y := (l (e true)).getLast?)
    (P := l (e false)) (Q := l (e true)) M' w (by simp [en]) (by simp [en])
  simp only [hM] at m1 m2 m3
  refine ⟨M, ?_, fun x hx hxw => ?_, fun s => ?_, ?_, fun s => ?_, ?_, fun x y => ?_⟩
  · have h1 : 1 < #(univ : Finset A) := one_lt_card.2 ⟨_, mem_univ _, _, mem_univ _, hne⟩
    rw [m0, Multiset.card_map, card_val, card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _)]
    rw [card_univ] at h1 ⊢; omega
  · rw [m1, ite_eq_right (Ne.symm hxw), add_zero]
    refine sum_eq_zero fun a _ => List.count_eq_zero.2 fun h' => ?_
    obtain ⟨s, -, h1⟩ := List.mem_map.1 h'; exact hx s h1
  · rw [m1, ite_eq_right (hw s).symm, add_zero]
    simp only [l, List.count_map_of_injective _ f hf]
    rw [tele hσ (fun v => (T v).1.count s)
      (fun s' => if σ (.inl s') ≠ .inl (.inl s') ∧ s' = s then 1 else 0) fun s' => by
        by_cases h4 : σ (.inl s') = .inl (.inl s')
        · simp [h4]
        · simp [t4 s' h4, h4, List.count_cons]]
    simp only [t1, t2, List.count_nil, sum_const_zero, add_zero, ← card_filter]
    refine card_le_one.2 fun a ha b hb => ?_
    simp at ha hb; rw [ha.2, hb.2]
  · rw [m1, sum_eq_zero fun a _ => List.count_eq_zero.2 (hlw a)]; simp
  · have h1 := m2 (f s)
    rw [ite_eq_right (hw s).symm, add_zero] at h1
    simp only [en, sum_add_distrib] at h1
    rw [hsplit fun a => if (l a).getLast? = some (f s) then 1 else 0] at h1
    have h2 : ∑ a, (if (T (σ (.inr a))).2 = none then
        (if (l a).getLast? = some (f s) then 1 else 0) else 0) =
        ∑ d, if σ (.inl s) = .inr d then 1 else 0 := by
      have h3 := tele hσ (fun v => if (T v).2 = none then
        (if (T v).1.getLast? = some s then 1 else 0) else 0)
        (fun s' => if s' = s ∧ ∃ d, σ (.inl s') = .inr d then 1 else 0) fun s' => by
          by_cases h4 : σ (.inl s') = .inl (.inl s')
          · simp [h4]
          · simp only [t4 s' h4]
            have h5 := nil s' _ h4 rfl
            rcases h6 : σ (.inl s') with (s'' | b) | d
            · rw [h6] at h5
              have h7 : (T (.inl (.inl s''))).1 ≠ [] := fun h7 => h5 h7 s'' rfl
              rw [List.getLast?_cons, List.getLast?_eq_some_getLast h7]
              simp
            · simp [t2]
            · simp [t1]
      simp only [t1, t2] at h3
      simp only [l, List.getLast?_map, Option.map_eq_some_iff, hf.eq_iff, exists_eq_right] 
      rw [h3]
      rcases h6 : σ (.inl s) with (s'' | b) | d
      · simp [h6]
      · simp [h6]
      · simp
        rw [card_eq_one]
        exact ⟨s, by ext s'; simp; rintro rfl; exact ⟨d, h6⟩⟩
    have h3 : ∑ a, (if (l a).head? = some (f s) then 1 else 0) =
        ∑ a, if σ (.inr a) = .inl (.inl s) then 1 else 0 := by
      refine sum_congr rfl fun a _ => ?_
      simp only [l, List.head?_map, Option.map_eq_some_iff, hf.eq_iff, exists_eq_right, hd]
      congr 1; rw [eq_iff_iff, and_iff_left_iff_imp]
      intro h5 h6; have := hσ.1 (h5.trans h6.symm); simp at this
    rw [h2, h3] at h1
    omega
  · have h1 := m2 w
    have h2 : ∀ a, en (some w) (l a) = 0 := fun a => by
      have := en_le w (l a); rw [List.count_eq_zero.2 (hlw a)] at this; omega
    have h3 : ∀ a, (l a).getLast? ≠ some w := fun a h' => hlw a (List.mem_of_getLast? h')
    simp only [h2, h3, sum_const_zero, ite_false, ite_true, add_zero, zero_add,
      List.getLast?_eq_none_iff] at h1
    rw [h1, Fintype.sum_bool, add_comm]
    have h4 : ∀ b, (if l (e b) = [] then 1 else 0) =
        ∑ a, if σ (.inr a) = .inl (.inr b) then 1 else 0 := fun b => by
      have h5 : (if l (e b) = [] then 1 else 0) = ∑ a, if (T (σ (.inr a))).2 = some b then
          (if l a = [] then 1 else 0) else 0 := by simp [he]
      rw [h5]
      refine sum_congr rfl fun a _ => ?_
      rcases h6 : σ (.inr a) with (s | b') | d
      · by_cases h4 : σ (.inl s) = .inl (.inl s)
        · have := hσ.1 (h6.trans h4.symm); simp at this
        · simp [l, h6, t4 s h4]
      · simp [l, h6, t2]
      · simp [t1]
    rw [h4, h4]
  · rw [m3, lk_ne _ (hw x) (hw y), lk_ne _ (hw x) (hw y), add_zero, add_zero]
    have h1 : ∀ a, ed s(f x, f y) (l a) = ed s(x, y) (T (σ (.inr a))).1 := fun a =>
      ed_map f hf s(x, y) _
    simp only [h1]
    rw [tele hσ (fun v => ed s(x, y) (T v).1) (fun s => if σ (.inl s) ≠ .inl (.inl s) then
        lk s s(x, y) (T (σ (.inl s))).1.head? else 0) fun s => by
          by_cases h4 : σ (.inl s) = .inl (.inl s)
          · simp [h4]
          · simp [t4 s h4, h4, ed]]
    simp only [t1, t2, ed, sum_const_zero, add_zero]
    have h2 : ∀ s, (if σ (.inl s) ≠ .inl (.inl s) then
        lk s s(x, y) (T (σ (.inl s))).1.head? else 0) =
        if ∃ s', s' ≠ s ∧ σ (.inl s) = .inl (.inl s') ∧ s(s, s') = s(x, y) then 1 else 0 := by
      intro s
      by_cases h4 : σ (.inl s) = .inl (.inl s)
      · simp [h4]
      · simp only [ne_eq, h4, not_false_eq_true, ite_true, lk, Option.map_eq_some_iff, hd]
        congr 1; rw [eq_iff_iff]
        constructor
        · rintro ⟨s', ⟨h5, -⟩, h7⟩
          exact ⟨s', fun h8 => h4 (h8 ▸ h5), h5, h7⟩
        · rintro ⟨s', h5, h6, h7⟩
          refine ⟨s', ⟨h6, fun h8 => h5 ?_⟩, h7⟩
          have := hσ.1 (h6.trans h8.symm); simp at this; exact this.symm
    simp only [h2]
    split_ifs with hxy hx hy hy
    · subst hxy
      refine sum_eq_zero fun s _ => ite_eq_right ?_
      rintro ⟨s', h5, h6, h7⟩
      rw [Sym2.eq_iff] at h7
      rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h5 rfl
    all_goals
      rw [← card_filter]
    · rcases h x y hx with h5 | h5
      · exact absurd h5.symm hxy
      rcases h y x hy with h6 | h6
      · exact absurd h6 hxy
      omega
    · rw [add_zero, card_eq_one]
      refine ⟨x, ?_⟩
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨s', h5, h6, h7⟩
        rw [Sym2.eq_iff] at h7
        rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h6 hy
      · rintro rfl; exact ⟨y, Ne.symm hxy, hx, rfl⟩
    · rw [zero_add, card_eq_one]
      refine ⟨y, ?_⟩
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨s', h5, h6, h7⟩
        rw [Sym2.eq_iff] at h7
        rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd h6 hx
        · rfl
      · rintro rfl; exact ⟨x, hxy, hy, Sym2.eq_swap⟩
    · rw [add_zero, card_eq_zero, filter_eq_empty_iff]
      rintro s - ⟨s', h5, h6, h7⟩
      rw [Sym2.eq_iff] at h7
      rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx h6
      · exact hy h6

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

theorem avoid {X : Type*} [Fintype X] (z : X) {l : List X} (h : l.Nodup) (h2 : 2 ≤ l.length)
    (h3 : ∀ x, ed s(z, x) l = 0) : z ∉ l := fun h4 => by
  have h5 := deg_list z h
  rw [sum_eq_zero fun x _ => h3 x, List.count_eq_one_of_mem h h4] at h5
  rcases l with _ | ⟨a, l⟩
  · simp at h4
  rcases l.eq_nil_or_concat with rfl | ⟨l, b, rfl⟩
  · simp at h2
  · have h6 : a ≠ b := by rintro rfl; simp at h
    simp only [en, List.head?_cons, Option.some.injEq, List.getLast?_cons,
      List.concat_eq_append, List.getLast?_append, List.getLast?_singleton] at h5
    simp at h5
    split_ifs at h5 with h7 h8 <;> simp_all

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

theorem between {Γ : Type*} [Fintype Γ] (lo hi : Γ → ℕ) (h : ∀ g, lo g ≤ hi g) (j : ℕ)
    (hj : ∑ g, lo g + j ≤ ∑ g, hi g) :
    ∃ p : Γ → ℕ, (∀ g, lo g ≤ p g ∧ p g ≤ hi g) ∧ ∑ g, p g = ∑ g, lo g + j := by
  induction j with
  | zero => exact ⟨lo, fun g => ⟨le_rfl, h g⟩, rfl⟩
  | succ j ih =>
    obtain ⟨p, h1, h2⟩ := ih (by omega)
    obtain ⟨g, -, hg⟩ := exists_lt_of_sum_lt (s := univ) (f := p) (g := hi) (by omega)
    refine ⟨Function.update p g (p g + 1), fun g' => ?_, ?_⟩
    · by_cases h3 : g' = g
      · subst h3; have := h1 g'; simp; omega
      · simpa [h3] using h1 g'
    · rw [sum_update_of_mem (mem_univ g), ← add_assoc, ← h2,
        ← add_sum_erase _ p (mem_univ g), ← sdiff_singleton_eq_erase]
      omega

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

def Trozos {V : Type} [Fintype V] (G : SimpleGraph V) (a : V → ℕ) {P : ℕ}
    (L : Fin P → List V) : Prop :=
  (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) ∧ (∀ v, ∑ i, en (some v) (L i) = a v) ∧
    ∀ u v, ∑ i, ed s(u, v) (L i) = if G.Adj u v then 1 else 0

def Corte {V : Type} (G : SimpleGraph V) (C : Finset V) (q : ℝ) : Prop :=
  ∀ Z ⊆ C, q * #Z * #(C \ Z) ≤ (#{e ∈ Z ×ˢ (C \ Z) | G.Adj e.1 e.2} : ℝ)

def Liga {V : Type} (R : V → V → Prop) (C B : Finset V) (z l : ℝ) (h : ℕ) : Prop :=
  ∀ u ∈ C, ∃ A : ℕ → Finset V, (∀ v ∈ A 0, R u v) ∧
    (∀ i < h, ∀ v ∈ A (i + 1), l * z ≤ (#{x ∈ B | x ∈ A i ∧ R v x} : ℝ)) ∧
      ∀ v ∈ C, ∃ i < h, v ∈ A (i + 1)

structure Masa {V : Type} [Fintype V] (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ)
    (m P Q r : ℕ) (Z : Fin Q → Finset V) (β₁ β₂ β₃ θ ρ : ℝ) : Prop where
  tam : Fintype.card V ≤ 2 * m
  hT : 100 * #T ≤ m
  P1 : m ≤ 8 * P
  P2 : P ≤ m
  d12 : Disjoint S₁ S₂
  d1 : Disjoint S₁ T
  d2 : Disjoint S₂ T
  ind : ∀ u ∈ T, ∀ v ∈ T, ¬ H.Adj u v
  Zs : ∀ q, Z q ⊆ T
  Zr : ∀ t ∈ T, #{q | t ∈ Z q} = r
  a3 : ∀ v, a v ≤ 3
  suma : ∑ v, a v = 2 * P
  exS : ∀ s ∉ T, H.degree s + a s + 2 * k s = 2 * P
  exT1 : ∀ t ∈ T, 2 * θ * m ≤ 2 * P * (1 - r / Q) - H.degree t - 2 * k t
  exT2 : ∀ t ∈ T, 2 * P * (1 - r / Q) - H.degree t - 2 * k t ≤ 8 * θ * m
  par : ∀ s ∉ T, ∀ q, |(#{t ∈ Z q | H.Adj s t} : ℝ) - r / Q * #{t ∈ T | H.Adj s t}| ≤
    (m : ℝ) ^ (9 / 10 : ℝ)
  v1 : ∀ s ∈ S₁, β₁ * m ≤ (#{u | u ∉ T ∧ u ∉ S₁ ∧ H.Adj s u} : ℝ)
  v2 : ∀ s ∈ S₂, β₂ * m ≤ (#{u | u ∉ T ∧ u ∉ S₁ ∧ u ∉ S₂ ∧ H.Adj s u} : ℝ)
  v3 : ∀ s, s ∉ T → s ∉ S₁ → s ∉ S₂ → β₃ * m ≤ (#{t ∈ T | H.Adj s t} : ℝ)
  c1 : (#S₁ : ℝ) ≤ ρ * β₁ * m
  c2 : (#S₂ : ℝ) ≤ ρ * β₂ * m

structure Hebras {V : Type} [Fintype V] (H : SimpleGraph V) (T : Finset V) (a k : V → ℕ)
    (m P Q : ℕ) (Z : Fin Q → Finset V) (θ : ℝ) (q : Fin P → Fin Q) (X Y : Fin P → List V)
    (C : Fin P → List (List V)) : Prop where
  rep : ∀ j, (#{i | q i = j} : ℝ) ≤ P / Q + (m : ℝ) ^ (1 / 10 : ℝ)
  noX : ∀ i, X i ≠ []
  noY : ∀ i, Y i ≠ []
  noC : ∀ i, ∀ l ∈ C i, l ≠ []
  dis : ∀ i, (X i ++ Y i ++ (C i).flatten).Nodup
  fue : ∀ i, ∀ v ∈ X i ++ Y i ++ (C i).flatten, v ∉ Z (q i)
  cub : ∀ v, #{i | v ∈ X i ++ Y i ++ (C i).flatten} + #{i | v ∈ Z (q i)} + k v = P
  pun : ∀ v, ∑ i, ((if (X i).getLast? = some v then 1 else 0) +
    if (Y i).head? = some v then 1 else 0) = a v
  ari : ∀ u v, ∑ i, (ed s(u, v) (X i) + ed s(u, v) (Y i) + ((C i).map (ed s(u, v))).sum) =
    if H.Adj u v then 1 else 0
  bX : ∀ i, ∀ v, (X i).head? = some v → v ∈ T
  bY : ∀ i, ∀ v, (Y i).getLast? = some v → v ∈ T
  bC : ∀ i, ∀ l ∈ C i, ∀ v, l.head? = some v ∨ l.getLast? = some v → v ∈ T
  num : ∀ i, ((C i).length + 1 : ℝ) ≤ 100 * θ * #T
  car : ∀ t ∈ T, ((∑ i, ((if (X i).head? = some t then 1 else 0) +
    (if (Y i).getLast? = some t then 1 else 0) + ((C i).map (en (some t))).sum) : ℕ) : ℝ) ≤
      100 * θ * m

structure Dato {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) (P : ℕ) (a k : V → ℕ)
    (l : ℝ) (h : ℕ) (ε ω ϑ : ℝ) (m₀ : ℕ) : Prop where
  gr : m₀ ≤ #C
  re : (Fintype.card V : ℝ) ≤ (1 + ϑ) * #C
  p1 : (1 / 2 - ε) * #C ≤ (P : ℝ)
  p2 : P ≤ #C
  a3 : ∀ v, a v ≤ 3
  de : ∀ v, G.degree v + a v + 2 * k v = 2 * P
  su : ∑ v, a v = 2 * P
  li : Liga G.Adj C {v ∈ C | 1 ≤ a v ∨ k v = 0} #C l h
  fu : ∀ v ∉ C, ω * #C ≤ (#{u ∈ C | G.Adj v u} : ℝ)

end

section

section InduccionDeShaik

theorem imp_cambio {V ι : Type} [Fintype ι] (L : ι → List V) (i : ι) (m : List V) (f : List V → ℕ) :
    ∑ j, f (Function.update L i m j) + f (L i) = ∑ j, f (L j) + f m := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => f (L j)) (mem_univ i),
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  simp; ring

theorem imp_giro {V : Type} (y b x : V) (A B : List V) (h : (b :: B).getLast? = some x) :
    (∀ e, ed e (A ++ y :: (b :: B).reverse) + (if s(y, b) = e then 1 else 0) =
      ed e (A ++ y :: b :: B) + if s(y, x) = e then 1 else 0) ∧
    ∀ v, en (some v) (A ++ y :: (b :: B).reverse) + (if x = v then 1 else 0) =
      en (some v) (A ++ y :: b :: B) + if b = v then 1 else 0 := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · rw [ed_append, ed_append, ed_reverse, List.head?_reverse, h]
    simp only [lk, Option.map_some, Option.some.injEq, List.head?_cons]
    omega
  · have h1 : ∀ C : List V, (A ++ y :: C).head? = (A ++ [y]).head? := fun C => by cases A <;> simp
    have h2 : (A ++ y :: (b :: B).reverse).getLast? = some b := by simp [List.getLast?_cons]
    have h3 : (A ++ y :: b :: B).getLast? = some x := by
      rw [List.getLast?_append, List.getLast?_cons_cons, h]; rfl
    simp only [en, h1, h2, h3, Option.some.injEq]
    omega

def imp_Mira {V : Type} (y : V) (Z : Finset V) (x : V) (m : List V) : Prop :=
  ∃ l, (m = l ∨ m = l.reverse) ∧ l.getLast? = some x ∧ ∀ A b B, l = A ++ y :: b :: B → b ∉ Z

theorem imp_sigue {V : Type} (y b : V) (A B : List V) : ed s(y, b) (A ++ y :: b :: B) ≠ 0 := by
  rw [ed_append]; simp [lk]

theorem imp_otra {V : Type} {y a b : V} (h : a ≠ b) : s(y, a) ≠ s(y, b) :=
  fun h' => h (Sym2.congr_right.1 h')

theorem imp_rota {V ι : Type} [Fintype V] [Fintype ι] (y : V) (n : ℕ) : ∀ (L : ι → List V)
    (Z : Finset V) (x : V), #Zᶜ ≤ n → x ∉ Z → x ≠ y → (∀ i, (L i).Nodup ∧ L i ≠ []) →
    (∑ j, ed s(y, x) (L j) = 0) → (∀ u, ∑ j, ed s(y, u) (L j) ≤ 1) →
    (∀ u ∉ Z, (u = x ∨ ∑ j, ed s(y, u) (L j) ≠ 0) → ∃ j, imp_Mira y Z u (L j)) →
    ∃ L' : ι → List V, (∀ i, (L' i).Nodup ∧ L' i ≠ []) ∧
      (∀ e, ∑ j, ed e (L' j) = ∑ j, ed e (L j) + if s(y, x) = e then 1 else 0) ∧
      ∀ v, ∑ j, en (some v) (L' j) + (if x = v then 1 else 0) =
        ∑ j, en (some v) (L j) + if y = v then 1 else 0 := by
  induction n with
  | zero =>
    intro L Z x h1 h2
    exact absurd (mem_compl.2 h2) (by simp [card_eq_zero.1 (Nat.le_zero.1 h1)])
  | succ n ih =>
    intro L Z x h1 hx hxy hL h0 hm hW
    obtain ⟨i, l, hl, hlx, hb⟩ := hW x hx (Or.inl rfl)
    have hed : ∀ e, ed e (L i) = ed e l := by
      rcases hl with h | h <;> simp [h, ed_reverse]
    have hen : ∀ z, en z (L i) = en z l := by
      rcases hl with h | h <;> simp [h, en_reverse]
    have hnd : l.Nodup := by
      have := (hL i).1
      rcases hl with h | h <;> simpa [h] using this
    have cero : ∀ j, ed s(y, x) (L j) = 0 := fun j => sum_eq_zero_iff.1 h0 j (mem_univ j)
    by_cases hy : y ∈ l
    · obtain ⟨A, C, rfl⟩ := List.append_of_mem hy
      rcases C with _ | ⟨b, B⟩
      · simp at hlx; exact absurd hlx.symm hxy
      have hbB : (b :: B).getLast? = some x := by
        rw [List.getLast?_append, List.getLast?_cons_cons] at hlx
        rcases h : (b :: B).getLast? with _ | z
        · simp at h
        · rw [h] at hlx; simpa using hlx
      obtain ⟨g1, g2⟩ := imp_giro y b x A B hbB
      set l' := A ++ y :: (b :: B).reverse with hl'
      have hperm : l'.Perm (A ++ y :: b :: B) :=
        List.Perm.append_left _ (List.Perm.cons _ (List.reverse_perm _))
      have hnd' : l'.Nodup := hperm.nodup_iff.2 hnd
      have hbx : b ≠ x := by
        rintro rfl
        exact imp_sigue y b A B (by rw [← hed]; exact cero i)
      have hby : b ≠ y := by
        rintro rfl
        simp [List.nodup_append] at hnd
      have c1 : ∀ e, ∑ j, ed e (Function.update L i l' j) + (if s(y, b) = e then 1 else 0) =
          ∑ j, ed e (L j) + if s(y, x) = e then 1 else 0 := fun e => by
        have a1 := imp_cambio L i l' (ed e)
        have a2 := g1 e
        rw [hed] at a1; omega
      have c2 : ∀ v, ∑ j, en (some v) (Function.update L i l' j) + (if x = v then 1 else 0) =
          ∑ j, en (some v) (L j) + if b = v then 1 else 0 := fun v => by
        have a1 := imp_cambio L i l' (en (some v))
        have a2 := g2 v
        rw [hen] at a1; omega
      obtain ⟨L', d1, d2, d3⟩ := ih (Function.update L i l') (insert x Z) b
        (by
          rw [compl_insert, card_erase_of_mem (mem_compl.2 hx)]; omega)
        (by simp [hbx, hb A b B rfl]) hby
        (fun j => by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact ⟨hnd', by simp [hl']⟩
          · rw [Function.update_of_ne h]; exact hL j)
        (by
          have a1 := c1 s(y, b)
          have a2 := hm b
          have a3 : s(y, x) ≠ s(y, b) := imp_otra hbx.symm
          rw [ite_eq_left rfl, ite_eq_right a3] at a1
          omega)
        (fun u => by
          have a1 := c1 s(y, u)
          have a2 := hm u
          by_cases h : u = x
          · subst h; rw [h0] at a1; split_ifs at a1 <;> omega
          · have a3 : s(y, x) ≠ s(y, u) := imp_otra (Ne.symm h)
            rw [ite_eq_right a3] at a1; omega)
        (fun u hu hu' => by
          simp only [mem_insert, not_or] at hu
          have a0 : u = x ∨ ∑ j, ed s(y, u) (L j) ≠ 0 := by
            right
            rcases hu' with rfl | hu'
            · intro h
              exact imp_sigue y u A B (by rw [← hed]; exact sum_eq_zero_iff.1 h i (mem_univ i))
            · have a1 := c1 s(y, u)
              have a3 : s(y, x) ≠ s(y, u) := imp_otra (Ne.symm hu.1)
              rw [ite_eq_right a3] at a1; omega
          obtain ⟨j, m, e1, e2, e3⟩ := hW u hu.2 a0
          have a4 : ∀ A' b' B', m = A' ++ y :: b' :: B' → b' ∉ insert x Z := fun A' b' B' h => by
            simp only [mem_insert, not_or]
            refine ⟨?_, e3 A' b' B' h⟩
            rintro rfl
            refine imp_sigue y b' A' B' ?_
            rw [← h, ← cero j]
            rcases e1 with h | h <;> simp [h, ed_reverse]
          refine ⟨j, ?_⟩
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            have a5 : m = (b :: B).reverse ++ y :: A.reverse := by
              have a6 : m ≠ A ++ y :: b :: B := by
                rintro rfl
                rw [hlx] at e2; exact hu.1 (by simpa using e2.symm)
              rcases hl with h | h <;> rcases e1 with h' | h'
              · exact absurd (h'.symm.trans h) a6
              · rw [h] at h'
                rw [← List.reverse_reverse m, ← h']; simp
              · rw [← h', h]; simp
              · exact absurd (List.reverse_injective (h'.symm.trans h)) a6
            have a7 : l'.reverse = (b :: B) ++ y :: A.reverse := by simp [hl']
            refine ⟨l'.reverse, Or.inr (by simp), ?_, fun A' b' B' h => ?_⟩
            · rw [a7]; rw [a5] at e2
              rw [List.getLast?_append] at e2 ⊢
              rcases h : (y :: A.reverse).getLast? with _ | z
              · simp at h
              · rw [h] at e2; simpa using e2
            · have a8 : l'.reverse.Nodup := List.nodup_reverse.2 hnd'
              rw [a7] at h a8
              have a9 := List.nodup_append.1 a8
              have a10 := (List.append_cons_inj_of_notMem
                (fun h => a9.2.2 y h y (by simp) rfl) (List.nodup_cons.1 a9.2.1).1).1 h
              exact a4 (b :: B).reverse b' B' (by rw [a5, a10.2.2])
          · rw [Function.update_of_ne hj]; exact ⟨m, e1, e2, a4⟩)
      refine ⟨L', d1, fun e => ?_, fun v => ?_⟩
      · rw [d2, c1]
      · have := d3 v; have := c2 v; omega
    · refine ⟨Function.update L i (l ++ [y]), fun j => ?_, fun e => ?_, fun v => ?_⟩
      · by_cases h : j = i
        · subst h; simp only [Function.update_self]
          refine ⟨?_, by simp⟩
          rw [List.nodup_append]
          refine ⟨hnd, by simp, fun a ha c hc => ?_⟩
          rintro rfl
          exact hy (by simpa using List.mem_singleton.1 hc ▸ ha)
        · rw [Function.update_of_ne h]; exact hL j
      · have a1 := imp_cambio L i (l ++ [y]) (ed e)
        rw [hed, ed_append, hlx] at a1
        simp only [ed, lk, Option.map_some, Option.some.injEq, List.head?_nil, Option.map_none,
          reduceCtorEq, ite_false] at a1
        omega
      · have a1 := imp_cambio L i (l ++ [y]) (en (some v))
        have a2 : l ≠ [] := by rintro rfl; simp at hlx
        rw [hen] at a1
        simp only [en, hlx, List.head?_append_of_ne_nil _ a2, List.getLast?_append,
          List.getLast?_singleton, Option.some_or, Option.some.injEq] at a1 ⊢
        omega

def imp_cuelga {V : Type} (G : SimpleGraph V) (y : V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | some u, some v => G.Adj u v
    | none, some v => v = y
    | some v, none => v = y
    | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by rintro (_ | u) h <;> simp at h⟩

theorem imp_cuelga_n {V : Type} (G : SimpleGraph V) (y v : V) :
    (if (imp_cuelga G y).Adj none (some v) then 1 else 0) = if v = y then 1 else 0 := by
  by_cases h : v = y <;> simp [imp_cuelga, h]

theorem imp_cuelga_t {V : Type} (G : SimpleGraph V) (y v : V) :
    (imp_cuelga G y).Adj (some v) none ↔ v = y := Iff.rfl

theorem imp_cuelga_s {V : Type} (G : SimpleGraph V) (y u v : V) :
    (imp_cuelga G y).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

theorem imp_grado {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = ∑ u, if G.Adj v u then 1 else 0 := by
  rw [← card_filter, ← card_neighborFinset_eq_degree]
  congr 1; ext u; simp

theorem imp_quita {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    ∃ H : SimpleGraph V, (∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y)) ∧
      ∀ v, H.degree v + ((if v = x then 1 else 0) + if v = y then 1 else 0) = G.degree v := by
  refine ⟨G.deleteEdges {s(x, y)}, fun u v => by simp [deleteEdges_adj], fun v => ?_⟩
  have h1 : ∑ u, (if s(v, u) = s(x, y) then 1 else 0) =
      (if v = x then 1 else 0) + if v = y then 1 else 0 := by
    have hxy := h.ne
    by_cases h1 : v = x
    · subst h1; simp [hxy]
    · by_cases h2 : v = y
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [imp_grado, imp_grado, ← h1, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [deleteEdges_adj, Set.mem_singleton_iff]
  by_cases h2 : s(v, u) = s(x, y)
  · have h3 : G.Adj v u := by rw [← mem_edgeSet, h2]; exact h
    simp [h2, h3]
  · simp [h2]

theorem imp_une {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V} (h : G.Adj x y)
    {H : SimpleGraph V} (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y)) {K : ℕ} (L : Fin K → List V) (h1 : ∀ i, (L i).Nodup ∧ L i ≠ [])
    (h2 : ∀ u v, ∑ i, ed s(u, v) (L i) = if H.Adj u v then 1 else 0)
    (h3 : ∀ u, G.Adj y u → ∑ i, en (some u) (L i) ≠ 0)
    (h4 : ∀ v, ∑ i, en (some v) (L i) + (if y = v then 1 else 0) =
      G.degree v % 2 + if x = v then 1 else 0) :
    ∃ (K : ℕ) (L : Fin K → List V), Trozos G (fun v => G.degree v % 2) L := by
  obtain ⟨L', a1, a2, a3⟩ := imp_rota y _ L ∅ x le_rfl (by simp) h.ne h1
    (by rw [h2]; simp [hH, Sym2.eq_swap]) (fun u => by rw [h2]; split_ifs <;> simp) (fun u _ hu => by
      have b1 : G.Adj y u := by
        rcases hu with rfl | hu
        · exact h.symm
        · rw [h2] at hu
          by_contra b2
          simp [hH, b2] at hu
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (h3 u b1)
      refine ⟨j, ?_⟩
      by_cases b2 : (L j).getLast? = some u
      · exact ⟨L j, Or.inl rfl, b2, by simp⟩
      · refine ⟨(L j).reverse, Or.inr (by simp), ?_, by simp⟩
        rw [List.getLast?_reverse]
        by_contra b3
        simp [en, b2, b3] at hj)
  have a4 : ∀ v, ∑ i, en (some v) (L' i) = G.degree v % 2 := fun v => by
    have := a3 v; have := h4 v; omega
  refine ⟨K, L', fun i => ⟨(a1 i).1, ?_⟩, a4, fun u v => ?_⟩
  · have b1 : ∀ v, en (some v) (L' i) ≤ 1 := fun v => by
      have := single_le_sum (f := fun i => en (some v) (L' i)) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      have := a4 v
      omega
    rcases h : L' i with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact absurd h (a1 i).2
    · have := b1 a; simp [h, en] at this
    · simp
  · rw [a2, h2]
    simp only [hH]
    by_cases b1 : s(u, v) = s(x, y)
    · have b2 : G.Adj u v := by rw [← mem_edgeSet, b1]; exact h
      simp [b1, b2, Sym2.eq_swap (a := y)]
    · have b2 : s(y, x) ≠ s(u, v) := fun h => b1 (by rw [← h, Sym2.eq_swap])
      simp [b1, b2]

theorem imp_separa {V : Type} {l : List (Option V)} (h : l.Nodup) (h2 : 2 ≤ l.length)
    (h3 : en (some none) l ≠ 0) : ∃ (b : V) (B : List V), (b :: B).Nodup ∧
      (∀ e, ed e l = ed e (none :: (b :: B).map some)) ∧
      ∀ z, en z l = en z (none :: (b :: B).map some) := by
  obtain ⟨A, hA, h4, h5⟩ : ∃ A : List (Option V), (none :: A).Perm l ∧
      (∀ e, ed e l = ed e (none :: A)) ∧ ∀ z, en z l = en z (none :: A) := by
    by_cases h4 : l.head? = some none
    · rcases l with _ | ⟨a, A⟩
      · simp at h2
      · obtain rfl : a = none := by simpa using h4
        exact ⟨A, List.Perm.refl _, fun _ => rfl, fun _ => rfl⟩
    · have h5 : l.reverse.head? = some none := by
        rw [List.head?_reverse]; by_contra h5; simp [en, h4, h5] at h3
      rcases h6 : l.reverse with _ | ⟨a, A⟩
      · simp [h6] at h5
      · rw [h6] at h5
        obtain rfl : a = none := by simpa using h5
        exact ⟨A, h6 ▸ List.reverse_perm l, fun e => by rw [← h6, ed_reverse],
          fun z => by rw [← h6, en_reverse]⟩
  have h6 := List.nodup_cons.1 (hA.nodup_iff.2 h)
  obtain ⟨B, rfl⟩ := unsome A h6.1
  rcases B with _ | ⟨b, B⟩
  · have := hA.length_eq; simp at this; omega
  · exact ⟨b, B, List.Nodup.of_map _ h6.2, h4, h5⟩

theorem imp_solo {X : Type} [Fintype X] {K : ℕ} (L : Fin K → List X) (z : X)
    (h : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) (h1 : ∑ i, ∑ u, ed s(z, u) (L i) = 1)
    (h2 : ∑ i, en (some z) (L i) = 1) : ∃ i, en (some z) (L i) ≠ 0 ∧ ∀ j ≠ i, z ∉ L j := by
  have c1 : ∑ j, List.count z (L j) = 1 := by
    have b1 : ∑ j, 2 * List.count z (L j) = 2 := by
      rw [sum_congr rfl fun j _ => (deg_list z (h j).1).symm, sum_add_distrib, h1, h2]
    rw [← mul_sum] at b1; omega
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h2 ▸ one_ne_zero)
  refine ⟨i, hi, fun j hj h => ?_⟩
  have b1 := en_le z (L i)
  have b2 := List.count_pos_iff.2 h
  have b3 := sum_le_sum_of_subset (f := fun i => List.count z (L i))
    (subset_univ ({i, j} : Finset (Fin K)))
  rw [sum_pair (Ne.symm hj), c1] at b3
  omega

theorem imp_vacio {V : Type} [Fintype V] (G : SimpleGraph V) (h : ∀ x y, ¬ G.Adj x y) :
    ∃ (K : ℕ) (L : Fin K → List V), Trozos G (fun v => G.degree v % 2) L :=
  ⟨0, fun _ => [], fun i => i.elim0, fun v => by simp [imp_grado, h], fun u v => by simp [h]⟩

theorem imp_impar_aux (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∑ v, (2 * G.degree v - 1) ≤ n →
    (∀ x y, 0 < G.degree x → Even (G.degree x) → 0 < G.degree y → Even (G.degree y) → x = y) →
    ∃ (K : ℕ) (L : Fin K → List V), Trozos G (fun v => G.degree v % 2) L := by
  have pos : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x y : V), G.Adj x y →
      0 < G.degree x := fun V _ G x y h => (G.degree_pos_iff_exists_adj x).2 ⟨y, h⟩
  induction n with
  | zero =>
    intro V _ G h1 h2
    refine imp_vacio G fun x y h => ?_
    have a1 := sum_eq_zero_iff.1 (Nat.le_zero.1 h1) x (mem_univ x)
    have := pos V G x y h
    omega
  | succ n ih =>
    intro V _ G h1 h2
    by_cases h0 : ∀ x y, ¬ G.Adj x y
    · exact imp_vacio G h0
    push Not at h0
    by_cases hc : ∃ x, 0 < G.degree x ∧ Even (G.degree x)
    · obtain ⟨x, hx, hx2⟩ := hc
      obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).1 hx
      have hy := pos V G y x hxy.symm
      have hy2 : ¬ Even (G.degree y) := fun h => hxy.ne (h2 x y hx hx2 hy h)
      obtain ⟨H, hH, hq⟩ := imp_quita G hxy
      have hx3 := hq x
      have hy3 := hq y
      simp only [ite_true, hxy.ne, hxy.ne.symm, ite_false, add_zero, zero_add] at hx3 hy3
      rw [Nat.even_iff] at hx2 hy2
      obtain ⟨K, L, a1, a2, a3⟩ := ih V H (by
        have : ∑ v, (2 * H.degree v - 1) < ∑ v, (2 * G.degree v - 1) :=
          sum_lt_sum (fun v _ => by have := hq v; omega) ⟨x, mem_univ x, by omega⟩
        omega) (fun u v b1 b2 b3 b4 => by
          have key : ∀ u, 0 < H.degree u →
              Even (H.degree u) → u = y := fun u b1 b2 => by
            by_contra b3
            have b4 := hq u
            rw [Nat.even_iff] at b2
            by_cases b5 : u = x
            · subst b5; omega
            · simp only [b3, b5, ite_false, add_zero] at b4
              exact b5 (h2 u x (b4 ▸ b1) (by rw [← b4, Nat.even_iff]; exact b2) hx
                (Nat.even_iff.2 hx2))
          rw [key u b1 b2, key v b3 b4])
      replace a2 : ∀ v, ∑ i, en (some v) (L i) = H.degree v % 2 := a2
      refine imp_une G hxy hH L (fun i => ⟨(a1 i).1, ?_⟩) a3 (fun u hu => ?_) fun v => ?_
      · have := (a1 i).2; rintro h; simp [h] at this
      · rw [a2]
        have b1 := hq u
        have b2 := pos V G u y hu.symm
        by_cases b3 : u = x
        · subst b3; omega
        · simp only [b3, hu.ne.symm, ite_false, add_zero] at b1
          intro b4
          exact b3 (h2 u x b2 (by rw [← b1, Nat.even_iff]; exact b4) hx (Nat.even_iff.2 hx2))
      · rw [a2]
        have b1 := hq v
        by_cases b2 : v = x
        · subst b2; simp only [hxy.ne.symm, ite_true, ite_false]; omega
        by_cases b3 : v = y
        · subst b3; simp only [hxy.ne, ite_true, ite_false]; omega
        · simp only [b2, b3, Ne.symm b2, Ne.symm b3, ite_false, add_zero] at b1 ⊢; rw [b1]
    push Not at hc
    have imp : ∀ v, 0 < G.degree v → G.degree v % 2 = 1 := fun v h => by
      have := hc v h; rw [Nat.even_iff] at this; omega
    by_cases h3 : ∃ x, 2 ≤ G.degree x
    · obtain ⟨x, hx⟩ := h3
      have hx1 := imp x (by omega)
      obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).1 (by omega)
      have hy1 := imp y (pos V G y x hxy.symm)
      obtain ⟨H, hH, hq⟩ := imp_quita G hxy
      have d1 : (imp_cuelga H y).degree none = 1 := by
        rw [imp_grado, Fintype.sum_option, sum_congr rfl fun v _ => imp_cuelga_n H y v]; simp [imp_cuelga]
      have d2 : ∀ v, (imp_cuelga H y).degree (some v) = H.degree v + if v = y then 1 else 0 :=
        fun v => by
          rw [imp_grado, imp_grado, Fintype.sum_option, add_comm]
          simp [imp_cuelga_s, imp_cuelga_t]
      have d3 : ∀ v, (imp_cuelga H y).degree (some v) + (if v = x then 1 else 0) = G.degree v :=
        fun v => by have := hq v; have := d2 v; omega
      have key : ∀ u, 0 < (imp_cuelga H y).degree u → Even ((imp_cuelga H y).degree u) → u = some x := by
        rintro (_ | u) b1 b2
        · rw [d1] at b2; simp at b2
        · have b3 := d3 u
          by_cases b4 : u = x
          · rw [b4]
          · simp only [b4, ite_false, add_zero] at b3
            rw [b3] at b1 b2
            have := imp u b1; rw [Nat.even_iff] at b2; omega
      obtain ⟨K, L, a1, a2, a3⟩ := ih (Option V) (imp_cuelga H y) (by
        rw [Fintype.sum_option, d1]
        have b1 : ∑ v, (2 * (imp_cuelga H y).degree (some v) - 1) + ∑ v, (if v = x then 2 else 0) ≤
            ∑ v, (2 * G.degree v - 1) := by
          rw [← sum_add_distrib]
          refine sum_le_sum fun v _ => ?_
          have b2 := d3 v
          by_cases b3 : v = x
          · subst b3; simp only [ite_true] at b2 ⊢; omega
          · simp only [b3, ite_false, add_zero] at b2 ⊢; rw [b2]
        simp only [sum_ite_eq', mem_univ, ite_true] at b1
        omega) (fun u v b1 b2 b3 b4 => by rw [key u b1 b2, key v b3 b4])
      replace a2 : ∀ v, ∑ i, en (some v) (L i) = (imp_cuelga H y).degree v % 2 := a2
      have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := fun u v => by
        rw [hH, Sym2.eq_swap (a := x)]
      obtain ⟨i, hi, c2⟩ := imp_solo L none a1 (by
        rw [sum_comm, sum_congr rfl fun u _ => a3 none u, ← imp_grado, d1]) (by rw [a2, d1])
      obtain ⟨b, B, b1, b2, b3⟩ := imp_separa (a1 i).1 (a1 i).2 hi
      obtain rfl : b = y := by
        have b4 := a3 none (some b)
        by_contra b5
        rw [ite_eq_right (by simpa [imp_cuelga] using b5)] at b4
        have b6 := sum_eq_zero_iff.1 b4 i (mem_univ i)
        rw [b2] at b6
        simp [ed, lk] at b6
      have c3 : ∀ j, ∃ m : List V, (m.Nodup ∧ m ≠ []) ∧
          (∀ u v, ed s(u, v) m = ed s(some u, some v) (L j)) ∧
          ∀ v, en (some v) m = en (some (some v)) (L j) + if i = j then (if v = b then 1 else 0)
            else 0 := fun j => by
        have e1 : ∀ (m : List V) (u v : V), ed s(some u, some v) (m.map some) = ed s(u, v) m :=
          fun m u v => ed_map some (Option.some_injective V) s(u, v) m
        by_cases hj : i = j
        · subst hj
          refine ⟨b :: B, ⟨b1, by simp⟩, fun u v => ?_, fun v => ?_⟩
          · have e2 : ∀ w : V, some w ≠ none := fun w => by simp
            rw [b2, ed.eq_def _ (none :: _)]
            simp only [lk_ne _ (e2 u) (e2 v), e1, add_zero]
          · rw [b3]
            simp only [en, List.head?_cons, List.map_cons, List.getLast?_cons_cons]
            rw [← List.map_cons, List.getLast?_map]
            rcases h : (b :: B).getLast? with _ | z
            · simp at h
            · simp [eq_comm (a := b), add_comm]
        · have b4 := c2 j (Ne.symm hj)
          obtain ⟨m, hm⟩ := unsome (L j) b4
          refine ⟨m, ⟨List.Nodup.of_map some (hm ▸ (a1 j).1), ?_⟩, fun u v => ?_, fun v => ?_⟩
          · rintro rfl; have := (a1 j).2; simp [← hm] at this
          · rw [← hm, e1]
          · rw [← hm]; simp [en, hj]
      choose M m1 m2 m3 using c3
      have c4 : ∀ v, ∑ j, en (some v) (M j) = (imp_cuelga H b).degree (some v) % 2 +
          if v = b then 1 else 0 := fun v => by
        rw [sum_congr rfl fun j _ => m3 j v, sum_add_distrib, a2]; simp
      refine imp_une G hxy.symm hH' M m1 (fun u v => ?_) (fun u hu => ?_) fun v => ?_
      · rw [sum_congr rfl fun j _ => m2 j u v, a3]; simp only [imp_cuelga_s]
      · rw [c4]
        have e1 := d3 u
        have e2 := imp u (pos V G u x hu.symm)
        simp only [hu.ne.symm, ite_false, add_zero] at e1
        omega
      · rw [c4]
        have e1 := d3 v
        by_cases e2 : v = x
        · subst e2; simp only [hxy.ne, hxy.ne.symm, ite_true, ite_false] at e1 ⊢; omega
        · simp only [e2, Ne.symm e2, ite_false, add_zero] at e1 ⊢
          rw [e1]; simp [eq_comm]
    · push Not at h3
      obtain ⟨x, y, hxy⟩ := h0
      have uno : ∀ v, 0 < G.degree v → G.degree v = 1 := fun v h => by have := h3 v; omega
      have hx := uno x (pos V G x y hxy)
      have hy := uno y (pos V G y x hxy.symm)
      obtain ⟨H, hH, hq⟩ := imp_quita G hxy
      have hx3 := hq x
      have hy3 := hq y
      simp only [ite_true, hxy.ne, hxy.ne.symm, ite_false, add_zero, zero_add] at hx3 hy3
      obtain ⟨K, L, a1, a2, a3⟩ := ih V H (by
        have : ∑ v, (2 * H.degree v - 1) < ∑ v, (2 * G.degree v - 1) :=
          sum_lt_sum (fun v _ => by have := hq v; omega) ⟨x, mem_univ x, by omega⟩
        omega) (fun u v b1 b2 b3 b4 => by
          have b5 := hq u
          have b6 := h3 u
          rw [Nat.even_iff] at b2; omega)
      replace a2 : ∀ v, ∑ i, en (some v) (L i) = H.degree v % 2 := a2
      have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := fun u v => by
        rw [hH, Sym2.eq_swap (a := x)]
      have c1 : ∀ v, ∑ j, en (some v) ((Fin.cons [y] L : Fin (K + 1) → List V) j) =
          H.degree v % 2 + if v = y then 2 else 0 := fun v => by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, a2]
        simp only [en, List.head?_cons, List.getLast?_singleton, Option.some.injEq, eq_comm (a := y)]
        split_ifs <;> omega
      refine imp_une G hxy.symm hH' (Fin.cons [y] L : Fin (K + 1) → List V) (fun i => ?_) (fun u v => ?_)
        (fun u hu => ?_) fun v => ?_
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · rw [Fin.cons_succ]
          refine ⟨(a1 i).1, ?_⟩
          have := (a1 i).2; rintro h; simp [h] at this
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, a3]
        simp [ed, lk]
      · have b1 : u = y := by
          by_contra b1
          have b2 : 1 < #(G.neighborFinset x) :=
            one_lt_card.2 ⟨u, by simpa using hu, y, by simpa using hxy, b1⟩
          rw [card_neighborFinset_eq_degree] at b2; omega
        rw [c1, b1]; simp
      · rw [c1]
        have b1 := hq v
        by_cases b2 : v = x
        · subst b2; simp only [hxy.ne, hxy.ne.symm, ite_true, ite_false]; omega
        by_cases b3 : v = y
        · subst b3; simp only [hxy.ne, ite_true, ite_false]; omega
        · simp only [b2, b3, Ne.symm b2, Ne.symm b3, ite_false, add_zero] at b1 ⊢; rw [b1]

theorem impar {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : #{v | 0 < G.degree v ∧ Even (G.degree v)} ≤ 1) :
    ∃ (K : ℕ) (L : Fin K → List V), Trozos G (fun v => G.degree v % 2) L :=
  imp_impar_aux _ V G le_rfl fun x y h1 h2 h3 h4 =>
    card_le_one.1 h x (by simp [h1, h2]) y (by simp [h3, h4])

end InduccionDeShaik

end

section

noncomputable def lg_capa {V : Type} (R : V → V → Prop) (C B : Finset V) (u : V) (t : ℝ) : ℕ → Finset V
  | 0 => {x ∈ C | R u x}
  | i + 1 => {v ∈ C | t ≤ (#{x ∈ B | x ∈ lg_capa R C B u t i ∧ R v x} : ℝ)}

theorem lg_grado {V : Type} {R : V → V → Prop} {C B : Finset V} {z l : ℝ} {h : ℕ}
    (hL : Liga R C B z l h) (h0 : 0 < l * z) {u : V} (hu : u ∈ C) :
    l * z ≤ (#{x ∈ B | R u x} : ℝ) := by
  obtain ⟨A, a1, a2, a3⟩ := hL u hu
  have key : ∀ i < h, ∀ v ∈ A (i + 1), l * z ≤ (#{x ∈ B | R u x} : ℝ) := fun i => by
    induction i with
    | zero =>
      intro hi v hv
      refine (a2 0 hi v hv).trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, a1 x hx.2.1⟩
    | succ i ih =>
      intro hi v hv
      have b1 := a2 (i + 1) hi v hv
      have b2 : 0 < #{x ∈ B | x ∈ A (i + 1) ∧ R v x} := by exact_mod_cast h0.trans_le b1
      obtain ⟨x, hx⟩ := card_pos.1 b2
      exact ih (by omega) x (mem_filter.1 hx).2.1
  obtain ⟨i, hi, hv⟩ := a3 u hu
  exact key i hi u hv

theorem lg_doble {V : Type} (P : V → V → Prop) (Z W : Finset V) :
    #{e ∈ Z ×ˢ W | P e.1 e.2} = ∑ v ∈ W, #{x ∈ Z | P x v} := by
  simp only [card_filter]; rw [sum_product_right]

theorem lg_crece {V : Type} (G : SimpleGraph V) (C U U' : Finset V) (q : ℝ) (h0 : 0 < q)
    (hG : Corte G C q) (hC : 0 < #C) (hU : U ⊆ C) (h1 : U ⊆ U')
    (h2 : ∀ v ∈ C, q ^ 3 / 20 * #C ≤ (#{x ∈ C | x ∈ U ∧ G.Adj v x} : ℝ) → v ∈ U')
    (h3 : q * #C / 2 ≤ (#U : ℝ)) (h4 : q * #C / 4 ≤ (#(C \ U) : ℝ)) :
    (#U : ℝ) + q ^ 3 / 20 * #C ≤ #U' := by
  have hm : (0 : ℝ) < #C := by exact_mod_cast hC
  set m : ℝ := ((#C : ℕ) : ℝ) with hm'
  set lam := q ^ 3 / 20 with hlam
  have l0 : 0 < lam := by positivity
  set W : Finset V := {v ∈ C \ U | lam * m ≤ (#{x ∈ U | G.Adj x v} : ℝ)} with hW
  have a1 : #U + #W ≤ #U' := by
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset h1 fun v hv => ?_)
      rw [hW, mem_filter, mem_sdiff] at hv
      refine h2 v hv.1.1 (hv.2.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)))
      rw [mem_filter] at hx ⊢
      exact ⟨hU hx.1, hx.1, hx.2.symm⟩
    · rw [Finset.disjoint_left]; intro v hv hv'
      rw [hW, mem_filter, mem_sdiff] at hv'; exact hv'.1.2 hv
  have a2 : lam * m ≤ (#W : ℝ) := by
    by_contra! b1
    have b2 := hG U hU
    rw [lg_doble G.Adj U (C \ U)] at b2
    push_cast at b2
    have b3 : ∑ v ∈ C \ U, (#{x ∈ U | G.Adj x v} : ℝ) ≤
        ∑ v ∈ C \ U, ((if lam * m ≤ (#{x ∈ U | G.Adj x v} : ℝ) then m else 0) + lam * m) := by
      refine sum_le_sum fun v _ => ?_
      split_ifs with b4
      · have : (#{x ∈ U | G.Adj x v} : ℝ) ≤ m :=
          Nat.cast_le.2 ((card_filter_le _ _).trans (card_le_card hU))
        have : 0 < lam * m := by positivity
        linarith
      · linarith [not_le.1 b4]
    rw [sum_add_distrib, ← sum_filter, ← hW, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at b3
    have b4 : (#(C \ U) : ℝ) ≤ m := Nat.cast_le.2 (card_le_card sdiff_subset)
    have b5 : (#(C \ U) : ℝ) * (lam * m) ≤ m * (lam * m) :=
      mul_le_mul_of_nonneg_right b4 (by positivity)
    have b6 : (#W : ℝ) * m < lam * m * m := mul_lt_mul_of_pos_right b1 hm
    have b7 : q * (q * m / 2) * (q * m / 4) ≤ q * #U * #(C \ U) := by gcongr
    have b8 : q * (q * m / 2) * (q * m / 4) = lam * m * m * (5 / 2) := by rw [hlam]; ring
    have b9 : 0 < lam * m * m := by positivity
    linarith
  have a3 : (#U : ℝ) + #W ≤ #U' := by exact_mod_cast a1
  linarith

theorem liga_corte (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1) :
    ∃ (l : ℝ) (h m₀ : ℕ), 0 < l ∧ l ≤ 1 ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (C : Finset V), m₀ ≤ #C → Corte G C q → Liga G.Adj C C #C l h := by
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = q ^ 3 / 20 := ⟨_, rfl⟩
  have l0 : 0 < lam := by rw [hlam]; positivity
  have l1 : lam ≤ q / 4 := by
    have : q ^ 3 ≤ q := by simpa using pow_le_pow_of_le_one h0.le h1 (show 1 ≤ 3 by norm_num)
    rw [hlam]; linarith
  obtain ⟨h, hh⟩ : ∃ h, h = ⌈1 / lam⌉₊ + 1 := ⟨_, rfl⟩
  have h2 : 1 < (h : ℝ) * lam := by
    have := Nat.le_ceil (1 / lam)
    rw [div_le_iff₀ l0] at this
    rw [hh]; push_cast; linarith
  have h3 : 0 < (h : ℝ) := by rw [hh]; positivity
  refine ⟨lam / h, h, 2, by positivity, ?_, ?_⟩
  · rw [div_le_one h3]
    have : (1 : ℝ) ≤ h := by rw [hh]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / lam⌉₊]
    linarith
  intro V _ G C hC hG u hu
  have hm2 : (2 : ℝ) ≤ #C := by exact_mod_cast hC
  set m : ℝ := ((#C : ℕ) : ℝ) with hm
  have hl : lam / h * m * h = lam * m := by field_simp
  set A := lg_capa G.Adj C C u (lam / h * m) with hA
  have hAC : ∀ i, A i ⊆ C := fun i => by cases i <;> exact filter_subset _ _
  set U : ℕ → Finset V := fun i => (range (i + 1)).biUnion A with hU
  have hUC : ∀ i, U i ⊆ C := fun i => biUnion_subset.2 fun j _ => hAC j
  have k1 : ∀ i < h, ∀ v ∈ C, lam * m ≤ (#{x ∈ C | x ∈ U i ∧ G.Adj v x} : ℝ) →
      ∃ j ≤ i, v ∈ A (j + 1) := fun i hi v hv hc => by
    by_contra! c1
    have c2 : ∀ j ∈ range (i + 1), (#{x ∈ C | x ∈ A j ∧ G.Adj v x} : ℝ) < lam / h * m :=
      fun j hj => by
        by_contra! c3
        exact c1 j (by simpa [Nat.lt_succ_iff] using hj) (mem_filter.2 ⟨hv, c3⟩)
    have c3 : ({x ∈ C | x ∈ U i ∧ G.Adj v x} : Finset V) ⊆
        (range (i + 1)).biUnion fun j => {x ∈ C | x ∈ A j ∧ G.Adj v x} := fun x hx => by
      simp only [mem_filter, hU, mem_biUnion] at hx ⊢
      obtain ⟨d1, ⟨j, d2, d3⟩, d4⟩ := hx
      exact ⟨j, d2, d1, d3, d4⟩
    have c4 : (#{x ∈ C | x ∈ U i ∧ G.Adj v x} : ℝ) ≤
        ∑ j ∈ range (i + 1), (#{x ∈ C | x ∈ A j ∧ G.Adj v x} : ℝ) := by
      exact_mod_cast (card_le_card c3).trans card_biUnion_le
    have c5 := sum_lt_sum_of_nonempty (s := range (i + 1)) (by simp) c2
    rw [sum_const, card_range, nsmul_eq_mul] at c5
    have c6 : ((i + 1 : ℕ) : ℝ) * (lam / h * m) ≤ h * (lam / h * m) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) (by positivity)
    linarith
  have k2 : ∀ v ∈ C, q * m / 2 ≤ (#{x ∈ C | G.Adj v x} : ℝ) := fun v hv => by
    have c1 := hG {v} (singleton_subset_iff.2 hv)
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hv), card_singleton,
      Nat.cast_sub (by omega)] at c1
    have c2 : #{e ∈ ({v} : Finset V) ×ˢ (C \ {v}) | G.Adj e.1 e.2} ≤ #{x ∈ C | G.Adj v x} := by
      refine card_le_card_of_injOn Prod.snd (fun e he => ?_) fun e he e' he' hee => ?_
      · simp only [coe_filter, mem_product, mem_singleton, mem_sdiff, Set.mem_setOf_eq] at he ⊢
        exact ⟨he.1.2.1, he.1.1 ▸ he.2⟩
      · simp only [coe_filter, mem_product, mem_singleton, mem_sdiff, Set.mem_setOf_eq] at he he'
        exact Prod.ext (he.1.1.trans he'.1.1.symm) hee
    have c3 : (#{e ∈ ({v} : Finset V) ×ˢ (C \ {v}) | G.Adj e.1 e.2} : ℝ) ≤
      #{x ∈ C | G.Adj v x} := by exact_mod_cast c2
    push_cast at c1
    nlinarith
  have k3 : ∀ i < h, q * m / 4 ≤ (#(C \ U i) : ℝ) → (#(U i) : ℝ) + lam * m ≤ #(U (i + 1)) :=
    fun i hi hc => by
    rw [hlam]
    refine lg_crece G C (U i) (U (i + 1)) q h0 hG (by omega) (hUC i) ?_ (fun v hv hv' => ?_) ?_ hc
    · exact biUnion_subset_biUnion_of_subset_left _ (range_mono (by omega))
    · obtain ⟨j, hj, hj'⟩ := k1 i hi v hv (by rw [hlam]; exact hv')
      exact mem_biUnion.2 ⟨j + 1, by simp; omega, hj'⟩
    · refine (k2 u hu).trans (Nat.cast_le.2 (card_le_card ?_))
      exact subset_biUnion_of_mem A (x := 0) (by simp)
  obtain ⟨i, hi, hc⟩ : ∃ i < h, (#(C \ U i) : ℝ) < q * m / 4 := by
    by_contra! c1
    have c2 : ∀ n ≤ h, (n : ℝ) * (lam * m) ≤ #(U n) := fun n => by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have := ih (by omega)
        have := k3 n hn (c1 n hn)
        push_cast; linarith
    have c3 := c2 h le_rfl
    have c4 : (#(U h) : ℝ) ≤ m := Nat.cast_le.2 (card_le_card (hUC h))
    nlinarith
  refine ⟨A, fun v hv => (mem_filter.1 hv).2, fun i _ v hv => (mem_filter.1 hv).2, fun v hv => ?_⟩
  obtain ⟨j, hj, hj'⟩ := k1 i hi v hv (by
    have c1 : ({x ∈ C | G.Adj v x} : Finset V) ⊆ {x ∈ C | x ∈ U i ∧ G.Adj v x} ∪ (C \ U i) :=
      fun x hx => by
        simp only [mem_filter, mem_union, mem_sdiff] at hx ⊢
        by_cases c2 : x ∈ U i
        · exact Or.inl ⟨hx.1, c2, hx.2⟩
        · exact Or.inr ⟨hx.1, c2⟩
    have c2 : (#{x ∈ C | G.Adj v x} : ℝ) ≤ #{x ∈ C | x ∈ U i ∧ G.Adj v x} + #(C \ U i) := by
      exact_mod_cast (card_le_card c1).trans (card_union_le _ _)
    have c3 := k2 v hv
    have c4 : lam * m ≤ q / 4 * m := mul_le_mul_of_nonneg_right l1 (by positivity)
    linarith)
  exact ⟨j, by omega, hj'⟩

theorem liga_poda {V : Type} (R R' : V → V → Prop) (C B B' : Finset V) (z l : ℝ) (h : ℕ)
    (h0 : 0 ≤ l * z) (hL : Liga R C B z l h) (hB : B' ⊆ B) (hc : (#(B \ B') : ℝ) ≤ l * z / 4)
    (hR : ∀ v, (#{x ∈ B | R v x ∧ ¬ R' v x} : ℝ) ≤ l * z / 4) : Liga R' C B' z (l / 4) h := by
  intro u hu
  obtain ⟨A, a1, a2, a3⟩ := hL u hu
  refine ⟨fun i => i.casesOn {v ∈ A 0 | R' u v} fun i => A (i + 1), fun v hv => (mem_filter.1 hv).2,
    fun i hi v hv => ?_, a3⟩
  have b1 := a2 i hi v hv
  have b2 : ({x ∈ B | x ∈ A i ∧ R v x} : Finset V) ⊆
      ({x ∈ B' | x ∈ (i.casesOn {v ∈ A 0 | R' u v} fun i => A (i + 1) : Finset V) ∧ R' v x} ∪
        (B \ B')) ∪ ({x ∈ B | R v x ∧ ¬ R' v x} ∪ {x ∈ B | R u x ∧ ¬ R' u x}) := fun x hx => by
    simp only [mem_filter, mem_union, mem_sdiff] at hx ⊢
    by_cases c1 : x ∈ B'
    · by_cases c2 : R' v x
      · rcases i with _ | i
        · by_cases c3 : R' u x
          · exact Or.inl (Or.inl ⟨c1, by simp [hx.2.1, c3], c2⟩)
          · exact Or.inr (Or.inr ⟨hx.1, a1 x hx.2.1, c3⟩)
        · exact Or.inl (Or.inl ⟨c1, hx.2.1, c2⟩)
      · exact Or.inr (Or.inl ⟨hx.1, hx.2.2, c2⟩)
    · exact Or.inl (Or.inr ⟨hx.1, c1⟩)
  have b3 := (card_le_card b2).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) (card_union_le _ _)))
  have b4 : (#{x ∈ B | x ∈ A i ∧ R v x} : ℝ) ≤
      (#{x ∈ B' | x ∈ (i.casesOn {v ∈ A 0 | R' u v} fun i => A (i + 1) : Finset V) ∧ R' v x} +
        #(B \ B')) + (#{x ∈ B | R v x ∧ ¬ R' v x} + #{x ∈ B | R u x ∧ ¬ R' u x}) := by
    exact_mod_cast b3
  have b5 := hR v
  have b6 := hR u
  linarith

noncomputable def lg_W {V : Type} (R : V → V → Prop) (B : Finset V) (u : V) : ℕ → V → ℝ
  | 0, v => if R u v then 1 else 0
  | i + 1, v => ∑ x ∈ B with R v x, lg_W R B u i x

theorem lg_W_nn {V : Type} (R : V → V → Prop) (B : Finset V) (u : V) (i : ℕ) :
    ∀ v, 0 ≤ lg_W R B u i v := by
  induction i with
  | zero => intro v; rw [lg_W]; split_ifs <;> simp
  | succ i ih => intro v; rw [lg_W]; exact sum_nonneg fun x _ => ih x

theorem lg_W_le {V : Type} (R : V → V → Prop) (B : Finset V) (u : V) (m : ℝ) (hm : (#B : ℝ) ≤ m)
    (i : ℕ) : ∀ v, lg_W R B u i v ≤ m ^ i := by
  have m0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  induction i with
  | zero => intro v; rw [lg_W]; split_ifs <;> simp
  | succ i ih =>
    intro v; rw [lg_W]
    refine (sum_le_sum fun x _ => ih x).trans ?_
    rw [sum_const, nsmul_eq_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le _ _)).trans hm) (by positivity)

theorem lg_W_ge {V : Type} (R : V → V → Prop) (B : Finset V) (u : V) (t : ℝ) (ht : 0 ≤ t) (h : ℕ)
    (A : ℕ → Finset V) (h0 : ∀ v ∈ A 0, R u v)
    (hA : ∀ i < h, ∀ v ∈ A (i + 1), t ≤ (#{x ∈ B | x ∈ A i ∧ R v x} : ℝ)) (i : ℕ) :
    i ≤ h → ∀ v ∈ A i, t ^ i ≤ lg_W R B u i v := by
  induction i with
  | zero => intro _ v hv; rw [lg_W, ite_eq_left (h0 v hv), pow_zero]
  | succ i ih =>
    intro hi v hv
    rw [lg_W, pow_succ']
    calc t * t ^ i ≤ #{x ∈ B | x ∈ A i ∧ R v x} * t ^ i :=
          mul_le_mul_of_nonneg_right (hA i hi v hv) (by positivity)
      _ = ∑ x ∈ B with x ∈ A i ∧ R v x, t ^ i := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B with x ∈ A i ∧ R v x, lg_W R B u i x :=
          sum_le_sum fun x hx => ih (by omega) x (mem_filter.1 hx).2.1
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => lg_W_nn R B u i x
          rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩

theorem lg_W_pre {V : Type} (R : V → V → Prop) (hs : ∀ u v, R u v → R v u) (B : Finset V) (u : V)
    (i : ℕ) : ∀ v, lg_W R B u (i + 1) v = ∑ y ∈ B with R u y, lg_W R B y i v := by
  induction i with
  | zero =>
    intro v
    simp only [lg_W, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have a1 : R v x ↔ R x v := ⟨hs _ _, hs _ _⟩
    by_cases a2 : R u x <;> by_cases a3 : R x v <;> simp [a1, a2, a3]
  | succ i ih =>
    intro v
    rw [lg_W, sum_congr rfl fun x _ => ih x, sum_comm]
    rfl

theorem lg_W_capa {V : Type} [Fintype V] (R : V → V → Prop) (B : Finset V) (u : V) (m l : ℝ)
    (hm : (#B : ℝ) ≤ m) (hl : 0 ≤ l) (i : ℕ) :
    ∀ v, v ∉ lg_capa R univ B u (l * m) i → lg_W R B u i v ≤ i * l * m ^ i := by
  have m0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  induction i with
  | zero =>
    intro v hv
    have : ¬ R u v := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
    simp [lg_W, this]
  | succ i ih =>
    intro v hv
    have a1 : (#{x ∈ B | x ∈ lg_capa R univ B u (l * m) i ∧ R v x} : ℝ) < l * m := by
      by_contra! h; exact hv (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [lg_W]
    calc ∑ x ∈ B with R v x, lg_W R B u i x
        ≤ ∑ x ∈ B with R v x, ((if x ∈ lg_capa R univ B u (l * m) i then m ^ i else 0) +
            i * l * m ^ i) := by
          refine sum_le_sum fun x _ => ?_
          have : 0 ≤ i * l * m ^ i := by positivity
          split_ifs with h
          · have := lg_W_le R B u m hm i x; linarith
          · have := ih x h; linarith
      _ = #{x ∈ B | x ∈ lg_capa R univ B u (l * m) i ∧ R v x} * m ^ i +
            #{x ∈ B | R v x} * (i * l * m ^ i) := by
          rw [sum_add_distrib, ← sum_filter, filter_filter, sum_const, sum_const, nsmul_eq_mul,
            nsmul_eq_mul]
          simp only [and_comm]
      _ ≤ l * m * m ^ i + m * (i * l * m ^ i) := by
          have : (#{x ∈ B | R v x} : ℝ) ≤ m := (Nat.cast_le.2 (card_filter_le _ _)).trans hm
          gcongr
      _ = _ := by push_cast; ring

theorem lg_palomar {V : Type} (N M : Finset V) (h : ℕ) (b : ℝ) (hb : 0 < b) (hN : b ≤ #N)
    (hM : b ≤ #M) (f : ℕ → V → V → ℝ) (h0 : ∀ j y z, 0 ≤ f j y z)
    (hf : ∀ y ∈ N, ∀ z ∈ M, ∃ j < h, b ^ (j + 1) ≤ f j y z) :
    ∃ j < h, b ^ (j + 3) / (h + 1) ≤ ∑ z ∈ M, ∑ y ∈ N, f j y z := by
  by_contra! hc
  have a1 : ∀ z ∈ M, ∀ y ∈ N, 1 ≤ ∑ j ∈ range h, f j y z / b ^ (j + 1) := fun z hz y hy => by
    obtain ⟨j, hj, hj'⟩ := hf y hy z hz
    refine le_trans ?_ (single_le_sum (f := fun j => f j y z / b ^ (j + 1))
      (fun j _ => div_nonneg (h0 j y z) (by positivity)) (mem_range.2 hj))
    exact (one_le_div (by positivity)).2 hj'
  have a2 : b * b ≤ ∑ z ∈ M, ∑ y ∈ N, ∑ j ∈ range h, f j y z / b ^ (j + 1) := by
    calc b * b ≤ #M * #N := by gcongr
      _ = ∑ z ∈ M, ∑ y ∈ N, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => sum_le_sum fun y hy => a1 z hz y hy
  have a3 : ∑ z ∈ M, ∑ y ∈ N, ∑ j ∈ range h, f j y z / b ^ (j + 1) =
      ∑ j ∈ range h, (∑ z ∈ M, ∑ y ∈ N, f j y z) / b ^ (j + 1) := by
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
    simp only [sum_div]
  have a4 : ∑ j ∈ range h, (∑ z ∈ M, ∑ y ∈ N, f j y z) / b ^ (j + 1) ≤
      ∑ _j ∈ range h, b * b / (h + 1) := by
    refine sum_le_sum fun j hj => ?_
    rw [div_le_iff₀ (by positivity)]
    refine (hc j (mem_range.1 hj)).le.trans_eq ?_
    field_simp
    ring
  rw [a3] at a2
  have a5 := a2.trans a4
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at a5
  nlinarith [mul_pos hb hb]

theorem liga_suma (l μ : ℝ) (h : ℕ) (h0 : 0 < l) (h1 : 0 < μ) :
    ∃ (l' : ℝ) (m₀ : ℕ), 0 < l' ∧ l' ≤ l ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (C B X : Finset V), m₀ ≤ #C → B ⊆ C → Liga G.Adj C B #C l h →
      (∀ v ∈ X, μ * (#C : ℝ) ≤ (#{u ∈ B | G.Adj v u} : ℝ)) →
      Liga G.Adj (C ∪ X) B #C l' (h + 2) := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = min μ (min l 1) := ⟨_, rfl⟩
  have n0 : 0 < ν := hν ▸ lt_min h1 (lt_min h0 one_pos)
  have n1 : ν ≤ μ := hν ▸ min_le_left _ _
  have n2 : ν ≤ l := hν ▸ (min_le_right _ _).trans (min_le_left _ _)
  have n3 : ν ≤ 1 := hν ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨l', hl'⟩ : ∃ l', l' = ν ^ (h + 2) / (2 * (h + 1) * (h + 2)) := ⟨_, rfl⟩
  have l0 : 0 < l' := by rw [hl']; positivity
  refine ⟨l', 1, l0, ?_, ?_⟩
  · rw [hl', div_le_iff₀ (by positivity)]
    have a1 : ν ^ (h + 2) ≤ ν := by simpa using pow_le_pow_of_le_one n0.le n3 (show 1 ≤ h + 2 by omega)
    have a2 : (1 : ℝ) ≤ 2 * (h + 1) * (h + 2) := by
      have : (0 : ℝ) ≤ h := by positivity
      nlinarith
    exact (a1.trans n2).trans (le_mul_of_one_le_right h0.le a2)
  intro V _ G C B X hC hB hL hX
  have hm : (0 : ℝ) < #C := by exact_mod_cast hC
  set m : ℝ := ((#C : ℕ) : ℝ) with hm'
  have hBm : (#B : ℝ) ≤ m := Nat.cast_le.2 (card_le_card hB)
  have hs : ∀ u v, G.Adj u v → G.Adj v u := fun u v h => h.symm
  have deg : ∀ v ∈ C ∪ X, ν * m ≤ (#{x ∈ B | G.Adj v x} : ℝ) := fun v hv => by
    rcases mem_union.1 hv with hv | hv
    · exact (mul_le_mul_of_nonneg_right n2 hm.le).trans (lg_grado hL (by positivity) hv)
    · exact (mul_le_mul_of_nonneg_right n1 hm.le).trans (hX v hv)
  intro u hu
  refine ⟨lg_capa G.Adj univ B u (l' * m), fun v hv => (mem_filter.1 hv).2,
    fun i _ v hv => (mem_filter.1 hv).2, fun v hv => ?_⟩
  obtain ⟨j, hj, hj'⟩ := lg_palomar {y ∈ B | G.Adj u y} {z ∈ B | G.Adj v z} h (ν * m)
    (by positivity) (deg u hu) (deg v hv) (fun j y z => lg_W G.Adj B y (j + 1) z)
    (fun j y z => lg_W_nn _ _ _ _ _) (fun y hy z hz => by
      obtain ⟨A, a1, a2, a3⟩ := hL y (hB (mem_filter.1 hy).1)
      obtain ⟨i, hi, hz'⟩ := a3 z (hB (mem_filter.1 hz).1)
      refine ⟨i, hi, le_trans ?_ (lg_W_ge G.Adj B y (l * m) (by positivity) h A a1 a2 (i + 1) hi z hz')⟩
      gcongr)
  refine ⟨j + 2, by omega, ?_⟩
  by_contra hc
  have c1 := lg_W_capa G.Adj B u m l' hBm l0.le (j + 2 + 1) v hc
  rw [lg_W, sum_congr rfl fun z _ => lg_W_pre G.Adj hs B u (j + 1) z] at c1
  have c2 := hj'.trans c1
  have c3 : ν ^ (h + 2) ≤ ν ^ (j + 3) := pow_le_pow_of_le_one n0.le n3 (by omega)
  have c4 : ((j + 2 + 1 : ℕ) : ℝ) * l' ≤ ν ^ (j + 3) / (h + 1) / 2 := by
    have d1 : ((j + 2 + 1 : ℕ) : ℝ) ≤ h + 2 := by exact_mod_cast (by omega : j + 2 + 1 ≤ h + 2)
    calc ((j + 2 + 1 : ℕ) : ℝ) * l' ≤ (h + 2) * l' := by gcongr
      _ = ν ^ (h + 2) / (h + 1) / 2 := by rw [hl']; field_simp
      _ ≤ _ := by gcongr
  have c5 : (ν * m) ^ (j + 3) / (h + 1) = ν ^ (j + 3) / (h + 1) * m ^ (j + 3) := by
    rw [mul_pow]; ring
  have c6 : 0 < ν ^ (j + 3) / (h + 1) * m ^ (j + 3) := by positivity
  have c7 : ((j + 2 + 1 : ℕ) : ℝ) * l' * m ^ (j + 2 + 1) ≤
      ν ^ (j + 3) / (h + 1) / 2 * m ^ (j + 3) := mul_le_mul_of_nonneg_right c4 (by positivity)
  rw [c5] at c2
  linarith

theorem lg_cola (c : ℝ) (h : ℕ) (hc : 0 < c) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    (4 * h * (m : ℝ) ^ 2 + 1) * (2 * Real.exp (-(c * m))) < 1 := by
  have a1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (8 * h / c ^ 2)
  have a2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2
  have a3 := (a1.add a2).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simp only [mul_zero, add_zero] at a3
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (a3.eventually_lt_const one_pos)
  refine ⟨n + 1, by omega, fun m hm => (hn m (by omega)).trans_le' (le_of_eq ?_)⟩
  simp only [Function.comp]
  field_simp
  ring

theorem lg_muestra {V J : Type} [Fintype V] [Fintype J] (S : J → Finset V) (D M : ℝ) (hM : 0 < M)
    (hS : ∀ j, (#(S j) : ℝ) / 16 ≤ M) (hD : 0 ≤ D) (hDM : D ≤ 2 * M)
    (h : Fintype.card J * (2 * Real.exp (-(D ^ 2 / (4 * M)))) < 1) :
    ∃ F : Finset V, ∀ j, |(#{x ∈ S j | x ∈ F} : ℝ) - #(S j) / 16| < D := by
  let q : V → Bool → ℝ := fun _ b => if b then 1 / 16 else 15 / 16
  let X : J → V → Bool → ℝ := fun j v b => if v ∈ S j ∧ b = true then 1 else 0
  have q0 : ∀ v b, 0 ≤ q v b := fun v b => by simp only [q]; split_ifs <;> norm_num
  have q1 : ∀ v, ∑ b, q v b = 1 := fun v => by simp [q]; norm_num
  have e1 : ∀ j, ∑ v, ∑ b, q v b * X j v b = #(S j) / 16 := fun j => by
    have : ∀ v, ∑ b, q v b * X j v b = if v ∈ S j then 1 / 16 else 0 := fun v => by simp [q, X]
    rw [sum_congr rfl fun v _ => this v, ← sum_filter, sum_const, nsmul_eq_mul,
      show ({v | v ∈ S j} : Finset V) = S j by ext; simp]
    ring
  obtain ⟨ω, -, hω⟩ := exists_good q q0 q1
    (fun j ω => D ≤ |∑ v, X j v (ω v) - ∑ v, ∑ b, q v b * X j v b|)
    (2 * Real.exp (-(D ^ 2 / (4 * M)))) (fun j => chernoff q q0 q1 (X j)
      (fun v b => by simp only [X]; split_ifs <;> simp)
      (fun v b => by simp only [X]; split_ifs <;> simp) M D hM (by rw [e1]; exact hS j) hD hDM) h
  refine ⟨({v | ω v = true} : Finset V), fun j => ?_⟩
  have h1 := not_le.1 (hω j)
  rw [e1] at h1
  have h2 : ∑ v, X j v (ω v) = #{x ∈ S j | x ∈ ({v | ω v = true} : Finset V)} := by
    simp only [X]
    rw [← Nat.cast_one, ← Nat.cast_zero (R := ℝ)]
    simp only [← Nat.cast_ite, ← Nat.cast_sum]
    rw [← card_filter]
    congr 2
    ext v; simp
  rwa [h2] at h1

theorem liga_azar (l : ℝ) (h : ℕ) (h0 : 0 < l) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (R : V → V → Prop) (C B E : Finset V) (e : ℕ), m₀ ≤ #C →
      Fintype.card V ≤ 2 * #C → B ⊆ C → E ⊆ B → e ≤ #E → #E ≤ 8 * e + 8 →
      Liga R C B #C l h →
      ∃ E' ⊆ E, #E' = e ∧ Liga R C ((B \ E) ∪ E') #C (l / 64) h := by
  obtain ⟨m₀, hm0, hcola⟩ := lg_cola (l ^ 2 / 4096) h (by positivity)
  refine ⟨m₀, fun V _ R C B E e hC hV hB hE he he' hL => ?_⟩
  have hC1 : 0 < #C := by omega
  have hm : (0 : ℝ) < #C := by exact_mod_cast hC1
  have hfin := hcola #C hC
  set m : ℝ := ((#C : ℕ) : ℝ) with hm'
  have hlm : 0 < l * m := by positivity
  have hEm : (#E : ℝ) ≤ m := Nat.cast_le.2 (card_le_card (hE.trans hB))
  have l1 : l ≤ 1 := by
    obtain ⟨u, hu⟩ := card_pos.1 hC1
    have a1 := (lg_grado hL hlm hu).trans (Nat.cast_le.2 ((card_filter_le _ _).trans
      (card_le_card hB)))
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact a1) hm
  choose! A a1 a2 a3 using hL
  suffices hs : ∃ E' ⊆ E, #E' = e ∧ ∀ u ∈ C, ∀ i < h, ∀ v ∈ A u (i + 1),
      l / 64 * m ≤ (#{x ∈ B \ E ∪ E' | x ∈ A u i ∧ R v x} : ℝ) by
    obtain ⟨E', b1, b2, b3⟩ := hs
    exact ⟨E', b1, b2, fun u hu => ⟨A u, a1 u hu, b3 u hu, a3 u hu⟩⟩
  have parte : ∀ u ∈ C, ∀ i < h, ∀ v ∈ A u (i + 1), l * m ≤
      (#{x ∈ B \ E | x ∈ A u i ∧ R v x} : ℝ) + #{x ∈ E | x ∈ A u i ∧ R v x} := fun u hu i hi v hv => by
    refine (a2 u hu i hi v hv).trans ?_
    have b1 : ({x ∈ B | x ∈ A u i ∧ R v x} : Finset V) ⊆
        {x ∈ B \ E | x ∈ A u i ∧ R v x} ∪ {x ∈ E | x ∈ A u i ∧ R v x} := fun x hx => by
      simp only [mem_filter, mem_union, mem_sdiff] at hx ⊢
      by_cases b2 : x ∈ E
      · exact Or.inr ⟨b2, hx.2⟩
      · exact Or.inl ⟨⟨hx.1, b2⟩, hx.2⟩
    exact_mod_cast (card_le_card b1).trans (card_union_le _ _)
  have sube : ∀ (E' : Finset V) (u : V) (i : ℕ) (v : V),
      (#{x ∈ B \ E | x ∈ A u i ∧ R v x} : ℝ) ≤ #{x ∈ B \ E ∪ E' | x ∈ A u i ∧ R v x} :=
    fun E' u i v =>
    Nat.cast_le.2 (card_le_card (filter_subset_filter _ subset_union_left))
  by_cases hc : (#E : ℝ) < l * m / 2
  · obtain ⟨E', b1, b2⟩ := exists_subset_card_eq he
    refine ⟨E', b1, b2, fun u hu i hi v hv => ?_⟩
    have c1 := parte u hu i hi v hv
    have c2 : (#{x ∈ E | x ∈ A u i ∧ R v x} : ℝ) ≤ #E := Nat.cast_le.2 (card_filter_le _ _)
    have c3 := sube E' u i v
    linarith
  rw [not_lt] at hc
  let S : Option (V × Fin h × V) → Finset V := fun j => j.elim E
    fun j => {x ∈ E | x ∈ A j.1 j.2.1 ∧ R j.2.2 x}
  have hSE : ∀ j, S j ⊆ E := by
    rintro (_ | j)
    · exact Subset.refl _
    · exact filter_subset _ _
  obtain ⟨F, hF⟩ := lg_muestra S (l * m / 32) m hm (fun j => by
      have : (#(S j) : ℝ) ≤ m := (Nat.cast_le.2 (card_le_card (hSE j))).trans hEm
      linarith) (by positivity) (by nlinarith) (by
      refine lt_of_le_of_lt ?_ hfin
      have b1 : (l * m / 32) ^ 2 / (4 * m) = l ^ 2 / 4096 * m := by field_simp; norm_num
      rw [b1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have b2 : (Fintype.card V : ℝ) ≤ 2 * m := by
        have : ((Fintype.card V : ℕ) : ℝ) ≤ ((2 * #C : ℕ) : ℝ) := Nat.cast_le.2 hV
        push_cast at this; exact this
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      push_cast
      calc (Fintype.card V * (h * Fintype.card V) + 1 : ℝ) ≤ 2 * m * (h * (2 * m)) + 1 := by gcongr
        _ = _ := by ring)
  have d1 : #{x ∈ E | x ∈ F} ≤ e := by
    have b1 := (abs_lt.1 (hF none)).2
    simp only [S, Option.elim] at b1
    have b2 : (#E : ℝ) ≤ 8 * e + 8 := by exact_mod_cast he'
    have b3 : (#{x ∈ E | x ∈ F} : ℝ) < e + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast b3)
  obtain ⟨E', b1, b2, b3⟩ := exists_subsuperset_card_eq (filter_subset _ _) d1 he
  refine ⟨E', b2, b3, fun u hu i hi v hv => ?_⟩
  have c1 := parte u hu i hi v hv
  have c3 := sube E' u i v
  by_cases c4 : l * m / 64 ≤ (#{x ∈ B \ E | x ∈ A u i ∧ R v x} : ℝ)
  · linarith
  · have c5 := (abs_lt.1 (hF (some (u, ⟨i, hi⟩, v)))).1
    simp only [S, Option.elim] at c5
    have c6 : (#{x ∈ {x ∈ E | x ∈ A u i ∧ R v x} | x ∈ F} : ℝ) ≤
        #{x ∈ B \ E ∪ E' | x ∈ A u i ∧ R v x} := by
      refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
      simp only [mem_filter, mem_union] at hx ⊢
      exact ⟨Or.inr (b1 (mem_filter.2 ⟨hx.1.1, hx.2⟩)), hx.1.2⟩
    linarith

theorem lg_sube {V : Type} (R : V → V → Prop) (hs : ∀ u v, R u v → R v u) (B : Finset V)
    (t : ℝ) (h : ℕ) (u : V) (A : ℕ → Finset V) (h0 : ∀ v ∈ A 0, R u v)
    (hA : ∀ i < h, ∀ v ∈ A (i + 1), t ≤ (#{x ∈ B | x ∈ A i ∧ R v x} : ℝ)) (i : ℕ) :
    i < h → ∀ v ∈ A (i + 1), ∀ F : Finset V, (#F + i + 1 : ℝ) ≤ t →
      ∃ w : List V, w ≠ [] ∧ w.length = i + 1 ∧ w.Nodup ∧ (∀ x ∈ w, x ∈ B ∧ x ∉ F) ∧
        List.IsChain R (u :: w ++ [v]) := by
  induction i with
  | zero =>
    intro hi v hv F hF
    have b1 := hF.trans (hA 0 hi v hv)
    obtain ⟨x, hx, hxF⟩ := exists_mem_notMem_of_card_lt_card
      (s := F) (t := {x ∈ B | x ∈ A 0 ∧ R v x}) (by
        have : (#F : ℝ) < #{x ∈ B | x ∈ A 0 ∧ R v x} := by push_cast at b1; linarith
        exact_mod_cast this)
    rw [mem_filter] at hx
    exact ⟨[x], by simp, by simp, by simp, by simp [hx.1, hxF], by
      simp [h0 x hx.2.1, hs _ _ hx.2.2]⟩
  | succ i ih =>
    intro hi v hv F hF
    have b1 := hF.trans (hA (i + 1) hi v hv)
    push_cast at hF b1
    obtain ⟨x, hx, hxF⟩ := exists_mem_notMem_of_card_lt_card
      (s := F) (t := {x ∈ B | x ∈ A (i + 1) ∧ R v x}) (by
        have : (#F : ℝ) < #{x ∈ B | x ∈ A (i + 1) ∧ R v x} := by
          have := Nat.cast_nonneg (α := ℝ) i
          linarith
        exact_mod_cast this)
    rw [mem_filter] at hx
    obtain ⟨w, w1, w2, w3, w4, w5⟩ := ih (by omega) x hx.2.1 (insert x F) (by
      rw [card_insert_of_notMem hxF]; push_cast; linarith)
    refine ⟨w ++ [x], by simp, by simp [w2], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨w3, by simp, fun a ha b hb => ?_⟩
      rintro rfl
      exact (w4 a ha).2 (by simp [List.mem_singleton.1 hb])
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨(w4 y hy).1, fun h => (w4 y hy).2 (mem_insert_of_mem h)⟩
      · rw [List.mem_singleton.1 hy]; exact ⟨hx.1, hxF⟩
    · have := List.isChain_append_cons_cons (R := R) (b := x) (c := v) (l₁ := u :: w) (l₂ := [])
      simp only [List.cons_append, List.append_assoc, List.nil_append] at this w5 ⊢
      exact this.2 ⟨w5, hs _ _ hx.2.2, by simp⟩

theorem camino {V : Type} (R : V → V → Prop) (hs : ∀ u v, R u v → R v u) (C B : Finset V)
    (z l : ℝ) (h : ℕ) (hL : Liga R C B z l h) (Φ : Finset V) (hΦ : (#Φ + h + 2 : ℝ) ≤ l * z)
    (u v : V) (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    ∃ w : List V, w ≠ [] ∧ w.length ≤ h ∧ (u :: w ++ [v]).Nodup ∧ (∀ x ∈ w, x ∈ B ∧ x ∉ Φ) ∧
      List.IsChain R (u :: w ++ [v]) := by
  obtain ⟨A, a1, a2, a3⟩ := hL u hu
  obtain ⟨i, hi, hvi⟩ := a3 v hv
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := lg_sube R hs B (l * z) h u A a1 a2 i hi v hvi
    (insert u (insert v Φ)) (by
      have b1 : (#(insert u (insert v Φ)) : ℝ) ≤ #Φ + 2 := by
        exact_mod_cast (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
      have b2 : (i + 1 : ℝ) ≤ h := by exact_mod_cast hi
      linarith)
  refine ⟨w, w1, by omega, ?_, fun x hx => ⟨(w4 x hx).1, fun h => (w4 x hx).2 (by simp [h])⟩, w5⟩
  have c1 : u ∉ w := fun h => (w4 u h).2 (by simp)
  have c2 : v ∉ w := fun h => (w4 v h).2 (by simp)
  rw [List.nodup_append]
  refine ⟨List.nodup_cons.2 ⟨c1, w3⟩, by simp, fun a ha b hb => ?_⟩
  rintro rfl
  rw [List.mem_singleton.1 hb] at ha
  rcases List.mem_cons.1 ha with h | h
  · exact huv h.symm
  · exact c2 h

theorem lg_largo {V : Type} (R : V → V → Prop) (hs : ∀ u v, R u v → R v u) (C B : Finset V)
    (z l : ℝ) (h : ℕ) (hL : Liga R C B z l h) (hBC : B ⊆ C) (hB : l * z ≤ (#B : ℝ)) (v : V)
    (hv : v ∈ C) (t : ℕ) : ∀ (Φ : Finset V) (u : V), (#Φ + (t + 1) * (h + 1) + 4 : ℝ) ≤ l * z →
      u ∈ C → u ≠ v → u ∉ Φ → v ∉ Φ → ∃ w : List V, t ≤ w.length ∧ (u :: w ++ [v]).Nodup ∧
        (∀ x ∈ w, x ∈ B ∧ x ∉ Φ) ∧ List.IsChain R (u :: w ++ [v]) := by
  induction t with
  | zero =>
    intro Φ u hΦ hu huv h1 h2
    obtain ⟨w, -, -, w3, w4, w5⟩ := camino R hs C B z l h hL Φ (by push_cast at hΦ; linarith)
      u v hu hv huv
    exact ⟨w, Nat.zero_le _, w3, w4, w5⟩
  | succ t ih =>
    intro Φ u hΦ hu huv h1 h2
    push_cast at hΦ
    have p1 : (0 : ℝ) ≤ t * (h + 1) := by positivity
    have p2 : (0 : ℝ) ≤ h := by positivity
    have b1 : (#(insert u (insert v Φ)) : ℝ) ≤ #Φ + 2 := by
      exact_mod_cast (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
    obtain ⟨x, hx, hxF⟩ := exists_mem_notMem_of_card_lt_card
      (s := insert u (insert v Φ)) (t := B) (by
        have : (#(insert u (insert v Φ)) : ℝ) < #B := by linarith
        exact_mod_cast this)
    simp only [mem_insert, not_or] at hxF
    obtain ⟨w, w1, w2, w3, w4, w5⟩ := camino R hs C B z l h hL (insert v Φ) (by
      have : (#(insert v Φ) : ℝ) ≤ #Φ + 1 := by exact_mod_cast card_insert_le _ _
      linarith) u x hu (hBC hx) (Ne.symm hxF.1)
    have b2 : (#(Φ ∪ (u :: w).toFinset) : ℝ) ≤ #Φ + (h + 1) := by
      have : #(Φ ∪ (u :: w).toFinset) ≤ #Φ + (h + 1) := (card_union_le _ _).trans
        (Nat.add_le_add_left ((List.toFinset_card_le _).trans (by simpa using w2)) _)
      exact_mod_cast this
    have b3 := List.nodup_append.1 w3
    have b4 : x ∉ u :: w := fun h => b3.2.2 x h x (by simp) rfl
    have b5 : v ∉ u :: w := fun h => by
      rcases List.mem_cons.1 h with h | h
      · exact huv h.symm
      · exact (w4 v h).2 (mem_insert_self _ _)
    obtain ⟨w', y1, y2, y3, y4⟩ := ih (Φ ∪ (u :: w).toFinset) x (by linarith) (hBC hx) hxF.2.1
      (by simp only [mem_union, List.mem_toFinset, not_or]; exact ⟨hxF.2.2, b4⟩)
      (by simp only [mem_union, List.mem_toFinset, not_or]; exact ⟨h2, b5⟩)
    have e1 : u :: (w ++ x :: w') ++ [v] = (u :: w) ++ (x :: w' ++ [v]) := by simp
    refine ⟨w ++ x :: w', by simp; omega, ?_, ?_, ?_⟩
    · rw [e1, List.nodup_append]
      refine ⟨b3.1, y2, fun a ha b hb => ?_⟩
      rintro rfl
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | hb | rfl
      · exact b4 ha
      · exact (y3 a hb).2 (mem_union_right _ (List.mem_toFinset.2 ha))
      · exact b5 ha
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨(w4 y hy).1, fun h => (w4 y hy).2 (mem_insert_of_mem h)⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hx, hxF.2.2⟩
        · exact ⟨(y3 y hy).1, fun h => (y3 y hy).2 (mem_union_left _ h)⟩
    · rw [e1]
      have := List.isChain_split (R := R) (c := x) (l₁ := u :: w) (l₂ := w' ++ [v])
      exact this.2 ⟨w5, y4⟩

theorem lg_hueco {V : Type} (N : V → Prop) : ∀ L : List V,
    (∀ A x y B, L = A ++ x :: y :: B → ¬ (N x ∧ N y)) →
      L.length ≤ 2 * L.countP (fun x => ¬ N x) + 1
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: L, h => by
    have h1 := lg_hueco N L fun A a b B e => h (x :: y :: A) a b B (by simp [e])
    have h2 := h [] x y L rfl
    simp only [List.length_cons, List.countP_cons, decide_not] at h1 ⊢
    by_cases hx : N x
    · have hy : ¬ N y := fun hy => h2 ⟨hx, hy⟩
      simp [hx, hy]; omega
    · simp [hx]; omega

theorem lg_mete {V : Type} (R : V → V → Prop) (hs : ∀ u v, R u v → R v u) (C : Finset V)
    (s : ℕ) (u v d : V) (w : List V) (h1 : (u :: w ++ [v]).Nodup)
    (h2 : List.IsChain R (u :: w ++ [v])) (h3 : ∀ x ∈ u :: w ++ [v], x ∈ C)
    (h4 : d ∉ u :: w ++ [v]) (h5 : #{x ∈ C | x ≠ d ∧ ¬ R d x} ≤ s) (h6 : 2 * s ≤ w.length) :
    ∃ w' : List V, w'.Perm (d :: w) ∧ List.IsChain R (u :: w' ++ [v]) := by
  have b1 : ¬ ∀ A x y B, u :: w ++ [v] = A ++ x :: y :: B → ¬ (R d x ∧ R d y) := fun h => by
    have c1 := lg_hueco (R d) _ h
    have c2 : (u :: w ++ [v]).countP (fun x => ¬ R d x) ≤ s := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h1.filter _)]
      refine (card_le_card fun x hx => ?_).trans h5
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      rw [mem_filter]
      exact ⟨h3 x hx.1, fun h => h4 (h ▸ hx.1), hx.2⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at c1
    omega
  push Not at b1
  obtain ⟨A, x, y, B, e, hx, hy⟩ := b1
  rw [e] at h2
  obtain ⟨c1, -, c2⟩ := List.isChain_append_cons_cons.1 h2
  have c3 : List.IsChain R (A ++ x :: d :: y :: B) :=
    List.isChain_append_cons_cons.2 ⟨c1, hs _ _ hx, List.isChain_cons_cons.2 ⟨hy, c2⟩⟩
  rcases A with _ | ⟨a, A⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    refine ⟨d :: w, List.Perm.refl _, ?_⟩
    simp only [List.nil_append] at c3
    simpa [e] using c3
  · simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rcases B.eq_nil_or_concat with rfl | ⟨B, b, rfl⟩
    · have e' : w ++ [v] = (A ++ [x]) ++ [y] := by simpa using e
      obtain ⟨rfl, e2⟩ := List.append_inj' e' rfl
      obtain rfl : v = y := by simpa using e2
      refine ⟨A ++ [x] ++ [d], ?_, by simpa using c3⟩
      exact List.perm_append_singleton _ _
    · have e' : w ++ [v] = (A ++ x :: y :: B) ++ [b] := by simpa using e
      obtain ⟨rfl, e2⟩ := List.append_inj' e' rfl
      obtain rfl : v = b := by simpa using e2
      refine ⟨A ++ x :: d :: y :: B, ?_, by simpa using c3⟩
      have : (A ++ [x] ++ d :: (y :: B)).Perm (d :: (A ++ [x] ++ y :: B)) := List.perm_middle
      simpa using this

theorem tramo (l : ℝ) (h : ℕ) (h0 : 0 < l) (h1 : l ≤ 1) :
    ∃ (ζ : ℝ) (z₀ : ℕ), 0 < ζ ∧ ∀ (V : Type) [Fintype V] (R : V → V → Prop) (C B D Φ : Finset V)
      (z : ℕ), z₀ ≤ z → (∀ u v, R u v → R v u) → B ⊆ C → D ⊆ C → Liga R C B z l h →
      (∀ d ∈ D, (#{u ∈ C | u ≠ d ∧ ¬ R d u} : ℝ) ≤ ζ * z) → (#Φ : ℝ) ≤ ζ * z →
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → u ∉ Φ → v ∉ Φ →
        ∃ w : List V, (u :: w ++ [v]).Nodup ∧ List.IsChain R (u :: w ++ [v]) ∧
          (∀ x ∈ w, x ∉ Φ ∧ (x ∈ B ∨ x ∈ D)) ∧ ∀ d ∈ D, d ∉ Φ → d ∈ u :: w ++ [v] := by
  have p2 : (0 : ℝ) ≤ h := by positivity
  refine ⟨l / (8 * (h + 1)), ⌈(4 * h + 20) / l⌉₊, by positivity, ?_⟩
  intro V _ R C B D Φ z hz hs hBC hDC hL hD hΦ u hu v hv huv hu' hv'
  set ζ := l / (8 * ((h : ℝ) + 1)) with hζ
  have q1 : (4 * h + 20 : ℝ) ≤ l * z := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hz)
    rw [div_le_iff₀ h0] at this; linarith
  have q2 : ζ * z * (h + 1) = l * z / 8 := by rw [hζ]; field_simp
  have q3 : 0 ≤ ζ * z := by positivity
  have q4 : ζ * z ≤ l * z / 8 := by nlinarith
  obtain ⟨s, hs1⟩ : ∃ s, s = ⌊ζ * z⌋₊ := ⟨_, rfl⟩
  have q5 : (s : ℝ) ≤ ζ * z := hs1 ▸ Nat.floor_le q3
  have q6 : ∀ n : ℕ, (n : ℝ) ≤ ζ * z → n ≤ s := fun n hn => hs1 ▸ Nat.le_floor hn
  have hB : l * z ≤ (#B : ℝ) := (lg_grado hL (by linarith) hu).trans
    (Nat.cast_le.2 (card_filter_le _ _))
  obtain ⟨w, w1, w2, w3, w4⟩ := lg_largo R hs C B z l h hL hBC hB v hv (2 * s) Φ u (by
    push_cast
    have : (s : ℝ) * (h + 1) ≤ l * z / 8 := q2 ▸ mul_le_mul_of_nonneg_right q5 (by positivity)
    linarith) hu huv hu' hv'
  have key : ∀ E ⊆ D, ∃ w : List V, 2 * s ≤ w.length ∧ (u :: w ++ [v]).Nodup ∧
      List.IsChain R (u :: w ++ [v]) ∧ (∀ x ∈ w, x ∉ Φ ∧ (x ∈ B ∨ x ∈ D)) ∧
        ∀ d ∈ E, d ∉ Φ → d ∈ u :: w ++ [v] := fun E => by
    induction E using Finset.induction_on with
    | empty => exact fun _ => ⟨w, w1, w2, w4, fun x hx => ⟨(w3 x hx).2, Or.inl (w3 x hx).1⟩, by simp⟩
    | insert d E hd ih =>
      intro hE
      obtain ⟨w, w1, w2, w4, w3, w5⟩ := ih fun x hx => hE (mem_insert_of_mem hx)
      by_cases c1 : d ∈ u :: w ++ [v] ∨ d ∈ Φ
      · refine ⟨w, w1, w2, w4, w3, fun x hx hx' => ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact c1.resolve_right hx'
        · exact w5 x hx hx'
      · rw [not_or] at c1
        have hdD := hE (mem_insert_self _ _)
        obtain ⟨w', y1, y2⟩ := lg_mete R hs C s u v d w w2 w4 (fun x hx => by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | hx | rfl
          · exact hu
          · exact (w3 x hx).2.elim (fun h => hBC h) fun h => hDC h
          · exact hv) c1.1 (q6 _ (hD d hdD)) w1
        have y3 : (u :: w' ++ [v]).Perm (d :: (u :: w ++ [v])) := by
          have e1 : (u :: w' ++ [v]).Perm (u :: (d :: w) ++ [v]) := (y1.cons u).append_right _
          exact e1.trans (List.Perm.swap d u (w ++ [v]))
        refine ⟨w', ?_, ?_, y2, fun x hx => ?_, fun x hx hx' => ?_⟩
        · rw [y1.length_eq]; simp; omega
        · rw [y3.nodup_iff, List.nodup_cons]; exact ⟨c1.1, w2⟩
        · rcases List.mem_cons.1 (y1.mem_iff.1 hx) with rfl | hx
          · exact ⟨c1.2, Or.inr hdD⟩
          · exact w3 x hx
        · rw [y3.mem_iff, List.mem_cons]
          rcases mem_insert.1 hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (w5 x hx hx')
  obtain ⟨w, -, w2, w4, w3, w5⟩ := key D (Subset.refl _)
  exact ⟨w, w2, w4, w3, w5⟩

end

section

section BuAzar
variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J]

theorem bu_prodE (p : I → A → ℝ) (F : I → A → ℝ) :
    ∑ ω : I → A, (∏ i, p i (ω i)) * ∏ i, F i (ω i) = ∏ i, ∑ a, p i a * F i a := by
  have h := prod_univ_sum (fun _ : I => (univ : Finset A)) fun i a => p i a * F i a
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

theorem bu_pr_nonneg (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (E : (I → A) → Prop) : 0 ≤ pr p E :=
  sum_nonneg fun ω _ => mul_nonneg (prod_nonneg fun i _ => h0 i _) (by split_ifs <;> simp)

theorem bu_pr_ex (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (E : J → (I → A) → Prop) (δ : ℝ)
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

theorem bu_chernoff_ind (p : I → A → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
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

end BuAzar

theorem bu_empuja {Ω Φ : Type*} [Fintype Ω] [Fintype Φ] [DecidableEq Φ] (p : Ω → ℝ)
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

theorem bu_reparte {V B : Type} [Fintype V] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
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
    refine (bu_empuja p F fun f => f t = b).trans ?_
    rw [← fib t ht b, sum_congr rfl fun u _ => (p3 ⟨t, ht⟩ u).symm]
    refine Eq.trans ?_ (bu_empuja p (fun σ => σ ⟨t, ht⟩) fun u => (e u).1 = b).symm
    exact sum_congr (by ext σ; simp [hF σ ⟨t, ht⟩]) fun _ _ => rfl

theorem bu_flujo {Γ V : Type} [Fintype Γ] (I : Finset (Γ × Bool)) (S : Finset V)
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

end

section

def buSt (b : Bool) (x y : ℕ) : Prop := if b then y = x + 1 else x = y + 1

def buIn (K i : ℕ) (b : Bool) (x : ℕ) : Prop := if b then x + 5 ≤ K + i else 6 ≤ x + i

def buAl (K : ℕ) (b : Bool) (x : ℕ) : Prop := if b then 1 ≤ x ∧ 2 * x ≤ K else K < 2 * x

def buEs (K x : ℕ) : Prop := x = 1 ∨ x = 2 ∨ x + 1 = K ∨ x = K

noncomputable def buAv {V Γ : Type} [Fintype Γ] (K : ℕ) (c : V → ℕ) (φ : V → Γ → ℕ) (s v : V) :
    ℕ := #{σ : Γ × Bool | buIn K (c s) σ.2 (φ s σ.1) ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)}

noncomputable def buMv {V : Type} (M : ℕ) (γ : ℝ) (c : V → ℕ) (v : V) : ℝ :=
  if c v = 4 then γ * M else M

noncomputable def buLt {V Γ : Type} [Fintype V] (H : SimpleGraph V) (φ : V → Γ → ℕ)
    (G : V → V → Γ) (v : V) (σ : Γ × Bool) : ℕ :=
  #{u | H.Adj v u ∧ G v u = σ.1 ∧ buSt σ.2 (φ v σ.1) (φ u σ.1)}

noncomputable def buLd {V Γ : Type} [Fintype V] (H : SimpleGraph V) (c : V → ℕ) (φ : V → Γ → ℕ)
    (G : V → V → Γ) (v : V) (j : ℕ) (σ : Γ × Bool) : ℕ :=
  #{u | H.Adj v u ∧ c u = j ∧ G v u = σ.1 ∧ buSt σ.2 (φ v σ.1) (φ u σ.1)}

structure BuCte (m P M K : ℕ) (θ ϱ ε υ γ e : ℝ) (β lam : ℕ → ℝ) : Prop where
  m0 : 0 < m
  M0 : 100 ≤ M
  mP : m ≤ 8 * P
  Pm : P ≤ m
  ev : Even K
  K0 : 100 ≤ K
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  ϱ0 : 0 < ϱ
  ϱθ : 50000 * ϱ ≤ θ * β 3
  ϱ2 : 4000 * ϱ ≤ β 2
  γ0 : 3 / 4 ≤ γ
  γ1 : γ ≤ 1
  ε0 : 0 < ε
  εϱ : 100 * ε ≤ ϱ
  εβ : ∀ i, 1000 * ε ≤ β i
  υ0 : 0 < υ
  υε : 100 * υ ≤ ε
  β1 : ∀ i, β i ≤ 1
  l0 : ∀ i, 0 < lam i
  l1 : ∀ i, lam i ≤ 1
  l3 : lam 3 = υ
  l12 : ∀ i, i ≠ 3 → lam i = 1 / K
  Kb : ∀ i, 100 ≤ ε * β i * K
  Kl : 100 ≤ ε * β 3 * υ * K
  mM : 100 * (M : ℝ) ≤ ε * m
  Mm : M ≤ m
  Km : K + 1 ≤ m
  e0 : 0 < e
  ee : ∀ i, 100 * K ^ 2 * e ≤ ε * β i * υ
  pe : 10 ^ 6 * (m : ℝ) ^ 5 * Real.exp (-(e ^ 2 * M / 4)) ≤ 1
  pm : (m : ℝ) ^ (9 / 10 : ℝ) ≤ e * m
  pb : 16 * (m : ℝ) * M * Real.exp (-((ε * (m / M)) ^ 2 / (8 * m))) < 1

structure BuNiv {V Γ : Type} [Fintype V] [Fintype Γ] (H : SimpleGraph V) (c a : V → ℕ)
    (φ : V → Γ → ℕ) (m P M K : ℕ) (ϱ ε υ γ : ℝ) (β lam : ℕ → ℝ) : Prop where
  nV : Fintype.card V ≤ 2 * m
  nΓ : Fintype.card Γ = M
  cl : ∀ v, 1 ≤ c v ∧ c v ≤ 4
  rg : ∀ v g, c v ≤ 3 → 5 ≤ φ v g + c v ∧ φ v g + 4 ≤ K + c v
  rT : ∀ v g, φ v g ≤ K
  sz : ∀ i, i ≤ 2 → (#{v | c v = i} : ℝ) ≤ ϱ * β i * m
  av : ∀ s v, s ≠ v → c s ≤ 3 → c s ≤ c v →
    |(buAv K c φ s v : ℝ) - 2 * buMv M γ c v / K| ≤ ε / 4 * M / K
  ex : ∀ s, c s ≤ 3 → 20 * #{σ : Γ × Bool | ¬ buIn K (c s) σ.2 (φ s σ.1)} ≤ M
  oo : ∀ s v, c s ≤ 3 → c s < c v → (#{σ : Γ × Bool | ¬ buIn K (c s) σ.2 (φ s σ.1) ∧
    buSt σ.2 (φ s σ.1) (φ v σ.1)} : ℝ) ≤ 4 * lam (c s) * M / K
  ca : ∀ s, c s ≤ 3 → ∀ σ : Γ × Bool, ¬ buIn K (c s) σ.2 (φ s σ.1) → β (c s) * lam (c s) * m / 4 ≤
    (#{v | H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)} : ℝ)
  pa : ∀ s, c s ≤ 3 → ∀ σ σ' : Γ × Bool, buIn K (c s) σ.2 (φ s σ.1) →
    buIn K (c s) σ'.2 (φ s σ'.1) → σ.1 ≠ σ'.1 → β (c s) * m / (4 * K ^ 2) ≤
      (#{v | H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1) ∧
        buSt σ'.2 (φ s σ'.1) (φ v σ'.1)} : ℝ)
  me : ∀ s, c s ≤ 3 → ∀ σ : Γ × Bool, buIn K (c s) σ.2 (φ s σ.1) →
    |∑ v with H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), 1 / (buAv K c φ s v : ℝ) -
      #{v | H.Adj s v ∧ c s < c v} / (2 * M)| ≤ ε * (m / M)
  mi : ∀ s, c s ≤ 3 → ∀ σ : Γ × Bool, buIn K (c s) σ.2 (φ s σ.1) →
    |∑ v with H.Adj s v ∧ c v = c s ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), 1 / (buAv K c φ s v : ℝ) -
      #{v | H.Adj s v ∧ c v = c s} / (2 * M)| ≤ ε * (m / M)
  ct : ∀ v i g x, i ≤ 3 → (#{s | H.Adj v s ∧ c s = i ∧ φ s g = x} : ℝ) ≤
    2 * #{s | c s = i} / K + ε * β i * lam i * m / (8 * K)
  c3 : ∀ t, c t = 4 → ∀ g x, 2 ≤ x → x + 1 ≤ K →
    |(#{s | H.Adj t s ∧ c s = 3 ∧ φ s g = x} : ℝ) - #{s | H.Adj t s ∧ c s = 3} / K| ≤ ε * m / K
  e1 : ∀ t, c t = 4 → (#{g | buEs K (φ t g)} : ℝ) ≤ 3 * υ * M
  e2 : ∀ g, (#{t | c t = 4 ∧ buEs K (φ t g)} : ℝ) ≤ 3 * υ * #{t | c t = 4}
  it : ∀ t, c t = 4 → (γ - 3 * υ) * M ≤ (#{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} : ℝ) ∧
    (#{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} : ℝ) ≤ γ * M
  t1 : ∀ g b, (∑ v with c v ≤ 3 ∧ ¬ buAl K b (φ v g), (a v : ℝ)) ≤ 11 / 10 * P
  t2 : ∀ g g' b b', g ≠ g' → (∑ v with c v ≤ 3 ∧ ¬ buAl K b (φ v g) ∧ ¬ buAl K b' (φ v g'),
    (a v : ℝ)) ≤ 3 / 5 * P

structure BuInv {V Γ : Type} [Fintype V] [Fintype Γ] (H : SimpleGraph V) (c : V → ℕ)
    (φ : V → Γ → ℕ) (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ) (p : Γ → ℕ) (m M K : ℕ) (ϱ ε : ℝ)
    (i : ℕ) (G : V → V → Γ) : Prop where
  sy : ∀ u v, G u v = G v u
  ok : ∀ u v, H.Adj u v → (c u = c v ∨ c u < i ∨ c v < i) →
    ∃ b, buSt b (φ u (G u v)) (φ v (G u v))
  ex : ∀ s, c s < i → c s ≤ 3 → ∀ σ, buLt H φ G s σ + τ s σ + kk s σ.1 = p σ.1
  ea : ∀ v j, 1 ≤ j → j ≤ 2 → j < i → j < c v → ∀ σ,
    (buLd H c φ G v j σ : ℝ) ≤ 20 * ϱ * (m / M)
  fr : ∀ s, c s ≤ 3 → ∀ σ, buIn K (c s) σ.2 (φ s σ.1) →
    |(buLd H c φ G s (c s) σ : ℝ) - #{v | H.Adj s v ∧ c v = c s} / (2 * M)| ≤ 2 * ε * (m / M)

structure BuPes {V Γ : Type} [Fintype V] [Fintype Γ] (H : SimpleGraph V) (c : V → ℕ)
    (φ : V → Γ → ℕ) (m M K : ℕ) (ε γ δ : ℝ) (β lam : ℕ → ℝ) (i : ℕ) (G : V → V → Γ)
    (w : V → V → Γ × Bool → ℝ) : Prop where
  me : ∀ s v, c s = i → i < c v → H.Adj s v → ∀ σ : Γ × Bool, buIn K i σ.2 (φ s σ.1) →
    buSt σ.2 (φ s σ.1) (φ v σ.1) → |w s v σ - K / (2 * buMv M γ c v)| ≤ δ * (K / M)
  ex : ∀ s v, c s = i → i < c v → H.Adj s v → ∀ σ : Γ × Bool, ¬ buIn K i σ.2 (φ s σ.1) →
    buSt σ.2 (φ s σ.1) (φ v σ.1) → 0 ≤ w s v σ ∧ w s v σ ≤ 8 / (β i * lam i * M)
  ld : ∀ v, i < c v → ∀ g b, |(buLd H c φ G v i (g, b) : ℝ) -
    ∑ s with H.Adj v s ∧ c s = i ∧ buSt b (φ v g) (φ s g), w s v (g, !b)| ≤ ε * (m / M)

end

section

theorem bu_pesos {V Γ : Type} [Fintype V] [Fintype Γ] [Nonempty Γ] (F : Finset V)
    (I : Finset (Γ × Bool)) (A : V → Γ × Bool → Prop) (x : Γ × Bool → ℕ) (hx : ∑ σ, x σ = #F)
    (o : V → ℝ)
    (ho : ∀ v, o v = ∑ σ with σ ∉ I ∧ A v σ, (x σ : ℝ) / #{u ∈ F | A u σ})
    (av : V → ℕ) (hav : ∀ v, av v = #{σ | σ ∈ I ∧ A v σ})
    {c Ξ B κ : ℝ} (c0 : 0 < c)
    (hc : ∀ σ ∈ I, ∀ σ' ∈ I, σ.1 ≠ σ'.1 → c ≤ #{v ∈ F | A v σ ∧ A v σ'})
    (hout : ∀ σ ∉ I, 0 < #{u ∈ F | A u σ})
    (hξ : ∀ σ ∈ I, |(x σ : ℝ) - ∑ v ∈ F with A v σ, (1 - o v) / av v| ≤ Ξ)
    (B0 : 0 < B) (hB : B + 2 ≤ #I) (av0 : ∀ v ∈ F, 0 < av v)
    (h1 : ∀ v ∈ F, av v * (2 * ((Ξ + 2 * Ξ / B) / B) / c) ≤ κ)
    (h2 : ∀ v ∈ F, κ ≤ (1 - o v) / av v) :
    ∃ μ : (V → Γ × Bool) → ℝ, (∀ f, 0 ≤ μ f) ∧ ∑ f, μ f = 1 ∧
      (∀ f, μ f ≠ 0 → (∀ v ∈ F, A v (f v)) ∧ ∀ σ, #{v ∈ F | f v = σ} = x σ) ∧
      ∀ v ∈ F, ∀ σ, A v σ → (σ ∈ I → |∑ f with f v = σ, μ f - (1 - o v) / av v| ≤ κ) ∧
        (σ ∉ I → ∑ f with f v = σ, μ f = x σ / #{u ∈ F | A u σ}) := by
  have so : ∑ v ∈ F, o v = ∑ σ with σ ∉ I, (x σ : ℝ) := by
    simp only [ho, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : σ ∈ I
    · simp [h]
    · simp only [h, not_false_eq_true, true_and, ite_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by have := hout σ h; positivity)
  have sa : ∀ v ∈ F, ∑ σ with σ ∈ I ∧ A v σ, (1 - o v) / av v = 1 - o v := fun v hv => by
    rw [sum_const, nsmul_eq_mul, ← hav]
    exact mul_div_cancel₀ _ (by have := av0 v hv; positivity)
  have hx' : ∑ σ with σ ∈ I, (x σ : ℝ) + ∑ σ with σ ∉ I, (x σ : ℝ) = #F := by
    rw [sum_filter_add_sum_filter_not]; exact_mod_cast hx
  obtain ⟨u, u1, u2, u3, u4⟩ := bu_flujo I F (fun v σ => σ ∈ I ∧ A v σ) (fun _ _ h => h.1)
    (fun σ => (x σ : ℝ) - ∑ v ∈ F with A v σ, (1 - o v) / av v) c0
    (fun σ hσ σ' hσ' h => by simpa [hσ, hσ'] using hc σ hσ σ' hσ' h) hξ (by
      rw [sum_sub_distrib]
      have : ∑ σ ∈ I, ∑ v ∈ F with A v σ, (1 - o v) / av v = ∑ v ∈ F, (1 - o v) := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun v hv => ?_
        refine Eq.trans ?_ (sa v hv)
        rw [← sum_filter]
        exact sum_congr (by ext σ; simp) fun _ _ => rfl
      rw [this, sum_sub_distrib, so, sum_const, nsmul_eq_mul, mul_one, ← hx']
      rw [show (univ.filter fun σ => σ ∈ I) = I by ext; simp]; ring) B0 hB
  obtain ⟨w, hw⟩ : ∃ w : V → Γ × Bool → ℝ, ∀ v σ, w v σ =
      (if σ ∈ I ∧ A v σ then (1 - o v) / av v else 0) + u v σ +
        if σ ∉ I ∧ A v σ then (x σ : ℝ) / #{u ∈ F | A u σ} else 0 := ⟨_, fun _ _ => rfl⟩
  have u5 : ∀ v ∈ F, ∀ σ, |u v σ| ≤ κ := fun v hv σ => (u4 v σ).trans (by
    convert h1 v hv using 2
    rw [hav]
    congr!)
  have w1 : ∀ v σ, σ ∈ I → A v σ → w v σ = (1 - o v) / av v + u v σ := fun v σ h h' => by
    rw [hw]; simp [h, h']
  have w2 : ∀ v σ, σ ∉ I → A v σ → w v σ = (x σ : ℝ) / #{u ∈ F | A u σ} := fun v σ h h' => by
    rw [hw, u1 v σ (by simp [h])]; simp [h, h']
  have w3 : ∀ v σ, ¬ A v σ → w v σ = 0 := fun v σ h => by
    rw [hw, u1 v σ (by simp [h])]; simp [h]
  obtain ⟨μ, m1, m2, m3, m4⟩ := bu_reparte F w x (fun v hv σ => by
      by_cases h : A v σ
      · by_cases h' : σ ∈ I
        · rw [w1 v σ h' h]
          have := (abs_le.1 (u5 v hv σ)).1
          have := h2 v hv
          linarith
        · rw [w2 v σ h' h]; positivity
      · rw [w3 v σ h]) (fun v hv => by
      simp only [hw, sum_add_distrib, u2, add_zero]
      rw [← sum_filter, ← sum_filter, sa v hv, ← ho]; ring) (fun σ => by
      simp only [hw, sum_add_distrib]
      by_cases h : σ ∈ I
      · rw [u3 σ h]; simp [h, sum_filter]
      · rw [sum_congr rfl fun v _ => u1 v σ (by simp [h])]
        simp only [h, false_and, ite_false, sum_const_zero, zero_add, not_false_eq_true, true_and]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (by have := hout σ h; positivity))
  refine ⟨μ, m1, m2, fun f hf => ⟨fun v hv => ?_, (m3 f hf).2⟩, fun v hv σ hA => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · by_contra h
    exact (m3 f hf).1 v hv (w3 v _ h)
  · rw [m4 v hv, w1 v σ h hA, add_sub_cancel_left]; exact u5 v hv σ
  · rw [m4 v hv, w2 v σ h hA]

theorem bu_sorteo {I A J : Type*} [Fintype I] [Fintype A] [Fintype J] (p : I → A → ℝ)
    (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1) (X : J → I → A → ℝ)
    (x0 : ∀ j i a, 0 ≤ X j i a) (x1 : ∀ j i a, X j i a ≤ 1) (W : J → Finset I) (B D : ℝ)
    (hB : 0 < B) (hm : ∀ j, (#(W j) : ℝ) ≤ B) (hD : 0 ≤ D) (hDB : D ≤ 2 * B)
    (hJ : Fintype.card J * (2 * Real.exp (-(D ^ 2 / (4 * B)))) < 1) :
    ∃ ω : I → A, (∀ i, p i (ω i) ≠ 0) ∧
      ∀ j, |∑ i ∈ W j, X j i (ω i) - ∑ i ∈ W j, ∑ a, p i a * X j i a| ≤ D := by
  obtain ⟨ω, h2, h3⟩ := exists_good p h0 h1 (fun j ω => D ≤ |∑ i ∈ W j, X j i (ω i) -
    ∑ i ∈ W j, ∑ a, p i a * X j i a|) (2 * Real.exp (-(D ^ 2 / (4 * B)))) (fun j =>
      bu_chernoff_ind p h0 h1 (W j) (X j) (x0 j) (x1 j) B D hB ((sum_le_sum fun i _ =>
        (sum_le_sum fun a _ => mul_le_of_le_one_right (h0 i a) (x1 j i a)).trans_eq
          (h1 i)).trans (by simpa using hm j)) hD hDB) hJ
  exact ⟨ω, fun i => (prod_ne_zero_iff.1 h2.ne') i (mem_univ i), fun j => (not_le.1 (h3 j)).le⟩

end

section

theorem bu_st1 {b b' : Bool} {x y : ℕ} (h : buSt b x y) (h' : buSt b' x y) : b = b' := by
  cases b <;> cases b' <;> simp [buSt] at h h' ⊢ <;> omega

theorem bu_st2 {b : Bool} {x y : ℕ} : buSt b x y ↔ buSt (!b) y x := by
  cases b <;> simp [buSt]

theorem bu_total {V Γ : Type} [Fintype Γ] (φ : V → Γ → ℕ) (g : V → Γ) (s : V)
    (Q : Finset V) (h : ∀ u ∈ Q, ∃ b, buSt b (φ s (g u)) (φ u (g u))) :
    ∑ σ : Γ × Bool, #{u ∈ Q | g u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)} = #Q := by
  obtain ⟨b, hb⟩ : ∃ b : V → Bool, ∀ u ∈ Q, buSt (b u) (φ s (g u)) (φ u (g u)) :=
    ⟨fun u => if h' : u ∈ Q then (h u h').choose else true, fun u hu => by
      simp only [hu, dite_true]; exact (h u hu).choose_spec⟩
  rw [card_eq_sum_card_fiberwise (s := Q) (f := fun u => (g u, b u)) (t := univ)
    fun _ _ => mem_univ _]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  ext u
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, Prod.ext h2 (bu_st1 (hb u h1) ?_)⟩
    rw [h2]; exact h3
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, rfl, hb u h1⟩

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem BuCte.u (C : BuCte m P M K θ ϱ ε υ γ e β lam) : 100 ≤ ε * ((m : ℝ) / M) ∧ (0 : ℝ) < M ∧
    (0 : ℝ) < K ∧ (0 : ℝ) < m ∧ (0 : ℝ) < m / M ∧ ε ≤ 1 / 1000 := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast (by have := C.M0; omega : 0 < M)
  have h2 : (0 : ℝ) < K := by exact_mod_cast (by have := C.K0; omega : 0 < K)
  have h3 : (0 : ℝ) < m := by exact_mod_cast C.m0
  refine ⟨?_, h1, h2, h3, by positivity, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ h1]; exact C.mM
  · have := C.εβ 1; have := C.β1 1; linarith

theorem bu_num1 {p' kk τ L nF nI nE a' k' P' U X S O ϱ ε t : ℝ} (hP : P' = nF + nI + nE + a' + k')
    (a0 : 0 ≤ a') (a1 : a' ≤ 1) (hp : |p' - P'| ≤ 1) (hk : |kk - k'| ≤ 1) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 3)
    (L0 : nI - 2 * ε * U ≤ L) (L1 : L ≤ nI + 2 * ε * U + 20 * t * ϱ * U) (n0 : 0 ≤ nE)
    (n1 : nE ≤ t * ϱ * U) (hS : |S - nF| ≤ ε * U) (O0 : 0 ≤ O) (O1 : O ≤ ε / 2 * U)
    (hX : X = S - O) (hU : 100 ≤ ε * U) :
    |p' - kk - τ - L - X| ≤ (21 * t * ϱ + 4 * ε) * U ∧
      nF - (20 * t * ϱ + 3 * ε) * U ≤ p' - kk - τ - L := by
  have := abs_le.1 hp; have := abs_le.1 hk; have := abs_le.1 hS
  subst hX
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith

theorem bu_num2 {K M m β Ξ D av : ℝ} (K0 : 0 < K) (M0 : 100 ≤ M) (m0 : 0 < m) (β0 : 0 < β)
    (Ξ0 : 0 ≤ Ξ) (h : 9 * Ξ ≤ β * D) (h1 : av ≤ 2.1 * M / K) (a0 : 0 ≤ av) :
    av * (2 * ((Ξ * (m / M) + 2 * (Ξ * (m / M)) / (1.9 * M)) / (1.9 * M)) /
      (β * m / (4 * K ^ 2))) ≤ D * (K / M) := by
  have M1 : 0 < M := by linarith
  have e1 : av * (2 * ((Ξ * (m / M) + 2 * (Ξ * (m / M)) / (1.9 * M)) / (1.9 * M)) /
      (β * m / (4 * K ^ 2))) = av * (Ξ / β) * (8 * K ^ 2 * (1 + 2 / (1.9 * M)) / (1.9 * M * M)) := by
    field_simp
    ring
  have e2 : 1 + 2 / (1.9 * M) ≤ 1.011 := by
    have : 2 / (1.9 * M) ≤ 2 / (1.9 * 100) := by gcongr
    norm_num at this ⊢; linarith
  have e3 : Ξ / β ≤ D / 9 := by rw [div_le_iff₀ β0]; linarith
  have e4 : 0 ≤ Ξ / β := by positivity
  have D0 : 0 ≤ D := by linarith
  rw [e1]
  calc _ ≤ 2.1 * M / K * (D / 9) * (8 * K ^ 2 * 1.011 / (1.9 * M * M)) := by gcongr
    _ = D * (K / M) * (2.1 * 8 * 1.011 / (9 * 1.9)) := by field_simp
    _ ≤ D * (K / M) * 1 := by
        gcongr; norm_num
    _ = _ := mul_one _

theorem bu_num3 {K M Mv ε av o : ℝ} (K0 : 0 < K) (M0 : 0 < M) (hv : 3 / 4 * M ≤ Mv)
    (hv1 : Mv ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000)
    (h : |av - 2 * Mv / K| ≤ ε / 4 * M / K) (o0 : 0 ≤ o) (o1 : o ≤ ε / 3) :
    av ≤ 2.1 * M / K ∧ 1.4 * M / K ≤ av ∧ 1 / 4 * (K / M) ≤ (1 - o) / av ∧
      |(1 - o) / av - K / (2 * Mv)| ≤ ε * (K / M) := by
  obtain ⟨u, hu⟩ : ∃ u, u = M / K := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Mv / K := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have h1 : 2 * Mv / K = 2 * x := by rw [hx]; ring
  have h2 : ε / 4 * M / K = ε / 4 * u := by rw [hu]; ring
  have h3 : ∀ r : ℝ, r * M / K = r * u := fun r => by rw [hu]; ring
  have h4 : K / M = 1 / u := by rw [hu]; field_simp
  have h5 : K / (2 * Mv) = 1 / (2 * x) := by
    rw [hx]; have : 0 < Mv := by linarith
    field_simp
  have x0 : 3 / 4 * u ≤ x := by
    rw [hu, hx, ← mul_div_assoc]; gcongr
  have x1 : x ≤ u := by rw [hu, hx]; gcongr
  rw [h1, h2] at h
  rw [h3, h3, h4, h5]
  have h6 := abs_le.1 h
  have h7 : ε * u ≤ 1 / 1000 * u := by gcongr
  have a1 : av ≤ 2.1 * u := by linarith
  have a2 : 1.4 * u ≤ av := by linarith
  have a0 : 0 < av := by linarith
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [le_div_iff₀ a0, show 1 / 4 * (1 / u) * av = av / (4 * u) by field_simp,
      div_le_iff₀ (by positivity)]
    nlinarith
  · have x2 : 0 < x := by linarith
    have : (1 - o) / av - 1 / (2 * x) = (-(av - 2 * x) - o * (2 * x)) / (av * (2 * x)) := by
      field_simp; ring
    rw [this, abs_div, abs_of_pos (by positivity : 0 < av * (2 * x)), div_le_iff₀ (by positivity),
      show ε * (1 / u) * (av * (2 * x)) = ε * (av * (2 * x)) / u by field_simp,
      le_div_iff₀ u0]
    have h8 : |-(av - 2 * x) - o * (2 * x)| ≤ ε / 4 * u + ε / 3 * (2 * u) := by
      rw [abs_le]
      have : o * (2 * x) ≤ ε / 3 * (2 * u) := by gcongr
      have : 0 ≤ o * (2 * x) := by positivity
      constructor <;> linarith
    calc _ ≤ (ε / 4 * u + ε / 3 * (2 * u)) * u := by gcongr
      _ ≤ ε * (1.4 * u * (2 * (3 / 4 * u))) := by nlinarith [mul_pos ε0 (mul_pos u0 u0)]
      _ ≤ _ := by gcongr

theorem BuNiv.prev {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ}
    {φ : V → Γ → ℕ} (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (C : BuCte m P M K θ ϱ ε υ γ e β lam) {τ : V → Γ × Bool → ℕ} {kk : V → Γ → ℕ} {p : Γ → ℕ}
    {i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3) {G : V → V → Γ} (I : BuInv H c φ τ kk p m M K ϱ ε i G)
    (s : V) (hs : i ≤ c s) (σ : Γ × Bool) :
    (#{u | H.Adj s u ∧ c u < i ∧ G s u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)} : ℝ) ≤
      20 * (i - 1) * ϱ * (m / M) ∧ (#{u | H.Adj s u ∧ c u < i} : ℝ) ≤ (i - 1) * ϱ * m := by
  have h1 : ∀ j, 1 ≤ j → j ≤ 2 → (#{u | c u = j} : ℝ) ≤ ϱ * m := fun j _ h2 =>
    (N.sz j h2).trans (by
      have := C.β1 j; have := C.ϱ0; have := (BuCte.u C).2.2.2.1
      calc ϱ * β j * m ≤ ϱ * 1 * m := by gcongr
        _ = _ := by ring)
  have h2 : ∀ j, 1 ≤ j → j ≤ 2 → j < i → (buLd H c φ G s j σ : ℝ) ≤ 20 * ϱ * (m / M) :=
    fun j h3 h4 h5 => I.ea s j h3 h4 h5 (h5.trans_le hs) σ
  interval_cases i
  · have : ∀ u, ¬ c u < 1 := fun u => by have := (N.cl u).1; omega
    simp [this]
  · have h3 := h2 1 le_rfl (by norm_num) (by norm_num)
    have h4 := h1 1 le_rfl (by norm_num)
    have h5 : ∀ u, c u < 2 ↔ c u = 1 := fun u => by have := (N.cl u).1; omega
    simp only [h5]
    refine ⟨h3.trans (by norm_num), ?_⟩
    refine le_trans ?_ (h4.trans (by norm_num))
    exact_mod_cast card_le_card fun u hu => by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
  · have h3 := h2 1 le_rfl (by norm_num) (by norm_num)
    have h4 := h1 1 le_rfl (by norm_num)
    have h3' := h2 2 (by norm_num) (by norm_num) (by norm_num)
    have h4' := h1 2 (by norm_num) (by norm_num)
    have h5 : ∀ u, c u < 3 ↔ c u = 1 ∨ c u = 2 := fun u => by have := (N.cl u).1; omega
    constructor
    · have : #{u | H.Adj s u ∧ c u < 3 ∧ G s u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)} ≤
          buLd H c φ G s 1 σ + buLd H c φ G s 2 σ := by
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        simp only [mem_filter, mem_univ, true_and, mem_union, h5] at hu ⊢
        tauto
      have : (#{u | H.Adj s u ∧ c u < 3 ∧ G s u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)} : ℝ) ≤
          buLd H c φ G s 1 σ + buLd H c φ G s 2 σ := by exact_mod_cast this
      push_cast; linarith
    · have : #{u | H.Adj s u ∧ c u < 3} ≤ #{u | c u = 1} + #{u | c u = 2} := by
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        simp only [mem_filter, mem_univ, true_and, mem_union, h5] at hu ⊢
        tauto
      have : (#{u | H.Adj s u ∧ c u < 3} : ℝ) ≤ #{u | c u = 1} + #{u | c u = 2} := by
        exact_mod_cast this
      push_cast; linarith

end

section

theorem bu_parejas {V S : Type} [Fintype V] [Fintype S] (a : V → ℕ) (q : S → ℕ)
    (A : V → S → Prop) (has : ∑ v, a v = ∑ σ, q σ)
    (key : ∀ D : Finset V, ∑ v ∈ D, a v ≤ ∑ σ with ∃ v ∈ D, A v σ, q σ) :
    ∃ τ : V → S → ℕ, (∀ v, ∑ σ, τ v σ = a v) ∧ (∀ σ, ∑ v, τ v σ = q σ) ∧
      ∀ v σ, τ v σ ≠ 0 → A v σ := by
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun x : Σ v, Fin (a v) => ({y | A x.1 y.1} : Finset (Σ σ, Fin (q σ)))).1 fun s => by
      have h1 : #s ≤ ∑ v ∈ s.image Sigma.fst, a v := by
        refine (card_le_card (t := (s.image Sigma.fst).sigma fun v => univ) fun x hx => ?_).trans ?_
        · exact mem_sigma.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩
        · rw [card_sigma]; simp
      refine (h1.trans (key _)).trans ?_
      have h2 : ∑ σ with ∃ v ∈ s.image Sigma.fst, A v σ, q σ =
          #(({σ | ∃ v ∈ s.image Sigma.fst, A v σ} : Finset S).sigma
            fun σ => (univ : Finset (Fin (q σ)))) := by
        rw [card_sigma]; simp
      rw [h2]
      refine card_le_card fun y hy => ?_
      obtain ⟨v, hv, hA⟩ := (mem_filter.1 (mem_sigma.1 hy).1).2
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
    rw [card_equiv (t := ({σ} : Finset S).sigma fun σ => (univ : Finset (Fin (q σ))))
      (Equiv.ofBijective f hb) fun x => by
        rw [mem_sigma, mem_singleton, mem_filter]
        exact ⟨fun h => ⟨h.2, mem_univ _⟩, fun h => ⟨mem_univ _, h.1⟩⟩]
    simp
  · obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hv)
    have h1 := (mem_filter.1 (h ⟨v, i⟩)).2
    rw [(mem_filter.1 hi).2] at h1
    exact h1

theorem bu_al {K x : ℕ} (h : x ≠ 0) : ∃ b, buAl K b x := by
  by_cases h1 : 2 * x ≤ K
  · exact ⟨true, by simp [buAl]; omega⟩
  · exact ⟨false, by simp [buAl]; omega⟩

theorem bu_al2 {K x : ℕ} {b b' : Bool} (h : x ≠ 0) (h1 : ¬ buAl K b x) (h2 : ¬ buAl K b' x) :
    b = b' := by
  obtain ⟨b'', h3⟩ := bu_al (K := K) h
  cases b <;> cases b' <;> cases b'' <;> first | rfl | exact absurd h3 h1 | exact absurd h3 h2

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_tokens (C : BuCte m P M K θ ϱ ε υ γ e β lam) {V Γ : Type} [Fintype V] [Fintype Γ]
    (H : SimpleGraph V) (c a : V → ℕ) (φ : V → Γ → ℕ)
    (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam) (p : Γ → ℕ) (hp : ∑ g, p g = P)
    (hp1 : ∀ g, |(p g : ℝ) - P / M| ≤ 1) (ha : ∀ v, a v ≤ 3) (has : ∑ v, a v = 2 * P)
    (hT : 100 * #{v | c v = 4} ≤ m) :
    ∃ τ : V → Γ × Bool → ℕ, (∀ v, ∑ σ, τ v σ = a v) ∧ (∀ σ, ∑ v, τ v σ = p σ.1) ∧
      ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1) := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have mP : (m : ℝ) ≤ 8 * P := by exact_mod_cast C.mP
  have MP : (M : ℝ) ≤ P / 1000 := by
    have h1 : ε * m ≤ 1 / 1000 * m := by gcongr
    linarith [C.mM]
  have M1 : (100 : ℝ) ≤ M := by exact_mod_cast C.M0
  have p2 : ∑ σ : Γ × Bool, p σ.1 = 2 * P := by
    rw [Fintype.sum_prod_type, ← hp, mul_sum]; simp [mul_comm]
  have aT : ∑ v with c v = 4, (a v : ℝ) ≤ 24 / 100 * P := by
    refine (sum_le_card_nsmul _ _ 3 fun v _ => by exact_mod_cast ha v).trans ?_
    have : (100 : ℝ) * #{v | c v = 4} ≤ m := by exact_mod_cast hT
    rw [nsmul_eq_mul]; linarith
  refine bu_parejas a (fun σ : Γ × Bool => p σ.1) (fun v σ => buAl K σ.2 (φ v σ.1))
    (by rw [has, p2]) fun D => ?_
  have parte : ∀ (R : V → Prop), (∀ v ∈ D, c v ≤ 3 → R v) → ∑ v ∈ D, (a v : ℝ) ≤
      ∑ v with c v ≤ 3 ∧ R v, (a v : ℝ) + 24 / 100 * P := fun R hR => by
    have h0 := add_le_add (le_refl (∑ v with c v ≤ 3 ∧ R v, (a v : ℝ))) aT
    refine le_trans ?_ h0
    rw [← sum_union (disjoint_filter.2 fun v _ h h' => by omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => Nat.cast_nonneg _
    have := (N.cl v).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h : c v = 4
    · exact Or.inr h
    · exact Or.inl ⟨by omega, hR v hv (by omega)⟩
  have uno : ∀ v ∈ D, ∑ g with φ v g ≠ 0, p g ≤ ∑ σ : Γ × Bool with ∃ v ∈ D, buAl K σ.2 (φ v σ.1),
      p σ.1 := fun v hv => by
    obtain ⟨f, hf⟩ : ∃ f : Γ → Bool, ∀ g, φ v g ≠ 0 → buAl K (f g) (φ v g) :=
      ⟨fun g => if h : φ v g ≠ 0 then (bu_al h).choose else true, fun g h => by
        simp only [h, ne_eq, not_false_eq_true, dite_true]; exact (bu_al h).choose_spec⟩
    rw [← sum_image (s := univ.filter fun g => φ v g ≠ 0) (g := fun g => (g, f g))
      (f := fun σ : Γ × Bool => p σ.1) fun g _ g' _ h => congrArg Prod.fst h]
    refine sum_le_sum_of_subset fun σ hσ => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hσ
    exact mem_filter.2 ⟨mem_univ _, v, hv, hf g (mem_filter.1 hg).2⟩
  by_cases h : ∃ s ∈ D, c s ≤ 3
  · obtain ⟨s, hs, hs3⟩ := h
    have s0 : ∀ g, φ s g ≠ 0 := fun g => by have := N.rg s g hs3; omega
    by_cases h1 : ∃ σ σ' : Γ × Bool, σ ≠ σ' ∧ (∀ v ∈ D, ¬ buAl K σ.2 (φ v σ.1)) ∧
      ∀ v ∈ D, ¬ buAl K σ'.2 (φ v σ'.1)
    · obtain ⟨⟨g, b⟩, ⟨g', b'⟩, h2, h3, h4⟩ := h1
      have hg : g ≠ g' := by
        rintro rfl
        exact h2 (Prod.ext rfl (bu_al2 (s0 g) (h3 s hs) (h4 s hs)))
      have h5 : ∑ v ∈ D, (a v : ℝ) ≤ 3 / 5 * P + 24 / 100 * P :=
        (parte (fun v => ¬ buAl K b (φ v g) ∧ ¬ buAl K b' (φ v g')) fun v hv _ =>
          ⟨h3 v hv, h4 v hv⟩).trans (add_le_add (by convert N.t2 g g' b b' hg) le_rfl)
      have h7 := uno s hs
      simp only [s0, ne_eq, not_false_eq_true, filter_true, hp] at h7
      refine le_trans ?_ h7
      have : ∑ v ∈ D, (a v : ℝ) ≤ P := by linarith
      exact_mod_cast this
    · by_cases h2 : ∃ σ : Γ × Bool, ∀ v ∈ D, ¬ buAl K σ.2 (φ v σ.1)
      · obtain ⟨⟨g, b⟩, h2⟩ := h2
        have h5 : ∑ v ∈ D, (a v : ℝ) ≤ 11 / 10 * P + 24 / 100 * P :=
          (parte (fun v => ¬ buAl K b (φ v g)) fun v hv _ => h2 v hv).trans
            (add_le_add (by convert N.t1 g b) le_rfl)
        have h7 : ∑ σ : Γ × Bool, p σ.1 = p g +
            ∑ σ : Γ × Bool with ∃ v ∈ D, buAl K σ.2 (φ v σ.1), p σ.1 := by
          rw [← add_sum_erase univ _ (mem_univ (g, b))]
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext σ
          simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
          constructor
          · intro h8
            by_contra h9
            push Not at h9
            exact h1 ⟨σ, (g, b), h8, h9, h2⟩
          · rintro ⟨v, hv, h8⟩ rfl
            exact h2 v hv h8
        rw [p2] at h7
        have h8 := (abs_le.1 (hp1 g)).2
        have h9 : (P : ℝ) / M ≤ P / 100 := by gcongr
        have h10 : (2 * P : ℝ) = p g +
          (∑ σ : Γ × Bool with ∃ v ∈ D, buAl K σ.2 (φ v σ.1), p σ.1 : ℕ) := by exact_mod_cast h7
        have : ((∑ v ∈ D, a v : ℕ) : ℝ) ≤
            (∑ σ : Γ × Bool with ∃ v ∈ D, buAl K σ.2 (φ v σ.1), p σ.1 : ℕ) := by
          push_cast at h10 ⊢; linarith
        exact_mod_cast this
      · push Not at h2
        rw [filter_true_of_mem fun σ _ => h2 σ, p2, ← has]
        exact sum_le_sum_of_subset (subset_univ _)
  · push Not at h
    rcases D.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp
    · have h1 := parte (fun _ => False) fun v hv h' => by have := h v hv; omega
      simp only [and_false, filter_false, sum_empty, zero_add] at h1
      have ht4 : c t = 4 := by have := h t ht; have := (N.cl t).2; omega
      have h2 := (N.it t ht4).1
      have h3 : (#{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} : ℝ) * (P / M - 1) ≤
          ∑ g with φ t g ≠ 0, (p g : ℝ) := by
        rw [← nsmul_eq_mul]
        refine (card_nsmul_le_sum _ _ _ fun g _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun _ _ _ => Nat.cast_nonneg _)
        · linarith [(abs_le.1 (hp1 g)).1]
        · simp only [mem_filter, mem_univ, true_and] at hg ⊢; omega
      have h4 : (7 / 10 : ℝ) * M ≤ #{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ M0.le) h2
        linarith [C.γ0, C.υε]
      have h5 : (0 : ℝ) ≤ P / M - 1 := by
        rw [sub_nonneg, le_div_iff₀ M0]; linarith
      have h6 : (7 / 10 : ℝ) * M * (P / M - 1) = 7 / 10 * (P - M) := by field_simp
      have h7 := mul_le_mul_of_nonneg_right h4 h5
      have h8 := uno t ht
      have h9 : (∑ g with φ t g ≠ 0, (p g : ℝ)) ≤
        (∑ σ : Γ × Bool with ∃ v ∈ D, buAl K σ.2 (φ v σ.1), p σ.1 : ℕ) := by exact_mod_cast h8
      have : ((∑ v ∈ D, a v : ℕ) : ℝ) ≤
          (∑ σ : Γ × Bool with ∃ v ∈ D, buAl K σ.2 (φ v σ.1), p σ.1 : ℕ) := by
        push_cast at h9 ⊢; linarith
      exact_mod_cast this

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_xi (C : BuCte m P M K θ ϱ ε υ γ e β lam) {i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3) :
    9 * (21 * ((i : ℝ) - 1) * ϱ + 4 * ε) ≤ β i * ((if i = 3 then θ / 20 else 1 / 4) - ε) ∧
      (if i = 3 then θ / 20 else 1 / 4) - ε ≤ 1 / 4 ∧
      (20 * ((i : ℝ) - 1) * ϱ + 3 * ε) ≤ β i / 4 := by
  have h1 := C.εβ; have h2 := C.ϱθ; have h3 := C.ϱ2; have h4 := C.β1; have h5 := C.ε0
  have h6 := C.εϱ; have h7 := C.θ1; have h8 := C.θ0
  have h9 := (BuCte.u C).2.2.2.2.2
  interval_cases i
  · have := h1 1; have := h4 1
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · have := h1 2; have := h4 2
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · have := h1 3; have := h4 3
    have : θ * β 3 ≤ β 3 := by nlinarith
    have : β 3 * ε ≤ ε := by nlinarith
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

noncomputable def buLe {V Γ : Type} [Fintype V] (H : SimpleGraph V) (c : V → ℕ) (φ : V → Γ → ℕ)
    (G : V → V → Γ) (i : ℕ) (s : V) (σ : Γ × Bool) : ℕ :=
  #{u | H.Adj s u ∧ c u ≤ i ∧ G s u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)}

noncomputable def buX {V Γ : Type} [Fintype V] (H : SimpleGraph V) (c : V → ℕ) (φ : V → Γ → ℕ)
    (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ) (p : Γ → ℕ)
    (G : V → V → Γ) (i : ℕ) (s : V) (σ : Γ × Bool) : ℕ :=
  p σ.1 - kk s σ.1 - τ s σ - buLe H c φ G i s σ

noncomputable def buO {V Γ : Type} [Fintype V] [Fintype Γ] (H : SimpleGraph V) (c : V → ℕ)
    (φ : V → Γ → ℕ) (K i : ℕ) (x : Γ × Bool → ℕ) (s v : V) : ℝ :=
  ∑ σ : Γ × Bool with ¬ buIn K i σ.2 (φ s σ.1) ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), (x σ : ℝ) /
    #{u | H.Adj s u ∧ i < c u ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)}

section
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {τ : V → Γ × Bool → ℕ} {kk : V → Γ → ℕ} {p : Γ → ℕ} {i : ℕ} {G : V → V → Γ} {s : V} {k : ℕ}

theorem bu_vA (I : BuInv H c φ τ kk p m M K ϱ ε i G) (hs : c s = i) :
    ∑ σ, buLe H c φ G i s σ = #{u | H.Adj s u ∧ c u ≤ i} := by
  refine Eq.trans ?_ (bu_total φ (G s) s {u | H.Adj s u ∧ c u ≤ i} fun u hu => ?_)
  · refine sum_congr rfl fun σ _ => ?_
    rw [buLe]; congr 1; ext u; simp only [mem_filter, mem_univ, true_and, and_assoc]
  · have := (mem_filter.1 hu).2
    exact I.ok s u this.1 (by rw [hs]; omega)

theorem bu_vB (φ : V → Γ → ℕ) (σ : Γ × Bool) : buLe H c φ G i s σ = buLd H c φ G s i σ +
    #{u | H.Adj s u ∧ c u < i ∧ G s u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)} := by
  rw [buLe, buLd, ← card_union_of_disjoint (disjoint_filter.2 fun u _ h h' => by omega)]
  congr 1; ext u
  simp only [mem_filter, mem_univ, true_and, mem_union, le_iff_lt_or_eq]; tauto

theorem bu_deg (H : SimpleGraph V) (c : V → ℕ) (i : ℕ) (s : V) :
    H.degree s = #{u | H.Adj s u ∧ i < c u} + #{u | H.Adj s u ∧ c u ≤ i} ∧
      #{u | H.Adj s u ∧ c u ≤ i} = #{u | H.Adj s u ∧ c u = i} + #{u | H.Adj s u ∧ c u < i} := by
  constructor
  · rw [← H.card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      ← card_filter_add_card_filter_not (s := univ.filter (H.Adj s)) (p := fun u => i < c u),
      filter_filter, filter_filter]
    simp only [not_lt]
  · rw [← card_union_of_disjoint (disjoint_filter.2 fun u _ h h' => by omega)]
    congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, mem_union, le_iff_lt_or_eq]; tauto

theorem bu_vO (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (hτ' : ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1)) (hs : c s = i) (hi3 : i ≤ 3) (σ : Γ × Bool)
    (hσ : ¬ buIn K i σ.2 (φ s σ.1)) : buLe H c φ G i s σ = 0 ∧ τ s σ = 0 := by
  obtain ⟨g, b⟩ := σ
  have hK := C.K0
  have h1 := N.rg s g (by omega)
  constructor
  · rw [buLe, card_eq_zero, filter_eq_empty_iff]
    rintro u - ⟨-, h2, -, h3⟩
    have h4 := N.rg u g (by omega)
    cases b <;> simp [buIn, buSt] at hσ h3 <;> omega
  · by_contra h2
    have h3 := hτ' s _ h2
    cases b <;> simp [buIn, buAl] at hσ h3 <;> omega

theorem bu_r1 {P M F I E a k ϱ t m β : ℝ} (M0 : 100 ≤ M) (h : F + I + E + a + 2 * k = 2 * P)
    (a0 : 0 ≤ a) (a1 : a ≤ 3) (F0 : F ≤ 2 * m) (F1 : β * m ≤ F) (E0 : 0 ≤ E) (E1 : E ≤ t * ϱ * m) :
    P / M = F / (2 * M) + I / (2 * M) + E / (2 * M) + a / (2 * M) + k / M ∧ 0 ≤ a / (2 * M) ∧
      a / (2 * M) ≤ 1 ∧ F / (2 * M) ≤ m / M ∧ β / 2 * (m / M) ≤ F / (2 * M) ∧ 0 ≤ E / (2 * M) ∧
        E / (2 * M) ≤ t * ϱ * (m / M) := by
  have M1 : 0 < M := by linarith
  refine ⟨by field_simp; linarith, by positivity, by rw [div_le_one (by positivity)]; linarith,
    ?_, ?_, by positivity, ?_⟩
  · rw [show m / M = 2 * m / (2 * M) by field_simp]; gcongr
  · rw [show β / 2 * (m / M) = β * m / (2 * M) by field_simp]; gcongr
  · rw [← mul_div_assoc]
    calc E / (2 * M) ≤ E / M := by gcongr; linarith
      _ ≤ _ := by gcongr

theorem bu_r2 {m M K β lam x n : ℝ} (m0 : 0 < m) (M0 : 0 < M) (K0 : 0 < K) (β0 : 0 < β)
    (l0 : 0 < lam) (hx : x ≤ 2 * (m / M)) (hn : β * lam * m / 4 ≤ n) :
    x / n ≤ 8 / (β * lam * M) ∧ 4 * lam * M / K * (8 / (β * lam * M)) = 32 / (β * K) := by
  constructor
  · refine (div_le_div₀ (by positivity) hx (by positivity) hn).trans_eq ?_
    field_simp; norm_num
  · field_simp; norm_num

theorem bu_vC (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (hs : c s = i) (hi3 : i ≤ 3) (x : Γ × Bool → ℕ) (hx : ∀ σ, (x σ : ℝ) ≤ 2 * (m / M))
    (v : V) (hv : i < c v) : 0 ≤ buO H c φ K i x s v ∧ buO H c φ K i x s v ≤ ε / 3 := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have β0 : 0 < β i := by linarith [C.εβ i, C.ε0]
  have lam0 := C.l0 i
  have h1 := N.oo s v (by omega) (by omega)
  rw [hs] at h1
  refine ⟨sum_nonneg fun σ _ => by positivity, ?_⟩
  refine (sum_le_card_nsmul _ _ (8 / (β i * lam i * M)) fun σ hσ => ?_).trans ?_
  · have h2 := N.ca s (by omega) σ (by rw [hs]; exact (mem_filter.1 hσ).2.1)
    rw [hs] at h2
    exact (bu_r2 m0 M0 K0 β0 lam0 (hx σ) h2).1
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [(bu_r2 (x := 0) m0 M0 K0 β0 lam0 (by positivity) le_rfl).2, div_le_iff₀ (by positivity)]
    linarith [C.Kb i]

theorem bu_vI (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (I : BuInv H c φ τ kk p m M K ϱ ε i G) (hs : c s = i) (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (hp1 : ∀ g, |(p g : ℝ) - P / M| ≤ 1) (hτ3 : ∀ σ, (τ s σ : ℝ) ≤ 3)
    (hk1 : ∀ g, |(kk s g : ℝ) - k / M| ≤ 1) {nE as : ℝ}
    (h1 : (P : ℝ) / M = (#{u | H.Adj s u ∧ i < c u} : ℝ) / (2 * M) +
      (#{u | H.Adj s u ∧ c u = i} : ℝ) / (2 * M) + nE + as + k / M) (a0 : 0 ≤ as) (a1 : as ≤ 1)
    (F1 : (#{u | H.Adj s u ∧ i < c u} : ℝ) / (2 * M) ≤ m / M)
    (F2 : β i / 2 * (m / M) ≤ (#{u | H.Adj s u ∧ i < c u} : ℝ) / (2 * M)) (E0 : 0 ≤ nE)
    (E1 : nE ≤ ((i : ℝ) - 1) * ϱ * (m / M)) (o : V → ℝ)
    (ho : ∀ v, i < c v → 0 ≤ o v ∧ o v ≤ ε / 3) (σ : Γ × Bool) (hσ : buIn K i σ.2 (φ s σ.1)) :
    |(p σ.1 : ℝ) - kk s σ.1 - τ s σ - buLe H c φ G i s σ -
      ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1),
        (1 - o v) / (buAv K c φ s v : ℝ)| ≤ (21 * ((i : ℝ) - 1) * ϱ + 4 * ε) * (m / M) ∧
        kk s σ.1 + τ s σ + buLe H c φ G i s σ ≤ p σ.1 := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have ε0 := C.ε0
  have h2 := N.me s (by omega) σ (by rwa [hs])
  have h3 := I.fr s (by omega) σ (by rwa [hs])
  have h4 := (N.prev C hi hi3 I s hs.ge σ).1
  rw [hs] at h2 h3
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = m / M := ⟨_, rfl⟩
  rw [← hU] at h2 h3 h4 u1 U0 F1 F2 E1 ⊢
  have h5 : (0 : ℝ) ≤ #{u | H.Adj s u ∧ c u < i ∧ G s u = σ.1 ∧
    buSt σ.2 (φ s σ.1) (φ u σ.1)} := Nat.cast_nonneg _
  have h6 : (buLe H c φ G i s σ : ℝ) = buLd H c φ G s i σ + #{u | H.Adj s u ∧ c u < i ∧
    G s u = σ.1 ∧ buSt σ.2 (φ s σ.1) (φ u σ.1)} := by exact_mod_cast bu_vB φ σ
  have h7 : ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1),
      (1 - o v) / (buAv K c φ s v : ℝ) =
      ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), 1 / (buAv K c φ s v : ℝ) -
      ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), o v / buAv K c φ s v := by
    rw [← sum_sub_distrib]
    simp only [sub_div]
  have h8 : ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1),
      o v / (buAv K c φ s v : ℝ) ≤ ε / 2 * U := by
    calc _ ≤ ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1),
          ε / 3 * (1 / (buAv K c φ s v : ℝ)) := by
          refine sum_le_sum fun v hv => ?_
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (ho v (mem_filter.1 hv).2.2.1).2 (Nat.cast_nonneg _)
      _ = ε / 3 * ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1),
          (1 / (buAv K c φ s v : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ ε / 3 * (3 / 2 * U) := by
          have h9 := (abs_le.1 h2).2
          have h10 : ε * U ≤ 1 / 1000 * U := mul_le_mul_of_nonneg_right ε1 U0.le
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by ring
  obtain ⟨h9, h10⟩ := abs_le.1 h3
  have h11 := bu_num1 (t := (i : ℝ) - 1) h1 a0 a1 (hp1 σ.1) (hk1 σ.1) (Nat.cast_nonneg _)
    (hτ3 σ) (L := buLe H c φ G i s σ) (by rw [h6]; linarith) (by rw [h6]; linarith) E0 E1 h2
    (sum_nonneg fun v hv => div_nonneg (ho v (mem_filter.1 hv).2.2.1).1 (Nat.cast_nonneg _)) h8 h7
    u1
  refine ⟨h11.1, ?_⟩
  have h12 := mul_le_mul_of_nonneg_right (bu_xi C hi hi3).2.2 U0.le
  have h13 : 0 ≤ β i * U := mul_nonneg (by linarith [C.εβ i]) U0.le
  have h14 : (kk s σ.1 : ℝ) + τ s σ + buLe H c φ G i s σ ≤ p σ.1 := by linarith [h11.2]
  exact_mod_cast h14

theorem bu_vX (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (I : BuInv H c φ τ kk p m M K ϱ ε i G) (hs : c s = i) (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (hp : ∑ g, p g = P) (hp1 : ∀ g, |(p g : ℝ) - P / M| ≤ 1) (ha : ∀ v, a v ≤ 3)
    (hτ : ∀ v, ∑ σ, τ v σ = a v) (hτ' : ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1))
    (hd : H.degree s + a s + 2 * k = 2 * P)
    (hb : β i * m ≤ (#{u | H.Adj s u ∧ i < c u} : ℝ))
    (hk : ∑ g, kk s g = k) (hk1 : ∀ g, |(kk s g : ℝ) - k / M| ≤ 1) :
    (∀ σ, buX H c φ τ kk p G i s σ + buLe H c φ G i s σ + τ s σ + kk s σ.1 = p σ.1) ∧
      ∑ σ, buX H c φ τ kk p G i s σ = #{u | H.Adj s u ∧ i < c u} ∧
      (∀ σ, (buX H c φ τ kk p G i s σ : ℝ) ≤ 2 * (m / M)) ∧
      ∀ σ, buIn K i σ.2 (φ s σ.1) → |(buX H c φ τ kk p G i s σ : ℝ) -
        ∑ v with H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1),
        (1 - buO H c φ K i (buX H c φ τ kk p G i s) s v) / (buAv K c φ s v : ℝ)| ≤
          (21 * ((i : ℝ) - 1) * ϱ + 4 * ε) * (m / M) := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have M1 : (100 : ℝ) ≤ M := by exact_mod_cast C.M0
  obtain ⟨d1, d2⟩ := bu_deg H c i s
  have h0 : (0 : ℝ) ≤ #{u | H.Adj s u ∧ c u = i} := Nat.cast_nonneg _
  have h1 := bu_r1 (I := (#{u | H.Adj s u ∧ c u = i} : ℝ)) (a := a s) (k := k) (P := P) M1 (by
      rw [d1, d2] at hd
      have h : (#{u | H.Adj s u ∧ i < c u} : ℝ) + (#{u | H.Adj s u ∧ c u = i} +
        #{u | H.Adj s u ∧ c u < i}) + a s + 2 * k = 2 * P := by exact_mod_cast hd
      rw [← h, add_assoc (#{u | H.Adj s u ∧ i < c u} : ℝ)]) (Nat.cast_nonneg _)
    (by exact_mod_cast ha s) (by exact_mod_cast (card_le_univ _).trans N.nV) hb (Nat.cast_nonneg _)
    (N.prev C hi hi3 I s hs.ge ((univ_nonempty_iff.1 (card_pos.1 (by
      rw [card_univ, N.nΓ]; have := C.M0; omega) : (univ : Finset Γ).Nonempty)).some, true)).2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h1
  have hτ3 : ∀ σ, (τ s σ : ℝ) ≤ 3 := fun σ => by
    have h1 := single_le_sum (f := τ s) (fun _ _ => Nat.zero_le _) (mem_univ σ)
    rw [hτ] at h1
    exact_mod_cast h1.trans (ha s)
  have U1 : ε * (m / M) ≤ 1 / 1000 * (m / M) := mul_le_mul_of_nonneg_right ε1 U0.le
  have PU : (P : ℝ) / M ≤ m / M := div_le_div_of_nonneg_right (by exact_mod_cast C.Pm) M0.le
  have x1 : ∀ σ, (buX H c φ τ kk p G i s σ : ℝ) ≤ 2 * (m / M) := fun σ => by
    have h8 : buX H c φ τ kk p G i s σ ≤ p σ.1 := by rw [buX]; omega
    have h9 : (buX H c φ τ kk p G i s σ : ℝ) ≤ p σ.1 := by exact_mod_cast h8
    linarith [(abs_le.1 (hp1 σ.1)).2]
  have h8 := fun σ hσ => bu_vI C N I hs hi hi3 hp1 hτ3 hk1 h1 h2 h3 h4 h5 h6 h7
    (buO H c φ K i (buX H c φ τ kk p G i s) s) (fun v hv => bu_vC C N hs hi3 _ x1 v hv) σ hσ
  have h9 : ∀ σ, kk s σ.1 + τ s σ + buLe H c φ G i s σ ≤ p σ.1 := by
    intro σ
    by_cases h : buIn K i σ.2 (φ s σ.1)
    · exact (h8 σ h).2
    · obtain ⟨h9, h10⟩ := bu_vO (G := G) C N hτ' hs hi3 σ h
      rw [h9, h10, add_zero, add_zero]
      have h11 := (abs_le.1 (hp1 σ.1)).1
      have h12 := (abs_le.1 (hk1 σ.1)).2
      have h13 : 500 * ε * (m / M) ≤ β i / 2 * (m / M) :=
        mul_le_mul_of_nonneg_right (by linarith [C.εβ i]) U0.le
      have h14 : (0 : ℝ) ≤ (#{u | H.Adj s u ∧ c u = i} : ℝ) / (2 * M) :=
        div_nonneg h0 (by linarith)
      have : (kk s σ.1 : ℝ) ≤ p σ.1 := by linarith
      exact_mod_cast this
  have h10 : ∀ σ, buX H c φ τ kk p G i s σ + buLe H c φ G i s σ + τ s σ + kk s σ.1 = p σ.1 :=
    fun σ => by have := h9 σ; rw [buX]; omega
  refine ⟨h10, ?_, x1, fun σ hσ => ?_⟩
  · have h1 : ∑ σ : Γ × Bool, (buX H c φ τ kk p G i s σ + buLe H c φ G i s σ + τ s σ + kk s σ.1) =
        ∑ σ : Γ × Bool, p σ.1 := sum_congr rfl fun σ _ => h10 σ
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, bu_vA I hs, hτ,
      Fintype.sum_prod_type (f := fun σ : Γ × Bool => kk s σ.1),
      Fintype.sum_prod_type (f := fun σ : Γ × Bool => p σ.1)] at h1
    simp only [sum_const, card_univ, Fintype.card_bool, smul_eq_mul, ← mul_sum, hk, hp] at h1
    omega
  · have h11 := (h8 σ hσ).1
    have h12 : (buX H c φ τ kk p G i s σ : ℝ) = p σ.1 - kk s σ.1 - τ s σ - buLe H c φ G i s σ := by
      have h13 : (buX H c φ τ kk p G i s σ : ℝ) + buLe H c φ G i s σ + τ s σ + kk s σ.1 = p σ.1 := by
        exact_mod_cast h10 σ
      linarith
    rw [h12]; exact h11

end

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {τ : V → Γ × Bool → ℕ} {kk : V → Γ → ℕ} {p : Γ → ℕ} {i : ℕ} {G : V → V → Γ} {s : V} {k : ℕ}

theorem bu_cI (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (hs : c s = i) (hi3 : i ≤ 3) :
    1.9 * (M : ℝ) + 2 ≤ #(univ.filter fun σ : Γ × Bool => buIn K i σ.2 (φ s σ.1)) := by
  have M1 : (100 : ℝ) ≤ M := by exact_mod_cast C.M0
  have h1 := N.ex s (by omega)
  rw [hs] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Γ × Bool)))
    (p := fun σ => buIn K i σ.2 (φ s σ.1))
  rw [card_univ, Fintype.card_prod, N.nΓ, Fintype.card_bool] at h2
  have h1 : (20 : ℝ) * #{σ : Γ × Bool | ¬ buIn K i σ.2 (φ s σ.1)} ≤ M := by exact_mod_cast h1
  have h2 : (#{σ : Γ × Bool | buIn K i σ.2 (φ s σ.1)} : ℝ) +
    #{σ : Γ × Bool | ¬ buIn K i σ.2 (φ s σ.1)} = M * 2 := by exact_mod_cast h2
  linarith

theorem bu_mv (C : BuCte m P M K θ ϱ ε υ γ e β lam) (v : V) :
    3 / 4 * (M : ℝ) ≤ buMv M γ c v ∧ buMv M γ c v ≤ M := by
  have M0 := C.u.2.1
  unfold buMv; split_ifs
  · exact ⟨mul_le_mul_of_nonneg_right C.γ0 M0.le, mul_le_of_le_one_left M0.le C.γ1⟩
  · constructor <;> linarith

theorem bu_vert [Nonempty Γ] (C : BuCte m P M K θ ϱ ε υ γ e β lam)
    (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (I : BuInv H c φ τ kk p m M K ϱ ε i G) (hs : c s = i) (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (hp : ∑ g, p g = P) (hp1 : ∀ g, |(p g : ℝ) - P / M| ≤ 1) (ha : ∀ v, a v ≤ 3)
    (hτ : ∀ v, ∑ σ, τ v σ = a v) (hτ' : ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1))
    (hd : H.degree s + a s + 2 * k = 2 * P)
    (hb : β i * m ≤ (#{u | H.Adj s u ∧ i < c u} : ℝ))
    (hk : ∑ g, kk s g = k) (hk1 : ∀ g, |(kk s g : ℝ) - k / M| ≤ 1) :
    ∃ μ : (V → Γ × Bool) → ℝ, (∀ f, 0 ≤ μ f) ∧ ∑ f, μ f = 1 ∧
      (∀ f, μ f ≠ 0 → (∀ v, H.Adj s v → i < c v → buSt (f v).2 (φ s (f v).1) (φ v (f v).1)) ∧
        ∀ σ, #{v | H.Adj s v ∧ i < c v ∧ f v = σ} + buLe H c φ G i s σ + τ s σ + kk s σ.1 =
          p σ.1) ∧
      ∀ v, H.Adj s v → i < c v → ∀ σ : Γ × Bool, buSt σ.2 (φ s σ.1) (φ v σ.1) →
        (buIn K i σ.2 (φ s σ.1) → |∑ f with f v = σ, μ f - K / (2 * buMv M γ c v)| ≤
          (if i = 3 then θ / 20 else 1 / 4) * (K / M)) ∧
        (¬ buIn K i σ.2 (φ s σ.1) → ∑ f with f v = σ, μ f ≤ 8 / (β i * lam i * M)) := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  obtain ⟨h1, h2, h3, h4⟩ := bu_vX C N I hs hi hi3 hp hp1 ha hτ hτ' hd hb hk hk1
  obtain ⟨x, hx⟩ : ∃ x : Γ × Bool → ℕ, x = buX H c φ τ kk p G i s := ⟨_, rfl⟩
  rw [← hx] at h1 h2 h3 h4
  obtain ⟨x1, x2, -⟩ := bu_xi C hi hi3
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = if i = 3 then θ / 20 else 1 / 4 := ⟨_, rfl⟩
  rw [← hδ] at x1 x2 ⊢
  have β0 : 0 < β i := by linarith [C.εβ i, C.ε0]
  have lam0 := C.l0 i
  have M1 : (100 : ℝ) ≤ M := by exact_mod_cast C.M0
  have t0 : (0 : ℝ) ≤ (i : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hi)
  have Ξ0 : 0 ≤ 21 * ((i : ℝ) - 1) * ϱ + 4 * ε :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) t0) C.ϱ0.le) (by linarith [C.ε0])
  have cand : ∀ σ : Γ × Bool, ¬ buIn K i σ.2 (φ s σ.1) → β i * lam i * m / 4 ≤
      (#{v | H.Adj s v ∧ i < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)} : ℝ) := fun σ hσ => by
    have := N.ca s (by omega) σ (by rwa [hs])
    rwa [hs] at this
  have num3 : ∀ v, i < c v → _ := fun v hv => bu_num3 K0 M0 (bu_mv C v).1 (bu_mv C v).2 C.ε0 ε1
    (N.av s v (by rintro rfl; omega) (by omega) (by omega)) (bu_vC C N hs hi3 x h3 v hv).1
    (bu_vC C N hs hi3 x h3 v hv).2
  have eF : ∀ q : V → Prop, univ.filter (fun v => (H.Adj s v ∧ i < c v) ∧ q v) =
      univ.filter fun v => H.Adj s v ∧ i < c v ∧ q v := fun q => by
    ext v; simp only [mem_filter, mem_univ, true_and, and_assoc]
  obtain ⟨μ, m1, m2, m3, m4⟩ := bu_pesos ({v | H.Adj s v ∧ i < c v} : Finset V)
    (univ.filter fun σ : Γ × Bool => buIn K i σ.2 (φ s σ.1))
    (fun v σ => buSt σ.2 (φ s σ.1) (φ v σ.1)) x h2 (buO H c φ K i x s) (fun v => by
      unfold buO
      refine sum_congr (by ext σ; simp) fun σ _ => ?_
      rw [filter_filter, eF]) (buAv K c φ s)
    (fun v => by simp [buAv, hs]) (c := β i * m / (4 * K ^ 2))
    (Ξ := (21 * ((i : ℝ) - 1) * ϱ + 4 * ε) * (m / M)) (B := 1.9 * M) (κ := (δ - ε) * (K / M))
    (by positivity) (fun σ hσ σ' hσ' h => by
      have := N.pa s (by omega) σ σ' (by simpa [hs] using hσ) (by simpa [hs] using hσ') h
      rw [hs] at this
      refine this.trans (Nat.cast_le.2 (card_le_card fun v hv => ?_))
      simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩)
    (fun σ hσ => by
      have := cand σ (by simpa using hσ)
      rw [filter_filter, eF]
      exact_mod_cast (by positivity : 0 < β i * lam i * m / 4).trans_le this)
    (fun σ hσ => by
      rw [filter_filter, eF]
      exact h4 σ (by simpa using hσ)) (by positivity) (bu_cI C N hs hi3)
    (fun v hv => by
      have := (num3 v (mem_filter.1 hv).2.2).2.1
      have h : 0 < 1.4 * (M : ℝ) / K := by positivity
      exact_mod_cast h.trans_le this)
    (fun v hv => bu_num2 K0 M1 m0 β0 Ξ0 x1 (num3 v (mem_filter.1 hv).2.2).1 (Nat.cast_nonneg _))
    (fun v hv => le_trans (mul_le_mul_of_nonneg_right x2 (by positivity))
      (num3 v (mem_filter.1 hv).2.2).2.2.1)
  refine ⟨μ, m1, m2, fun f hf => ⟨fun v h1 h2 => (m3 f hf).1 v (by simp [h1, h2]), fun σ => ?_⟩,
    fun v h5 h6 σ h7 => ?_⟩
  · have := (m3 f hf).2 σ
    rw [← h1 σ, ← this]
    congr 4; ext v
    simp only [mem_filter, mem_univ, true_and, and_assoc]
  · obtain ⟨h8, h9⟩ := m4 v (by simp [h5, h6]) σ h7
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h10 := h8 (by simpa using h)
      have h11 := (num3 v h6).2.2.2
      have := abs_sub_le (∑ f with f v = σ, μ f) ((1 - buO H c φ K i x s v) / buAv K c φ s v)
        (K / (2 * buMv M γ c v))
      linarith
    · rw [h9 (by simpa using h), filter_filter, eF]
      exact (bu_r2 m0 M0 K0 β0 lam0 (h3 σ) (cand σ h)).1

theorem bu_carga (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (hi : 1 ≤ i) (hi2 : i ≤ 2) (w : V → V → Γ × Bool → ℝ)
    (W : BuPes H c φ m M K ε γ (if i = 3 then θ / 20 else 1 / 4) β lam i G w) (v : V)
    (hv : i < c v) (σ : Γ × Bool) : (buLd H c φ G v i σ : ℝ) ≤ 20 * ϱ * (m / M) := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  obtain ⟨g, b⟩ := σ
  have β0 : 0 < β i := by linarith [C.εβ i, C.ε0]
  have hl := C.l12 i (by omega)
  rw [ite_eq_right (by omega : i ≠ 3)] at W
  have q0 : 0 < 8 / (β i * lam i * M) := by have := C.l0 i; positivity
  have h1 : ∀ s, H.Adj v s ∧ c s = i ∧ buSt b (φ v g) (φ s g) →
      w s v (g, !b) ≤ 8 / (β i * lam i * M) := by
    rintro s ⟨h1, h2, h3⟩
    have h3 := bu_st2.1 h3
    by_cases h : buIn K i (!b) (φ s g)
    · have h4 := (abs_le.1 (W.me s v h2 hv h1.symm (g, !b) h h3)).2
      have h5 : (K : ℝ) / (2 * buMv M γ c v) ≤ K / (2 * (3 / 4 * M)) := by
        have := (bu_mv (c := c) C v).1; gcongr
      have h6 : 8 / (β i * lam i * M) = 8 / β i * (K / M) := by rw [hl]; field_simp
      have h7 : (8 : ℝ) ≤ 8 / β i := by rw [le_div_iff₀ β0]; linarith [C.β1 i]
      have h8 : (K : ℝ) / (2 * (3 / 4 * M)) = 2 / 3 * (K / M) := by field_simp; norm_num
      rw [h6]
      have h9 : (0 : ℝ) < K / M := by positivity
      have := mul_le_mul_of_nonneg_right h7 h9.le
      linarith
    · exact (W.ex s v h2 hv h1.symm (g, !b) h h3).2
  obtain ⟨x, hx⟩ : ∃ x, ∀ s, buSt b (φ v g) (φ s g) → φ s g = x := by
    cases b
    · exact ⟨φ v g - 1, fun s h => by simp [buSt] at h; omega⟩
    · exact ⟨φ v g + 1, fun s h => by simpa [buSt] using h⟩
  have h2 : (#{s | H.Adj v s ∧ c s = i ∧ buSt b (φ v g) (φ s g)} : ℝ) ≤
      2 * (ϱ * β i * m) / K + ε * β i * lam i * m / (8 * K) := by
    refine le_trans ?_ ((N.ct v i g x (by omega)).trans (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (N.sz i hi2) (by norm_num)) K0.le) _))
    exact_mod_cast card_le_card fun s hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨hs.1, hs.2.1, hx s hs.2.2⟩
  have h3 := (abs_le.1 (W.ld v hv g b)).2
  have h4 : ∑ s with H.Adj v s ∧ c s = i ∧ buSt b (φ v g) (φ s g), w s v (g, !b) ≤
      16 * ϱ * (m / M) + ε / K * (m / M) := by
    refine (sum_le_card_nsmul _ _ _ fun s hs => h1 s (mem_filter.1 hs).2).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 q0.le).trans_eq ?_
    rw [hl]; field_simp; ring
  have h5 : ε / K ≤ ε := div_le_self C.ε0.le (by exact_mod_cast (by have := C.K0; omega : 1 ≤ K))
  have h6 := mul_le_mul_of_nonneg_right h5 U0.le
  have h7 : ε * (m / M) ≤ ϱ / 100 * (m / M) :=
    mul_le_mul_of_nonneg_right (by linarith [C.εϱ]) U0.le
  have h8 : 0 < ϱ * (m / M) := mul_pos C.ϱ0 U0
  linarith

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {τ : V → Γ × Bool → ℕ} {kk : V → Γ → ℕ} {p : Γ → ℕ} {i : ℕ} {G : V → V → Γ} {s : V}

noncomputable def buG (c : V → ℕ) (i : ℕ) (G : V → V → Γ) (f : V → V → Γ × Bool) (u v : V) : Γ :=
  if c u = i ∧ i < c v then (f u v).1 else if c v = i ∧ i < c u then (f v u).1 else G u v

theorem buG1 {f : V → V → Γ × Bool} {u v : V} (h : c u = i) (h' : i < c v) :
    buG c i G f u v = (f u v).1 := by simp [buG, h, h']

theorem buG2 {f : V → V → Γ × Bool} {u v : V} (h : c v = i) (h' : i < c u) :
    buG c i G f u v = (f v u).1 := by
  rw [buG, ite_eq_right (by omega), ite_eq_left ⟨h, h'⟩]

theorem buG3 {f : V → V → Γ × Bool} {u v : V} (h : c u = c v ∨ c u < i ∨ c v < i) :
    buG c i G f u v = G u v := by
  rw [buG, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem bu_pas1 (I : BuInv H c φ τ kk p m M K ϱ ε i G) (hi3 : i ≤ 3) (f : V → V → Γ × Bool)
    (h1 : ∀ s, c s = i → ∀ v, H.Adj s v → i < c v →
      buSt (f s v).2 (φ s (f s v).1) (φ v (f s v).1))
    (h2 : ∀ s, c s = i → ∀ σ, #{v | H.Adj s v ∧ i < c v ∧ f s v = σ} + buLe H c φ G i s σ +
      τ s σ + kk s σ.1 = p σ.1)
    (h3 : ∀ v, i ≤ 2 → i < c v → ∀ σ,
      (buLd H c φ (buG c i G f) v i σ : ℝ) ≤ 20 * ϱ * (m / M)) :
    BuInv H c φ τ kk p m M K ϱ ε (i + 1) (buG c i G f) where
  sy u v := by
    by_cases h : c u = i ∧ i < c v
    · rw [buG1 h.1 h.2, buG2 h.1 h.2]
    · by_cases h' : c v = i ∧ i < c u
      · rw [buG2 h'.1 h'.2, buG1 h'.1 h'.2]
      · by_cases h4 : c u = c v ∨ c u < i ∨ c v < i
        · rw [buG3 h4, buG3 (by omega)]; exact I.sy u v
        · unfold buG
          rw [ite_eq_right h, ite_eq_right h', ite_eq_right h', ite_eq_right h]; exact I.sy u v
  ok u v huv h := by
    by_cases h4 : c u = c v ∨ c u < i ∨ c v < i
    · rw [buG3 h4]; exact I.ok u v huv h4
    · by_cases h5 : c u = i
      · rw [buG1 h5 (by omega)]; exact ⟨_, h1 u h5 v huv (by omega)⟩
      · have h6 : c v = i := by omega
        rw [buG2 h6 (by omega)]; exact ⟨_, bu_st2.1 (h1 v h6 u huv.symm (by omega))⟩
  ex s hs hs3 σ := by
    by_cases h : c s = i
    · rw [← h2 s h σ]
      congr 2
      have h4 : buLt H φ (buG c i G f) s σ = #{u | H.Adj s u ∧ i < c u ∧ f s u = σ} +
          buLe H c φ G i s σ := by
        rw [buLt, buLe, ← card_union_of_disjoint (disjoint_filter.2 fun u _ h h' => by omega)]
        congr 1; ext u
        simp only [mem_filter, mem_univ, true_and, mem_union]
        by_cases hu : i < c u
        · rw [buG1 h hu]
          constructor
          · rintro ⟨h5, h6, h7⟩
            refine Or.inl ⟨h5, hu, Prod.ext h6 (bu_st1 (h1 s h u h5 hu) ?_)⟩
            rw [h6]; exact h7
          · rintro (⟨h5, -, h6⟩ | ⟨-, h5, -⟩)
            · have := h1 s h u h5 hu
              rw [h6] at this ⊢
              exact ⟨h5, rfl, this⟩
            · omega
        · rw [buG3 (by omega)]
          constructor
          · rintro ⟨h5, h6⟩; exact Or.inr ⟨h5, by omega, h6⟩
          · rintro (⟨-, h5, -⟩ | ⟨h5, -, h6⟩)
            · omega
            · exact ⟨h5, h6⟩
      exact h4
    · rw [← I.ex s (by omega) hs3 σ]
      congr 2
      unfold buLt
      congr 1; ext u
      rw [mem_filter, mem_filter, buG3 (by omega)]
  ea v j h4 h5 h6 h7 σ := by
    by_cases h : j = i
    · subst h; exact h3 v h5 h7 σ
    · refine le_trans (le_of_eq ?_) (I.ea v j h4 h5 (by omega) h7 σ)
      unfold buLd
      congr 2; ext u
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h8, h9, h10⟩; rw [buG3 (by omega)] at h10; exact ⟨h8, h9, h10⟩
      · rintro ⟨h8, h9, h10⟩; rw [buG3 (by omega)]; exact ⟨h8, h9, h10⟩
  fr s hs σ hσ := by
    have h4 : buLd H c φ (buG c i G f) s (c s) σ = buLd H c φ G s (c s) σ := by
      unfold buLd
      congr 1; ext u
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h8, h9, h10⟩; rw [buG3 (by omega)] at h10; exact ⟨h8, h9, h10⟩
      · rintro ⟨h8, h9, h10⟩; rw [buG3 (by omega)]; exact ⟨h8, h9, h10⟩
    rw [h4]; exact I.fr s hs σ hσ

theorem bu_pas2 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam)
    (μ : V → (V → Γ × Bool) → ℝ) (h0 : ∀ s f, 0 ≤ μ s f) (h1 : ∀ s, ∑ f, μ s f = 1)
    (h2 : ∀ s, c s = i → ∀ f, μ s f ≠ 0 → ∀ v, H.Adj s v → i < c v →
      buSt (f v).2 (φ s (f v).1) (φ v (f v).1)) :
    ∃ f : V → V → Γ × Bool, (∀ s, μ s (f s) ≠ 0) ∧ ∀ v, i < c v → ∀ g b,
      |(buLd H c φ (buG c i G f) v i (g, b) : ℝ) - ∑ s with H.Adj v s ∧ c s = i ∧
        buSt b (φ v g) (φ s g), ∑ f with f v = (g, !b), μ s f| ≤ ε * (m / M) := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have ε0 := C.ε0
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast (by have := C.M0; omega : 1 ≤ M)
  obtain ⟨f, f1, f2⟩ := bu_sorteo (J := V × Γ × Bool) μ h0 h1
    (fun j s f => if H.Adj j.1 s ∧ c s = i ∧ f j.1 = j.2 then 1 else 0)
    (fun j s f => by split_ifs <;> norm_num) (fun j s f => by split_ifs <;> norm_num)
    (fun _ => univ) (2 * m) (ε * (m / M)) (by positivity)
    (fun _ => by rw [card_univ]; exact_mod_cast N.nV) (by positivity) (by
      have : (m : ℝ) / M ≤ m := div_le_self m0.le M1
      have : ε * (m / M) ≤ 1 * m := by gcongr; linarith
      linarith) (by
      refine lt_of_le_of_lt ?_ C.pb
      rw [Fintype.card_prod, Fintype.card_prod, N.nΓ, Fintype.card_bool]
      push_cast
      have h3 : (Fintype.card V : ℝ) ≤ 2 * m := by exact_mod_cast N.nV
      have h4 := Real.exp_pos (-((ε * (m / M)) ^ 2 / (8 * m)))
      rw [show (4 * (2 * (m : ℝ))) = 8 * m by ring]
      calc _ ≤ 2 * (m : ℝ) * (M * 2) * (2 * Real.exp (-((ε * (m / M)) ^ 2 / (8 * m)))) := by gcongr
        _ ≤ _ := by nlinarith [mul_pos (mul_pos m0 M0) h4])
  refine ⟨f, f1, fun v hv g b => ?_⟩
  have h3 := f2 (v, g, !b)
  have h4 : (buLd H c φ (buG c i G f) v i (g, b) : ℝ) =
      ∑ s, if H.Adj v s ∧ c s = i ∧ f s v = (g, !b) then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, buLd]
    congr 2; ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h5, h6, h7, h8⟩
      rw [buG2 h6 hv] at h7
      refine ⟨h5, h6, Prod.ext h7 (bu_st1 (h2 s h6 _ (f1 s) v h5.symm hv) ?_)⟩
      rw [h7]; exact bu_st2.1 h8
    · rintro ⟨h5, h6, h7⟩
      have h8 := h2 s h6 _ (f1 s) v h5.symm hv
      rw [buG2 h6 hv, h7]
      rw [h7] at h8
      exact ⟨h5, h6, rfl, by simpa using bu_st2.1 h8⟩
  have h5 : ∑ s, ∑ f, μ s f * (if H.Adj v s ∧ c s = i ∧ f v = (g, !b) then 1 else 0) =
      ∑ s with H.Adj v s ∧ c s = i ∧ buSt b (φ v g) (φ s g), ∑ f with f v = (g, !b), μ s f := by
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h6 : H.Adj v s ∧ c s = i
    · simp only [h6, true_and, mul_ite, mul_one, mul_zero, ← sum_filter]
      by_cases h7 : buSt b (φ v g) (φ s g)
      · rw [ite_eq_left h7]
      · rw [ite_eq_right h7]
        refine sum_eq_zero fun f' hf => ?_
        by_contra h8
        have h9 := h2 s h6.2 f' h8 v h6.1.symm hv
        rw [(mem_filter.1 hf).2] at h9
        exact h7 (bu_st2.2 h9)
    · rw [ite_eq_right fun h7 => h6 ⟨h7.1, h7.2.1⟩]
      exact sum_eq_zero fun f' _ => by rw [ite_eq_right fun h7 => h6 ⟨h7.1, h7.2.1⟩, mul_zero]
  rw [h4, ← h5]
  exact h3

theorem bu_paso (C : BuCte m P M K θ ϱ ε υ γ e β lam) {V Γ : Type} [Fintype V] [Fintype Γ]
    (H : SimpleGraph V) (c a k : V → ℕ) (φ : V → Γ → ℕ)
    (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam) (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ)
    (p : Γ → ℕ) (hp : ∑ g, p g = P) (hp1 : ∀ g, |(p g : ℝ) - P / M| ≤ 1) (ha : ∀ v, a v ≤ 3)
    (hd : ∀ v, c v ≤ 3 → H.degree v + a v + 2 * k v = 2 * P)
    (hb : ∀ v, c v ≤ 3 → β (c v) * m ≤ (#{u | H.Adj v u ∧ c v < c u} : ℝ))
    (hτ : ∀ v, ∑ σ, τ v σ = a v) (hτ' : ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1))
    (hk : ∀ v, c v ≤ 3 → ∑ g, kk v g = k v) (hk1 : ∀ v g, c v ≤ 3 → |(kk v g : ℝ) - k v / M| ≤ 1)
    (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) (G : V → V → Γ) (I : BuInv H c φ τ kk p m M K ϱ ε i G) :
    ∃ (G' : V → V → Γ) (w : V → V → Γ × Bool → ℝ),
      BuInv H c φ τ kk p m M K ϱ ε (i + 1) G' ∧
        BuPes H c φ m M K ε γ (if i = 3 then θ / 20 else 1 / 4) β lam i G' w := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.1 (by rw [N.nΓ]; have := C.M0; omega)
  have h : ∀ s, ∃ μ : (V → Γ × Bool) → ℝ, (∀ f, 0 ≤ μ f) ∧ ∑ f, μ f = 1 ∧ (c s = i →
      (∀ f, μ f ≠ 0 → (∀ v, H.Adj s v → i < c v → buSt (f v).2 (φ s (f v).1) (φ v (f v).1)) ∧
        ∀ σ, #{v | H.Adj s v ∧ i < c v ∧ f v = σ} + buLe H c φ G i s σ + τ s σ + kk s σ.1 =
          p σ.1) ∧
      ∀ v, H.Adj s v → i < c v → ∀ σ : Γ × Bool, buSt σ.2 (φ s σ.1) (φ v σ.1) →
        (buIn K i σ.2 (φ s σ.1) → |∑ f with f v = σ, μ f - K / (2 * buMv M γ c v)| ≤
          (if i = 3 then θ / 20 else 1 / 4) * (K / M)) ∧
        (¬ buIn K i σ.2 (φ s σ.1) → ∑ f with f v = σ, μ f ≤ 8 / (β i * lam i * M))) := by
    intro s
    by_cases hs : c s = i
    · obtain ⟨μ, m1, m2, m3⟩ := bu_vert C N I hs hi hi3 hp hp1 ha hτ hτ' (hd s (by omega))
        (by have := hb s (by omega); rwa [hs] at this) (hk s (by omega))
        fun g => hk1 s g (by omega)
      exact ⟨μ, m1, m2, fun _ => m3⟩
    · exact ⟨fun f => if f = fun _ => Classical.arbitrary _ then 1 else 0,
        fun f => by dsimp only; split_ifs <;> norm_num, by simp, fun h => absurd h hs⟩
  choose μ m1 m2 m3 using h
  obtain ⟨f, f1, f2⟩ := bu_pas2 (G := G) C N μ m1 m2 fun s hs f hf => ((m3 s hs).1 f hf).1
  have W : BuPes H c φ m M K ε γ (if i = 3 then θ / 20 else 1 / 4) β lam i (buG c i G f)
      fun s v σ => ∑ f with f v = σ, μ s f :=
    ⟨fun s v h1 h2 h3 σ h4 h5 => ((m3 s h1).2 v h3 h2 σ h5).1 h4,
      fun s v h1 h2 h3 σ h4 h5 => ⟨sum_nonneg fun f _ => m1 s f, ((m3 s h1).2 v h3 h2 σ h5).2 h4⟩,
      f2⟩
  exact ⟨buG c i G f, _, bu_pas1 I hi3 f (fun s hs => ((m3 s hs).1 _ (f1 s)).1)
    (fun s hs => ((m3 s hs).1 _ (f1 s)).2)
    fun v h1 h2 σ => bu_carga C N hi h1 _ W v h2 σ, W⟩

end

section

theorem bk_ev (A c : ℝ) (n : ℕ) (hc : 0 < c) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    A * x ^ n * Real.exp (-(c * x)) < 1 := by
  have a1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (A / c ^ n)
  have a3 := a1.comp (Filter.tendsto_id.const_mul_atTop hc)
  simp only [mul_zero] at a3
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (a3.eventually_lt_const one_pos)
  refine ⟨X, fun x hx => (hX x hx).trans_le' (le_of_eq ?_)⟩
  simp only [Function.comp, id]
  field_simp
  rw [mul_pow]; ring

theorem bk_mM {Q x M m ε : ℝ} (hx : 1 ≤ x) (he : 0 < ε) (hm : x ^ 10 = m)
    (h : 100 * Q ≤ ε * x) (hM : M ≤ Q * x) : 100 * M ≤ ε * m := by
  have a1 : x ^ 2 ≤ x ^ 10 := pow_le_pow_right₀ hx (by norm_num)
  calc 100 * M ≤ 100 * (Q * x) := by gcongr
    _ = 100 * Q * x := by ring
    _ ≤ ε * x * x := by gcongr
    _ = ε * x ^ 2 := by ring
    _ ≤ ε * x ^ 10 := by gcongr
    _ = ε * m := by rw [hm]

theorem bk_pe {Q x M m e : ℝ} (hx : 1 ≤ x) (hm : x ^ 10 = m) (hM : Q * x / 2 ≤ M)
    (h : 10 ^ 6 * x ^ 50 * Real.exp (-(e ^ 2 * Q / 8 * x)) < 1) :
    10 ^ 6 * m ^ 5 * Real.exp (-(e ^ 2 * M / 4)) ≤ 1 := by
  refine le_trans ?_ h.le
  have a2 : m ^ 5 = x ^ 50 := by rw [← hm]; ring
  rw [a2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  have a3 : e ^ 2 * (Q * x / 2) ≤ e ^ 2 * M := by gcongr
  linarith

theorem bk_pb {Q x M m ε : ℝ} (hx : 1 ≤ x) (hQ : 0 < Q) (hm : x ^ 10 = m) (hM0 : 0 < M)
    (hM : M ≤ Q * x) (h : 16 * Q * x ^ 11 * Real.exp (-(ε ^ 2 / (8 * Q ^ 2) * x)) < 1) :
    16 * m * M * Real.exp (-((ε * (m / M)) ^ 2 / (8 * m))) < 1 := by
  refine lt_of_le_of_lt ?_ h
  have x0 : 0 < x := by linarith
  have m0 : 0 < m := by rw [← hm]; positivity
  have a1 : 16 * m * M ≤ 16 * Q * x ^ 11 := by
    calc 16 * m * M ≤ 16 * m * (Q * x) := by gcongr
      _ = _ := by rw [← hm]; ring
  have a2 : ε ^ 2 / (8 * Q ^ 2) * x ≤ (ε * (m / M)) ^ 2 / (8 * m) := by
    have a3 : (ε * (m / M)) ^ 2 / (8 * m) = ε ^ 2 * m / (8 * M ^ 2) := by field_simp
    have a4 : ε ^ 2 * m / (8 * (Q * x) ^ 2) ≤ ε ^ 2 * m / (8 * M ^ 2) := by gcongr
    have a5 : ε ^ 2 * m / (8 * (Q * x) ^ 2) = ε ^ 2 / (8 * Q ^ 2) * x ^ 8 := by
      rw [← hm]; field_simp
    have a6 : x ≤ x ^ 8 := le_self_pow₀ hx (by norm_num)
    rw [a3]
    refine le_trans ?_ (a5 ▸ a4)
    gcongr
  exact mul_le_mul a1 (Real.exp_le_exp.2 (neg_le_neg a2)) (Real.exp_pos _).le (by positivity)

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_ctes (β₂ β₃ θ : ℝ) (h2 : 0 < β₂) (h2' : β₂ ≤ 1) (h3 : 0 < β₃) (h3' : β₃ ≤ 1)
    (ht : 0 < θ) (ht' : θ ≤ 1) (Q r : ℕ) (hr : 1 ≤ r) (hQ : 4 * r ≤ Q) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ β₁ : ℝ, 0 < β₁ → β₁ ≤ 1 → ∃ m₀ : ℕ, ∀ m P : ℕ, m₀ ≤ m → m ≤ 8 * P →
      P ≤ m → ∃ (L K : ℕ) (ε υ e : ℝ) (lam : ℕ → ℝ), (L : ℝ) ≤ (m : ℝ) ^ (1 / 10 : ℝ) ∧
        BuCte m P (Q * L) K θ ϱ ε υ (1 - r / Q) e
          (fun i => if i = 1 then β₁ else if i = 2 then β₂ else β₃) lam := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = min (θ * β₃ / 50000) (β₂ / 4000) := ⟨_, rfl⟩
  have r0 : 0 < ϱ := hϱ ▸ lt_min (by positivity) (by positivity)
  have r1 : ϱ ≤ θ * β₃ / 50000 := hϱ ▸ min_le_left _ _
  have r2 : ϱ ≤ β₂ / 4000 := hϱ ▸ min_le_right _ _
  refine ⟨ϱ, r0, fun β₁ h1 h1' => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min β₁ (min β₂ β₃) := ⟨_, rfl⟩
  have b0 : 0 < b := hb ▸ lt_min h1 (lt_min h2 h3)
  have b1 : b ≤ β₁ := hb ▸ min_le_left _ _
  have b2 : b ≤ β₂ := hb ▸ (min_le_right _ _).trans (min_le_left _ _)
  have b3 : b ≤ β₃ := hb ▸ (min_le_right _ _).trans (min_le_right _ _)
  have b4 : b ≤ 1 := b1.trans h1'
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (ϱ / 100) (b / 1000) := ⟨_, rfl⟩
  have e0 : 0 < ε := hε ▸ lt_min (by positivity) (by positivity)
  have e1 : ε ≤ ϱ / 100 := hε ▸ min_le_left _ _
  have e2 : ε ≤ b / 1000 := hε ▸ min_le_right _ _
  obtain ⟨υ, hυ⟩ : ∃ υ, υ = ε / 100 := ⟨_, rfl⟩
  have u0 : 0 < υ := by rw [hυ]; positivity
  have u1 : υ ≤ 1 := by rw [hυ]; linarith
  have w0 : 0 < ε * b * υ := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (⌈200 / (ε * b * υ)⌉₊ + 50) := ⟨_, rfl⟩
  have k0 : 100 ≤ K := by omega
  have k1 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have k2 : 100 ≤ ε * b * υ * K := by
    have := Nat.le_ceil (200 / (ε * b * υ))
    rw [div_le_iff₀ w0] at this
    rw [hK]; push_cast; linarith
  obtain ⟨e, he⟩ : ∃ e, e = ε * b * υ / (100 * K ^ 2) := ⟨_, rfl⟩
  have z0 : 0 < e := by rw [he]; positivity
  have q1 : (4 : ℝ) ≤ Q := by exact_mod_cast (by omega : 4 ≤ Q)
  have q0 : (0 : ℝ) < Q := by linarith
  obtain ⟨X₁, hX₁⟩ := bk_ev (10 ^ 6) (e ^ 2 * Q / 8) 50 (by positivity)
  obtain ⟨X₂, hX₂⟩ := bk_ev (16 * Q) (ε ^ 2 / (8 * Q ^ 2)) 11 (by positivity)
  obtain ⟨X, hX⟩ : ∃ X, X = 50 + |X₁| + |X₂| + 100 * Q / ε + K + 1 / e := ⟨_, rfl⟩
  have x0 : 0 < 100 * Q / ε := by positivity
  have x1 : 0 < 1 / e := by positivity
  have x2 := le_abs_self X₁
  have x3 := le_abs_self X₂
  have x4 := abs_nonneg X₁
  have x5 := abs_nonneg X₂
  refine ⟨⌈X ^ 10⌉₊ + 1, fun m P hm hmP hPm => ?_⟩
  have m0 : 0 < m := by omega
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  obtain ⟨x, hx⟩ : ∃ x, x = (m : ℝ) ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  have y0 : 0 < x := by rw [hx]; positivity
  have y1 : x ^ 10 = m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul m1.le]; norm_num
  have y2 : (m : ℝ) ^ (9 / 10 : ℝ) = x ^ 9 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul m1.le]; norm_num
  have y3 : X ≤ x := by
    have a1 : X ^ 10 ≤ x ^ 10 := by
      rw [y1]; exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    exact le_of_pow_le_pow_left₀ (by norm_num) y0.le a1
  have y4 : 100 * Q ≤ ε * x := by
    have : 100 * Q / ε ≤ x := by linarith
    rw [div_le_iff₀ e0] at this; linarith
  have y5 : 1 ≤ e * x := by
    have : 1 / e ≤ x := by linarith
    rw [div_le_iff₀ z0] at this; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = ⌊x⌋₊ := ⟨_, rfl⟩
  have l1 : (L : ℝ) ≤ x := hL ▸ Nat.floor_le y0.le
  have l2 : x / 2 ≤ L := by
    have := Nat.lt_floor_add_one x
    rw [← hL] at this; linarith
  have M1 : Q * x / 2 ≤ ((Q * L : ℕ) : ℝ) := by
    push_cast
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left l2 q0.le
  have M2 : ((Q * L : ℕ) : ℝ) ≤ Q * x := by
    push_cast; exact mul_le_mul_of_nonneg_left l1 q0.le
  have M3 : (0 : ℝ) < ((Q * L : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) M1
  have x6 : 1 ≤ x := by linarith
  have M4 : 100 * ((Q * L : ℕ) : ℝ) ≤ ε * m := bk_mM x6 e0 y1 y4 M2
  have hβ : ∀ i : ℕ, b ≤ (if i = 1 then β₁ else if i = 2 then β₂ else β₃) ∧
      (if i = 1 then β₁ else if i = 2 then β₂ else β₃) ≤ 1 := fun i => by
    split_ifs
    · exact ⟨b1, h1'⟩
    · exact ⟨b2, h2'⟩
    · exact ⟨b3, h3'⟩
  have hβ3 : (if (3 : ℕ) = 1 then β₁ else if (3 : ℕ) = 2 then β₂ else β₃) = β₃ := by norm_num
  have g1 : (r : ℝ) / Q ≤ 1 / 4 := by
    rw [div_le_div_iff₀ q0 (by norm_num)]
    have : ((4 * r : ℕ) : ℝ) ≤ Q := Nat.cast_le.2 hQ
    push_cast at this; linarith
  refine ⟨L, K, ε, υ, e, fun i => if i = 3 then υ else 1 / K, hx ▸ l1, ?_⟩
  constructor
  · exact m0
  · have : (100 : ℝ) ≤ ((Q * L : ℕ) : ℝ) := by
      have : 4 * x ≤ Q * x := mul_le_mul_of_nonneg_right q1 y0.le
      linarith
    exact_mod_cast this
  · exact hmP
  · exact hPm
  · exact ⟨⌈200 / (ε * b * υ)⌉₊ + 50, by omega⟩
  · exact k0
  · exact ht
  · exact ht'
  · exact r0
  · rw [hβ3]; linarith
  · simp only [OfNat.ofNat_ne_one, ite_true, ite_false]; linarith
  · linarith
  · have : (0 : ℝ) ≤ r / Q := by positivity
    linarith
  · exact e0
  · linarith
  · intro i; have := (hβ i).1; linarith
  · exact u0
  · rw [hυ]; linarith
  · exact fun i => (hβ i).2
  · intro i
    by_cases h : i = 3
    · simp only [h, ite_true]; exact u0
    · simp only [h, ite_false]; positivity
  · intro i
    by_cases h : i = 3
    · simp only [h, ite_true]; exact u1
    · simp only [h, ite_false]
      rw [div_le_one k1]
      have : (100 : ℝ) ≤ K := by exact_mod_cast k0
      linarith
  · simp only [ite_true]
  · intro i h; simp only [h, ite_false]
  · intro i
    have a1 : ε * b * υ * K ≤ ε * b * 1 * K := by gcongr
    have a2 : ε * b * K ≤ ε * (if i = 1 then β₁ else if i = 2 then β₂ else β₃) * K := by
      have := (hβ i).1; gcongr
    linarith
  · rw [hβ3]
    have : ε * b * υ * K ≤ ε * β₃ * υ * K := by gcongr
    linarith
  · exact M4
  · have a1 : ((Q * L : ℕ) : ℝ) ≤ m := by
      have : ε * m ≤ 1 * m := mul_le_mul_of_nonneg_right (by linarith) m1.le
      linarith
    exact_mod_cast a1
  · have a1 : (K : ℝ) + 1 ≤ m := by
      have a2 : x ^ 1 ≤ x ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [pow_one, y1] at a2; linarith
    exact_mod_cast a1
  · exact z0
  · intro i
    have a1 : 100 * (K : ℝ) ^ 2 * e = ε * b * υ := by rw [he]; field_simp
    rw [a1]
    have := (hβ i).1; gcongr
  · exact bk_pe x6 y1 M1 (hX₁ x (by linarith))
  · rw [y2, ← y1]
    have : 0 < x ^ 9 := by positivity
    calc x ^ 9 = x ^ 9 * 1 := (mul_one _).symm
      _ ≤ x ^ 9 * (e * x) := by gcongr
      _ = e * x ^ 10 := by ring
  · exact bk_pb x6 q0 y1 M3 M2 (hX₂ x (by linarith))

end

section

section BjCadenas
attribute [-instance] instDecidableEqSum
variable {S A D : Type}

noncomputable def bj_ch (σ : S ⊕ A → S ⊕ D) : ℕ → S ⊕ D → List S × Option D
  | _, .inr d => ([], some d)
  | 0, .inl _ => ([], none)
  | n + 1, .inl s => if σ (.inl s) = .inl s then ([], none) else
      (s :: (bj_ch σ n (σ (.inl s))).1, (bj_ch σ n (σ (.inl s))).2)

theorem bj_ch_stable (σ : S ⊕ A → S ⊕ D) (φ : S → ℕ) (K : ℕ) (hK : ∀ s, φ s < K)
    (h : ∀ s s', σ (.inl s) = .inl s' → s' = s ∨ φ s < φ s') (n : ℕ) (s : S)
    (hn : K ≤ n + φ s) : bj_ch σ n (.inl s) = bj_ch σ (n + 1) (.inl s) := by
  induction n generalizing s with
  | zero => have := hK s; omega
  | succ n ih =>
    rw [bj_ch, bj_ch]
    split_ifs with h1
    · rfl
    · have : bj_ch σ n (σ (.inl s)) = bj_ch σ (n + 1) (σ (.inl s)) := by
        rcases h2 : σ (.inl s) with s' | d
        · refine ih s' ?_
          rcases h s s' h2 with rfl | h3
          · exact absurd h2 h1
          · omega
        · simp [bj_ch]
      rw [this]

theorem bj_tele [Fintype S] [Fintype A] [Fintype D] {σ : S ⊕ A → S ⊕ D} (hσ : σ.Bijective)
    (G : S ⊕ D → ℕ) (δ : S → ℕ) (h : ∀ s, G (.inl s) = G (σ (.inl s)) + δ s) :
    ∑ a, G (σ (.inr a)) = ∑ s, δ s + ∑ d, G (.inr d) := by
  have := hσ.sum_comp G
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_congr rfl fun s _ => h s,
    sum_add_distrib] at this
  omega

theorem bj_cadenas [Fintype S] [Fintype A] [Fintype D] (σ : S ⊕ A → S ⊕ D) (hσ : σ.Bijective)
    (φ : S → ℕ) (h : ∀ s s', σ (.inl s) = .inl s' → s' = s ∨ φ s < φ s') :
    ∃ (l : A → List S) (e : A → D), e.Bijective ∧
      (∀ s, ∑ a, (l a).count s = if σ (.inl s) = .inl s then 0 else 1) ∧
      (∀ x y, ∑ a, ed s(x, y) (l a) = if x = y then 0 else
        (if σ (.inl x) = .inl y then 1 else 0) + if σ (.inl y) = .inl x then 1 else 0) ∧
      (∀ a s, (l a).head? = some s ↔ σ (.inr a) = .inl s) ∧
      (∀ a s, (l a).getLast? = some s ↔ σ (.inl s) = .inr (e a)) ∧
      ∀ a s s', (l a).head? = some s → (l a).getLast? = some s' → φ s ≤ φ s' := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ s, φ s < K :=
    ⟨univ.sup φ + 1, fun s => Nat.lt_succ_of_le (le_sup (mem_univ s))⟩
  obtain ⟨T, t1, t3, t4⟩ : ∃ T : S ⊕ D → List S × Option D,
      (∀ d, T (.inr d) = ([], some d)) ∧
      (∀ s, σ (.inl s) = .inl s → T (.inl s) = ([], none)) ∧
      ∀ s, σ (.inl s) ≠ .inl s → T (.inl s) = (s :: (T (σ (.inl s))).1, (T (σ (.inl s))).2) := by
    refine ⟨bj_ch σ K, fun d => by simp [bj_ch], fun s hs => ?_, fun s hs => ?_⟩
    · rw [bj_ch_stable σ φ K hK h K s (by omega), bj_ch, ite_eq_left hs]
    · rw [bj_ch_stable σ φ K hK h K s (by omega), bj_ch, ite_eq_right hs]
  have fin : ∀ n s, K ≤ n + φ s → σ (.inl s) ≠ .inl s → ∃ d s', (T (.inl s)).2 = some d ∧
      (T (.inl s)).1.getLast? = some s' ∧ σ (.inl s') = .inr d ∧ φ s ≤ φ s' := fun n => by
    induction n with
    | zero => intro s hs; have := hK s; omega
    | succ n ih =>
      intro s hs hs'
      rw [t4 s hs']
      rcases h1 : σ (.inl s) with s' | d
      · have h2 : s' ≠ s := by rintro rfl; exact hs' h1
        have h3 := (h s s' h1).resolve_left h2
        obtain ⟨d, x, a1, a2, a3, a4⟩ := ih s' (by omega) fun h4 =>
          h2 (Sum.inl_injective (hσ.1 (h4.trans h1.symm)))
        exact ⟨d, x, a1, by simp only [List.getLast?_cons, a2, Option.getD_some], a3, by omega⟩
      · exact ⟨d, s, by rw [t1], by rw [t1]; rfl, h1, le_rfl⟩
  have hd : ∀ v s, (T v).1.head? = some s ↔ v = .inl s ∧ σ (.inl s) ≠ .inl s := by
    rintro (s' | d) s
    · by_cases h4 : σ (.inl s') = .inl s'
      · rw [t3 s' h4]; simp; rintro rfl; exact h4
      · rw [t4 s' h4]; simp; rintro rfl; exact h4
    · simp [t1]
  have nl : ∀ a s, σ (.inr a) = .inl s → σ (.inl s) ≠ .inl s := fun a s h1 h2 => by
    have := hσ.1 (h1.trans h2.symm); simp at this
  have key : ∀ a, ∃ d, (T (σ (.inr a))).2 = some d ∧
      (∀ s, (T (σ (.inr a))).1.getLast? = some s ↔ σ (.inl s) = .inr d) ∧
      ∀ s s', (T (σ (.inr a))).1.head? = some s → (T (σ (.inr a))).1.getLast? = some s' →
        φ s ≤ φ s' := fun a => by
    rcases h1 : σ (.inr a) with s0 | d
    · obtain ⟨d, x, a1, a2, a3, a4⟩ := fin K s0 (by omega) (nl a s0 h1)
      refine ⟨d, a1, fun s => ?_, fun s s' b1 b2 => ?_⟩
      · rw [a2]
        constructor
        · intro b1; rw [← Option.some_injective _ b1]; exact a3
        · intro b1; rw [Sum.inl_injective (hσ.1 (b1.trans a3.symm))]
      · obtain rfl : s0 = s := Sum.inl_injective ((hd _ _).1 b1).1
        rw [a2] at b2
        rw [← Option.some_injective _ b2]; exact a4
    · refine ⟨d, by rw [t1], fun s => ?_, fun s s' b1 => ?_⟩
      · rw [t1]
        constructor
        · intro b1; simp at b1
        · intro b1; have := hσ.1 (b1.trans h1.symm); simp at this
      · rw [t1] at b1; simp at b1
  choose e e1 e2 e3 using key
  refine ⟨fun a => (T (σ (.inr a))).1, e, ?_, fun s => ?_, fun x y => ?_, fun a s => ?_, e2, e3⟩
  · rw [Function.bijective_iff_existsUnique]
    intro d
    have := bj_tele hσ (fun v => if (T v).2 = some d then 1 else 0) (fun _ => 0) fun s => by
      by_cases h4 : σ (.inl s) = .inl s
      · rw [h4, add_zero]
      · simp only [t4 s h4, add_zero]
    simp only [t1, e1, Option.some.injEq] at this
    simp at this
    obtain ⟨a, ha⟩ := card_eq_one.1 this
    exact ⟨a, by simpa using Finset.ext_iff.1 ha a, fun a' h => by
      simpa [h] using Finset.ext_iff.1 ha a'⟩
  · rw [bj_tele hσ (fun v => (T v).1.count s)
      (fun s' => if σ (.inl s') ≠ .inl s' ∧ s' = s then 1 else 0) fun s' => by
        by_cases h4 : σ (.inl s') = .inl s'
        · simp [h4]
        · simp [t4 s' h4, h4, List.count_cons]]
    simp only [t1, List.count_nil, sum_const_zero, add_zero, ← card_filter]
    by_cases h4 : σ (.inl s) = .inl s
    · rw [ite_eq_left h4, card_eq_zero, filter_eq_empty_iff]
      rintro s' - ⟨h5, rfl⟩; exact h5 h4
    · rw [ite_eq_right h4, card_eq_one]
      refine ⟨s, ?_⟩
      ext s'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h5 => h5.2, by rintro rfl; exact ⟨h4, rfl⟩⟩
  · rw [bj_tele hσ (fun v => ed s(x, y) (T v).1) (fun s => if σ (.inl s) ≠ .inl s then
        lk s s(x, y) (T (σ (.inl s))).1.head? else 0) fun s => by
          by_cases h4 : σ (.inl s) = .inl s
          · simp [h4]
          · simp [t4 s h4, h4, ed]]
    simp only [t1, ed, sum_const_zero, add_zero]
    have h2 : ∀ s, (if σ (.inl s) ≠ .inl s then
        lk s s(x, y) (T (σ (.inl s))).1.head? else 0) =
        if ∃ s', s' ≠ s ∧ σ (.inl s) = .inl s' ∧ s(s, s') = s(x, y) then 1 else 0 := by
      intro s
      by_cases h4 : σ (.inl s) = .inl s
      · simp [h4]
      · simp only [ne_eq, h4, not_false_eq_true, ite_true, lk, Option.map_eq_some_iff, hd]
        congr 1; rw [eq_iff_iff]
        constructor
        · rintro ⟨s', ⟨h5, -⟩, h7⟩
          exact ⟨s', fun h8 => h4 (h8 ▸ h5), h5, h7⟩
        · rintro ⟨s', h5, h6, h7⟩
          refine ⟨s', ⟨h6, fun h8 => h5 ?_⟩, h7⟩
          have := hσ.1 (h6.trans h8.symm); simp at this; exact this.symm
    simp only [h2]
    split_ifs with hxy hx hy hy
    · subst hxy
      refine sum_eq_zero fun s _ => ite_eq_right ?_
      rintro ⟨s', h5, h6, h7⟩
      rw [Sym2.eq_iff] at h7
      rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h5 rfl
    all_goals
      rw [← card_filter]
    · rcases h x y hx with h5 | h5
      · exact absurd h5.symm hxy
      rcases h y x hy with h6 | h6
      · exact absurd h6 hxy
      omega
    · rw [add_zero, card_eq_one]
      refine ⟨x, ?_⟩
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨s', h5, h6, h7⟩
        rw [Sym2.eq_iff] at h7
        rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h6 hy
      · rintro rfl; exact ⟨y, Ne.symm hxy, hx, rfl⟩
    · rw [zero_add, card_eq_one]
      refine ⟨y, ?_⟩
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨s', h5, h6, h7⟩
        rw [Sym2.eq_iff] at h7
        rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd h6 hx
        · rfl
      · rintro rfl; exact ⟨x, hxy, hy, Sym2.eq_swap⟩
    · rw [add_zero, card_eq_zero, filter_eq_empty_iff]
      rintro s - ⟨s', h5, h6, h7⟩
      rw [Sym2.eq_iff] at h7
      rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx h6
      · exact hy h6
  · rw [hd]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, nl a s h1⟩⟩

def bj_eq (V : Type) (b : ℕ) : Option V ⊕ Fin b ≃ V ⊕ Option (Fin b) where
  toFun
    | .inl none => .inr none
    | .inl (some v) => .inl v
    | .inr d => .inr (some d)
  invFun
    | .inr none => .inl none
    | .inl v => .inl (some v)
    | .inr (some d) => .inr d
  left_inv := by rintro ((_ | v) | d) <;> rfl
  right_inv := by rintro (v | _ | d) <;> rfl

theorem bj_eq1 {V : Type} {b : ℕ} (z : Option V ⊕ Fin b) (v : V) :
    bj_eq V b z = .inl v ↔ z = .inl (some v) := (bj_eq V b).eq_symm_apply.symm

theorem bj_eq2 {V : Type} {b : ℕ} (z : Option V ⊕ Fin b) :
    bj_eq V b z = .inr none ↔ z = .inl none := (bj_eq V b).eq_symm_apply.symm

theorem bj_eq3 {V : Type} {b : ℕ} (z : Option V ⊕ Fin b) (d : Fin b) :
    bj_eq V b z = .inr (some d) ↔ z = .inr d := (bj_eq V b).eq_symm_apply.symm

theorem bj_color {V : Type} [Fintype V] (b : ℕ) (σ : Option V ⊕ Fin b → Option V ⊕ Fin b)
    (hσ : σ.Bijective) (φ : V → ℕ)
    (h : ∀ s s', σ (.inl (some s)) = .inl (some s') → s' = s ∨ φ s < φ s') (x y : V)
    (hx : σ (.inl (some x)) = .inl none) (hy : σ (.inl none) = .inl (some y)) (hxy : φ x < φ y) :
    ∃ (X Y : List V) (C : List (List V)), X ≠ [] ∧ Y ≠ [] ∧ (∀ l ∈ C, l ≠ []) ∧
      (X ++ Y ++ C.flatten).Nodup ∧
      (∀ v, v ∈ X ++ Y ++ C.flatten ↔ σ (.inl (some v)) ≠ .inl (some v)) ∧
      (∀ v, X.getLast? = some v ↔ σ (.inl (some v)) = .inl none) ∧
      (∀ v, Y.head? = some v ↔ σ (.inl none) = .inl (some v)) ∧
      (∀ u v, ed s(u, v) X + ed s(u, v) Y + (C.map (ed s(u, v))).sum = if u = v then 0 else
        (if σ (.inl (some u)) = .inl (some v) then 1 else 0) +
          if σ (.inl (some v)) = .inl (some u) then 1 else 0) ∧
      (∀ v, (if X.head? = some v then 1 else 0) +
        (C.map fun l => if l.head? = some v then 1 else 0).sum =
          ∑ d, if σ (.inr d) = .inl (some v) then 1 else 0) ∧
      (∀ v, (if Y.getLast? = some v then 1 else 0) +
        (C.map fun l => if l.getLast? = some v then 1 else 0).sum =
          ∑ d, if σ (.inl (some v)) = .inr d then 1 else 0) ∧ C.length + 1 ≤ b := by
  obtain ⟨l, e, he, l1, l2, l3, l4, l5⟩ := bj_cadenas
    (fun z => bj_eq V b (σ ((bj_eq V b).symm z)))
    ((bj_eq V b).bijective.comp (hσ.comp (bj_eq V b).symm.bijective)) φ
    fun s s' hs => h s s' ((bj_eq1 _ _).1 hs)
  have s1 : ∀ v, (bj_eq V b).symm (.inl v) = .inl (some v) := fun _ => rfl
  have s2 : (bj_eq V b).symm (.inr none) = .inl none := rfl
  have s3 : ∀ d, (bj_eq V b).symm (.inr (some d)) = .inr d := fun _ => rfl
  simp only [s1, bj_eq1] at l1 l2
  obtain ⟨a₁, ha⟩ := he.2 none
  have hX : ∀ v, (l a₁).getLast? = some v ↔ σ (.inl (some v)) = .inl none := fun v => by
    rw [l4, ha, s1, bj_eq2]
  have hY : ∀ v, (l none).head? = some v ↔ σ (.inl none) = .inl (some v) := fun v => by
    rw [l3, s2, bj_eq1]
  have hne : a₁ ≠ none := by
    rintro rfl
    have := l5 none y x ((hY y).2 hy) ((hX x).2 hx)
    omega
  have hX0 : l a₁ ≠ [] := fun h0 => by have := (hX x).2 hx; simp [h0] at this
  have hY0 : l none ≠ [] := fun h0 => by have := (hY y).2 hy; simp [h0] at this
  obtain ⟨C, hC⟩ : ∃ C, C = (((univ.erase none).erase a₁).toList.map l).filter (· ≠ []) := ⟨_, rfl⟩
  have fil : ∀ (g : List V → ℕ), g [] = 0 → ∀ L : List (List V),
      ((L.filter (· ≠ [])).map g).sum = (L.map g).sum := fun g g0 L => by
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases h1 : a = []
      · subst h1; simpa [g0] using ih
      · simp only [List.filter_cons, h1, ne_eq, not_false_eq_true, decide_true, ite_true,
          List.map_cons, List.sum_cons]
        exact congrArg _ (by simpa using ih)
  have spl : ∀ g : List V → ℕ, g [] = 0 →
      g (l a₁) + g (l none) + (C.map g).sum = ∑ a, g (l a) := fun g g0 => by
    rw [hC, fil g g0, List.map_map, ← add_sum_erase univ _ (mem_univ none),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne, mem_univ a₁⟩), sum_map_toList]
    simp only [Function.comp]
    ring
  have cnt : ∀ v, List.count v (l a₁ ++ l none ++ C.flatten) =
      if σ (.inl (some v)) = .inl (some v) then 0 else 1 := fun v => by
    rw [← l1, ← spl (List.count v) (by simp), List.count_append, List.count_append,
      List.count_flatten]
  refine ⟨l a₁, l none, C, hX0, hY0, fun m hm => ?_, ?_, fun v => ?_, hX, hY, fun u v => ?_,
    fun v => ?_, fun v => ?_, ?_⟩
  · rw [hC, List.mem_filter] at hm; simpa using hm.2
  · refine List.nodup_iff_count_le_one.2 fun v => ?_
    rw [cnt]; split_ifs <;> simp
  · rw [← List.count_pos_iff, cnt]; split_ifs with h1 <;> simp [h1]
  · rw [spl (ed s(u, v)) rfl, l2]
  · have a1 := spl (fun l => if l.head? = some v then 1 else 0) (by simp)
    have a2 : ∀ d, ((l (some d)).head? = some v) = (σ (.inr d) = .inl (some v)) := fun d =>
      propext (by rw [l3, s3, bj_eq1])
    rw [Fintype.sum_option] at a1
    simp only [a2] at a1
    omega
  · have a1 := spl (fun l => if l.getLast? = some v then 1 else 0) (by simp)
    have a2 : ∑ a, (if (l a).getLast? = some v then 1 else 0) =
        ∑ d, if bj_eq V b (σ (.inl (some v))) = .inr d then 1 else 0 := by
      refine Eq.trans (sum_congr rfl fun a _ => ?_)
        (he.sum_comp fun d => if bj_eq V b (σ (.inl (some v))) = .inr d then 1 else 0)
      simp only [l4, s1]
    rw [a2, Fintype.sum_option] at a1
    simp only [bj_eq2, bj_eq3, ← hX v] at a1
    omega
  · have a1 : C.length ≤ #((univ.erase none).erase a₁) := by
      rw [hC]; refine (List.length_filter_le _ _).trans (by simp)
    rw [card_erase_of_mem (mem_erase.2 ⟨hne, mem_univ a₁⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_option, Fintype.card_fin] at a1
    have a2 : 0 < b := by
      rcases b with _ | b
      · rcases a₁ with _ | d
        · exact absurd rfl hne
        · exact d.elim0
      · omega
    omega

theorem bj_fill {S : Type} [Fintype S] (k b : ℕ) (B : S → S → ℕ) (hr : ∀ s, ∑ j, B s j ≤ k)
    (hc : ∀ j, ∑ s, B s j ≤ k) (h : k * Fintype.card S ≤ ∑ s, ∑ j, B s j + k * b) :
    ∃ σ : Fin k → S ⊕ Fin b → S ⊕ Fin b, (∀ c, (σ c).Bijective) ∧
      ∀ s j, ∑ c, (if σ c (.inl s) = .inl j then 1 else 0) = B s j := by
  have e1 : ∀ s, ∑ j, Sum.elim (B s) (fun _ : PEmpty.{1} => 0) j = ∑ j, B s j := fun s => by
    rw [Fintype.sum_sum_type]; simp
  obtain ⟨σ, s1, s2⟩ := fill (W := PEmpty.{1}) k b b (fun s => Sum.elim (B s) fun _ => 0)
    (fun s => by rw [e1]; exact hr s)
    (by rintro (j | j); exacts [hc j, j.elim]) (by simp) (by simpa only [e1] using h)
  let E : (S ⊕ PEmpty.{1}) ⊕ Fin b ≃ S ⊕ Fin b :=
    Equiv.sumCongr (Equiv.sumEmpty S PEmpty.{1}) (Equiv.refl _)
  refine ⟨fun c z => E (σ c z), fun c => E.bijective.comp (s1 c), fun s j => ?_⟩
  have e2 : ∀ z, E z = .inl j ↔ z = .inl (.inl j) := fun z => E.eq_symm_apply.symm
  simp only [e2]
  exact s2 s (.inl j)

theorem bj_col {S : Type} [Fintype S] {k b : ℕ} {B : S → S → ℕ}
    {σ : Fin k → S ⊕ Fin b → S ⊕ Fin b} (hσ : ∀ c, (σ c).Bijective)
    (h : ∀ s j, ∑ c, (if σ c (.inl s) = .inl j then 1 else 0) = B s j) (j : S) :
    ∑ c, ∑ d, (if σ c (.inr d) = .inl j then 1 else 0) + ∑ s, B s j = k := by
  simp only [← h]
  rw [sum_comm (s := (univ : Finset S)), ← sum_add_distrib]
  have : ∀ c, ∑ d, (if σ c (.inr d) = .inl j then 1 else 0) +
      ∑ s, (if σ c (.inl s) = .inl j then 1 else 0) = 1 := fun c => by
    have a1 := (hσ c).sum_comp fun z => if z = .inl j then 1 else 0
    rw [Fintype.sum_sum_type] at a1
    simp at a1 ⊢
    omega
  rw [sum_congr rfl fun c _ => this c]; simp

theorem bj_fila {S : Type} [Fintype S] {k b : ℕ} {B : S → S → ℕ}
    {σ : Fin k → S ⊕ Fin b → S ⊕ Fin b}
    (h : ∀ s j, ∑ c, (if σ c (.inl s) = .inl j then 1 else 0) = B s j) (s : S) :
    ∑ c, ∑ d, (if σ c (.inl s) = .inr d then 1 else 0) + ∑ j, B s j = k := by
  simp only [← h]
  rw [sum_comm (s := (univ : Finset S)), ← sum_add_distrib]
  have : ∀ c, ∑ d, (if σ c (.inl s) = .inr d then 1 else 0) +
      ∑ j, (if σ c (.inl s) = .inl j then 1 else 0) = 1 := fun c => by
    rcases σ c (.inl s) with j | d <;> simp
  rw [sum_congr rfl fun c _ => this c]; simp

noncomputable def bj_B {V Γ : Type} (H : SimpleGraph V) (φ : V → Γ → ℕ) (G : V → V → Γ)
    (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ) (p : Γ → ℕ) (g : Γ) : Option V → Option V → ℕ
  | some v, some u => (if H.Adj v u ∧ G v u = g ∧ φ u g = φ v g + 1 then 1 else 0) +
      if v = u then (if φ v g = 0 then p g else kk v g) else 0
  | some v, none => τ v (g, true)
  | none, some v => τ v (g, false)
  | none, none => 0

theorem bj_grupo {V Γ : Type} [Fintype V] [Fintype Γ] {K : ℕ} (H : SimpleGraph V) (T : Finset V)
    (p b : Γ → ℕ) (φ : V → Γ → ℕ) (G : V → V → Γ) (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ)
    (hG : ∀ u v, G u v = G v u) (hG2 : ∀ u v, H.Adj u v → φ u (G u v) ≠ 0)
    (hz : ∀ v ∉ T, ∀ g, φ v g ≠ 0)
    (hτ1 : ∀ σ, ∑ v, τ v σ = p σ.1) (hτ2 : ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1))
    (hS : ∀ v ∉ T, ∀ σ, buLt H φ G v σ + τ v σ + kk v σ.1 = p σ.1)
    (hT : ∀ v ∈ T, ∀ σ : Γ × Bool, φ v σ.1 ≠ 0 → buLt H φ G v σ + τ v σ + kk v σ.1 ≤ p σ.1)
    (hb : ∀ g, ∑ t ∈ T with φ t g ≠ 0,
      (p g - (buLt H φ G t (g, false) + τ t (g, false) + kk t g)) ≤ p g * b g) (g : Γ) :
    ∃ σ : Fin (p g) → Option V ⊕ Fin (b g) → Option V ⊕ Fin (b g), (∀ c, (σ c).Bijective) ∧
      (∀ s j, ∑ c, (if σ c (.inl s) = .inl j then 1 else 0) = bj_B H φ G τ kk p g s j) ∧
      (∀ v, ∑ c, ∑ d, (if σ c (.inr d) = .inl (some v) then 1 else 0) = if φ v g = 0 then 0 else
        p g - (buLt H φ G v (g, false) + τ v (g, false) + kk v g)) ∧
      (∀ v, ∑ c, ∑ d, (if σ c (.inl (some v)) = .inr d then 1 else 0) = if φ v g = 0 then 0 else
        p g - (buLt H φ G v (g, true) + τ v (g, true) + kk v g)) ∧
      (∀ c s s', σ c (.inl (some s)) = .inl (some s') → s' = s ∨ φ s g < φ s' g) ∧
      (∀ c v, φ v g = 0 → σ c (.inl (some v)) = .inl (some v)) ∧
      ∀ c, ∃ x y, σ c (.inl (some x)) = .inl none ∧ σ c (.inl none) = .inl (some y) ∧
        φ x g < φ y g := by
  have z1 : ∀ v b, φ v g = 0 → buLt H φ G v (g, b) = 0 := fun v b hv => by
    rw [buLt, card_eq_zero, filter_eq_empty_iff]
    rintro u - ⟨a1, a2, -⟩
    exact hG2 v u a1 (a2 ▸ hv)
  have z2 : ∀ v b, φ v g = 0 → τ v (g, b) = 0 := fun v b hv => by
    by_contra a1
    have a2 := hτ2 v (g, b) a1
    simp only [hv] at a2
    cases b <;> simp [buAl] at a2
  have fila : ∀ v, ∑ j, bj_B H φ G τ kk p g (some v) j = if φ v g = 0 then p g else
      buLt H φ G v (g, true) + τ v (g, true) + kk v g := fun v => by
    rw [Fintype.sum_option]
    simp only [bj_B, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    have a1 : ∑ u, (if H.Adj v u ∧ G v u = g ∧ φ u g = φ v g + 1 then 1 else 0) =
        buLt H φ G v (g, true) := by rw [← card_filter, buLt]; simp [buSt]
    rw [a1]
    split_ifs with a2
    · rw [z1 v _ a2, z2 v _ a2]; simp
    · ring
  have colu : ∀ v, ∑ j, bj_B H φ G τ kk p g j (some v) = if φ v g = 0 then p g else
      buLt H φ G v (g, false) + τ v (g, false) + kk v g := fun v => by
    rw [Fintype.sum_option]
    simp only [bj_B, sum_add_distrib]
    have a1 : ∑ u, (if H.Adj u v ∧ G u v = g ∧ φ v g = φ u g + 1 then 1 else 0) =
        buLt H φ G v (g, false) := by
      rw [← card_filter, buLt]; simp [buSt, H.adj_comm v, hG v]
    have a3 : ∑ u, (if u = v then (if φ u g = 0 then p g else kk u g) else 0) =
        if φ v g = 0 then p g else kk v g := by
      rw [sum_eq_single v] <;> simp +contextual
    rw [a1, a3]
    split_ifs with a2
    · rw [z1 v _ a2, z2 v _ a2]; simp
    · ring
  have fila0 : ∑ j, bj_B H φ G τ kk p g none j = p g := by
    rw [Fintype.sum_option]; simp only [bj_B]; rw [hτ1 (g, false)]; simp
  have colu0 : ∑ j, bj_B H φ G τ kk p g j none = p g := by
    rw [Fintype.sum_option]; simp only [bj_B]; rw [hτ1 (g, true)]; simp
  have le : ∀ v b, φ v g ≠ 0 → buLt H φ G v (g, b) + τ v (g, b) + kk v g ≤ p g := fun v b hv => by
    by_cases a1 : v ∈ T
    · exact hT v a1 (g, b) hv
    · exact (hS v a1 (g, b)).le
  have filal : ∀ s, ∑ j, bj_B H φ G τ kk p g s j ≤ p g := by
    rintro (_ | v)
    · exact fila0.le
    · rw [fila]; split_ifs with a1
      · exact le_rfl
      · exact le v true a1
  have colul : ∀ s, ∑ j, bj_B H φ G τ kk p g j s ≤ p g := by
    rintro (_ | v)
    · exact colu0.le
    · rw [colu]; split_ifs with a1
      · exact le_rfl
      · exact le v false a1
  obtain ⟨σ, s1, s2⟩ := bj_fill (p g) (b g) (bj_B H φ G τ kk p g) filal colul (by
    rw [sum_comm]
    have a1 : ∑ j, (p g - ∑ s, bj_B H φ G τ kk p g s j) ≤ p g * b g := by
      rw [Fintype.sum_option, colu0, Nat.sub_self, zero_add]
      refine le_trans ?_ (hb g)
      rw [sum_filter, ← sum_subset (subset_univ T)]
      · refine sum_le_sum fun v _ => ?_
        rw [colu]; split_ifs <;> simp_all
      · intro v _ hv
        rw [colu, ite_eq_right (hz v hv g), hS v hv (g, false), Nat.sub_self]
    have a2 : ∑ j, (p g - ∑ s, bj_B H φ G τ kk p g s j) + ∑ j, ∑ s, bj_B H φ G τ kk p g s j =
        p g * Fintype.card (Option V) := by
      rw [← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (colul j)]
      simp [mul_comm]
    omega)
  have pos : ∀ c s j, σ c (.inl s) = .inl j → bj_B H φ G τ kk p g s j ≠ 0 := fun c s j h1 h2 => by
    have := sum_eq_zero_iff.1 ((s2 s j).trans h2) c (mem_univ c)
    simp [h1] at this
  refine ⟨σ, s1, s2, fun v => ?_, fun v => ?_, fun c s s' h1 => ?_, fun c v hv => ?_, fun c => ?_⟩
  · have a1 := bj_col s1 s2 (some v)
    rw [colu] at a1
    split_ifs at a1 ⊢ <;> omega
  · have a1 := bj_fila s2 (some v)
    rw [fila] at a1
    split_ifs at a1 ⊢ <;> omega
  · have a1 := pos c _ _ h1
    simp only [bj_B] at a1
    by_cases a2 : s = s'
    · exact Or.inl a2.symm
    · right
      by_contra a3
      rw [ite_eq_right a2, ite_eq_right fun a4 => a3 (by rw [a4.2.2]; omega)] at a1
      exact a1 rfl
  · have a1 := s2 (some v) (some v)
    simp only [bj_B, H.irrefl, false_and, ite_false, ite_true, hv, zero_add] at a1
    by_contra a2
    have a3 := sum_lt_sum (s := univ) (f := fun c => if σ c (.inl (some v)) = .inl (some v) then 1
      else 0) (g := fun _ => 1) (fun c _ => by split_ifs <;> simp) ⟨c, mem_univ c, by simp [a2]⟩
    rw [a1] at a3; simp at a3
  · have a1 := bj_col s1 s2 none
    rw [colu0] at a1
    have a2 := bj_fila s2 none
    rw [fila0] at a2
    have a3 : ∀ d, σ c (.inr d) ≠ .inl none := fun d h1 => by
      have := sum_eq_zero_iff.1 (sum_eq_zero_iff.1
        (by omega : ∑ c, ∑ d, (if σ c (.inr d) = .inl none then 1 else 0) = 0) c (mem_univ c))
        d (mem_univ d)
      simp [h1] at this
    have a4 : ∀ d, σ c (.inl none) ≠ .inr d := fun d h1 => by
      have := sum_eq_zero_iff.1 (sum_eq_zero_iff.1
        (by omega : ∑ c, ∑ d, (if σ c (.inl none) = .inr d then 1 else 0) = 0) c (mem_univ c))
        d (mem_univ d)
      simp [h1] at this
    obtain ⟨(_ | x) | d, hx⟩ := (s1 c).2 (.inl none)
    · exact absurd rfl (pos c _ _ hx)
    · rcases hy : σ c (.inl none) with (_ | y) | d
      · exact absurd rfl (pos c _ _ hy)
      · refine ⟨x, y, hx, rfl, ?_⟩
        have b1 := hτ2 x (g, true) (pos c _ _ hx)
        have b2 := hτ2 y (g, false) (pos c _ _ hy)
        simp only [buAl, ite_true, Bool.false_eq_true, ite_false] at b1 b2
        omega
      · exact absurd hy (a4 d)
    · exact absurd hx (a3 d)

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_junta {V Γ : Type} [Fintype V] [Fintype Γ] (H : SimpleGraph V) (T : Finset V)
    (a k : V → ℕ) (Q : ℕ) (Z : Fin Q → Finset V) (qg : Γ → Fin Q) (p b : Γ → ℕ)
    (φ : V → Γ → ℕ) (G : V → V → Γ) (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ) (hK : Even K)
    (hp : ∑ g, p g = P) (hp1 : ∀ g, 1 ≤ p g)
    (hq : ∀ j, (∑ g with qg g = j, (p g : ℝ)) ≤ P / Q + (m : ℝ) ^ (1 / 10 : ℝ))
    (hG : ∀ u v, G u v = G v u)
    (hG1 : ∀ u v, H.Adj u v → ∃ b, buSt b (φ u (G u v)) (φ v (G u v)))
    (hG2 : ∀ u v, H.Adj u v → φ u (G u v) ≠ 0) (hZ : ∀ v g, φ v g = 0 ↔ v ∈ Z (qg g))
    (hZT : ∀ j, Z j ⊆ T)
    (hτ : ∀ v, ∑ σ, τ v σ = a v) (hτ1 : ∀ σ, ∑ v, τ v σ = p σ.1)
    (hτ2 : ∀ v σ, τ v σ ≠ 0 → buAl K σ.2 (φ v σ.1))
    (hk : ∀ v, ∑ g, kk v g = k v) (hk0 : ∀ v g, φ v g = 0 → kk v g = 0)
    (hS : ∀ v ∉ T, ∀ σ, buLt H φ G v σ + τ v σ + kk v σ.1 = p σ.1)
    (hT : ∀ v ∈ T, ∀ σ : Γ × Bool, φ v σ.1 ≠ 0 → buLt H φ G v σ + τ v σ + kk v σ.1 ≤ p σ.1)
    (hb : ∀ g, ∑ t ∈ T with φ t g ≠ 0,
      (p g - (buLt H φ G t (g, false) + τ t (g, false) + kk t g)) ≤ p g * b g)
    (hb1 : ∀ g, (b g : ℝ) ≤ 100 * θ * #T)
    (hc : ∀ t ∈ T, ((∑ σ : Γ × Bool with φ t σ.1 ≠ 0,
      (p σ.1 - (buLt H φ G t σ + τ t σ + kk t σ.1)) : ℕ) : ℝ) ≤ 100 * θ * m) :
    ∃ (q : Fin P → Fin Q) (X Y : Fin P → List V) (C : Fin P → List (List V)),
      Hebras H T a k m P Q Z θ q X Y C := by
  have hz : ∀ v ∉ T, ∀ g, φ v g ≠ 0 := fun v hv g h => hv (hZT _ ((hZ v g).1 h))
  choose σ s1 s2 s3 s4 s5 s6 s7 using
    bj_grupo (K := K) H T p b φ G τ kk hG hG2 hz hτ1 hτ2 hS hT hb
  choose X Y C c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 using fun g (c : Fin (p g)) =>
    (s7 g c).elim fun x hx => hx.elim fun y hy =>
      bj_color (b g) (σ g c) (s1 g c) (fun v => φ v g) (s5 g c) x y hy.1 hy.2.1 hy.2.2
  obtain ⟨E⟩ : Nonempty (Fin P ≃ Σ g, Fin (p g)) := Fintype.card_eq.1 (by simp [hp])
  have suma : ∀ F : (Σ g, Fin (p g)) → ℕ, ∑ i, F (E i) = ∑ g, ∑ c, F ⟨g, c⟩ := fun F =>
    (E.sum_comp F).trans (Fintype.sum_sigma _)
  have cero : ∀ (L : List (List V)) (f : List V → ℕ), (L.map f).sum = 0 → ∀ l ∈ L, f l = 0 :=
    fun L f h l hl => List.sum_eq_zero_iff.1 h (f l) (List.mem_map_of_mem hl)
  have b1 : ∀ v ∉ T, ∀ g c, ∑ d, (if σ g c (.inr d) = .inl (some v) then 1 else 0) = 0 :=
    fun v hv g c => by
    have a1 := s3 g v
    rw [ite_eq_right (hz v hv g), hS v hv (g, false), Nat.sub_self] at a1
    exact sum_eq_zero_iff.1 a1 c (mem_univ c)
  have b2 : ∀ v ∉ T, ∀ g c, ∑ d, (if σ g c (.inl (some v)) = .inr d then 1 else 0) = 0 :=
    fun v hv g c => by
    have a1 := s4 g v
    rw [ite_eq_right (hz v hv g), hS v hv (g, true), Nat.sub_self] at a1
    exact sum_eq_zero_iff.1 a1 c (mem_univ c)
  refine ⟨fun i => qg (E i).1, fun i => X (E i).1 (E i).2, fun i => Y (E i).1 (E i).2,
    fun i => C (E i).1 (E i).2, ?_⟩
  constructor
  · intro j
    refine le_trans (le_of_eq ?_) (hq j)
    have a1 : #{i | qg (E i).1 = j} = ∑ g with qg g = j, p g := by
      rw [card_filter, sum_filter]
      refine (suma fun s => if qg s.1 = j then 1 else 0).trans (sum_congr rfl fun g _ => ?_)
      split_ifs <;> simp
    rw [a1]; push_cast; rfl
  · exact fun i => c1 _ _
  · exact fun i => c2 _ _
  · exact fun i => c3 _ _
  · exact fun i => c4 _ _
  · intro i v hv h1
    exact (c5 _ _ v).1 hv (s6 _ _ v ((hZ v _).2 h1))
  · intro v
    rw [card_filter, card_filter, ← sum_add_distrib]
    refine Eq.trans (congrArg (· + k v) (suma fun s => (if v ∈ X s.1 s.2 ++ Y s.1 s.2 ++
      (C s.1 s.2).flatten then 1 else 0) + if v ∈ Z (qg s.1) then 1 else 0)) ?_
    rw [← hk, ← hp, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    simp only [c5, ← hZ]
    by_cases a1 : φ v g = 0
    · rw [hk0 v g a1, sum_congr rfl fun c _ => by rw [ite_eq_right (not_not.2 (s6 g c v a1)),
        ite_eq_left a1]]
      simp
    · have a2 := s2 g (some v) (some v)
      simp only [bj_B, H.irrefl, false_and, ite_false, ite_true, a1, zero_add] at a2
      rw [← a2, ← sum_add_distrib, sum_congr rfl fun c _ => (?_ : _ = 1)]
      · simp
      · rw [ite_eq_right a1]
        by_cases a3 : σ g c (.inl (some v)) = .inl (some v)
        · rw [ite_eq_right (not_not.2 a3), ite_eq_left a3]
        · rw [ite_eq_left a3, ite_eq_right a3]
  · intro v
    refine Eq.trans (suma fun s => (if (X s.1 s.2).getLast? = some v then 1 else 0) +
      if (Y s.1 s.2).head? = some v then 1 else 0) ?_
    rw [← hτ v, Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => ?_
    simp only [c6, c7]
    rw [sum_add_distrib, s2, s2, Fintype.sum_bool]
    rfl
  · intro u v
    refine Eq.trans (suma fun s => ed s(u, v) (X s.1 s.2) + ed s(u, v) (Y s.1 s.2) +
      ((C s.1 s.2).map (ed s(u, v))).sum) ?_
    simp only [c8]
    by_cases a1 : u = v
    · subst a1; simp
    · have a2 : ∀ g, ∑ c, (if u = v then 0 else
          (if σ g c (.inl (some u)) = .inl (some v) then 1 else 0) +
            if σ g c (.inl (some v)) = .inl (some u) then 1 else 0) =
          if H.Adj u v ∧ G u v = g then 1 else 0 := fun g => by
        simp only [a1, ite_false]
        rw [sum_add_distrib, s2, s2]
        simp only [bj_B, a1, Ne.symm a1, ite_false, add_zero, H.adj_comm v, hG v]
        by_cases a3 : H.Adj u v ∧ G u v = g
        · obtain ⟨b', hb'⟩ := hG1 u v a3.1
          rw [a3.2] at hb'
          simp only [a3.1, a3.2, true_and, and_self, ite_true]
          cases b'
          · simp only [buSt, Bool.false_eq_true, ite_false] at hb'
            rw [ite_eq_right (by omega), ite_eq_left hb']
          · simp only [buSt, ite_true] at hb'
            rw [ite_eq_left hb', ite_eq_right (by omega)]
        · rw [ite_eq_right a3, ite_eq_right fun a4 => a3 ⟨a4.1, a4.2.1⟩,
            ite_eq_right fun a4 => a3 ⟨a4.1, a4.2.1⟩]
      rw [sum_congr rfl fun g _ => a2 g]
      by_cases a3 : H.Adj u v <;> simp [a3]
  · intro i v hv
    by_contra a1
    have a2 := c9 (E i).1 (E i).2 v
    rw [b1 v a1, ite_eq_left hv] at a2
    omega
  · intro i v hv
    by_contra a1
    have a2 := c10 (E i).1 (E i).2 v
    rw [b2 v a1, ite_eq_left hv] at a2
    omega
  · intro i l hl v hv
    by_contra a1
    have a2 := c9 (E i).1 (E i).2 v
    have a3 := c10 (E i).1 (E i).2 v
    rw [b1 v a1] at a2
    rw [b2 v a1] at a3
    have a4 := cero _ _ (by omega : ((C (E i).1 (E i).2).map
      fun l => if l.head? = some v then 1 else 0).sum = 0) l hl
    have a5 := cero _ _ (by omega : ((C (E i).1 (E i).2).map
      fun l => if l.getLast? = some v then 1 else 0).sum = 0) l hl
    rcases hv with hv | hv
    · simp [hv] at a4
    · simp [hv] at a5
  · intro i
    exact le_trans (by exact_mod_cast c11 (E i).1 (E i).2) (hb1 (E i).1)
  · intro t ht
    refine le_trans (Nat.cast_le.2 (le_of_eq ?_)) (hc t ht)
    refine Eq.trans (suma fun s => (if (X s.1 s.2).head? = some t then 1 else 0) +
      (if (Y s.1 s.2).getLast? = some t then 1 else 0) +
        ((C s.1 s.2).map (en (some t))).sum) ?_
    have a1 : ∀ g c, (if (X g c).head? = some t then 1 else 0) +
        (if (Y g c).getLast? = some t then 1 else 0) + ((C g c).map (en (some t))).sum =
        ∑ d, (if σ g c (.inr d) = .inl (some t) then 1 else 0) +
          ∑ d, if σ g c (.inl (some t)) = .inr d then 1 else 0 := fun g c => by
      have a2 : ((C g c).map (en (some t))).sum =
          ((C g c).map fun l => if l.head? = some t then 1 else 0).sum +
            ((C g c).map fun l => if l.getLast? = some t then 1 else 0).sum := by
        rw [← List.sum_map_add]; rfl
      rw [a2, ← c9, ← c10]; ring
    simp only [a1]
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_add_distrib, s3, s4, Fintype.sum_bool]
    by_cases a2 : φ t g = 0
    · simp [a2]
    · simp only [a2, ne_eq, not_false_eq_true, ite_true, ite_false]; ring

end BjCadenas

end

section

theorem bf_clases {V : Type} (S : Finset V) (c : V → ℕ)
    (h : ∀ u ∈ S, c u = 1 ∨ c u = 2 ∨ c u = 3) :
    #S = #{u ∈ S | c u = 1} + #{u ∈ S | c u = 2} + #{u ∈ S | c u = 3} := by
  rw [card_eq_sum_card_fiberwise (s := S) (f := c) (t := {1, 2, 3}) fun u hu => by
    have := h u hu
    simpa using this]
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton, add_assoc]

theorem bf_frac {D M m U γ θ : ℝ} (M0 : 0 < M) (m0 : 0 < m) (hU : U = m / M) (g0 : 3 / 4 ≤ γ)
    (g1 : γ ≤ 1) (t0 : 0 < θ) (h1 : 2 * θ * m ≤ D) (h2 : D ≤ 8 * θ * m) :
    θ * U ≤ D / (2 * γ * M) ∧ D / (2 * γ * M) ≤ 16 / 3 * (θ * U) := by
  have g : 0 < γ := by linarith
  have a : 0 < θ * m := by positivity
  subst hU
  constructor
  · rw [le_div_iff₀ (by positivity), show θ * (m / M) * (2 * γ * M) = 2 * γ * (θ * m) by field_simp]
    have : γ * (θ * m) ≤ 1 * (θ * m) := by gcongr
    linarith
  · rw [div_le_iff₀ (by positivity),
      show 16 / 3 * (θ * (m / M)) * (2 * γ * M) = 32 / 3 * (γ * (θ * m)) by field_simp; ring]
    have : 3 / 4 * (θ * m) ≤ γ * (θ * m) := by gcongr
    linarith

theorem bf_salto {k M m N U γ υ ε : ℝ} (M0 : 0 < M) (m0 : 0 < m) (hU : U = m / M)
    (g0 : 3 / 4 ≤ γ) (u0 : 0 < υ) (hu : 100 * υ ≤ ε) (e1 : ε ≤ 1 / 1000) (k0 : 0 ≤ k)
    (k1 : k ≤ m) (h1 : (γ - 3 * υ) * M ≤ N) (h2 : N ≤ γ * M) :
    k / (γ * M) ≤ k / N ∧ k / N ≤ k / (γ * M) + ε * U := by
  have g : 0 < γ := by linarith
  have g' : 1 / 2 ≤ γ - 3 * υ := by linarith
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) h1
  refine ⟨by gcongr, ?_⟩
  have h3 : k / N ≤ k / ((γ - 3 * υ) * M) := by
    have : 0 < (γ - 3 * υ) * M := by positivity
    gcongr
  have h4 : k / ((γ - 3 * υ) * M) - k / (γ * M) = 3 * υ * k / (γ * (γ - 3 * υ)) / M := by
    have : γ - 3 * υ ≠ 0 := by linarith
    field_simp
    ring
  have h5 : 3 * υ * k / (γ * (γ - 3 * υ)) ≤ ε * m := by
    rw [div_le_iff₀ (by positivity)]
    have a1 : 3 / 4 * (1 / 2) ≤ γ * (γ - 3 * υ) := by gcongr
    have a2 : υ * k ≤ υ * m := by gcongr
    have a3 : υ * m ≤ ε / 100 * m := by gcongr; linarith
    have a4 : 0 < ε * m := by have : 0 < ε := by linarith
                              positivity
    have a5 : ε * m * (3 / 4 * (1 / 2)) ≤ ε * m * (γ * (γ - 3 * υ)) := by gcongr
    linarith
  have h6 : 3 * υ * k / (γ * (γ - 3 * υ)) / M ≤ ε * U := by
    rw [hU, ← mul_div_assoc]; gcongr
  linarith

theorem bf_peso {S q n K M m U γ θ ε : ℝ} (M0 : 0 < M) (m0 : 0 < m) (K0 : 0 < K) (hU : U = m / M)
    (g0 : 3 / 4 ≤ γ) (g1 : γ ≤ 1) (t0 : 0 < θ) (t1 : θ ≤ 1) (e0 : 0 < ε) (n0 : 0 ≤ n)
    (n1 : n ≤ 2 * m)
    (hS : |S - q * (K / (2 * (γ * M)))| ≤ q * (θ / 20 * (K / M))) :
    (q ≤ n / K + ε * m / K → S ≤ n / (2 * γ * M) + θ / 10 * U + ε * U) ∧
      (n / K - ε * m / K ≤ q → n / (2 * γ * M) - θ / 10 * U - ε * U ≤ S) := by
  have g : 0 < γ := by linarith
  have hs := abs_le.1 hS
  have a1 : 1 / (2 * γ) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have a2 : 1 / 2 ≤ 1 / (2 * γ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have b1 : K / (2 * (γ * M)) = 1 / (2 * γ) * (K / M) := by field_simp
  have b2 : n / (2 * γ * M) = 1 / (2 * γ) * (n / M) := by field_simp
  have b3 : θ * (n / M) ≤ 2 * (θ * U) := by
    rw [hU, show 2 * (θ * (m / M)) = θ * (2 * m / M) by ring]; gcongr
  have U0 : 0 < U := by rw [hU]; positivity
  have b4 : 0 < ε * U := by positivity
  rw [b1] at hs
  rw [b2]
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / (2 * γ) := ⟨_, rfl⟩
  rw [← hz] at a1 a2 hs ⊢
  constructor
  · intro h
    have c1 : q * ((z + θ / 20) * (K / M)) ≤ (n / K + ε * m / K) * ((z + θ / 20) * (K / M)) := by
      gcongr
    have c2 : (n / K + ε * m / K) * ((z + θ / 20) * (K / M)) =
        z * (n / M) + 1 / 20 * (θ * (n / M)) + (z + θ / 20) * (ε * U) := by
      rw [hU]; field_simp
    have c3 : (z + θ / 20) * (ε * U) ≤ 1 * (ε * U) := by gcongr; linarith
    linarith [hs.2]
  · intro h
    have c0 : 0 ≤ z - θ / 20 := by linarith
    have c1 : (n / K - ε * m / K) * ((z - θ / 20) * (K / M)) ≤ q * ((z - θ / 20) * (K / M)) := by
      gcongr
    have c2 : (n / K - ε * m / K) * ((z - θ / 20) * (K / M)) =
        z * (n / M) - 1 / 20 * (θ * (n / M)) - (z - θ / 20) * (ε * U) := by
      rw [hU]; field_simp
    have c3 : (z - θ / 20) * (ε * U) ≤ 1 * (ε * U) := by gcongr; linarith
    linarith [hs.1]

theorem bf_fuera {q n K M m U υ ε β : ℝ} (M0 : 0 < M) (m0 : 0 < m) (K0 : 0 < K) (hU : U = m / M)
    (u0 : 0 < υ) (e0 : 0 < ε) (e1 : ε ≤ 1 / 1000) (b0 : 0 < β) (b1 : β ≤ 1) (u1 : υ ≤ 1)
    (n1 : n ≤ 2 * m) (hK : 100 ≤ ε * β * υ * K)
    (h : q ≤ 2 * n / K + ε * β * υ * m / (8 * K)) : q * (8 / (β * υ * M)) ≤ ε * U := by
  have a1 : ε * β * υ ≤ 1 * 1 * 1 := by gcongr; linarith
  have a2 : q ≤ 5 * m / K := by
    refine h.trans ?_
    rw [show 2 * n / K + ε * β * υ * m / (8 * K) = (2 * n + ε * β * υ * m / 8) / K by field_simp]
    have : ε * β * υ * m ≤ 1 * 1 * 1 * m := by gcongr
    gcongr; linarith
  have U0 : 0 < U := by rw [hU]; positivity
  calc q * (8 / (β * υ * M)) ≤ 5 * m / K * (8 / (β * υ * M)) := by gcongr
    _ = 40 / (β * υ * K) * U := by rw [hU]; field_simp; norm_num
    _ ≤ ε * U := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith

theorem bf_med {p PM L L1 L2 L3 S τ kk f q r n' x y U θ ϱ ε : ℝ} (hL : L = L1 + L2 + L3)
    (hp : |p - PM| ≤ 1) (hq : PM - q - r = f) (f0 : θ * U ≤ f) (f1 : f ≤ 16 / 3 * (θ * U))
    (l1 : L1 ≤ 20 * ϱ * U) (l2 : L2 ≤ 20 * ϱ * U) (l10 : 0 ≤ L1) (l20 : 0 ≤ L2)
    (l3 : |L3 - S| ≤ ε * U) (t1 : τ ≤ 3) (hk : |kk - x| ≤ 1) (x0 : r ≤ x)
    (x1 : x ≤ r + ε * U) (hy : y = θ / 10 * U + ε * U) (n0 : n' ≤ q) (n1 : q ≤ n' + 2 * ϱ * U)
    (hu : 100 ≤ ε * U) (e1 : 100 * (ε * U) ≤ ϱ * U) (r1 : 50000 * (ϱ * U) ≤ θ * U) :
    (S ≤ n' + y → L + τ + kk ≤ p) ∧ (n' - y ≤ S → p ≤ L + kk + 6 * θ * U) := by
  have := abs_le.1 hp; have := abs_le.1 l3; have := abs_le.1 hk
  constructor <;> intro h <;> nlinarith

theorem bf_borde {p PM L L1 L2 L3 S τ f q r U θ ϱ ε : ℝ} (hL : L = L1 + L2 + L3)
    (hp : |p - PM| ≤ 1) (hq : PM - q - r = f) (f0 : θ * U ≤ f) (q0 : 0 ≤ q) (r0 : 0 ≤ r)
    (l1 : L1 ≤ 20 * ϱ * U) (l2 : L2 ≤ 20 * ϱ * U) (l3 : |L3 - S| ≤ ε * U) (t1 : τ ≤ 3)
    (hS : S ≤ ε * U) (hu : 100 ≤ ε * U) (e1 : 100 * (ε * U) ≤ ϱ * U)
    (r1 : 50000 * (ϱ * U) ≤ θ * U) : L + τ + 0 ≤ p := by
  have := abs_le.1 hp; have := abs_le.1 l3
  nlinarith

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_final (C : BuCte m P M K θ ϱ ε υ γ e β lam) {V Γ : Type} [Fintype V] [Fintype Γ]
    (H : SimpleGraph V) (c a k : V → ℕ) (φ : V → Γ → ℕ)
    (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam) (hT : ∀ u v, H.Adj u v → c u = 4 → c v ≠ 4)
    (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ)
    (p : Γ → ℕ) (hp1 : ∀ g, |(p g : ℝ) - P / M| ≤ 1) (ha : ∀ v, a v ≤ 3)
    (hτ : ∀ v, ∑ σ, τ v σ = a v)
    (h1 : ∀ t, c t = 4 → 2 * θ * m ≤ 2 * P * γ - H.degree t - 2 * k t)
    (h2 : ∀ t, c t = 4 → 2 * P * γ - H.degree t - 2 * k t ≤ 8 * θ * m)
    (hk0 : ∀ t g, c t = 4 → ¬ (2 ≤ φ t g ∧ φ t g + 1 ≤ K) → kk t g = 0)
    (hk1 : ∀ t g, c t = 4 → 2 ≤ φ t g → φ t g + 1 ≤ K →
      |(kk t g : ℝ) - k t / #{g' | 2 ≤ φ t g' ∧ φ t g' + 1 ≤ K}| ≤ 1)
    (G : V → V → Γ) (w : V → V → Γ × Bool → ℝ) (I : BuInv H c φ τ kk p m M K ϱ ε 4 G)
    (W : BuPes H c φ m M K ε γ (θ / 20) β lam 3 G w) (t : V) (ht : c t = 4) (σ : Γ × Bool)
    (h0 : φ t σ.1 ≠ 0) :
    buLt H φ G t σ + τ t σ + kk t σ.1 ≤ p σ.1 ∧
      (¬ buEs K (φ t σ.1) → (p σ.1 : ℝ) ≤ buLt H φ G t σ + kk t σ.1 + 6 * θ * (m / M)) := by
  obtain ⟨g, b⟩ := σ
  simp only at h0 ⊢
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = m / M := ⟨_, rfl⟩
  rw [← hU] at u1 U0 ⊢
  have ε0 := C.ε0
  have ϱ0 := C.ϱ0
  have θ0 := C.θ0
  have γ0 := C.γ0
  have K1 := C.K0
  have g' : 0 < γ := by linarith
  have e1 : 100 * (ε * U) ≤ ϱ * U := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right C.εϱ U0.le
  have r1 : 50000 * (ϱ * U) ≤ θ * U := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (C.ϱθ.trans ?_) U0.le
    exact mul_le_of_le_one_right θ0.le (C.β1 3)
  have cu : ∀ u, H.Adj t u → c u = 1 ∨ c u = 2 ∨ c u = 3 := fun u hu => by
    have := N.cl u; have := hT t u hu ht; omega
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ j, L j = buLd H c φ G t j (g, b) := ⟨_, fun _ => rfl⟩
  have eL : (buLt H φ G t (g, b) : ℝ) = L 1 + L 2 + L 3 := by
    rw [buLt, bf_clases _ c fun u hu => cu u (mem_filter.1 hu).2.1, hL, hL, hL]
    push_cast
    simp only [buLd, filter_filter]
    congr 1
    · congr 1
      · congr 2; ext u; simp only [mem_filter, mem_univ, true_and]; tauto
      · congr 2; ext u; simp only [mem_filter, mem_univ, true_and]; tauto
    · congr 2; ext u; simp only [mem_filter, mem_univ, true_and]; tauto
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℝ, ∀ j, n j = #{u | H.Adj t u ∧ c u = j} := ⟨_, fun _ => rfl⟩
  have ed : (H.degree t : ℝ) = n 1 + n 2 + n 3 := by
    rw [← H.card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      bf_clases _ c fun u hu => cu u (mem_filter.1 hu).2, hn, hn, hn]
    push_cast
    simp only [filter_filter]
  have n0 : ∀ j, 0 ≤ n j := fun j => by rw [hn]; exact Nat.cast_nonneg _
  have n12 : ∀ j, j ≤ 2 → n j ≤ ϱ * m := fun j hj => by
    have h3 : n j ≤ #{v | c v = j} := by
      rw [hn]; exact_mod_cast card_le_card fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
    refine h3.trans ((N.sz j hj).trans ?_)
    have := C.β1 j
    calc ϱ * β j * m ≤ ϱ * 1 * m := by gcongr
      _ = _ := by ring
  have cV : (Fintype.card V : ℝ) ≤ 2 * m := by exact_mod_cast N.nV
  have n3 : n 3 ≤ 2 * m := by
    refine le_trans ?_ cV
    rw [hn]; exact_mod_cast card_le_univ _
  have l12 : ∀ j, 1 ≤ j → j ≤ 2 → L j ≤ 20 * ϱ * U := fun j h3 h4 => by
    rw [hL, hU]; exact I.ea t j h3 h4 (by omega) (by omega) _
  have L0 : ∀ j, 0 ≤ L j := fun j => by rw [hL]; exact Nat.cast_nonneg _
  have τ3 : (τ t (g, b) : ℝ) ≤ 3 := by
    have h3 := single_le_sum (f := τ t) (fun _ _ => Nat.zero_le _) (mem_univ (g, b))
    rw [hτ] at h3
    exact_mod_cast h3.trans (ha t)
  obtain ⟨f0, f1⟩ := bf_frac M0 m0 hU C.γ0 C.γ1 θ0 (h1 t ht) (h2 t ht)
  have hq : (P : ℝ) / M - H.degree t / (2 * γ * M) - k t / (γ * M) =
      (2 * P * γ - H.degree t - 2 * k t) / (2 * γ * M) := by
    field_simp
  have k0 : (0 : ℝ) ≤ k t := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ H.degree t := Nat.cast_nonneg _
  have k1 : (k t : ℝ) ≤ m := by
    have h3 := h1 t ht
    have h4 : (P : ℝ) * γ ≤ m * 1 := by
      have : (P : ℝ) ≤ m := by exact_mod_cast C.Pm
      exact mul_le_mul this C.γ1 g'.le m0.le
    have h5 : 0 < θ * m := by positivity
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = univ.filter fun s =>
      H.Adj t s ∧ c s = 3 ∧ buSt b (φ t g) (φ s g) := ⟨_, rfl⟩
  have l3 := W.ld t (by omega) g b
  rw [← hL, ← hQ, ← hU] at l3
  have mQ : ∀ s ∈ Q, H.Adj t s ∧ c s = 3 ∧ buSt b (φ t g) (φ s g) := fun s hs => by
    rw [hQ] at hs; simpa using hs
  have rg : ∀ s ∈ Q, 2 ≤ φ s g ∧ φ s g + 1 ≤ K := fun s hs => by
    have := N.rg s g (by rw [(mQ s hs).2.1]); rw [(mQ s hs).2.1] at this; omega
  obtain ⟨x, hx, hb⟩ : ∃ x, (∀ y, buSt b (φ t g) y ↔ y = x) ∧
      (b = true ∧ x = φ t g + 1 ∨ b = false ∧ x + 1 = φ t g) := by
    cases b
    · exact ⟨φ t g - 1, fun y => by simp only [buSt, Bool.false_eq_true, ite_false]; omega,
        Or.inr ⟨rfl, by omega⟩⟩
    · exact ⟨φ t g + 1, fun y => by simp [buSt], Or.inl ⟨rfl, rfl⟩⟩
  have Qx : Q = univ.filter fun s => H.Adj t s ∧ c s = 3 ∧ φ s g = x := by
    rw [hQ]; simp only [hx]
  have inn : ∀ s ∈ Q, (buIn K 3 (!b) (φ s g) ↔ 2 ≤ φ t g ∧ φ t g + 1 ≤ K) := fun s hs => by
    have h3 := rg s hs
    have h4 := (hx _).1 (mQ s hs).2.2
    rcases hb with ⟨rfl, h5⟩ | ⟨rfl, h5⟩
    · simp only [buIn, Bool.not_true, Bool.false_eq_true, ite_false]; omega
    · simp only [buIn, Bool.not_false, ite_true]; omega
  have mv : buMv M γ c t = γ * M := by simp [buMv, ht]
  have rT := N.rT t g
  by_cases hm : 2 ≤ φ t g ∧ φ t g + 1 ≤ K
  · have hk := hk1 t g ht hm.1 hm.2
    obtain ⟨x0, x1⟩ := bf_salto M0 m0 hU γ0 C.υ0 C.υε ε1 k0 k1 (N.it t ht).1 (N.it t ht).2
    have hS : |∑ s ∈ Q, w s t (g, !b) - #Q * (K / (2 * (γ * M)))| ≤ #Q * (θ / 20 * (K / M)) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (θ / 20 * (K / M))
        fun s hs => ?_).trans_eq (nsmul_eq_mul _ _))
      have h3 := mQ s hs
      have h4 := W.me s t h3.2.1 (by omega) h3.1.symm (g, !b) ((inn s hs).2 hm) (bu_st2.1 h3.2.2)
      rwa [mv] at h4
    obtain ⟨s1, s2⟩ := bf_peso M0 m0 K0 hU γ0 C.γ1 θ0 C.θ1 ε0 (n0 3) n3 hS
    have nn : n 3 / (2 * γ * M) ≤ H.degree t / (2 * γ * M) := by
      rw [ed]; have := n0 1; have := n0 2; gcongr; linarith
    have nn' : (H.degree t : ℝ) / (2 * γ * M) ≤ n 3 / (2 * γ * M) + 2 * ϱ * U := by
      have h3 := n12 1 (by norm_num)
      have h4 := n12 2 le_rfl
      have h5 : (H.degree t : ℝ) ≤ n 3 + 2 * (ϱ * m) := by rw [ed]; linarith
      have h6 : 2 * (ϱ * m) / (2 * γ * M) ≤ 2 * ϱ * U := by
        rw [div_le_iff₀ (by positivity), hU,
          show 2 * ϱ * (m / M) * (2 * γ * M) = 4 * γ * (ϱ * m) by field_simp; norm_num]
        have : 0 < ϱ * m := by positivity
        nlinarith
      calc _ ≤ (n 3 + 2 * (ϱ * m)) / (2 * γ * M) := by gcongr
        _ = n 3 / (2 * γ * M) + 2 * (ϱ * m) / (2 * γ * M) := add_div _ _ _
        _ ≤ _ := by linarith
    obtain ⟨r2, r3⟩ := bf_med eL (hp1 g) hq f0 f1 (l12 1 le_rfl (by norm_num))
      (l12 2 (by norm_num) le_rfl) (L0 1) (L0 2) l3 τ3 hk x0 x1 rfl nn nn' u1 e1 r1
    have cc : 2 ≤ x → x + 1 ≤ K → |(#Q : ℝ) - n 3 / K| ≤ ε * m / K := fun h3 h4 => by
      rw [Qx, hn]; exact N.c3 t ht g x h3 h4
    constructor
    · refine Nat.cast_le (α := ℝ).1 ?_
      push_cast
      refine r2 ((s1 ?_).trans_eq (add_assoc _ _ _))
      by_cases h3 : 2 ≤ x ∧ x + 1 ≤ K
      · have := (abs_le.1 (cc h3.1 h3.2)).2; linarith
      · have : Q = ∅ := by
          refine eq_empty_of_forall_notMem fun s hs => h3 ?_
          rw [← (hx _).1 (mQ s hs).2.2]; exact rg s hs
        rw [this, card_empty, Nat.cast_zero]
        have := n0 3
        positivity
    · intro h3
      refine r3 (le_trans (by linarith) (s2 ?_))
      simp only [buEs] at h3
      have := (abs_le.1 (cc (by omega) (by omega))).1
      linarith
  · have hk := hk0 t g ht hm
    refine ⟨?_, fun h3 => absurd h3 (not_not.2 (by simp only [buEs]; omega))⟩
    rw [hk]
    refine Nat.cast_le (α := ℝ).1 ?_
    push_cast
    have h3 : ∑ s ∈ Q, w s t (g, !b) ≤ ε * U := by
      have h4 : ∑ s ∈ Q, w s t (g, !b) ≤ #Q * (8 / (β 3 * υ * M)) := by
        refine (sum_le_card_nsmul _ _ _ fun s hs => ?_).trans_eq (nsmul_eq_mul _ _)
        have h3 := mQ s hs
        have h4 := (W.ex s t h3.2.1 (by omega) h3.1.symm (g, !b) (mt (inn s hs).1 hm)
          (bu_st2.1 h3.2.2)).2
        rwa [C.l3] at h4
      refine h4.trans (bf_fuera (n := #{s | c s = 3}) M0 m0 K0 hU C.υ0 ε0 ε1 ?_ (C.β1 3) ?_ ?_ C.Kl ?_)
      · have := C.εβ 3; linarith
      · have := C.υε; linarith
      · refine le_trans ?_ cV; exact_mod_cast card_le_univ _
      · have := N.ct t 3 g x le_rfl
        rw [C.l3] at this
        rwa [Qx]
    exact bf_borde eL (hp1 g) hq f0 (by positivity) (by positivity) (l12 1 le_rfl (by norm_num))
      (l12 2 (by norm_num) le_rfl) l3 τ3 h3 u1 e1 r1

end

section

theorem bl_uni {A : Type} [Fintype A] (S : Finset A) (hS : S.Nonempty) (Y : A → Prop)
    [DecidablePred Y] :
    (∀ a, (0 : ℝ) ≤ if a ∈ S then 1 / (#S : ℝ) else 0) ∧
      ∑ a, (if a ∈ S then 1 / (#S : ℝ) else 0) = 1 ∧
      ∑ a, (if a ∈ S then 1 / (#S : ℝ) else 0) * (if Y a then (1 : ℝ) else 0) =
        #{a ∈ S | Y a} * (1 / (#S : ℝ)) := by
  have h : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  refine ⟨fun a => by split_ifs <;> positivity, ?_, ?_⟩
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  · rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    rw [filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter fun a => a ∉ S) fun a ha => by
      rw [ite_eq_right (mem_filter.1 ha).2, zero_mul], add_zero]
    refine sum_congr rfl fun a ha => ?_
    rw [ite_eq_left ha]
    split_ifs <;> simp

theorem bl_disp {V Γ : Type} [Fintype Γ] (K : ℕ) (c : V → ℕ) (φ : V → Γ → ℕ) (s v : V)
    (hs : c s ≤ 3) (h : c v = c s) (r : ∀ u, c u ≤ 3 → ∀ g, 5 ≤ φ u g + c u ∧ φ u g + 4 ≤ K + c u) :
    #{g | ∃ b, buSt b (φ s g) (φ v g)} = buAv K c φ s v := by
  symm
  refine card_bij (fun σ _ => σ.1) (fun σ hσ => ?_) (fun σ hσ σ' hσ' h' => ?_) fun g hg => ?_
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢; exact ⟨_, hσ.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hσ hσ'
    refine Prod.ext h' (bu_st1 hσ.2 ?_)
    rw [h']; exact hσ'.2
  · simp only [mem_filter, mem_univ, true_and] at hg
    obtain ⟨b, hb⟩ := hg
    refine ⟨(g, b), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, hb⟩
    have h1 := r s hs g
    have h2 := r v (by omega) g
    cases b <;> simp [buIn, buSt] at hb ⊢ <;> omega

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_libres (C : BuCte m P M K θ ϱ ε υ γ e β lam) {V Γ : Type} [Fintype V] [Fintype Γ]
    (H : SimpleGraph V) (c a : V → ℕ) (φ : V → Γ → ℕ)
    (N : BuNiv H c a φ m P M K ϱ ε υ γ β lam) (hT : ∀ u v, H.Adj u v → c u = 4 → c v ≠ 4)
    (τ : V → Γ × Bool → ℕ) (kk : V → Γ → ℕ) (p : Γ → ℕ) :
    ∃ G : V → V → Γ, BuInv H c φ τ kk p m M K ϱ ε 1 G := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have ε0 := C.ε0
  have cΓ : 0 < Fintype.card Γ := by rw [N.nΓ]; have := C.M0; omega
  have nΓ : (univ : Finset Γ).Nonempty := card_pos.1 (by rwa [card_univ])
  have av0 : ∀ s v, s ≠ v → c s ≤ 3 → c v = c s → 0 < buAv K c φ s v := fun s v h1 h2 h3 => by
    have h4 := (abs_le.1 (N.av s v h1 h2 h3.ge)).1
    have h5 : buMv M γ c v = M := by rw [buMv, ite_eq_right (by omega)]
    rw [h5] at h4
    have h6 : ε / 4 * M / K ≤ 1 * M / K := by gcongr; linarith
    have h7 : (0 : ℝ) < M / K := by positivity
    have h8 : (2 : ℝ) * M / K = 2 * (M / K) := by ring
    have h9 : (1 : ℝ) * M / K = M / K := by ring
    have : (0 : ℝ) < buAv K c φ s v := by linarith
    exact_mod_cast this
  obtain ⟨A, hA⟩ : ∃ A : Sym2 V → Finset Γ, ∀ s v,
      A s(s, v) = univ.filter fun g => ∃ b, buSt b (φ s g) (φ v g) := by
    refine ⟨Sym2.lift ⟨fun s v => univ.filter fun g => ∃ b, buSt b (φ s g) (φ v g),
      fun s v => ?_⟩, fun s v => rfl⟩
    ext g
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨b, h⟩ => ⟨!b, bu_st2.1 h⟩, fun ⟨b, h⟩ => ⟨!b, bu_st2.1 h⟩⟩
  obtain ⟨B, hB⟩ : ∃ B : Sym2 V → Finset Γ, ∀ i, B i = if (A i).Nonempty then A i else univ :=
    ⟨_, fun _ => rfl⟩
  have B0 : ∀ i, (B i).Nonempty := fun i => by rw [hB]; split_ifs with h; exacts [h, nΓ]
  have BA : ∀ s v, s ≠ v → c s ≤ 3 → c v = c s → B s(s, v) = A s(s, v) ∧
      #(A s(s, v)) = buAv K c φ s v := fun s v h1 h2 h3 => by
    have h4 : #(A s(s, v)) = buAv K c φ s v := by
      rw [hA]; exact bl_disp K c φ s v h2 h3 fun u hu g => N.rg u g hu
    refine ⟨?_, h4⟩
    rw [hB, ite_eq_left (card_pos.1 (by rw [h4]; exact av0 s v h1 h2 h3))]
  obtain ⟨S, hS⟩ : ∃ S : V → Finset V, ∀ s, S s = univ.filter fun u => H.Adj s u ∧ c u = c s :=
    ⟨_, fun _ => rfl⟩
  have inj : ∀ s, Set.InjOn (fun u => s(s, u)) (S s : Set V) := fun s u _ v _ h =>
    Sym2.congr_right.1 h
  obtain ⟨ω, w1, w2⟩ := bu_sorteo (I := Sym2 V) (A := Γ) (J := V × Γ × Bool)
    (fun i g => if g ∈ B i then 1 / (#(B i) : ℝ) else 0)
    (fun i => (bl_uni (B i) (B0 i) fun _ => True).1)
    (fun i => (bl_uni (B i) (B0 i) fun _ => True).2.1)
    (fun j i g => if g = j.2.1 ∧ ∃ u, i = s(j.1, u) ∧ buSt j.2.2 (φ j.1 j.2.1) (φ u j.2.1)
      then 1 else 0)
    (fun j i g => by split_ifs <;> norm_num) (fun j i g => by split_ifs <;> norm_num)
    (fun j => (S j.1).image fun u => s(j.1, u)) (2 * m) (ε * (m / M)) (by positivity)
    (fun j => by
      have h1 : #((S j.1).image fun u => s(j.1, u)) ≤ 2 * m :=
        card_image_le.trans ((card_le_univ _).trans N.nV)
      exact_mod_cast h1) (by positivity)
    (by
      have h1 : (m : ℝ) / M ≤ m := div_le_self m0.le (by
        have : (100 : ℝ) ≤ M := by exact_mod_cast C.M0
        linarith)
      have h2 : ε * ((m : ℝ) / M) ≤ 1 * m := by gcongr; linarith
      linarith)
    (by
      refine lt_of_le_of_lt ?_ C.pb
      have h1 : (Fintype.card (V × Γ × Bool) : ℝ) ≤ 4 * m * M := by
        rw [Fintype.card_prod, Fintype.card_prod, N.nΓ, Fintype.card_bool]
        have : (Fintype.card V : ℝ) ≤ 2 * m := by exact_mod_cast N.nV
        push_cast
        calc (Fintype.card V : ℝ) * (M * 2) ≤ 2 * m * (M * 2) := by gcongr
          _ = _ := by ring
      rw [show (4 : ℝ) * (2 * m) = 8 * m by ring]
      have h2 := Real.exp_pos (-((ε * ((m : ℝ) / M)) ^ 2 / (8 * m)))
      calc _ ≤ 4 * (m : ℝ) * M * (2 * Real.exp (-((ε * ((m : ℝ) / M)) ^ 2 / (8 * m)))) := by gcongr
        _ = 8 * ((m : ℝ) * M * Real.exp (-((ε * ((m : ℝ) / M)) ^ 2 / (8 * m)))) := by ring
        _ ≤ 16 * ((m : ℝ) * M * Real.exp (-((ε * ((m : ℝ) / M)) ^ 2 / (8 * m)))) := by
            gcongr; norm_num
        _ = _ := by ring)
  have w3 : ∀ i, ω i ∈ B i := fun i => by
    by_contra h; exact w1 i (ite_eq_right h)
  have c1 : ∀ v, 1 ≤ c v := fun v => (N.cl v).1
  refine ⟨fun u v => ω s(u, v), ⟨fun u v => by rw [Sym2.eq_swap], fun u v h1 h2 => ?_,
    fun s h => by have := c1 s; omega, fun v j h1 _ h2 => by omega, fun s hs σ hσ => ?_⟩⟩
  · have h3 : c v = c u := by have := c1 u; have := c1 v; omega
    have h4 : c u ≤ 3 := by
      have := N.cl u
      by_contra h
      exact hT u v h1 (by omega) (by omega)
    have h5 := w3 s(u, v)
    rw [(BA u v h1.ne h4 h3).1, hA] at h5
    simpa using h5
  · obtain ⟨g, b⟩ := σ
    have h1 := w2 (s, g, b)
    have h2 := N.mi s hs (g, b) hσ
    have key : ∀ u g', (g' = g ∧ ∃ u', s(s, u) = s(s, u') ∧ buSt b (φ s g) (φ u' g)) ↔
        g' = g ∧ buSt b (φ s g) (φ u g) := fun u g' => by
      refine and_congr_right fun _ => ⟨?_, fun h => ⟨u, rfl, h⟩⟩
      rintro ⟨u', h, h'⟩
      rw [Sym2.congr_right.1 h]; exact h'
    simp only at h1 h2 hσ ⊢
    rw [sum_image (inj s), sum_image (inj s)] at h1
    simp only [key] at h1
    have e1 : ∑ u ∈ S s, (if ω s(s, u) = g ∧ buSt b (φ s g) (φ u g) then (1 : ℝ) else 0) =
        buLd H c φ (fun u v => ω s(u, v)) s (c s) (g, b) := by
      rw [sum_boole, hS, filter_filter, buLd]
      simp only [and_assoc]
    have e2 : ∑ u ∈ S s, ∑ g', (if g' ∈ B s(s, u) then 1 / (#(B s(s, u)) : ℝ) else 0) *
        (if g' = g ∧ buSt b (φ s g) (φ u g) then (1 : ℝ) else 0) =
        ∑ v with H.Adj s v ∧ c v = c s ∧ buSt b (φ s g) (φ v g), 1 / (buAv K c φ s v : ℝ) := by
      refine (sum_congr rfl fun u hu => ?_).trans (?_ : ∑ u ∈ S s,
        (if buSt b (φ s g) (φ u g) then 1 / (buAv K c φ s u : ℝ) else 0) = _)
      · have h3 : H.Adj s u ∧ c u = c s := by rw [hS] at hu; simpa using hu
        obtain ⟨h4, h5⟩ := BA s u h3.1.ne hs h3.2
        have h6 := (bl_uni (B s(s, u)) (B0 _) fun g' => g' = g ∧ buSt b (φ s g) (φ u g)).2.2
        have h7 : (#{g' ∈ B s(s, u) | g' = g ∧ buSt b (φ s g) (φ u g)} : ℝ) =
            if buSt b (φ s g) (φ u g) then 1 else 0 := by
          split_ifs with h8
          · have : g ∈ B s(s, u) := by
              rw [h4, hA]; simp only [mem_filter, mem_univ, true_and]; exact ⟨b, h8⟩
            have h9 : (B s(s, u)).filter (fun g' => g' = g ∧ buSt b (φ s g) (φ u g)) = {g} := by
              ext g'; simp only [mem_filter, mem_singleton]
              exact ⟨fun h => h.2.1, fun h => ⟨h ▸ this, h, h8⟩⟩
            rw [h9, card_singleton, Nat.cast_one]
          · rw [filter_false_of_mem fun g' _ h => h8 h.2, card_empty, Nat.cast_zero]
        refine h6.trans ?_
        rw [h7, h4, h5]
        split_ifs <;> simp
      · rw [← sum_filter, hS, filter_filter]
        simp only [and_assoc]
    rw [e1, e2] at h1
    have := abs_le.1 h1; have := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith

end

section

noncomputable def buCl {V : Type} (T S₁ S₂ : Finset V) (v : V) : ℕ :=
  if v ∈ T then 4 else if v ∈ S₁ then 1 else if v ∈ S₂ then 2 else 3

end

section

noncomputable def buF {V Γ A : Type} [Fintype Γ] (π : V → Γ → A → ℝ) (v : V) (r : Γ → A) : ℝ :=
  ∏ g, π v g (r g)

section
variable {V Γ A : Type} [Fintype V] [Fintype Γ] [Fintype A] {π : V → Γ → A → ℝ}

theorem buF0 (h0 : ∀ v g x, 0 ≤ π v g x) (v : V) (r : Γ → A) : 0 ≤ buF π v r :=
  prod_nonneg fun _ _ => h0 _ _ _

theorem buF1 (h1 : ∀ v g, ∑ x, π v g x = 1) (v : V) : ∑ r, buF π v r = 1 := total (π v) (h1 v)

theorem bu_marg (h1 : ∀ v g, ∑ x, π v g x = 1) (v : V) {g g' : Γ} (hg : g ≠ g')
    (Q Q' : A → Prop) :
    ∑ r : Γ → A, buF π v r * (if Q (r g) ∧ Q' (r g') then 1 else 0) =
      (∑ x with Q x, π v g x) * ∑ x with Q' x, π v g' x := by
  have h := bu_prodE (π v) fun i x =>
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
  unfold buF
  by_cases c1 : Q (a g) <;> by_cases c2 : Q' (a g') <;> simp [c1, c2]

theorem bu_condi {B : Type} [Fintype B] (q : V → B → ℝ) (h0 : ∀ v a, 0 ≤ q v a)
    (h1 : ∀ v, ∑ a, q v a = 1) {u v : V} (huv : u ≠ v) (Q : B → B → Prop) (δ : ℝ)
    (h : ∀ r, ∑ s, q v s * (if Q r s then 1 else 0) ≤ δ) :
    pr q (fun ω => Q (ω u) (ω v)) ≤ δ := by
  refine cond_le q h0 h1 u _ δ fun r => ?_
  have c0 := cnd0 q h0 u r
  have c1 := cnd1 q h1 u r
  refine le_trans (pr_mono (p := cnd q u r) c0 (F := fun ω => Q r (ω v)) fun ω _ hω => ?_) ?_
  · have := hω.2; rw [hω.1] at this; exact this
  · have := coord (cnd q u r) c1 v fun a => if Q r a then 1 else 0
    rw [cnd_ne _ _ _ huv.symm] at this
    exact this.trans_le (h r)

theorem bu_base {J₁ J₂ J₃ : Type} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (h0 : ∀ v g x, 0 ≤ π v g x) (h1 : ∀ v g, ∑ x, π v g x = 1) {m M : ℕ} {e : ℝ} (M0 : 0 < M)
    (mM : 2 * M ≤ m) (e0 : 0 ≤ e) (e1 : e ≤ 1) (hV : Fintype.card V ≤ 2 * m)
    (hΓ : Fintype.card Γ = M) (W : J₁ → Finset V) (R : J₁ → (Γ → A) → Prop) (v₂ u₂ : J₂ → V)
    (hj : ∀ j, u₂ j ≠ v₂ j) (S : J₂ → Γ → A → A → Prop) (v₃ : J₃ → V) (D : J₃ → Γ → A → Prop)
    (hc : ((Fintype.card J₁ + Fintype.card J₂ + Fintype.card J₃ : ℕ) : ℝ) *
      (2 * Real.exp (-(e ^ 2 * M / 4))) < 1) :
    ∃ φ : V → Γ → A, (∀ v g, π v g (φ v g) ≠ 0) ∧
      (∀ j, |(#{v ∈ W j | R j (φ v)} : ℝ) -
        ∑ v ∈ W j, ∑ r, buF π v r * (if R j r then 1 else 0)| ≤ e * m) ∧
      (∀ j, |(#{g | S j g (φ (u₂ j) g) (φ (v₂ j) g)} : ℝ) -
        ∑ g, ∑ y with S j g (φ (u₂ j) g) y, π (v₂ j) g y| ≤ e * M) ∧
      ∀ j, |(#{g | D j g (φ (v₃ j) g)} : ℝ) - ∑ g, ∑ y with D j g y, π (v₃ j) g y| ≤ e * M := by
  have M1 : (0 : ℝ) < M := by exact_mod_cast M0
  have m1 : (2 : ℝ) * M ≤ m := by exact_mod_cast mM
  have m0 : (0 : ℝ) < m := by linarith
  have ch : ∀ (q : Γ → A → ℝ) (_ : ∀ g x, 0 ≤ q g x) (_ : ∀ g, ∑ x, q g x = 1)
      (E : Γ → A → Prop), pr q (fun s => e * M ≤ |(#{g | E g (s g)} : ℝ) -
        ∑ g, ∑ y with E g y, q g y|) ≤ 2 * Real.exp (-(e ^ 2 * M / 4)) := fun q q0 q1 E => by
    have h2 := bu_chernoff_ind q q0 q1 univ (fun g x => if E g x then 1 else 0)
      (fun g x => by split_ifs <;> norm_num) (fun g x => by split_ifs <;> norm_num) M (e * M) M1
      (by
        refine (sum_le_sum fun g _ => (sum_le_sum fun x _ => mul_le_of_le_one_right (q0 g x)
          (by split_ifs <;> norm_num)).trans_eq (q1 g)).trans ?_
        rw [sum_const, card_univ, hΓ, nsmul_eq_mul, mul_one]) (by positivity) (by nlinarith)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul] at h2
    rwa [show (e * M) ^ 2 / (4 * M) = e ^ 2 * M / 4 by field_simp] at h2
  obtain ⟨φ, f1, f2⟩ := exists_good (buF π) (buF0 h0) (buF1 h1) (J := (J₁ ⊕ J₂) ⊕ J₃)
    (Sum.elim (Sum.elim
      (fun j ω => e * m ≤ |(#{v ∈ W j | R j (ω v)} : ℝ) -
        ∑ v ∈ W j, ∑ r, buF π v r * (if R j r then 1 else 0)|)
      (fun j ω => e * M ≤ |(#{g | S j g (ω (u₂ j) g) (ω (v₂ j) g)} : ℝ) -
        ∑ g, ∑ y with S j g (ω (u₂ j) g) y, π (v₂ j) g y|))
      (fun j ω => e * M ≤ |(#{g | D j g (ω (v₃ j) g)} : ℝ) -
        ∑ g, ∑ y with D j g y, π (v₃ j) g y|)) (2 * Real.exp (-(e ^ 2 * M / 4))) (by
    rintro ((j | j) | j)
    · have h2 := bu_chernoff_ind (buF π) (buF0 h0) (buF1 h1) (W j)
        (fun v r => if R j r then 1 else 0) (fun g x => by split_ifs <;> norm_num)
        (fun g x => by split_ifs <;> norm_num) (2 * m) (e * m) (by positivity) (by
          refine (sum_le_sum fun v _ => (sum_le_sum fun r _ => mul_le_of_le_one_right
            (buF0 h0 v r) (by split_ifs <;> norm_num)).trans_eq (buF1 h1 v)).trans ?_
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (card_le_univ _).trans hV) (by positivity) (by nlinarith)
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num))
      rw [show (e * (m : ℝ)) ^ 2 / (4 * (2 * m)) = e ^ 2 * (m / 2) / 4 by field_simp]
      gcongr; linarith
    · exact bu_condi (buF π) (buF0 h0) (buF1 h1) (hj j) (fun r s => e * M ≤
        |(#{g | S j g (r g) (s g)} : ℝ) - ∑ g, ∑ y with S j g (r g) y, π (v₂ j) g y|) _
        fun r => ch (π (v₂ j)) (h0 _) (h1 _) fun g => S j g (r g)
    · have h2 := coord (buF π) (buF1 h1) (v₃ j) fun s => if e * M ≤ |(#{g | D j g (s g)} : ℝ) -
        ∑ g, ∑ y with D j g y, π (v₃ j) g y| then 1 else 0
      exact h2.trans_le (ch (π (v₃ j)) (h0 _) (h1 _) (D j))) (by
    simpa using hc)
  refine ⟨φ, fun v g => ?_, fun j => (not_le.1 (f2 (.inl (.inl j)))).le,
    fun j => (not_le.1 (f2 (.inl (.inr j)))).le, fun j => (not_le.1 (f2 (.inr j))).le⟩
  have h2 := (prod_ne_zero_iff.1 f1.ne') v (mem_univ v)
  exact (prod_ne_zero_iff.1 h2) g (mem_univ g)

end

end

section

noncomputable def buS (K i x : ℕ) : ℝ :=
  if 5 ≤ x + i ∧ x + 4 ≤ K + i then 1 / ((K : ℝ) - 8 + 2 * i) else 0

noncomputable def buT (K : ℕ) (υ : ℝ) (x : ℕ) : ℝ :=
  if x = 1 ∨ x = K then υ else if 2 ≤ x ∧ x + 1 ≤ K then (1 - 2 * υ) / ((K : ℝ) - 2) else 0

theorem bu_ran {K : ℕ} (f : ℕ → ℝ) (E : ℕ → Prop) [DecidablePred E] :
    ∑ x : Fin (K + 1) with E x.1, f x = ∑ x ∈ range (K + 1) with E x, f x := by
  rw [sum_filter, sum_filter, Fin.sum_univ_eq_sum_range fun x => if E x then f x else 0]

theorem bu_ico {K l r : ℕ} (f : ℕ → ℝ) (E : ℕ → Prop) [DecidablePred E] (y : ℝ) (h1 : ∀ x, l ≤ x → x < r → f x = y)
    (h2 : ∀ x ≤ K, E x → ¬ (l ≤ x ∧ x < r) → f x = 0) (h3 : ∀ x, l ≤ x → x < r → E x)
    (h4 : r ≤ K + 1) : ∑ x : Fin (K + 1) with E x.1, f x = (r - l : ℕ) * y := by
  rw [bu_ran, ← sum_subset (s₁ := Ico l r)]
  · rw [sum_congr rfl fun x hx => h1 x (mem_Ico.1 hx).1 (mem_Ico.1 hx).2, sum_const, nsmul_eq_mul,
      Nat.card_Ico]
  · intro x hx
    have := mem_Ico.1 hx
    exact mem_filter.2 ⟨mem_range.2 (by omega), h3 x this.1 this.2⟩
  · intro x hx hx'
    have := mem_filter.1 hx
    exact h2 x (by have := mem_range.1 this.1; omega) this.2 fun h => hx' (mem_Ico.2 h)

theorem bu_uno {K y : ℕ} (hy : y ≤ K) (f : ℕ → ℝ) : ∑ x : Fin (K + 1) with x.1 = y, f x = f y := by
  rw [bu_ico (l := y) (r := y + 1) f (fun x => x = y) (f y) (fun x h1 h2 => by rw [show x = y by omega])
    (fun x _ h1 h2 => by omega) (fun x h1 h2 => by omega) (by omega)]
  simp

section
variable {K i : ℕ} {υ : ℝ}

theorem buS0 (hK : 100 ≤ K) (x : ℕ) : 0 ≤ buS K i x := by
  have : (100 : ℝ) ≤ K := by exact_mod_cast hK
  unfold buS; split_ifs
  · exact div_nonneg zero_le_one (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith)
  · exact le_rfl

theorem buS1 (hK : 100 ≤ K) (hi : 1 ≤ i) (hi3 : i ≤ 3) : ∑ x : Fin (K + 1), buS K i x = 1 := by
  have h : (100 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 := bu_ico (K := K) (l := 5 - i) (r := K + i - 3) (buS K i) (fun _ => True)
    (1 / ((K : ℝ) - 8 + 2 * i)) (fun x _ _ => ite_eq_left ⟨by omega, by omega⟩)
    (fun x _ _ h => ite_eq_right (by omega)) (fun _ _ _ => trivial) (by omega)
  rw [filter_true] at h1
  rw [h1, show K + i - 3 - (5 - i) = K + 2 * i - 8 by omega, Nat.cast_sub (by omega)]
  push_cast
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [mul_one_div, div_eq_one_iff_eq (by linarith)]; ring

theorem buS2 (hK : 100 ≤ K) (hE : Even K) (hi : 1 ≤ i) (hi3 : i ≤ 3) (b : Bool) :
    ∑ x : Fin (K + 1) with ¬ buAl K b x.1, buS K i x = 1 / 2 := by
  have h : (100 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨L, hL⟩ := hE
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h3 : (K : ℝ) = 2 * L := by rw [hL]; push_cast; ring
  have key : ((L + i - 4 : ℕ) : ℝ) * (1 / ((K : ℝ) - 8 + 2 * i)) = 1 / 2 := by
    rw [Nat.cast_sub (by omega), h3, mul_one_div, div_eq_div_iff (by linarith) (by norm_num)]
    push_cast; ring
  cases b
  · have h1 := bu_ico (K := K) (l := 5 - i) (r := L + 1) (buS K i) (fun x => ¬ buAl K false x)
      (1 / ((K : ℝ) - 8 + 2 * i)) (fun x _ _ => ite_eq_left ⟨by omega, by omega⟩)
      (fun x _ h h' => ite_eq_right (by simp [buAl] at h; omega))
      (fun x _ _ => by simp [buAl]; omega) (by omega)
    rw [h1, show L + 1 - (5 - i) = L + i - 4 by omega, key]
  · have h1 := bu_ico (K := K) (l := L + 1) (r := K + i - 3) (buS K i) (fun x => ¬ buAl K true x)
      (1 / ((K : ℝ) - 8 + 2 * i)) (fun x _ _ => ite_eq_left ⟨by omega, by omega⟩)
      (fun x _ h h' => ite_eq_right (by simp [buAl] at h; omega))
      (fun x _ _ => by simp [buAl]; omega) (by omega)
    rw [h1, show K + i - 3 - (L + 1) = L + i - 4 by omega, key]

theorem buS3 {η : ℝ} (hK : 100 ≤ K) (hη : 7 ≤ η * K) (hi : 1 ≤ i) (hi3 : i ≤ 3) (x : ℕ) :
    buS K i x ≤ (1 + η) / K ∧ (5 ≤ x + i → x + 4 ≤ K + i → 1 / (K : ℝ) ≤ buS K i x) := by
  have h : (100 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) ≤ 3 := by exact_mod_cast hi3
  have h3 : 0 ≤ η := by by_contra! h3; nlinarith
  constructor
  · unfold buS; split_ifs
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · positivity
  · intro h4 h5
    rw [buS, ite_eq_left ⟨h4, h5⟩]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem buT0 (hK : 100 ≤ K) (h0 : 0 ≤ υ) (h1 : υ ≤ 1 / 2) (x : ℕ) : 0 ≤ buT K υ x := by
  have : (100 : ℝ) ≤ K := by exact_mod_cast hK
  unfold buT; split_ifs
  · exact h0
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem bu_dos (hK : 100 ≤ K) (E : ℕ → Prop) [DecidablePred E] (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ x : Fin (K + 1) with E x.1, f x = (if E 1 then f 1 else 0) + (if E K then f K else 0) +
      ∑ x : Fin (K + 1) with E x.1 ∧ 2 ≤ x.1 ∧ x.1 + 1 ≤ K, f x := by
  have h1 : ∀ y ≤ K, ∑ x : Fin (K + 1) with x.1 = y, (if E x.1 then f x else 0) =
      if E y then f y else 0 := fun y hy => bu_uno hy fun x => if E x then f x else 0
  rw [← h1 1 (by omega), ← h1 K le_rfl]
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx := x.2
  by_cases h2 : E x.1
  · by_cases h3 : x.1 = 0
    · rw [h3, h0]; simp
    · by_cases h4 : x.1 = 1
      · simp only [h2, h4]; simp; omega
      · by_cases h5 : x.1 = K
        · simp only [h2, h5]; simp; omega
        · have h6 : 2 ≤ x.1 ∧ x.1 + 1 ≤ K := by omega
          simp [h2, h4, h5, h6]
  · simp [h2]

theorem buTi (hK : 100 ≤ K) : ∑ x : Fin (K + 1) with 2 ≤ x.1 ∧ x.1 + 1 ≤ K, buT K υ x =
    1 - 2 * υ := by
  have h : (100 : ℝ) ≤ K := by exact_mod_cast hK
  rw [bu_ico (l := 2) (r := K) (buT K υ) (fun x => 2 ≤ x ∧ x + 1 ≤ K) ((1 - 2 * υ) / ((K : ℝ) - 2))
    (fun x h1 h2 => by rw [buT, ite_eq_right (by omega), ite_eq_left (by omega)])
    (fun x _ h1 h2 => by omega) (fun x h1 h2 => by omega) (by omega), Nat.cast_sub (by omega)]
  push_cast
  exact mul_div_cancel₀ _ (by linarith)

theorem buT1 (hK : 100 ≤ K) : ∑ x : Fin (K + 1), buT K υ x = 1 := by
  have h := bu_dos hK (fun _ => True) (buT K υ) (by simp [buT]; omega)
  simp only [filter_true, true_and, ite_true] at h
  rw [h, buTi hK]
  simp [buT]; ring

theorem buT3 {η : ℝ} (hK : 100 ≤ K) (h0 : 0 ≤ υ) (h1 : 2 * υ ≤ η) (hη : 7 ≤ η * K) (η1 : η ≤ 1) (x : ℕ)
    (h2 : 2 ≤ x) (h3 : x + 1 ≤ K) : buT K υ x ≤ (1 + η) / K ∧ (1 - η) / K ≤ buT K υ x := by
  have h : (100 : ℝ) ≤ K := by exact_mod_cast hK
  rw [buT, ite_eq_right (by omega), ite_eq_left ⟨h2, h3⟩]
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem buT4 {η : ℝ} (hK : 100 ≤ K) (h0 : 0 ≤ υ) (h1 : 2 * υ ≤ η) (hη : 7 ≤ η * K) (η1 : η ≤ 1) :
    ∑ x : Fin (K + 1) with buEs K x.1, buT K υ x ≤ 2 * υ + 2 * ((1 + η) / K) := by
  rw [bu_dos hK (buEs K) (buT K υ) (by simp [buT]; omega)]
  have h2 : (univ.filter fun x : Fin (K + 1) => buEs K x.1 ∧ 2 ≤ x.1 ∧ x.1 + 1 ≤ K) =
      (univ.filter fun x : Fin (K + 1) => x.1 = 2) ∪
        univ.filter fun x : Fin (K + 1) => x.1 = K - 1 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]; unfold buEs; omega
  rw [h2, sum_union (disjoint_filter.2 fun x _ h h' => by omega),
    bu_uno (y := 2) (by omega) (buT K υ), bu_uno (y := K - 1) (by omega) (buT K υ),
    ite_eq_left (show buEs K 1 from Or.inl rfl), ite_eq_left (show buEs K K by unfold buEs; omega)]
  have h3 := (buT3 hK h0 h1 hη η1 2 le_rfl (by omega)).1
  have h4 := (buT3 hK h0 h1 hη η1 (K - 1) (by omega) (by omega)).1
  have h5 : buT K υ 1 = υ := by simp [buT]
  have h6 : buT K υ K = υ := by simp [buT]
  rw [h5, h6]; linarith

end

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ]

noncomputable def buQ (K : ℕ) (f : ℕ → ℝ) (E : ℕ → Prop) : ℝ :=
  ∑ x : Fin (K + 1) with E x.1, f x

noncomputable def buW (H : SimpleGraph V) (c a : V → ℕ) (u : Option V) (i n : ℕ) : Finset V :=
  {v | (∀ w ∈ u, H.Adj w v) ∧ c v = i ∧ n ≤ a v}

def buE (K : ℕ) : Fin (K + 1) ⊕ Bool ⊕ Bool → ℕ → Prop
  | .inl y, x => x = y
  | .inr (.inl b), x => ¬ buAl K b x
  | .inr (.inr true), x => buEs K x
  | .inr (.inr false), _ => True

def buD (K i : ℕ) : Option Bool → ℕ → Prop
  | some b, x => ¬ buIn K i b x
  | none, x => buEs K x

theorem bu_cuenta {n : ℕ} (hm : 100 ≤ m) (hM : M ≤ m) (hK : K + 1 ≤ m) (hn : n ≤ 2 * m) :
    (n + 1) * (5 * 4) * (M * M) * ((K + 1 + (2 + 2)) * (K + 1 + (2 + 2))) + n * n * (2 * 2) + n * 3 ≤
      262 * m ^ 5 := by
  have h1 : n + 1 ≤ 3 * m := by omega
  have h2 : K + 1 + (2 + 2) ≤ 2 * m := by omega
  have h3 : (n + 1) * (5 * 4) * (M * M) * ((K + 1 + (2 + 2)) * (K + 1 + (2 + 2))) ≤
      3 * m * (5 * 4) * (m * m) * (2 * m * (2 * m)) := by gcongr
  have h4 : n * n * (2 * 2) ≤ 2 * m * (2 * m) * (2 * 2) := by gcongr
  have h5 : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : m ^ 1 ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc _ ≤ 3 * m * (5 * 4) * (m * m) * (2 * m * (2 * m)) + 2 * m * (2 * m) * (2 * 2) +
        2 * m * 3 := by gcongr
    _ = 240 * m ^ 5 + 16 * m ^ 2 + 6 * m ^ 1 := by ring
    _ ≤ _ := by linarith

theorem bu_azar (C : BuCte m P M K θ ϱ ε υ γ e β lam) (H : SimpleGraph V) (c a : V → ℕ)
    (nV : Fintype.card V ≤ 2 * m) (nΓ : Fintype.card Γ = M) (π : V → Γ → ℕ → ℝ)
    (h0 : ∀ v g x, 0 ≤ π v g x) (h1 : ∀ v g, ∑ x : Fin (K + 1), π v g x = 1) :
    ∃ φ : V → Γ → ℕ, (∀ v g, φ v g ≤ K ∧ π v g (φ v g) ≠ 0) ∧
      (∀ u i n g g' E E', i ≤ 4 → n ≤ 3 → g ≠ g' →
        |(#{v ∈ buW H c a u i n | buE K E (φ v g) ∧ buE K E' (φ v g')} : ℝ) -
          ∑ v ∈ buW H c a u i n, buQ K (π v g) (buE K E) * buQ K (π v g') (buE K E')| ≤ e * m) ∧
      (∀ s v b (o : Bool), s ≠ v →
        |(#{g | (buIn K (c s) b (φ s g) ↔ o = true) ∧ buSt b (φ s g) (φ v g)} : ℝ) -
          ∑ g, buQ K (π v g) (fun y => (buIn K (c s) b (φ s g) ↔ o = true) ∧
            buSt b (φ s g) y)| ≤ e * M) ∧
      ∀ v D, |(#{g | buD K (c v) D (φ v g)} : ℝ) - ∑ g, buQ K (π v g) (buD K (c v) D)| ≤
        e * M := by
  have M100 := C.M0
  have m1 : 100 ≤ m := M100.trans C.Mm
  have mM : 2 * M ≤ m := by
    have h2 := C.mM
    have h3 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h4 : ε ≤ 1 := by have := C.εβ 1; have := C.β1 1; linarith [C.ε0]
    have h5 : ε * m ≤ 1 * m := mul_le_mul_of_nonneg_right h4 h3.le
    have h6 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    exact_mod_cast (by linarith : (2 : ℝ) * M ≤ m)
  have e1 : e ≤ 1 := by
    have h2 := C.ee 1
    have h3 : (1 : ℝ) ≤ K := by exact_mod_cast (by have := C.K0; omega : 1 ≤ K)
    have h4 : ε * β 1 * υ ≤ 1 := by
      have a1 : ε ≤ 1 := by have := C.εβ 1; have := C.β1 1; linarith [C.ε0]
      have a2 : υ ≤ 1 := by linarith [C.υε, C.υ0]
      have a3 : 0 ≤ β 1 := by linarith [C.εβ 1, C.ε0]
      exact (mul_le_of_le_one_right (mul_nonneg C.ε0.le a3) a2).trans
        ((mul_le_of_le_one_right C.ε0.le (C.β1 1)).trans a1)
    have h5 : 1 * e ≤ 100 * (K : ℝ) ^ 2 * e := by
      refine mul_le_mul_of_nonneg_right ?_ C.e0.le
      nlinarith
    linarith
  have hc : ((Fintype.card ((Option V × Fin 5 × Fin 4) × (Γ × Γ) ×
      (Fin (K + 1) ⊕ Bool ⊕ Bool) × (Fin (K + 1) ⊕ Bool ⊕ Bool)) +
      Fintype.card ({q : V × V // q.1 ≠ q.2} × Bool × Bool) +
      Fintype.card (V × Option Bool) : ℕ) : ℝ) * (2 * Real.exp (-(e ^ 2 * M / 4))) < 1 := by
    have h2 : Fintype.card {q : V × V // q.1 ≠ q.2} ≤ Fintype.card V * Fintype.card V :=
      (Fintype.card_subtype_le _).trans (Fintype.card_prod _ _).le
    have h3 : Fintype.card ((Option V × Fin 5 × Fin 4) × (Γ × Γ) ×
        (Fin (K + 1) ⊕ Bool ⊕ Bool) × (Fin (K + 1) ⊕ Bool ⊕ Bool)) +
        Fintype.card ({q : V × V // q.1 ≠ q.2} × Bool × Bool) + Fintype.card (V × Option Bool) ≤
        262 * m ^ 5 := by
      refine le_trans ?_ (bu_cuenta (n := Fintype.card V) m1 C.Mm C.Km nV)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
        Fintype.card_bool, nΓ]
      have h4 := Nat.mul_le_mul_right (2 * 2) h2
      have h5 : (Fintype.card V + 1) * (5 * 4) * (M * M * ((K + 1 + (2 + 2)) *
        (K + 1 + (2 + 2)))) = (Fintype.card V + 1) * (5 * 4) * (M * M) *
          ((K + 1 + (2 + 2)) * (K + 1 + (2 + 2))) := by ring
      omega
    have h4 := C.pe
    have h5 := Real.exp_pos (-(e ^ 2 * M / 4))
    have h6 : ((Fintype.card ((Option V × Fin 5 × Fin 4) × (Γ × Γ) ×
        (Fin (K + 1) ⊕ Bool ⊕ Bool) × (Fin (K + 1) ⊕ Bool ⊕ Bool)) +
        Fintype.card ({q : V × V // q.1 ≠ q.2} × Bool × Bool) +
        Fintype.card (V × Option Bool) : ℕ) : ℝ) ≤ 262 * m ^ 5 := by exact_mod_cast h3
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_lt ?_
    linarith
  obtain ⟨φ, f1, f2, f3, f4⟩ := bu_base (π := fun v g (x : Fin (K + 1)) => π v g x)
    (fun v g x => h0 v g x) h1 (show 0 < M by omega) mM C.e0.le e1 nV nΓ
    (fun j : (Option V × Fin 5 × Fin 4) × (Γ × Γ) × (Fin (K + 1) ⊕ Bool ⊕ Bool) ×
      (Fin (K + 1) ⊕ Bool ⊕ Bool) => buW H c a j.1.1 j.1.2.1 j.1.2.2)
    (fun j r => buE K j.2.2.1 (r j.2.1.1).1 ∧ buE K j.2.2.2 (r j.2.1.2).1)
    (fun j : {q : V × V // q.1 ≠ q.2} × Bool × Bool => j.1.1.2) (fun j => j.1.1.1)
    (fun j => j.1.2)
    (fun j _ x y => (buIn K (c j.1.1.1) j.2.1 x.1 ↔ j.2.2 = true) ∧ buSt j.2.1 x.1 y.1)
    (fun j : V × Option Bool => j.1) (fun j _ x => buD K (c j.1) j.2 x.1) hc
  refine ⟨fun v g => (φ v g).1, fun v g => ⟨Nat.lt_succ_iff.1 (φ v g).2, f1 v g⟩,
    fun u i n g g' E E' hi hn hg => ?_, fun s v b o hs => ?_, fun v D => ?_⟩
  · have hi' : i < 5 := by omega
    have hn' : n < 4 := by omega
    have h2 := f2 ((u, ⟨i, hi'⟩, ⟨n, hn'⟩), (g, g'), E, E')
    have h3 : ∀ v, _ := fun v => bu_marg (π := fun v g (x : Fin (K + 1)) => π v g x) h1 v hg
      (fun x : Fin (K + 1) => buE K E x.1) fun x : Fin (K + 1) => buE K E' x.1
    have h4 : ∑ v ∈ buW H c a u i n, buQ K (π v g) (buE K E) * buQ K (π v g') (buE K E') =
        ∑ v ∈ buW H c a u i n, ∑ r, buF (fun v g (x : Fin (K + 1)) => π v g x) v r *
          (if buE K E (r g).1 ∧ buE K E' (r g').1 then 1 else 0) :=
      sum_congr rfl fun v _ => (h3 v).symm
    rw [h4]
    convert h2
  · have h2 := f3 (⟨(s, v), hs⟩, b, o)
    unfold buQ
    convert h2
  · exact f4 (v, D)

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {Z : Γ → Finset V} {π : V → Γ → ℕ → ℝ}

noncomputable def buP (K : ℕ) (υ : ℝ) (j y : ℕ) : ℝ := if j = 4 then buT K υ y else buS K j y

noncomputable def buR (K : ℕ) (υ : ℝ) (c : V → ℕ) (Z : Γ → Finset V) (v : V) (g : Γ) (y : ℕ) :
    ℝ := if v ∈ Z g then (if y = 0 then 1 else 0) else buP K υ (c v) y

theorem BuCte.n (C : BuCte m P M K θ ϱ ε υ γ e β lam) : 0 < ε / 14 ∧ 2 * υ ≤ ε / 14 ∧
    7 ≤ ε / 14 * K ∧ ε / 14 ≤ 1 ∧ ε ≤ 1 / 1000 ∧ (0 : ℝ) < K ∧ 1 / (K : ℝ) ≤ ε / 100 := by
  have h1 := C.ε0
  have h2 : ε ≤ 1 / 1000 := by linarith [C.εβ 1, C.β1 1]
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by have := C.K0; omega : 0 < K)
  have h3 : 100 ≤ ε * K := (C.Kb 1).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h1.le (C.β1 1)) K0.le)
  refine ⟨by linarith, by linarith [C.υε], by linarith, by linarith, h2, K0, ?_⟩
  rw [div_le_iff₀ K0]; linarith

theorem BuCte.lk (C : BuCte m P M K θ ϱ ε υ γ e β lam) (i : ℕ) : 100 * K * e ≤ ε * lam i ∧
    100 * K ^ 2 * e ≤ ε * β i ∧ lam i ≤ ε / 100 := by
  obtain ⟨-, -, -, -, h1, K0, h2⟩ := C.n
  have K1 : (100 : ℝ) ≤ K := by exact_mod_cast C.K0
  have b0 : 0 < β i := by linarith [C.εβ i, C.ε0]
  have b1 := C.β1 i
  have u1 : υ ≤ 1 := by linarith [C.υε]
  have h3 := C.ee i
  have h4 : ε * β i * υ ≤ ε * β i := mul_le_of_le_one_right (mul_pos C.ε0 b0).le u1
  have h5 : ε * β i * υ ≤ ε * υ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right C.ε0.le b1) C.υ0.le
  refine ⟨?_, h3.trans h4, ?_⟩
  · by_cases hi : i = 3
    · rw [hi, C.l3]
      have h6 : 100 * (K : ℝ) * e ≤ 100 * K ^ 2 * e := by
        refine mul_le_mul_of_nonneg_right ?_ C.e0.le
        rw [sq]; nlinarith
      linarith
    · rw [C.l12 i hi, mul_one_div, le_div_iff₀ K0]
      have h6 : ε * υ ≤ ε := mul_le_of_le_one_right C.ε0.le u1
      have h7 : 100 * (K : ℝ) * e * K = 100 * K ^ 2 * e := by ring
      linarith
  · by_cases hi : i = 3
    · rw [hi, C.l3]; linarith [C.υε]
    · rw [C.l12 i hi]; exact h2

theorem buP0 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (j y : ℕ) : 0 ≤ buP K υ j y := by
  obtain ⟨h1, h2, h3, h4, -⟩ := C.n
  unfold buP; split_ifs
  · exact buT0 C.K0 C.υ0.le (by linarith) y
  · exact buS0 C.K0 y

theorem bu_p1 (C : BuCte m P M K θ ϱ ε υ γ e β lam) {i j y : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ 4) (hi3 : i ≤ 3) (h1 : 5 ≤ y + i) (h2 : y + 4 ≤ K + i) :
    (1 - ε / 14) / K ≤ buP K υ j y ∧ buP K υ j y ≤ (1 + ε / 14) / K := by
  obtain ⟨n1, n2, n3, n4, -, K0, -⟩ := C.n
  unfold buP; split_ifs with h
  · have := buT3 C.K0 C.υ0.le n2 n3 n4 y (by omega) (by omega)
    exact ⟨this.2, this.1⟩
  · have := buS3 C.K0 n3 (by omega : 1 ≤ j) (by omega) y
    refine ⟨le_trans ?_ (this.2 (by omega) (by omega)), this.1⟩
    exact div_le_div_of_nonneg_right (by linarith) K0.le

theorem bu_p2 (C : BuCte m P M K θ ϱ ε υ γ e β lam) {i j y : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 4) (h : y + i = 4 ∨ y + 3 = K + i) :
    (1 - ε / 14) * lam i ≤ buP K υ j y ∧ buP K υ j y ≤ (1 + ε / 14) * lam i := by
  have k0 := C.K0
  by_cases hi3 : i = 3
  · have h1 : buP K υ j y = υ := by
      rw [buP, ite_eq_left (by omega), buT, ite_eq_left (by omega)]
    have h2 : 0 ≤ ε / 14 * υ := mul_nonneg C.n.1.le C.υ0.le
    rw [h1, hi3, C.l3]
    constructor <;> linarith
  · rw [C.l12 i hi3, mul_one_div, mul_one_div]
    exact bu_p1 C (i := i + 1) (by omega) (by omega) hj (by omega) (by omega) (by omega)

theorem buR0 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (v : V) (g : Γ) (y : ℕ) :
    0 ≤ buR K υ c Z v g y := by
  unfold buR; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact buP0 C _ _

theorem buR1 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (hc : ∀ v, 1 ≤ c v ∧ c v ≤ 4) (v : V) (g : Γ) :
    ∑ x : Fin (K + 1), buR K υ c Z v g x = 1 := by
  unfold buR; split_ifs
  · have := bu_uno (Nat.zero_le K) fun x => if x = 0 then (1 : ℝ) else 0
    simp only [ite_true] at this
    refine Eq.trans ?_ this
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> rfl
  · unfold buP; split_ifs
    · exact buT1 C.K0
    · exact buS1 C.K0 (hc v).1 (by have := (hc v).2; omega)

structure BuAz (K m M : ℕ) (e : ℝ) (H : SimpleGraph V) (c a : V → ℕ) (π : V → Γ → ℕ → ℝ)
    (φ : V → Γ → ℕ) : Prop where
  ps : ∀ v g, φ v g ≤ K ∧ π v g (φ v g) ≠ 0
  fa : ∀ u i n g g' E E', i ≤ 4 → n ≤ 3 → g ≠ g' →
    |(#{v ∈ buW H c a u i n | buE K E (φ v g) ∧ buE K E' (φ v g')} : ℝ) -
      ∑ v ∈ buW H c a u i n, buQ K (π v g) (buE K E) * buQ K (π v g') (buE K E')| ≤ e * m
  fb : ∀ s v b (o : Bool), s ≠ v →
    |(#{g | (buIn K (c s) b (φ s g) ↔ o = true) ∧ buSt b (φ s g) (φ v g)} : ℝ) -
      ∑ g, buQ K (π v g) (fun y => (buIn K (c s) b (φ s g) ↔ o = true) ∧
        buSt b (φ s g) y)| ≤ e * M
  fd : ∀ v D, |(#{g | buD K (c v) D (φ v g)} : ℝ) - ∑ g, buQ K (π v g) (buD K (c v) D)| ≤ e * M

theorem buQ1 {y : ℕ} (hy : y ≤ K) (f : ℕ → ℝ) (E : ℕ → Prop) (hE : ∀ x, E x ↔ x = y) :
    buQ K f E = f y := by
  rw [← bu_uno hy f, buQ]
  exact sum_congr (by ext x; simp [hE]) fun _ _ => rfl

theorem buQ0 (f : ℕ → ℝ) (E : ℕ → Prop) (hE : ∀ x ≤ K, E x → f x = 0) : buQ K f E = 0 :=
  sum_eq_zero fun x hx => hE x (Nat.lt_succ_iff.1 x.2) (mem_filter.1 hx).2

theorem BuAz.f1 (A : BuAz K m M e H c a π φ) (hM : 100 ≤ M) (nΓ : Fintype.card Γ = M)
    (h1 : ∀ v g, ∑ x : Fin (K + 1), π v g x = 1) (u : Option V) {i n : ℕ} (hi : i ≤ 4)
    (hn : n ≤ 3) (g : Γ) (E : Fin (K + 1) ⊕ Bool ⊕ Bool) :
    |(#{v ∈ buW H c a u i n | buE K E (φ v g)} : ℝ) -
      ∑ v ∈ buW H c a u i n, buQ K (π v g) (buE K E)| ≤ e * m := by
  obtain ⟨g', hg⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Γ) g
  have h := A.fa u i n g g' E (.inr (.inr false)) hi hn hg.symm
  have h2 : ∀ v, buQ K (π v g') (buE K (.inr (.inr false))) = 1 := fun v => by
    rw [← h1 v g', buQ]
    exact sum_congr (filter_true_of_mem fun x _ => trivial) fun _ _ => rfl
  simp only [h2, mul_one] at h
  convert h using 6
  exact (and_iff_left trivial).symm

theorem BuAz.fy (A : BuAz K m M e H c a π φ) (hM : 100 ≤ M) (nΓ : Fintype.card Γ = M)
    (h1 : ∀ v g, ∑ x : Fin (K + 1), π v g x = 1) (u : Option V) {i n y : ℕ} (hi : i ≤ 4)
    (hn : n ≤ 3) (g : Γ) (hy : y ≤ K) :
    |(#{v ∈ buW H c a u i n | φ v g = y} : ℝ) - ∑ v ∈ buW H c a u i n, π v g y| ≤ e * m := by
  have h := A.f1 hM nΓ h1 u hi hn g (.inl ⟨y, by omega⟩)
  have h2 : ∀ v, buQ K (π v g) (buE K (.inl ⟨y, by omega⟩)) = π v g y := fun v =>
    buQ1 hy (π v g) _ fun x => Iff.rfl
  simp only [h2] at h
  have h4 : #{v ∈ buW H c a u i n | φ v g = y} =
      #{v ∈ buW H c a u i n | buE K (.inl ⟨y, by omega⟩) (φ v g)} := by
    congr 1; ext v; rw [mem_filter, mem_filter]; exact Iff.rfl
  rw [h4]; exact h

theorem BuAz.fyy (A : BuAz K m M e H c a π φ) (u : Option V) {i n y y' : ℕ} (hi : i ≤ 4)
    (hn : n ≤ 3) {g g' : Γ} (hg : g ≠ g') (hy : y ≤ K) (hy' : y' ≤ K) :
    |(#{v ∈ buW H c a u i n | φ v g = y ∧ φ v g' = y'} : ℝ) -
      ∑ v ∈ buW H c a u i n, π v g y * π v g' y'| ≤ e * m := by
  have h := A.fa u i n g g' (.inl ⟨y, by omega⟩) (.inl ⟨y', by omega⟩) hi hn hg
  have h2 : ∀ v, buQ K (π v g) (buE K (.inl ⟨y, by omega⟩)) = π v g y := fun v =>
    buQ1 hy (π v g) _ fun x => Iff.rfl
  have h3 : ∀ v, buQ K (π v g') (buE K (.inl ⟨y', by omega⟩)) = π v g' y' := fun v =>
    buQ1 hy' (π v g') _ fun x => Iff.rfl
  simp only [h2, h3] at h
  have h4 : #{v ∈ buW H c a u i n | φ v g = y ∧ φ v g' = y'} =
      #{v ∈ buW H c a u i n | buE K (.inl ⟨y, by omega⟩) (φ v g) ∧
        buE K (.inl ⟨y', by omega⟩) (φ v g')} := by
    congr 1; ext v; rw [mem_filter, mem_filter]; exact Iff.rfl
  rw [h4]; exact h

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {Z : Γ → Finset V}

structure BuDat (m P M : ℕ) (ϱ γ e : ℝ) (β : ℕ → ℝ) (H : SimpleGraph V) (c a : V → ℕ)
    (Z : Γ → Finset V) : Prop where
  nV : Fintype.card V ≤ 2 * m
  nΓ : Fintype.card Γ = M
  cl : ∀ v, 1 ≤ c v ∧ c v ≤ 4
  ZT : ∀ g, ∀ v ∈ Z g, c v = 4
  Zg : ∀ s, c s ≤ 3 → ∀ g, |(#{t ∈ buW H c a (some s) 4 0 | t ∈ Z g} : ℝ) -
    (1 - γ) * #(buW H c a (some s) 4 0)| ≤ e * m
  Zn : ∀ t, c t = 4 → (#{g | t ∈ Z g} : ℝ) = (1 - γ) * M
  dg : ∀ s, c s ≤ 3 → β (c s) * m ≤ (#{u | H.Adj s u ∧ c s < c u} : ℝ)
  sz : ∀ i, i ≤ 2 → (#{v | c v = i} : ℝ) ≤ ϱ * β i * m
  a3 : ∀ v, a v ≤ 3
  su : ∑ v, a v = 2 * P
  Tn : β 3 * m ≤ (#{t | c t = 4} : ℝ)

def buY (b : Bool) (x : ℕ) : ℕ := if b then x + 1 else x - 1

noncomputable def buU (γ : ℝ) (j : ℕ) : ℝ := if j = 4 then γ else 1

theorem bu_sty {b : Bool} {x y : ℕ} (hx : 1 ≤ x) : buSt b x y ↔ y = buY b x := by
  cases b <;> simp [buSt, buY]; omega

theorem bu_yin {i x : ℕ} {b : Bool} (hK : 100 ≤ K) (hi3 : i ≤ 3) (h1 : 5 ≤ x + i)
    (h2 : x + 4 ≤ K + i) : (buIn K i b x → 5 ≤ buY b x + i ∧ buY b x + 4 ≤ K + i) ∧
      (¬ buIn K i b x → buY b x + i = 4 ∨ buY b x + 3 = K + i) := by
  cases b <;> simp [buIn, buY] <;> omega

theorem bu_sepb (Q : Γ → Bool → Prop) [DecidablePred fun σ : Γ × Bool => Q σ.1 σ.2]
    [∀ b, DecidablePred fun g => Q g b] :
    #{σ : Γ × Bool | Q σ.1 σ.2} = #{g | Q g true} + #{g | Q g false} := by
  simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]

theorem buMv_U (v : V) : buMv M γ c v = buU γ (c v) * M := by
  unfold buMv buU; split_ifs <;> ring

theorem buU1 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (j : ℕ) : 3 / 4 ≤ buU γ j ∧ buU γ j ≤ 1 := by
  unfold buU; split_ifs
  · exact ⟨C.γ0, C.γ1⟩
  · constructor <;> norm_num

theorem buQs {y : ℕ} (hy : y ≤ K) (f : ℕ → ℝ) (E : ℕ → Prop) (h : E y)
    (h0 : ∀ x ≤ K, E x → x ≠ y → f x = 0) : buQ K f E = f y := by
  unfold buQ
  rw [sum_eq_single (⟨y, by omega⟩ : Fin (K + 1))]
  · intro x hx hx'
    exact h0 x (Nat.lt_succ_iff.1 x.2) (mem_filter.1 hx).2 fun h => hx' (Fin.ext h)
  · intro h'
    exact absurd (mem_filter.2 ⟨mem_univ (⟨y, by omega⟩ : Fin (K + 1)), h⟩) h'

theorem bu_rg (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (v : V) (g : Γ) (hv : c v ≤ 3) :
    5 ≤ φ v g + c v ∧ φ v g + 4 ≤ K + c v := by
  have h := (A.ps v g).2
  have h1 : v ∉ Z g := fun h => by have := D.ZT g v h; omega
  rw [buR, ite_eq_right h1, buP, ite_eq_right (by omega), buS] at h
  by_contra h2
  exact h (ite_eq_right h2)

theorem bu_cero (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (v : V) (g : Γ) : φ v g = 0 ↔ v ∈ Z g := by
  have h := (A.ps v g).2
  have k0 := C.K0
  constructor
  · intro h1
    by_contra h2
    rw [buR, ite_eq_right h2, h1, buP] at h
    apply h
    split_ifs with h3
    · rw [buT, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [buS, ite_eq_right (by have := D.cl v; omega)]
  · intro h1
    by_contra h2
    rw [buR, ite_eq_left h1] at h
    exact h (ite_eq_right h2)

theorem bu_nin (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) (b : Bool) :
    (#{g | ¬ buIn K (c s) b (φ s g)} : ℝ) ≤ (1 + ε / 10) * (M / K) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have k0 := C.K0
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h1 := (abs_le.1 (A.fd s (some b))).2
  have hc := (D.cl s).1
  have h2 : ∀ g, buQ K (buR K υ c Z s g) (buD K (c s) (some b)) ≤ (1 + ε / 14) / K := fun g => by
    have h3 : s ∉ Z g := fun h => by have := D.ZT g s h; omega
    have h4 : ∀ x, buR K υ c Z s g x = buS K (c s) x := fun x => by
      rw [buR, ite_eq_right h3, buP, ite_eq_right (by omega)]
    obtain ⟨y, h5, h6, h7⟩ : ∃ y ≤ K, buD K (c s) (some b) y ∧
        ∀ x ≤ K, buD K (c s) (some b) x → x ≠ y → buS K (c s) x = 0 := by
      cases b
      · refine ⟨5 - c s, by omega, by simp [buD, buIn]; omega, fun x _ h8 h9 => ?_⟩
        rw [buS, ite_eq_right]; simp [buD, buIn] at h8; omega
      · refine ⟨K + c s - 4, by omega, by simp [buD, buIn]; omega, fun x _ h8 h9 => ?_⟩
        rw [buS, ite_eq_right]; simp [buD, buIn] at h8; omega
    rw [buQs h5 _ _ h6 fun x hx hx' hx'' => (h4 x).trans (h7 x hx hx' hx''), h4]
    exact (buS3 C.K0 n3 hc hs y).1
  have h3 := sum_le_sum fun g (_ : g ∈ (univ : Finset Γ)) => h2 g
  rw [sum_const, card_univ, D.nΓ, nsmul_eq_mul] at h3
  have h4 : (#{g | ¬ buIn K (c s) b (φ s g)} : ℝ) ≤ M * ((1 + ε / 14) / K) + e * M := by
    have h5 : (#{g | ¬ buIn K (c s) b (φ s g)} : ℝ) = #{g | buD K (c s) (some b) (φ s g)} := by
      congr 2; ext g; rw [mem_filter, mem_filter]; exact Iff.rfl
    rw [h5]; linarith
  have h5 : e ≤ ε / 100 * (1 / K) := by
    rw [mul_one_div, le_div_iff₀ K0]
    have := (C.lk 3).1
    have h6 : ε * lam 3 ≤ ε := mul_le_of_le_one_right C.ε0.le (C.l1 3)
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 M0
  have h7 : (0 : ℝ) ≤ M / K := by positivity
  have h8 : 0 ≤ ε * (M / K) := mul_nonneg C.ε0.le h7
  have h9 : (M : ℝ) * ((1 + ε / 14) / K) = (1 + ε / 14) * (M / K) := by ring
  have h10 : ε / 100 * (1 / K) * M = ε / 100 * (M / K) := by ring
  rw [h9] at h4; rw [h10] at h6
  linarith

theorem bu_noZ (D : BuDat m P M ϱ γ e β H c a Z) (v : V) :
    (#{g | v ∉ Z g} : ℝ) = buU γ (c v) * M := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset Γ)) (p := fun g => v ∈ Z g)
  rw [card_univ, D.nΓ] at h
  have h : (#{g | v ∈ Z g} : ℝ) + #{g | v ∉ Z g} = M := by exact_mod_cast h
  unfold buU; split_ifs with h1
  · rw [D.Zn v h1] at h; linarith
  · have h2 : #{g | v ∈ Z g} = 0 := card_eq_zero.2 (filter_false_of_mem fun g _ h => h1 (D.ZT g v h))
    rw [h2] at h; push_cast at h; linarith

theorem bu_avn {X S n q t u e' k : ℝ} (h1 : |X - S| ≤ e') (h2 : n * ((1 - ε / 14) * k) ≤ S)
    (h3 : S ≤ n * ((1 + ε / 14) * k)) (h4 : n * k ≤ u * t) (h5 : u * t ≤ n * k + q * k)
    (h6 : q ≤ (1 + ε / 10) * t) (h7 : e' ≤ ε / 100 * t) (h8 : k ≤ ε / 100) (hu : u ≤ 1)
    (ht : 0 ≤ t) (k0 : 0 ≤ k) (ε0 : 0 < ε) (ε1 : ε ≤ 1) : |X - u * t| ≤ ε / 8 * t := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have b1 : q * k ≤ (1 + ε / 10) * t * (ε / 100) :=
    mul_le_mul h6 h8 k0 (mul_nonneg (by linarith) ht)
  have b2 : u * t ≤ t := mul_le_of_le_one_left ht hu
  have b3 : 0 ≤ ε * t := mul_nonneg ε0.le ht
  have b4 : ε / 14 * (n * k) ≤ ε / 14 * t := mul_le_mul_of_nonneg_left (h4.trans b2) (by linarith)
  have b5 : ε * (ε * t) ≤ 1 * (ε * t) := mul_le_mul_of_nonneg_right ε1 b3
  rw [abs_le]
  constructor <;> linarith

theorem bu_avb (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s v : V) (hsv : s ≠ v) (hs : c s ≤ 3)
    (hc : c s ≤ c v) (b : Bool) :
    |(#{g | buIn K (c s) b (φ s g) ∧ buSt b (φ s g) (φ v g)} : ℝ) - buU γ (c v) * (M / K)| ≤
      ε / 8 * (M / K) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have k0 := C.K0
  have h1 := A.fb s v b true hsv
  have e1 : ∑ g, buQ K (buR K υ c Z v g) (fun y => (buIn K (c s) b (φ s g) ↔ true = true) ∧
      buSt b (φ s g) y) = ∑ g with buIn K (c s) b (φ s g) ∧ v ∉ Z g,
        buP K υ (c v) (buY b (φ s g)) := by
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    have h2 := bu_rg C D A s g hs
    by_cases h3 : buIn K (c s) b (φ s g)
    · have h4 := (bu_yin k0 hs h2.1 h2.2 (b := b)).1 h3
      rw [buQ1 (y := buY b (φ s g)) (by omega) _ _ fun x => by
        simp only [h3, true_and]; exact bu_sty (by omega), buR]
      by_cases h5 : v ∈ Z g
      · rw [ite_eq_left h5, ite_eq_right (by omega), ite_eq_right fun h => h.2 h5]
      · rw [ite_eq_right h5, ite_eq_left ⟨h3, h5⟩]
    · rw [ite_eq_right fun h => h3 h.1]
      exact buQ0 _ _ fun x _ h => absurd (h.1.2 rfl) h3
  have e2 : (#{g | (buIn K (c s) b (φ s g) ↔ true = true) ∧ buSt b (φ s g) (φ v g)} : ℝ) =
      #{g | buIn K (c s) b (φ s g) ∧ buSt b (φ s g) (φ v g)} := by
    congr 2
  rw [e1, e2] at h1
  have h2 : ∀ g ∈ (univ.filter fun g => buIn K (c s) b (φ s g) ∧ v ∉ Z g),
      (1 - ε / 14) / K ≤ buP K υ (c v) (buY b (φ s g)) ∧
        buP K υ (c v) (buY b (φ s g)) ≤ (1 + ε / 14) / K := fun g hg => by
    have h3 := bu_rg C D A s g hs
    have h4 := (bu_yin k0 hs h3.1 h3.2 (b := b)).1 (mem_filter.1 hg).2.1
    exact bu_p1 C (D.cl s).1 hc (D.cl v).2 hs h4.1 h4.2
  have h3 := card_nsmul_le_sum _ _ _ fun g hg => (h2 g hg).1
  have h4 := sum_le_card_nsmul _ _ _ fun g hg => (h2 g hg).2
  rw [nsmul_eq_mul] at h3 h4
  have h5 : (#{g | buIn K (c s) b (φ s g) ∧ v ∉ Z g} : ℝ) ≤ buU γ (c v) * M := by
    rw [← bu_noZ D v]
    exact_mod_cast card_le_card fun g hg => by
      simp only [mem_filter, mem_univ, true_and] at hg ⊢; exact hg.2
  have h6 : buU γ (c v) * M ≤ #{g | buIn K (c s) b (φ s g) ∧ v ∉ Z g} +
      (#{g | ¬ buIn K (c s) b (φ s g)} : ℝ) := by
    rw [← bu_noZ D v]
    exact_mod_cast (card_le_card fun g hg => by
      simp only [mem_filter, mem_univ, true_and, mem_union] at hg ⊢; tauto).trans
        (card_union_le _ _)
  have h7 := bu_nin C D A s hs b
  have h8 : e ≤ ε / 100 * (1 / K) := by
    rw [mul_one_div, le_div_iff₀ K0]
    have := (C.lk 3).1
    have h6 : ε * lam 3 ≤ ε := mul_le_of_le_one_right C.ε0.le (C.l1 3)
    linarith
  obtain ⟨u1, u2⟩ := buU1 C (c v)
  have k1 : (0 : ℝ) ≤ 1 / K := by positivity
  have k2 := mul_le_mul_of_nonneg_right h8 M0
  have k3 := mul_le_mul_of_nonneg_right h5 k1
  have k4 := mul_le_mul_of_nonneg_right h6 k1
  refine bu_avn (k := 1 / K) h1 (h3.trans' (le_of_eq (by ring))) (h4.trans (le_of_eq (by ring)))
    (k3.trans (le_of_eq (by ring))) (le_trans (le_of_eq (by ring)) (k4.trans (le_of_eq (by ring))))
    h7 (k2.trans (le_of_eq (by ring))) n6 u2 (by positivity) k1 C.ε0 (by linarith)

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {Z : Γ → Finset V}

theorem BuCte.lb (C : BuCte m P M K θ ϱ ε υ γ e β lam) (i : ℕ) :
    100 * K * e ≤ ε * β i * lam i := by
  obtain ⟨-, -, -, -, h1, K0, h2⟩ := C.n
  have K1 : (100 : ℝ) ≤ K := by exact_mod_cast C.K0
  have b0 : 0 < β i := by linarith [C.εβ i, C.ε0]
  have h3 := C.ee i
  by_cases hi : i = 3
  · have h6 : 100 * (K : ℝ) * e ≤ 100 * K ^ 2 * e := by
      refine mul_le_mul_of_nonneg_right ?_ C.e0.le
      rw [sq]; nlinarith
    rw [show lam i = υ by rw [hi, C.l3]]; linarith
  · rw [C.l12 i hi, mul_one_div, le_div_iff₀ K0]
    have h7 : 100 * (K : ℝ) * e * K = 100 * K ^ 2 * e := by ring
    rw [h7]; exact (C.lk i).2.1

theorem bu_mW {u v : V} {j n : ℕ} :
    v ∈ buW H c a (some u) j n ↔ H.Adj u v ∧ c v = j ∧ n ≤ a v := by simp [buW]

theorem bu_mN {v : V} {j n : ℕ} : v ∈ buW H c a none j n ↔ c v = j ∧ n ≤ a v := by simp [buW]

theorem bu_cW (D : BuDat m P M ϱ γ e β H c a Z) (u : Option V) (j n : ℕ) :
    (#(buW H c a u j n) : ℝ) ≤ 2 * m := by exact_mod_cast (card_le_univ _).trans D.nV

theorem bu_sumR (W : Finset V) {j y : ℕ} (hW : ∀ v ∈ W, c v = j) (hy : y ≠ 0) (g : Γ) :
    ∑ v ∈ W, buR K υ c Z v g y = #{v ∈ W | v ∉ Z g} * buP K υ j y := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  unfold buR
  rw [hW v hv]
  by_cases h : v ∈ Z g <;> simp [h, hy]

theorem bu_wz (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (s : V) (hs : c s ≤ 3) (j : ℕ) (g : Γ) :
    |(#{v ∈ buW H c a (some s) j 0 | v ∉ Z g} : ℝ) - buU γ j * #(buW H c a (some s) j 0)| ≤
      e * m := by
  have h := card_filter_add_card_filter_not (s := buW H c a (some s) j 0) (p := fun v => v ∈ Z g)
  have h : (#{v ∈ buW H c a (some s) j 0 | v ∈ Z g} : ℝ) +
    #{v ∈ buW H c a (some s) j 0 | v ∉ Z g} = #(buW H c a (some s) j 0) := by exact_mod_cast h
  unfold buU; split_ifs with h1
  · subst h1
    have := abs_le.1 (D.Zg s hs g)
    rw [abs_le]; constructor <;> linarith
  · have h2 : #{v ∈ buW H c a (some s) j 0 | v ∈ Z g} = 0 :=
      card_eq_zero.2 (filter_false_of_mem fun v hv h => h1 ((bu_mW.1 hv).2.1.symm.trans (D.ZT g v h)))
    rw [h2] at h; push_cast at h
    rw [show (#{v ∈ buW H c a (some s) j 0 | v ∉ Z g} : ℝ) - 1 * #(buW H c a (some s) j 0) = 0 by
      linarith, abs_zero]
    exact mul_nonneg C.e0.le (Nat.cast_nonneg _)

theorem bu_w2n {X W N u p η k E : ℝ} (h1 : |X - W * p| ≤ E) (h2 : |W - u * N| ≤ E)
    (h3 : (1 - η) * k ≤ p) (h4 : p ≤ (1 + η) * k) (hu : u ≤ 1) (u0 : 0 ≤ u) (N0 : 0 ≤ N)
    (k0 : 0 ≤ k) (k1 : k ≤ 1 / 2) (η0 : 0 ≤ η) (η1 : η ≤ 1) :
    |X - u * N * k| ≤ η * (N * k) + 2 * E := by
  have p0 : 0 ≤ p := le_trans (mul_nonneg (by linarith) k0) h3
  have p1 : p ≤ 1 := h4.trans (by nlinarith)
  have h5 : |W * p - u * N * p| ≤ E := by
    rw [← sub_mul, abs_mul, abs_of_nonneg p0]
    exact (mul_le_of_le_one_right (abs_nonneg _) p1).trans h2
  have h6 : |u * N * p - u * N * k| ≤ η * (N * k) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg u0 N0)]
    have h7 : |p - k| ≤ η * k := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * N * (η * k) := mul_le_mul (mul_le_mul_of_nonneg_right hu N0) h7 (abs_nonneg _)
          (by linarith)
      _ = _ := by ring
  have := abs_sub_le X (W * p) (u * N * k)
  have := abs_sub_le (W * p) (u * N * p) (u * N * k)
  linarith

theorem bu_w2 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) {j y : ℕ} (hj : c s ≤ j)
    (hj4 : j ≤ 4) (h1 : 5 ≤ y + c s) (h2 : y + 4 ≤ K + c s) (g : Γ) :
    |(#{v ∈ buW H c a (some s) j 0 | φ v g = y} : ℝ) -
      buU γ j * #(buW H c a (some s) j 0) * (1 / K)| ≤
        ε / 14 * (#(buW H c a (some s) j 0) * (1 / K)) + 2 * (e * m) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have h3 := A.fy C.M0 D.nΓ (buR1 C D.cl) (some s) hj4 (Nat.zero_le 3) g (by omega : y ≤ K)
  rw [bu_sumR _ (fun v hv => (bu_mW.1 hv).2.1) (by omega)] at h3
  have h4 := bu_p1 C (D.cl s).1 hj hj4 hs h1 h2
  obtain ⟨u1, u2⟩ := buU1 C j
  exact bu_w2n h3 (bu_wz C D s hs j g) ((mul_one_div _ _).trans_le h4.1)
    (h4.2.trans_eq (mul_one_div _ _).symm) u2 (by linarith) (Nat.cast_nonneg _) (by positivity)
    (by linarith) n1.le n4

theorem bu_part (D : BuDat m P M ϱ γ e β H c a Z) (s : V) (i : ℕ) (R : V → Prop)
    [DecidablePred R] (F : V → ℝ) :
    ∑ v with H.Adj s v ∧ i < c v ∧ R v, F v =
      ∑ j ∈ Ioc i 4, ∑ v ∈ buW H c a (some s) j 0 with R v, F v := by
  rw [← sum_fiberwise_of_maps_to (t := Ioc i 4) (g := c) fun v hv =>
    mem_Ioc.2 ⟨(mem_filter.1 hv).2.2.1, (D.cl v).2⟩]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
  have := mem_Ioc.1 hj
  ext v
  simp only [mem_filter, mem_univ, true_and, bu_mW]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h4, Nat.zero_le _⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h2⟩

theorem bu_partc (D : BuDat m P M ϱ γ e β H c a Z) (s : V) (i : ℕ) (R : V → Prop)
    [DecidablePred R] :
    (#{v | H.Adj s v ∧ i < c v ∧ R v} : ℝ) =
      ∑ j ∈ Ioc i 4, (#{v ∈ buW H c a (some s) j 0 | R v} : ℝ) := by
  have h := bu_part D s i R fun _ => 1
  simpa only [sum_const, nsmul_eq_mul, mul_one] using h

theorem bu_partn (D : BuDat m P M ϱ γ e β H c a Z) (s : V) (i : ℕ) :
    (#{v | H.Adj s v ∧ i < c v} : ℝ) = ∑ j ∈ Ioc i 4, (#(buW H c a (some s) j 0) : ℝ) := by
  have h := bu_partc D s i fun _ => True
  simpa using h

theorem bu_i3 {i : ℕ} (hi : 1 ≤ i) (F : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ Ioc i 4, |F j| ≤ B) : |∑ j ∈ Ioc i 4, F j| ≤ 3 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  rw [Nat.card_Ioc]; exact_mod_cast (by omega : 4 - i ≤ 3)

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {Z : Γ → Finset V}

theorem bu_d_av (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s v : V) (hsv : s ≠ v) (hs : c s ≤ 3)
    (hc : c s ≤ c v) : |(buAv K c φ s v : ℝ) - 2 * buMv M γ c v / K| ≤ ε / 4 * M / K := by
  have h1 := bu_avb C D A s v hsv hs hc true
  have h2 := bu_avb C D A s v hsv hs hc false
  have h3 : buAv K c φ s v = #{g | buIn K (c s) true (φ s g) ∧ buSt true (φ s g) (φ v g)} +
      #{g | buIn K (c s) false (φ s g) ∧ buSt false (φ s g) (φ v g)} :=
    bu_sepb fun g b => buIn K (c s) b (φ s g) ∧ buSt b (φ s g) (φ v g)
  rw [h3, buMv_U]; push_cast
  have h4 := abs_add_le ((#{g | buIn K (c s) true (φ s g) ∧ buSt true (φ s g) (φ v g)} : ℝ) -
    buU γ (c v) * (M / K)) ((#{g | buIn K (c s) false (φ s g) ∧ buSt false (φ s g) (φ v g)} : ℝ) -
    buU γ (c v) * (M / K))
  refine le_trans (le_of_eq ?_) (h4.trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  · congr 1; ring
  · ring

theorem bu_d_ex (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) :
    20 * #{σ : Γ × Bool | ¬ buIn K (c s) σ.2 (φ s σ.1)} ≤ M := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have h1 := bu_nin C D A s hs true
  have h2 := bu_nin C D A s hs false
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h3 := bu_sepb fun (g : Γ) b => ¬ buIn K (c s) b (φ s g)
  have h4 : (M : ℝ) / K ≤ 1 / 1000 * M := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) M0
  have h5 : (1 + ε / 10) * ((M : ℝ) / K) ≤ 2 * (1 / 1000 * M) :=
    mul_le_mul (by linarith) h4 (by positivity) (by norm_num)
  have h6 : (20 : ℝ) * #{σ : Γ × Bool | ¬ buIn K (c s) σ.2 (φ s σ.1)} ≤ M := by
    rw [h3]; push_cast; linarith
  exact_mod_cast h6

theorem bu_oob (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s v : V) (hs : c s ≤ 3) (hc : c s < c v) (b : Bool) :
    (#{g | ¬ buIn K (c s) b (φ s g) ∧ buSt b (φ s g) (φ v g)} : ℝ) ≤ 2 * (lam (c s) * (M / K)) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have k0 := C.K0
  have l0 := C.l0 (c s)
  have h1 := (abs_le.1 (A.fb s v b false (by rintro rfl; omega))).2
  have e1 : ∑ g, buQ K (buR K υ c Z v g) (fun y => (buIn K (c s) b (φ s g) ↔ false = true) ∧
      buSt b (φ s g) y) ≤ ∑ g with ¬ buIn K (c s) b (φ s g), (1 + ε / 14) * lam (c s) := by
    rw [sum_filter]
    refine sum_le_sum fun g _ => ?_
    have h2 := bu_rg C D A s g hs
    by_cases h3 : buIn K (c s) b (φ s g)
    · rw [ite_eq_right (not_not.2 h3)]
      exact (buQ0 _ _ fun x _ h => absurd (h.1.1 h3) (by simp)).le
    · have h4 := (bu_yin k0 hs h2.1 h2.2 (b := b)).2 h3
      rw [ite_eq_left h3, buQ1 (y := buY b (φ s g)) (by omega) _ _ fun x => by
        simp only [h3, Bool.false_eq_true, true_and]; exact bu_sty (by omega), buR]
      split_ifs with h5 h6
      · have := D.ZT g v h5; omega
      · positivity
      · exact (bu_p2 C (D.cl s).1 hc (D.cl v).2 h4).2
  have e2 : (#{g | (buIn K (c s) b (φ s g) ↔ false = true) ∧ buSt b (φ s g) (φ v g)} : ℝ) =
      #{g | ¬ buIn K (c s) b (φ s g) ∧ buSt b (φ s g) (φ v g)} := by
    congr 2
  rw [e2] at h1
  rw [sum_const, nsmul_eq_mul] at e1
  have h2 := bu_nin C D A s hs b
  have h3 := (C.lk (c s)).1
  have h4 : e * M ≤ ε / 100 * (lam (c s) * (M / K)) := by
    have h5 : e ≤ ε / 100 * lam (c s) / K := by rw [le_div_iff₀ K0]; linarith
    refine (mul_le_mul_of_nonneg_right h5 M0).trans (le_of_eq (by ring))
  have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : 0 ≤ 1 + ε / 14) l0.le)
  have h6 : (0 : ℝ) ≤ lam (c s) * (M / K) := by positivity
  have h7 : (1 + ε / 10) * ((M : ℝ) / K) * ((1 + ε / 14) * lam (c s)) =
      (1 + ε / 10) * (1 + ε / 14) * (lam (c s) * (M / K)) := by ring
  have h8 : (1 + ε / 10) * (1 + ε / 14) ≤ 3 / 2 := by nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 h6
  have h10 : ε / 100 * (lam (c s) * (M / K)) ≤ 1 / 2 * (lam (c s) * (M / K)) :=
    mul_le_mul_of_nonneg_right (by linarith) h6
  linarith

theorem bu_d_oo (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s v : V) (hs : c s ≤ 3) (hc : c s < c v) :
    (#{σ : Γ × Bool | ¬ buIn K (c s) σ.2 (φ s σ.1) ∧
      buSt σ.2 (φ s σ.1) (φ v σ.1)} : ℝ) ≤ 4 * lam (c s) * M / K := by
  have h1 := bu_oob C D A s v hs hc true
  have h2 := bu_oob C D A s v hs hc false
  rw [bu_sepb fun (g : Γ) b => ¬ buIn K (c s) b (φ s g) ∧ buSt b (φ s g) (φ v g)]
  push_cast
  rw [show 4 * lam (c s) * M / K = 2 * (lam (c s) * (M / K)) + 2 * (lam (c s) * (M / K)) by ring]
  exact add_le_add h1 h2

theorem bu_men1 {A u t ε : ℝ} (h : |A - 2 * u * t| ≤ ε / 4 * t) (hu : 3 / 4 ≤ u) (ht : 0 < t)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000) : |1 / A - 1 / (2 * u * t)| ≤ ε / 5 * (1 / (2 * u * t)) := by
  have h1 := abs_le.1 h
  have h2 : 3 / 4 * t ≤ u * t := mul_le_mul_of_nonneg_right hu ht.le
  have h3 : ε * t ≤ 1 / 1000 * t := mul_le_mul_of_nonneg_right ε1 ht.le
  have B0 : 0 < 2 * u * t := by linarith
  have A1 : 5 / 4 * t ≤ A := by linarith
  have A0 : 0 < A := by linarith
  rw [div_sub_div _ _ A0.ne' B0.ne', abs_div, abs_of_pos (mul_pos A0 B0), mul_one_div,
    div_le_div_iff₀ (mul_pos A0 B0) B0, one_mul, mul_one, abs_sub_comm]
  have h4 : |A - 2 * u * t| ≤ ε / 5 * A := by
    have := mul_le_mul_of_nonneg_left A1 (by linarith : 0 ≤ ε / 5)
    linarith
  calc _ ≤ ε / 5 * A * (2 * u * t) := mul_le_mul_of_nonneg_right h4 B0.le
    _ = _ := by ring

theorem bu_men2 {S X u N k M' m' ε E w : ℝ} (h1 : |S - X * w| ≤ X * (ε / 5 * w))
    (h2 : |X - u * N * k| ≤ ε / 14 * (N * k) + 2 * E) (hw : w = 1 / (2 * u * (M' * k)))
    (hE : E ≤ ε / 100 * (m' * k)) (hN : N ≤ 2 * m') (N0 : 0 ≤ N) (hu : 3 / 4 ≤ u)
    (k0 : 0 < k) (M0 : 0 < M') (m0 : 0 < m') (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000) :
    |S - N / (2 * M')| ≤ ε / 3 * (m' / M') := by
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : k * w ≤ 2 / 3 * (1 / M') := by
    rw [hw, show k * (1 / (2 * u * (M' * k))) = 1 / (2 * u) * (1 / M') by field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]; linarith
  have w2 : u * N * k * w = N / (2 * M') := by rw [hw]; field_simp
  have h3 : |X * w - N / (2 * M')| ≤ ε / 8 * (m' / M') := by
    rw [← w2, ← sub_mul, abs_mul, abs_of_pos w0]
    have h4 : ε / 14 * (N * k) + 2 * E ≤ (ε / 14 * 2 + ε / 50) * m' * k := by
      have := mul_le_mul_of_nonneg_right hN k0.le
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ ε / 14)
      linarith
    calc _ ≤ (ε / 14 * 2 + ε / 50) * m' * k * w :=
          mul_le_mul_of_nonneg_right (h2.trans h4) w0.le
      _ = (ε / 14 * 2 + ε / 50) * m' * (k * w) := by ring
      _ ≤ (ε / 14 * 2 + ε / 50) * m' * (2 / 3 * (1 / M')) :=
          mul_le_mul_of_nonneg_left w1 (by positivity)
      _ = (ε / 14 * 2 + ε / 50) * (2 / 3) * (m' / M') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : N / (2 * M') ≤ m' / M' := by
    rw [div_le_div_iff₀ (by linarith) M0]
    have := mul_le_mul_of_nonneg_right hN M0.le
    linarith
  have h6 : 0 < m' / M' := by positivity
  have h7 := (abs_le.1 h3).2
  have h8 : ε * (m' / M') ≤ 1 / 1000 * (m' / M') := mul_le_mul_of_nonneg_right ε1 h6.le
  have h9 : ε * (X * w) ≤ ε * (1.01 * (m' / M')) := mul_le_mul_of_nonneg_left (by linarith) ε0.le
  have h10 := abs_sub_le S (X * w) (N / (2 * M'))
  have h11 : 0 < ε * (m' / M') := mul_pos ε0 h6
  linarith

theorem bu_me1 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) {j y : ℕ} (hj : c s ≤ j)
    (hj4 : j ≤ 4) (h1 : 5 ≤ y + c s) (h2 : y + 4 ≤ K + c s) (g : Γ) :
    |∑ v ∈ buW H c a (some s) j 0 with φ v g = y, 1 / (buAv K c φ s v : ℝ) -
      #(buW H c a (some s) j 0) / (2 * M)| ≤ ε / 3 * (m / M) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by have := C.M0; omega : 0 < M)
  obtain ⟨u1, u2⟩ := buU1 C j
  refine bu_men2 (X := #{v ∈ buW H c a (some s) j 0 | φ v g = y}) ?_
    (bu_w2 C D A s hs hj hj4 h1 h2 g) rfl ?_ (bu_cW D _ _ _) (Nat.cast_nonneg _) u1
    (by positivity) M0 m0 C.ε0 n5
  · have e1 : ∀ x : ℝ, (#{v ∈ buW H c a (some s) j 0 | φ v g = y} : ℝ) * x =
        ∑ _v ∈ buW H c a (some s) j 0 with φ _v g = y, x := fun x => by
      rw [sum_const, nsmul_eq_mul]
    rw [e1, e1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
    obtain ⟨h3, h4, -⟩ := bu_mW.1 (mem_filter.1 hv).1
    have h5 := bu_d_av C D A s v h3.ne hs (by omega)
    rw [buMv_U, h4] at h5
    refine bu_men1 ?_ u1 (by positivity) C.ε0 n5
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq (by ring)))
    congr 1; ring
  · have h5 : e ≤ ε / 100 * (1 / K) := by
      rw [mul_one_div, le_div_iff₀ K0]
      have := (C.lk 3).1
      have h6 : ε * lam 3 ≤ ε := mul_le_of_le_one_right C.ε0.le (C.l1 3)
      linarith
    exact (mul_le_mul_of_nonneg_right h5 m0.le).trans (le_of_eq (by ring))

theorem bu_d_me (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) (σ : Γ × Bool)
    (hσ : buIn K (c s) σ.2 (φ s σ.1)) :
    |∑ v with H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), 1 / (buAv K c φ s v : ℝ) -
      #{v | H.Adj s v ∧ c s < c v} / (2 * M)| ≤ ε * (m / M) := by
  have h1 := bu_rg C D A s σ.1 hs
  have h2 := (bu_yin C.K0 hs h1.1 h1.2 (b := σ.2)).1 hσ
  have hx : 1 ≤ φ s σ.1 := by omega
  have e1 : (univ.filter fun v => H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)) =
      univ.filter fun v => H.Adj s v ∧ c s < c v ∧ φ v σ.1 = buY σ.2 (φ s σ.1) := by
    ext v; simp only [mem_filter, mem_univ, true_and, bu_sty hx]
  rw [e1, bu_part D s (c s) (fun v => φ v σ.1 = buY σ.2 (φ s σ.1)), bu_partn D s (c s), sum_div,
    ← sum_sub_distrib]
  refine (bu_i3 (D.cl s).1 _ (B := ε / 3 * (m / M)) (by have := C.ε0; positivity) fun j hj => ?_).trans
    (le_of_eq (by ring))
  have := mem_Ioc.1 hj
  exact bu_me1 C D A s hs (by omega) this.2 h2.1 h2.2 σ.1

theorem bu_d_mi (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) (σ : Γ × Bool)
    (hσ : buIn K (c s) σ.2 (φ s σ.1)) :
    |∑ v with H.Adj s v ∧ c v = c s ∧ buSt σ.2 (φ s σ.1) (φ v σ.1), 1 / (buAv K c φ s v : ℝ) -
      #{v | H.Adj s v ∧ c v = c s} / (2 * M)| ≤ ε * (m / M) := by
  have h1 := bu_rg C D A s σ.1 hs
  have h2 := (bu_yin C.K0 hs h1.1 h1.2 (b := σ.2)).1 hσ
  have hx : 1 ≤ φ s σ.1 := by omega
  have h3 := bu_me1 C D A s hs le_rfl (by omega) h2.1 h2.2 σ.1
  have e1 : (univ.filter fun v => H.Adj s v ∧ c v = c s ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)) =
      (buW H c a (some s) (c s) 0).filter fun v => φ v σ.1 = buY σ.2 (φ s σ.1) := by
    ext v; simp only [mem_filter, mem_univ, true_and, bu_mW, bu_sty hx]; simp [and_assoc]
  have e2 : (univ.filter fun v => H.Adj s v ∧ c v = c s) = buW H c a (some s) (c s) 0 := by
    ext v; simp only [mem_filter, mem_univ, true_and, bu_mW]; simp
  rw [e1, e2]
  refine h3.trans (mul_le_mul_of_nonneg_right (by linarith [C.ε0]) (by positivity))

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {Z : Γ → Finset V}

theorem bu_i3l {i : ℕ} (hi : 1 ≤ i) (F G : ℕ → ℝ) {B h : ℝ} (hB : 0 ≤ B)
    (hF : ∀ j ∈ Ioc i 4, G j * h - B ≤ F j) :
    (∑ j ∈ Ioc i 4, G j) * h - 3 * B ≤ ∑ j ∈ Ioc i 4, F j := by
  have h1 := sum_le_sum hF
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at h1
  have h2 : (#(Ioc i 4) : ℝ) ≤ 3 := by
    rw [Nat.card_Ioc]; exact_mod_cast (by omega : 4 - i ≤ 3)
  have := mul_le_mul_of_nonneg_right h2 hB
  linarith

theorem bu_lown {X W N p q u E : ℝ} (h1 : |X - W * p| ≤ E) (h2 : u * N - E ≤ W) (hu : 1 / 2 ≤ u)
    (N0 : 0 ≤ N) (hq : 9 / 10 * q ≤ p) (p0 : 0 ≤ p) (p1 : p ≤ 1) (E0 : 0 ≤ E) :
    N * (9 / 20 * q) - 2 * E ≤ X := by
  have h3 := (abs_le.1 h1).1
  have h4 := mul_le_mul_of_nonneg_right h2 p0
  have h5 : E * p ≤ E := mul_le_of_le_one_right E0 p1
  have h6 : 1 / 2 * N * p ≤ u * N * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu N0) p0
  have h7 := mul_le_mul_of_nonneg_left hq N0
  linarith

theorem bu_d_ca (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) (σ : Γ × Bool)
    (hσ : ¬ buIn K (c s) σ.2 (φ s σ.1)) : β (c s) * lam (c s) * m / 4 ≤
      (#{v | H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)} : ℝ) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have k0 := C.K0
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have h1 := bu_rg C D A s σ.1 hs
  have h2 := (bu_yin C.K0 hs h1.1 h1.2 (b := σ.2)).2 hσ
  have hx : 1 ≤ φ s σ.1 := by omega
  have l0 := C.l0 (c s)
  have l1 := C.l1 (c s)
  have E0 : 0 ≤ e * m := mul_nonneg C.e0.le m0.le
  have e1 : (univ.filter fun v => H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1)) =
      univ.filter fun v => H.Adj s v ∧ c s < c v ∧ φ v σ.1 = buY σ.2 (φ s σ.1) := by
    ext v; simp only [mem_filter, mem_univ, true_and, bu_sty hx]
  rw [e1, bu_partc D s (c s) (fun v => φ v σ.1 = buY σ.2 (φ s σ.1))]
  refine le_trans ?_ (bu_i3l (D.cl s).1 _ (fun j => (#(buW H c a (some s) j 0) : ℝ))
    (B := 2 * (e * m)) (h := 9 / 20 * lam (c s)) (by linarith) fun j hj => ?_)
  · rw [← bu_partn D s (c s)]
    have h3 := mul_le_mul_of_nonneg_right (D.dg s hs) l0.le
    have h4 := C.lb (c s)
    have h5 : 100 * e ≤ β (c s) * lam (c s) := by
      have b0 : 0 < β (c s) := by linarith [C.εβ (c s), C.ε0]
      have h6 : ε * β (c s) * lam (c s) ≤ β (c s) * lam (c s) := by
        rw [mul_assoc]; exact mul_le_of_le_one_left (mul_pos b0 l0).le (by linarith)
      have h7 : 100 * e ≤ 100 * K * e := by
        have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        exact mul_le_mul_of_nonneg_right (by linarith) C.e0.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 m0.le
    linarith
  · obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
    have h3 := A.fy C.M0 D.nΓ (buR1 C D.cl) (some s) j2 (Nat.zero_le 3) σ.1
      (by omega : buY σ.2 (φ s σ.1) ≤ K)
    rw [bu_sumR _ (fun v hv => (bu_mW.1 hv).2.1) (by omega)] at h3
    have h4 := bu_p2 C (D.cl s).1 j1 j2 h2
    have h5 := (abs_le.1 (bu_wz C D s hs j σ.1)).1
    have h6 : (1 + ε / 14) * lam (c s) ≤ 2 * (ε / 100) :=
      mul_le_mul (by linarith) (C.lk (c s)).2.2 l0.le (by norm_num)
    exact bu_lown h3 (by linarith) (by linarith [(buU1 C j).1]) (Nat.cast_nonneg _)
      (h4.1.trans' (mul_le_mul_of_nonneg_right (by linarith) l0.le)) (buP0 C _ _) (by linarith) E0

theorem bu_d_pa (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (s : V) (hs : c s ≤ 3) (σ σ' : Γ × Bool)
    (hσ : buIn K (c s) σ.2 (φ s σ.1)) (hσ' : buIn K (c s) σ'.2 (φ s σ'.1)) (hne : σ.1 ≠ σ'.1) :
    β (c s) * m / (4 * K ^ 2) ≤ (#{v | H.Adj s v ∧ c s < c v ∧
      buSt σ.2 (φ s σ.1) (φ v σ.1) ∧ buSt σ'.2 (φ s σ'.1) (φ v σ'.1)} : ℝ) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have k0 := C.K0
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have h1 := bu_rg C D A s σ.1 hs
  have h2 := (bu_yin C.K0 hs h1.1 h1.2 (b := σ.2)).1 hσ
  have h1' := bu_rg C D A s σ'.1 hs
  have h2' := (bu_yin C.K0 hs h1'.1 h1'.2 (b := σ'.2)).1 hσ'
  have hx : 1 ≤ φ s σ.1 := by omega
  have hx' : 1 ≤ φ s σ'.1 := by omega
  have E0 : 0 ≤ e * m := mul_nonneg C.e0.le m0.le
  have q0 : (0 : ℝ) ≤ 1 / K := by positivity
  have e1 : (univ.filter fun v => H.Adj s v ∧ c s < c v ∧ buSt σ.2 (φ s σ.1) (φ v σ.1) ∧
      buSt σ'.2 (φ s σ'.1) (φ v σ'.1)) = univ.filter fun v => H.Adj s v ∧ c s < c v ∧
        (φ v σ.1 = buY σ.2 (φ s σ.1) ∧ φ v σ'.1 = buY σ'.2 (φ s σ'.1)) := by
    ext v; simp only [mem_filter, mem_univ, true_and, bu_sty hx, bu_sty hx']
  rw [e1, bu_partc D s (c s) (fun v => φ v σ.1 = buY σ.2 (φ s σ.1) ∧
    φ v σ'.1 = buY σ'.2 (φ s σ'.1))]
  refine le_trans ?_ (bu_i3l (D.cl s).1 _ (fun j => (#(buW H c a (some s) j 0) : ℝ))
    (B := 2 * (2 * (e * m))) (h := 9 / 20 * (1 / K * (1 / K))) (by linarith) fun j hj => ?_)
  · rw [← bu_partn D s (c s)]
    have h3 := mul_le_mul_of_nonneg_right (D.dg s hs) (mul_nonneg q0 q0)
    have h4 := (C.lk (c s)).2.1
    have b0 : 0 < β (c s) := by linarith [C.εβ (c s), C.ε0]
    have h5 : 100 * e ≤ β (c s) * (1 / K * (1 / K)) := by
      rw [show β (c s) * (1 / K * (1 / K)) = β (c s) / (K : ℝ) ^ 2 by ring,
        le_div_iff₀ (by positivity)]
      have : ε * β (c s) ≤ β (c s) := mul_le_of_le_one_left b0.le (by linarith)
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 m0.le
    have h7 : β (c s) * m / (4 * K ^ 2) = 1 / 4 * (β (c s) * m * (1 / K * (1 / K))) := by
      field_simp
    have h8 : 0 ≤ β (c s) * m * (1 / K * (1 / K)) := by positivity
    rw [h7]
    linarith
  · obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
    have h3 := A.fyy (some s) j2 (Nat.zero_le 3) hne
      (by omega : buY σ.2 (φ s σ.1) ≤ K) (by omega : buY σ'.2 (φ s σ'.1) ≤ K)
    have h4 := bu_p1 C (D.cl s).1 j1.le j2 hs h2.1 h2.2
    have h4' := bu_p1 C (D.cl s).1 j1.le j2 hs h2'.1 h2'.2
    have e2 : ∑ v ∈ buW H c a (some s) j 0, buR K υ c Z v σ.1 (buY σ.2 (φ s σ.1)) *
        buR K υ c Z v σ'.1 (buY σ'.2 (φ s σ'.1)) =
        #{v ∈ buW H c a (some s) j 0 | v ∉ Z σ.1 ∧ v ∉ Z σ'.1} *
          (buP K υ j (buY σ.2 (φ s σ.1)) * buP K υ j (buY σ'.2 (φ s σ'.1))) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun v hv => ?_
      unfold buR
      rw [(bu_mW.1 hv).2.1, ite_eq_right (by omega : ¬ buY σ.2 (φ s σ.1) = 0),
        ite_eq_right (by omega : ¬ buY σ'.2 (φ s σ'.1) = 0)]
      by_cases h : v ∈ Z σ.1 <;> by_cases h' : v ∈ Z σ'.1 <;> simp [h, h']
    rw [e2] at h3
    have h5 := (abs_le.1 (bu_wz C D s hs j σ.1)).1
    have h5' := (abs_le.1 (bu_wz C D s hs j σ'.1)).1
    have h6 : (#{v ∈ buW H c a (some s) j 0 | v ∉ Z σ.1} : ℝ) +
        #{v ∈ buW H c a (some s) j 0 | v ∉ Z σ'.1} ≤
          #{v ∈ buW H c a (some s) j 0 | v ∉ Z σ.1 ∧ v ∉ Z σ'.1} +
            #(buW H c a (some s) j 0) := by
      have := card_union_add_card_inter ((buW H c a (some s) j 0).filter fun v => v ∉ Z σ.1)
        ((buW H c a (some s) j 0).filter fun v => v ∉ Z σ'.1)
      rw [← filter_and] at this
      have h7 := card_le_card (union_subset (filter_subset (fun v => v ∉ Z σ.1)
        (buW H c a (some s) j 0)) (filter_subset (fun v => v ∉ Z σ'.1) _))
      exact_mod_cast (by omega : #{v ∈ buW H c a (some s) j 0 | v ∉ Z σ.1} +
        #{v ∈ buW H c a (some s) j 0 | v ∉ Z σ'.1} ≤
          #{v ∈ buW H c a (some s) j 0 | v ∉ Z σ.1 ∧ v ∉ Z σ'.1} + #(buW H c a (some s) j 0))
    rw [div_eq_mul_one_div (1 - ε / 14) (K : ℝ), div_eq_mul_one_div (1 + ε / 14) (K : ℝ)] at h4 h4'
    have p1 : (1 + ε / 14) * (1 / (K : ℝ)) ≤ 1 := by
      have := mul_le_mul (by linarith : 1 + ε / 14 ≤ 2) n6 q0 (by norm_num)
      linarith
    have h8 : 9 / 10 * (1 / (K : ℝ) * (1 / K)) ≤ (1 - ε / 14) * (1 / K) * ((1 - ε / 14) * (1 / K)) := by
      have := mul_nonneg q0 q0
      have h9 : 9 / 10 ≤ (1 - ε / 14) * (1 - ε / 14) := by nlinarith
      have := mul_le_mul_of_nonneg_right h9 this
      linarith
    have r0 : (0 : ℝ) ≤ (1 - ε / 14) * (1 / K) := mul_nonneg (by linarith) q0
    refine bu_lown (u := 2 * buU γ j - 1) (h3.trans (by linarith)) (by linarith)
      (by linarith [(buU1 C j).1]) (Nat.cast_nonneg _) (h8.trans (mul_le_mul h4.1 h4'.1 r0
        (buP0 C _ _))) (mul_nonneg (buP0 C _ _) (buP0 C _ _))
      ((mul_le_of_le_one_left (buP0 C _ _) (h4.2.trans p1)).trans (h4'.2.trans p1)) (by linarith)

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}
variable {V Γ : Type} [Fintype V] [Fintype Γ] {H : SimpleGraph V} {c a : V → ℕ} {φ : V → Γ → ℕ}
  {Z : Γ → Finset V}

theorem bu_sum3 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (u : Option V) {i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (g : Γ) {x : ℕ} (hx : x ≤ K) : |(#{s ∈ buW H c a u i 0 | φ s g = x} : ℝ) -
      #(buW H c a u i 0) * buS K i x| ≤ e * m := by
  have h := A.fy C.M0 D.nΓ (buR1 C D.cl) u (by omega : i ≤ 4) (Nat.zero_le 3) g hx
  rw [sum_congr rfl (g := fun _ => buS K i x) fun v hv => ?_, sum_const, nsmul_eq_mul] at h
  · exact h
  · have h1 : c v = i := (mem_filter.1 hv).2.2.1
    rw [buR, ite_eq_right fun h => by have := D.ZT g v h; omega, buP, h1, ite_eq_right (by omega)]

theorem bu_d_ct (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (v : V) (i : ℕ) (g : Γ) (x : ℕ) (hi3 : i ≤ 3) :
    (#{s | H.Adj v s ∧ c s = i ∧ φ s g = x} : ℝ) ≤
      2 * #{s | c s = i} / K + ε * β i * lam i * m / (8 * K) := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have b0 : 0 < β i := by linarith [C.εβ i, C.ε0]
  have l0 := C.l0 i
  have ε0 := C.ε0
  have r0 : (0 : ℝ) ≤ 2 * #{s | c s = i} / K + ε * β i * lam i * m / (8 * K) := by positivity
  by_cases hi : 1 ≤ i ∧ x ≤ K
  · have h1 := (abs_le.1 (bu_sum3 C D A (some v) hi.1 hi3 g hi.2)).2
    have e1 : #{s | H.Adj v s ∧ c s = i ∧ φ s g = x} =
        #{s ∈ buW H c a (some v) i 0 | φ s g = x} := by
      congr 1; ext s; simp only [mem_filter, mem_univ, true_and, bu_mW]; simp [and_assoc]
    rw [e1]
    have h2 : (#(buW H c a (some v) i 0) : ℝ) ≤ #{s | c s = i} := by
      exact_mod_cast card_le_card fun s hs => by
        simp only [mem_filter, mem_univ, true_and]; exact (bu_mW.1 hs).2.1
    have h3 := (buS3 C.K0 n3 hi.1 hi3 x).1
    have h4 : (1 + ε / 14) / (K : ℝ) ≤ 2 / K := div_le_div_of_nonneg_right (by linarith) K0.le
    have h5 := mul_le_mul h2 (h3.trans h4) (buS0 C.K0 x) (Nat.cast_nonneg _)
    have h6 : e * m ≤ ε * β i * lam i * m / (8 * K) := by
      rw [le_div_iff₀ (by positivity)]
      have h7 := mul_le_mul_of_nonneg_right (C.lb i) m0.le
      have h8 : 0 ≤ e * m * K := by have := C.e0; positivity
      linarith
    have h7 : (#{s | c s = i} : ℝ) * (2 / K) = 2 * #{s | c s = i} / K := by ring
    linarith
  · have h1 : #{s | H.Adj v s ∧ c s = i ∧ φ s g = x} = 0 := by
      refine card_eq_zero.2 (filter_false_of_mem fun s _ h => ?_)
      have := D.cl s
      have := (A.ps s g).1
      omega
    rw [h1]; simpa using r0

theorem bu_d_c3 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (t : V) (g : Γ) (x : ℕ) (h2 : 2 ≤ x)
    (h3 : x + 1 ≤ K) : |(#{s | H.Adj t s ∧ c s = 3 ∧ φ s g = x} : ℝ) -
      #{s | H.Adj t s ∧ c s = 3} / K| ≤ ε * m / K := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have h1 := bu_sum3 C D A (some t) (by omega) le_rfl g (by omega : x ≤ K)
  have e1 : (univ.filter fun s => H.Adj t s ∧ c s = 3 ∧ φ s g = x) =
      (buW H c a (some t) 3 0).filter fun s => φ s g = x := by
    ext s; simp only [mem_filter, mem_univ, true_and, bu_mW]; simp [and_assoc]
  have e2 : (univ.filter fun s => H.Adj t s ∧ c s = 3) = buW H c a (some t) 3 0 := by
    ext s; simp only [mem_filter, mem_univ, true_and, bu_mW]; simp
  rw [e1, e2]
  obtain ⟨h4, h5⟩ := buS3 C.K0 n3 (by omega : 1 ≤ 3) le_rfl x
  have h5 := h5 (by omega) (by omega)
  have hN := bu_cW D (some t) 3 0
  have N0 : (0 : ℝ) ≤ #(buW H c a (some t) 3 0) := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left h4 N0
  have h7 := mul_le_mul_of_nonneg_left h5 N0
  have k1 : (0 : ℝ) ≤ 1 / K := by positivity
  have h8 := mul_le_mul_of_nonneg_right hN (mul_nonneg n1.le k1)
  have h9 : e * m ≤ ε / 100 * (m * (1 / K)) := by
    have h5 : e ≤ ε / 100 * (1 / K) := by
      rw [mul_one_div, le_div_iff₀ K0]
      have := (C.lk 3).1
      have h6 : ε * lam 3 ≤ ε := mul_le_of_le_one_right C.ε0.le (C.l1 3)
      linarith
    exact (mul_le_mul_of_nonneg_right h5 m0.le).trans (le_of_eq (by ring))
  have h10 : 0 ≤ ε * (m * (1 / (K : ℝ))) := mul_nonneg C.ε0.le (mul_nonneg m0.le k1)
  rw [div_eq_mul_one_div (1 + ε / 14) (K : ℝ)] at h6
  rw [div_eq_mul_one_div _ (K : ℝ), div_eq_mul_one_div (ε * m) (K : ℝ)]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith

theorem bu_es (C : BuCte m P M K θ ϱ ε υ γ e β lam) (t : V) (ht : c t = 4) (g : Γ) :
    buQ K (buR K υ c Z t g) (buEs K) ≤ 2 * υ + υ / 2 := by
  obtain ⟨n1, n2, n3, n4, n5, K0, n6⟩ := C.n
  have k0 := C.K0
  by_cases h : t ∈ Z g
  · refine (buQ0 _ _ fun x _ hx => ?_).trans_le (by linarith [C.υ0])
    rw [buR, ite_eq_left h, ite_eq_right (by unfold buEs at hx; omega)]
  · have h1 : ∀ x, buR K υ c Z t g x = buT K υ x := fun x => by
      rw [buR, ite_eq_right h, buP, ite_eq_left ht]
    have h2 := buT4 C.K0 C.υ0.le n2 n3 n4
    have h3 : (1 + ε / 14) / (K : ℝ) ≤ υ / 4 := by
      rw [div_le_iff₀ K0]
      have h4 := C.Kl
      have h5 : ε * β 3 * υ * K ≤ 1 * (υ * K) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_pos C.υ0 K0).le
        exact (mul_le_of_le_one_right C.ε0.le (C.β1 3)).trans (by linarith)
      linarith
    have h4 : buQ K (buR K υ c Z t g) (buEs K) =
        ∑ x : Fin (K + 1) with buEs K x.1, buT K υ x := by
      unfold buQ; exact sum_congr rfl fun x _ => h1 x
    rw [h4]; linarith

theorem bu_d_e1 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (t : V) (ht : c t = 4) :
    (#{g | buEs K (φ t g)} : ℝ) ≤ 3 * υ * M := by
  have h1 := (abs_le.1 (A.fd t none)).2
  have h2 := sum_le_sum fun g (_ : g ∈ (univ : Finset Γ)) => bu_es (Z := Z) C t ht g
  rw [sum_const, card_univ, D.nΓ, nsmul_eq_mul] at h2
  have h3 : (#{g | buEs K (φ t g)} : ℝ) = #{g | buD K (c t) none (φ t g)} := by
    congr 2
  have h4 : ∑ g, buQ K (buR K υ c Z t g) (buD K (c t) none) =
    ∑ g, buQ K (buR K υ c Z t g) (buEs K) := rfl
  rw [h4] at h1
  have h5 : e ≤ υ / 100 := by
    have h6 := C.ee 3
    have K1 : (100 : ℝ) ≤ K := by exact_mod_cast C.K0
    have h7 : 100 * e ≤ 100 * K ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) C.e0.le
    have h8 : ε * β 3 * υ ≤ 1 * υ := by
      refine mul_le_mul_of_nonneg_right ?_ C.υ0.le
      exact (mul_le_of_le_one_right C.ε0.le (C.β1 3)).trans (by linarith [C.n.2.2.2.2.1])
    linarith
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_right h5 M0
  have h7 := mul_nonneg C.υ0.le M0
  rw [h3]; linarith

theorem bu_d_e2 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (g : Γ) :
    (#{t | c t = 4 ∧ buEs K (φ t g)} : ℝ) ≤ 3 * υ * #{t | c t = 4} := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have h1 := (abs_le.1 (A.f1 C.M0 D.nΓ (buR1 C D.cl) none le_rfl (Nat.zero_le 3) g
    (.inr (.inr true)))).2
  have h2 := sum_le_sum fun t (ht : t ∈ buW H c a none 4 0) =>
    bu_es (Z := Z) C t (bu_mN.1 ht).1 g
  rw [sum_const, nsmul_eq_mul] at h2
  have e1 : buW H c a none 4 0 = univ.filter fun t => c t = 4 := by
    ext t; simp [bu_mN]
  have h3 : (#{t | c t = 4 ∧ buEs K (φ t g)} : ℝ) =
      #{t ∈ buW H c a none 4 0 | buE K (.inr (.inr true)) (φ t g)} := by
    rw [e1, filter_filter]
    congr 2
  have h4 : ∑ t ∈ buW H c a none 4 0, buQ K (buR K υ c Z t g) (buE K (.inr (.inr true))) =
    ∑ t ∈ buW H c a none 4 0, buQ K (buR K υ c Z t g) (buEs K) := rfl
  rw [h4] at h1
  rw [h3]
  have h5 : e ≤ υ / 100 * β 3 := by
    have h6 := C.ee 3
    have K1 : (100 : ℝ) ≤ K := by exact_mod_cast C.K0
    have h7 : 100 * e ≤ 100 * K ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) C.e0.le
    have h8 : ε * (β 3 * υ) ≤ 1 * (β 3 * υ) := by
      refine mul_le_mul_of_nonneg_right (by linarith [C.n.2.2.2.2.1]) ?_
      exact mul_nonneg (by linarith [C.εβ 3, C.ε0]) C.υ0.le
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 m0.le
  have h7 := mul_le_mul_of_nonneg_left D.Tn (by linarith [C.υ0] : 0 ≤ υ / 100)
  rw [e1] at h1 h2 ⊢
  have h8 : 0 ≤ υ * #{t | c t = 4} := mul_nonneg C.υ0.le (Nat.cast_nonneg _)
  linarith

theorem bu_d_it (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (t : V) (ht : c t = 4) :
    (γ - 3 * υ) * M ≤ (#{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} : ℝ) ∧
      (#{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} : ℝ) ≤ γ * M := by
  have h1 := bu_noZ D t
  rw [ht, buU, ite_eq_left rfl] at h1
  have h2 := bu_d_e1 C D A t ht
  rw [← h1]
  constructor
  · have h3 : (#{g | t ∉ Z g} : ℝ) ≤ #{g | 2 ≤ φ t g ∧ φ t g + 1 ≤ K} + #{g | buEs K (φ t g)} := by
      exact_mod_cast (card_le_card fun g hg => by
        have h4 := (mem_filter.1 hg).2
        rw [← bu_cero C D A] at h4
        have := (A.ps t g).1
        simp only [mem_filter, mem_univ, true_and, mem_union]
        unfold buEs; omega).trans (card_union_le _ _)
    linarith
  · exact_mod_cast card_le_card fun g hg => by
      have h4 := (mem_filter.1 hg).2
      simp only [mem_filter, mem_univ, true_and]
      rw [← bu_cero C D A]; omega

theorem bu_capas (D : BuDat m P M ϱ γ e β H c a Z) (R : V → Prop) [DecidablePred R] :
    ∑ v with c v ≤ 3 ∧ R v, (a v : ℝ) =
      ∑ j ∈ Icc 1 3, ∑ n ∈ Icc 1 3, (#{v ∈ buW H c a none j n | R v} : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 3) (g := c) fun v hv =>
    mem_Icc.2 ⟨(D.cl v).1, (mem_filter.1 hv).2.1⟩]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_Icc.1 hj
  have h1 : ∀ v, (a v : ℝ) = ∑ n ∈ Icc 1 3, if n ≤ a v then (1 : ℝ) else 0 := fun v => by
    have h2 := D.a3 v
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h3 : (Icc 1 3).filter (fun n => n ≤ a v) = Icc 1 (a v) := by
      ext n; simp only [mem_filter, mem_Icc]; omega
    rw [h3, Nat.card_Icc]; simp
  rw [sum_congr rfl fun v _ => h1 v, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  congr 2; ext v
  simp only [mem_filter, mem_univ, true_and, bu_mN]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h4⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, h1, h2⟩

theorem bu_al9 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (R : V → Prop) [DecidablePred R] {q : ℝ} (q0 : 0 ≤ q)
    (h : ∀ j, 1 ≤ j → j ≤ 3 → ∀ n ≤ 3,
      |(#{v ∈ buW H c a none j n | R v} : ℝ) - #(buW H c a none j n) * q| ≤ e * m) :
    ∑ v with c v ≤ 3 ∧ R v, (a v : ℝ) ≤ q * (2 * P) + P / 10 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have h1 : ∑ v with c v ≤ 3 ∧ True, (a v : ℝ) ≤ 2 * P := by
    have : (∑ v, a v : ℝ) = 2 * P := by exact_mod_cast D.su
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  rw [bu_capas D fun _ => True] at h1
  simp only [filter_true] at h1
  rw [bu_capas D R]
  have h2 : ∑ j ∈ Icc 1 3, ∑ n ∈ Icc 1 3, (#{v ∈ buW H c a none j n | R v} : ℝ) ≤
      ∑ j ∈ Icc 1 3, ∑ n ∈ Icc 1 3, ((#(buW H c a none j n) : ℝ) * q + e * m) :=
    sum_le_sum fun j hj => sum_le_sum fun n hn => by
      have := (abs_le.1 (h j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 n (mem_Icc.1 hn).2)).2
      linarith
  simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, Nat.card_Icc] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 q0
  have h4 : e ≤ 1 / 1000 := by
    have h6 := C.ee 3
    have K1 : (100 : ℝ) ≤ K := by exact_mod_cast C.K0
    have h7 : 100 * e ≤ 100 * K ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) C.e0.le
    have h8 := (C.lk 3).2.1
    have h9 : ε * β 3 ≤ ε := mul_le_of_le_one_right C.ε0.le (C.β1 3)
    linarith [C.n.2.2.2.2.1]
  have h5 := mul_le_mul_of_nonneg_right h4 m0.le
  have h6 : (m : ℝ) ≤ 8 * P := by exact_mod_cast C.mP
  push_cast at h2
  norm_num at h2
  linarith

theorem bu_med (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    {j n : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ 3) (b : Bool) (g : Γ) (v : V)
    (hv : v ∈ buW H c a none j n) :
    buQ K (buR K υ c Z v g) (buE K (.inr (.inl b))) = 1 / 2 := by
  have h2 := (bu_mN.1 hv).1
  rw [← buS2 C.K0 C.ev h1 h3 b, buQ]
  refine sum_congr ?_ fun x _ => ?_
  · ext x; rw [mem_filter, mem_filter]; exact Iff.rfl
  · rw [buR, ite_eq_right fun h => by have := D.ZT g v h; omega, buP, h2, ite_eq_right (by omega)]

theorem bu_d_t1 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (g : Γ) (b : Bool) :
    (∑ v with c v ≤ 3 ∧ ¬ buAl K b (φ v g), (a v : ℝ)) ≤ 11 / 10 * P := by
  refine (bu_al9 C D (fun v => ¬ buAl K b (φ v g)) (q := 1 / 2) (by norm_num)
    fun j h1 h3 n hn => ?_).trans (by linarith)
  have h := A.f1 C.M0 D.nΓ (buR1 C D.cl) none (by omega : j ≤ 4) hn g (.inr (.inl b))
  rw [sum_congr rfl fun v hv => bu_med C D h1 h3 b g v hv, sum_const, nsmul_eq_mul] at h
  have h4 : #{v ∈ buW H c a none j n | ¬ buAl K b (φ v g)} =
      #{v ∈ buW H c a none j n | buE K (.inr (.inl b)) (φ v g)} := by
    congr 1; ext v; rw [mem_filter, mem_filter]; exact Iff.rfl
  rw [h4]; exact h

theorem bu_d_t2 (C : BuCte m P M K θ ϱ ε υ γ e β lam) (D : BuDat m P M ϱ γ e β H c a Z)
    (A : BuAz K m M e H c a (buR K υ c Z) φ) (g g' : Γ) (b b' : Bool) (hg : g ≠ g') :
    (∑ v with c v ≤ 3 ∧ ¬ buAl K b (φ v g) ∧ ¬ buAl K b' (φ v g'), (a v : ℝ)) ≤ 3 / 5 * P := by
  refine (bu_al9 C D (fun v => ¬ buAl K b (φ v g) ∧ ¬ buAl K b' (φ v g')) (q := 1 / 4)
    (by norm_num) fun j h1 h3 n hn => ?_).trans (by linarith)
  have h := A.fa none j n g g' (.inr (.inl b)) (.inr (.inl b')) (by omega) hn hg
  rw [sum_congr rfl (g := fun _ => (1 / 4 : ℝ)) fun v hv => by
    rw [bu_med C D h1 h3 b g v hv, bu_med C D h1 h3 b' g' v hv]; norm_num, sum_const,
    nsmul_eq_mul] at h
  have h4 : #{v ∈ buW H c a none j n | ¬ buAl K b (φ v g) ∧ ¬ buAl K b' (φ v g')} =
      #{v ∈ buW H c a none j n | buE K (.inr (.inl b)) (φ v g) ∧
        buE K (.inr (.inl b')) (φ v g')} := by
    congr 1; ext v; rw [mem_filter, mem_filter]; exact Iff.rfl
  rw [h4]; exact h

end

section

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bu_nivd (C : BuCte m P M K θ ϱ ε υ γ e β lam) {V Γ : Type} [Fintype V] [Fintype Γ]
    {H : SimpleGraph V} {c a : V → ℕ} {Z : Γ → Finset V} (D : BuDat m P M ϱ γ e β H c a Z) :
    ∃ φ : V → Γ → ℕ, BuNiv H c a φ m P M K ϱ ε υ γ β lam ∧ ∀ v g, φ v g = 0 ↔ v ∈ Z g := by
  obtain ⟨φ, f1, f2, f3, f4⟩ := bu_azar C H c a D.nV D.nΓ (buR K υ c Z) (buR0 C) (buR1 C D.cl)
  have A : BuAz K m M e H c a (buR K υ c Z) φ := ⟨f1, f2, f3, f4⟩
  exact ⟨φ, {
    nV := D.nV
    nΓ := D.nΓ
    cl := D.cl
    rg := fun v g hv => bu_rg C D A v g hv
    rT := fun v g => (A.ps v g).1
    sz := D.sz
    av := fun s v hsv hs hc => bu_d_av C D A s v hsv hs hc
    ex := fun s hs => bu_d_ex C D A s hs
    oo := fun s v hs hc => bu_d_oo C D A s v hs hc
    ca := fun s hs σ hσ => bu_d_ca C D A s hs σ hσ
    pa := fun s hs σ σ' h h' hne => bu_d_pa C D A s hs σ σ' h h' hne
    me := fun s hs σ hσ => bu_d_me C D A s hs σ hσ
    mi := fun s hs σ hσ => bu_d_mi C D A s hs σ hσ
    ct := fun v i g x hi => bu_d_ct C D A v i g x hi
    c3 := fun t _ g x h2 h3 => bu_d_c3 C D A t g x h2 h3
    e1 := fun t ht => bu_d_e1 C D A t ht
    e2 := fun g => bu_d_e2 C D A g
    it := fun t ht => bu_d_it C D A t ht
    t1 := fun g b => bu_d_t1 C D A g b
    t2 := fun g g' b b' hg => bu_d_t2 C D A g g' b b' hg }, bu_cero C D A⟩

theorem buCl4 {V : Type} {T S₁ S₂ : Finset V} {v : V} : buCl T S₁ S₂ v = 4 ↔ v ∈ T := by
  unfold buCl; split_ifs <;> simp_all

theorem bu_dat (C : BuCte m P M K θ ϱ ε υ γ e β lam) {Q r L : ℕ} (hr : 1 ≤ r) (hQ : 4 * r ≤ Q)
    (hγ : γ = 1 - r / Q) (hM : M = Q * L)
    {V : Type} [Fintype V] (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ)
    (Z : Fin Q → Finset V) (D : Masa H T S₁ S₂ a k m P Q r Z (β 1) (β 2) (β 3) θ ϱ) :
    BuDat m P M ϱ γ e β H (buCl T S₁ S₂) a fun g : Fin Q × Fin L => Z g.1 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast C.m0
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have b0 : ∀ i, 0 < β i := fun i => by linarith [C.εβ i, C.ε0]
  have hT : ∀ v, buCl T S₁ S₂ v ≤ 3 → v ∉ T := fun v h h' => by
    rw [← buCl4 (S₁ := S₁) (S₂ := S₂)] at h'; omega
  have γr : 1 - γ = r / Q := by rw [hγ]; ring
  exact {
    nV := D.tam
    nΓ := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hM]
    cl := fun v => by unfold buCl; split_ifs <;> omega
    ZT := fun g v hv => buCl4.2 (D.Zs g.1 hv)
    Zg := fun s hs g => by
      have h := (D.par s (hT s hs) g.1).trans C.pm
      have e1 : #{t ∈ buW H (buCl T S₁ S₂) a (some s) 4 0 | t ∈ Z g.1} =
          #{t ∈ Z g.1 | H.Adj s t} := by
        congr 1; ext t
        simp only [mem_filter, bu_mW, buCl4]
        constructor
        · rintro ⟨⟨h1, -, -⟩, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h2, D.Zs _ h1, Nat.zero_le _⟩, h1⟩
      have e2 : #(buW H (buCl T S₁ S₂) a (some s) 4 0) = #{t ∈ T | H.Adj s t} := by
        congr 1; ext t
        simp only [mem_filter, bu_mW, buCl4]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, Nat.zero_le _⟩
      rw [e1, e2, γr]; exact h
    Zn := fun t ht => by
      have h := D.Zr t (buCl4.1 ht)
      have e1 : (univ.filter fun g : Fin Q × Fin L => t ∈ Z g.1) =
          (univ.filter fun q => t ∈ Z q) ×ˢ univ := by ext g; simp
      rw [e1, card_product, h, card_univ, Fintype.card_fin, γr, hM]
      push_cast; field_simp
    dg := fun s hs => by
      have h0 := hT s hs
      have key : ∀ F : Finset V, (∀ u ∈ F, H.Adj s u ∧ buCl T S₁ S₂ s < buCl T S₁ S₂ u) →
          (#F : ℝ) ≤ #{u | H.Adj s u ∧ buCl T S₁ S₂ s < buCl T S₁ S₂ u} := fun F hF => by
        exact_mod_cast card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, hF u hu⟩
      by_cases h1 : s ∈ S₁
      · have e1 : buCl T S₁ S₂ s = 1 := by simp [buCl, h0, h1]
        rw [show β (buCl T S₁ S₂ s) = β 1 by rw [e1]]
        refine (D.v1 s h1).trans (key _ fun u hu => ?_)
        obtain ⟨-, h2, h3, h4⟩ := mem_filter.1 hu
        refine ⟨h4, ?_⟩
        rw [e1]; unfold buCl; rw [ite_eq_right h2, ite_eq_right h3]; split_ifs <;> omega
      · by_cases h2 : s ∈ S₂
        · have e1 : buCl T S₁ S₂ s = 2 := by simp [buCl, h0, h1, h2]
          rw [show β (buCl T S₁ S₂ s) = β 2 by rw [e1]]
          refine (D.v2 s h2).trans (key _ fun u hu => ?_)
          obtain ⟨-, h3, h4, h5, h6⟩ := mem_filter.1 hu
          refine ⟨h6, ?_⟩
          rw [e1]; unfold buCl
          rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]; omega
        · have e1 : buCl T S₁ S₂ s = 3 := by simp [buCl, h0, h1, h2]
          rw [show β (buCl T S₁ S₂ s) = β 3 by rw [e1]]
          refine (D.v3 s h0 h1 h2).trans (key _ fun u hu => ?_)
          obtain ⟨h3, h4⟩ := mem_filter.1 hu
          refine ⟨h4, ?_⟩
          rw [e1, buCl4.2 h3]; omega
    sz := fun i hi => by
      have key : ∀ F : Finset V, (∀ v, buCl T S₁ S₂ v = i → v ∈ F) →
          (#{v | buCl T S₁ S₂ v = i} : ℝ) ≤ #F := fun F hF => by
        exact_mod_cast card_le_card fun u hu => hF u (mem_filter.1 hu).2
      have h1 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h1 with rfl | rfl | rfl
      · refine (key ∅ fun v h => ?_).trans ?_
        · unfold buCl at h; split_ifs at h
        · rw [card_empty, Nat.cast_zero]
          exact mul_nonneg (mul_nonneg C.ϱ0.le (b0 0).le) m0.le
      · refine (key S₁ fun v h => ?_).trans D.c1
        unfold buCl at h; split_ifs at h <;> first | assumption | omega
      · refine (key S₂ fun v h => ?_).trans D.c2
        unfold buCl at h; split_ifs at h <;> first | assumption | omega
    a3 := D.a3
    su := D.suma
    Tn := by
      have e1 : (univ.filter fun t => buCl T S₁ S₂ t = 4) = T := by
        ext t; simp [buCl4]
      rw [e1]
      by_cases h : ∃ s, s ∉ T ∧ s ∉ S₁ ∧ s ∉ S₂
      · obtain ⟨s, h1, h2, h3⟩ := h
        exact (D.v3 s h1 h2 h3).trans (by exact_mod_cast card_le_card (filter_subset _ _))
      · push Not at h
        exfalso
        have h2 : ∀ s ∈ S₂, False := fun s hs => by
          have h3 := D.v2 s hs
          rw [filter_false_of_mem fun u _ hu => hu.2.2.1 (h u hu.1 hu.2.1), card_empty,
            Nat.cast_zero] at h3
          have := mul_pos (b0 2) m0
          linarith
        have h1 : ∀ s ∈ S₁, False := fun s hs => by
          have h3 := D.v1 s hs
          rw [filter_false_of_mem fun u _ hu => h2 u (h u hu.1 hu.2.1), card_empty,
            Nat.cast_zero] at h3
          have := mul_pos (b0 1) m0
          linarith
        have h3 : ∀ v, v ∈ T := fun v => by
          by_contra hv
          exact h2 v (h v hv fun hv' => h1 v hv')
        have h4 : ∑ v, a v ≤ #T * 3 := by
          rw [show T = univ from eq_univ_iff_forall.2 h3]
          exact sum_le_card_nsmul _ _ _ fun v _ => D.a3 v
        have := D.suma
        have := D.hT
        have := D.P1
        have := C.m0
        omega }

theorem bu_niv (C : BuCte m P M K θ ϱ ε υ γ e β lam) {Q r L : ℕ} (hr : 1 ≤ r) (hQ : 4 * r ≤ Q)
    (hγ : γ = 1 - r / Q) (hM : M = Q * L)
    {V : Type} [Fintype V] (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ)
    (Z : Fin Q → Finset V) (D : Masa H T S₁ S₂ a k m P Q r Z (β 1) (β 2) (β 3) θ ϱ) :
    ∃ φ : V → Fin Q × Fin L → ℕ, BuNiv H (buCl T S₁ S₂) a φ m P M K ϱ ε υ γ β lam ∧
      ∀ v g, φ v g = 0 ↔ v ∈ Z g.1 :=
  bu_nivd C (bu_dat C hr hQ hγ hM H T S₁ S₂ a k Z D)

end

section

theorem bv_reparte {Γ : Type} [Fintype Γ] (k : ℕ) (S : Finset Γ) (hS : S.Nonempty) :
    ∃ f : Γ → ℕ, ∑ g, f g = k ∧ (∀ g ∉ S, f g = 0) ∧ ∀ g ∈ S, |(f g : ℝ) - k / #S| ≤ 1 := by
  have c0 := hS.card_pos
  obtain ⟨f, h1, h2⟩ := even_split (Γ := S) k (by simpa using c0)
  refine ⟨fun g => if h : g ∈ S then f ⟨g, h⟩ else 0, ?_, fun g hg => by simp [hg], fun g hg => ?_⟩
  · rw [← h1, ← sum_subset (subset_univ S) fun g _ hg => by simp [hg], ← sum_attach S,
      univ_eq_attach]
    exact sum_congr rfl fun x _ => by simp
  · have h3 := h2 ⟨g, hg⟩
    rw [Fintype.card_coe] at h3
    simp only [hg, dite_true]
    have c1 : (0 : ℝ) < #S := by exact_mod_cast c0
    have h4 : ((k / #S : ℕ) : ℝ) ≤ k / #S := Nat.cast_div_le
    have h5 : (k : ℝ) / #S ≤ (k / #S : ℕ) + 1 := by
      rw [div_le_iff₀ c1]
      have := Nat.div_add_mod k #S
      have := Nat.mod_lt k c0
      have h6 : k ≤ (k / #S + 1) * #S := by rw [add_mul, one_mul, mul_comm]; omega
      exact_mod_cast h6
    have h6 : ((k / #S : ℕ) : ℝ) ≤ f ⟨g, hg⟩ := by exact_mod_cast h3.1
    have h7 : (f ⟨g, hg⟩ : ℝ) ≤ (k / #S : ℕ) + 1 := by exact_mod_cast h3.2
    rw [abs_le]
    constructor <;> linarith

theorem bv_cl {V : Type} (T S₁ S₂ : Finset V) (v : V) :
    (buCl T S₁ S₂ v = 4 ↔ v ∈ T) ∧ (buCl T S₁ S₂ v ≤ 3 ↔ v ∉ T) := by
  unfold buCl
  split_ifs <;> simp_all

variable {m P M K : ℕ} {θ ϱ ε υ γ e : ℝ} {β lam : ℕ → ℝ}

theorem bv_T (C : BuCte m P M K θ ϱ ε υ γ e β lam) {Q r : ℕ} {V : Type} [Fintype V]
    (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ) (Z : Fin Q → Finset V)
    (D : Masa H T S₁ S₂ a k m P Q r Z (β 1) (β 2) (β 3) θ ϱ) : β 3 * m ≤ #T := by
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  by_cases h : ∃ s, s ∉ T ∧ s ∉ S₁ ∧ s ∉ S₂
  · obtain ⟨s, h1, h2, h3⟩ := h
    refine (D.v3 s h1 h2 h3).trans ?_
    exact_mod_cast card_filter_le _ _
  · exfalso
    push Not at h
    have h1 : (univ : Finset V) ⊆ T ∪ S₁ ∪ S₂ := fun v _ => by
      have := h v
      simp only [mem_union]; tauto
    have h2 : 2 * P ≤ (#T + #S₁ + #S₂) * 3 := by
      rw [← D.suma]
      refine (sum_le_card_nsmul _ _ 3 fun v _ => D.a3 v).trans ?_
      rw [smul_eq_mul]
      gcongr
      exact (card_le_card h1).trans ((card_union_le _ _).trans (by gcongr; exact card_union_le _ _))
    have h3 : (2 : ℝ) * P ≤ (#T + #S₁ + #S₂) * 3 := by exact_mod_cast h2
    have h4 : (100 : ℝ) * #T ≤ m := by exact_mod_cast D.hT
    have h5 : (m : ℝ) ≤ 8 * P := by exact_mod_cast C.mP
    have h6 : ϱ ≤ 1 / 50000 := by
      have := C.ϱθ
      have : θ * β 3 ≤ 1 * 1 := mul_le_mul C.θ1 (C.β1 3) (by have := C.εβ 3; have := C.ε0; linarith)
        (by norm_num)
      linarith
    have h7 : ∀ i, ϱ * β i * m ≤ 1 / 50000 * 1 * m := fun i => by
      have := C.β1 i
      have := C.εβ i
      have := C.ε0
      have : 0 ≤ β i := by linarith
      gcongr
    have := D.c1
    have := D.c2
    have := h7 1
    have := h7 2
    linarith

theorem bv_num {U θ υ t p b : ℝ} (hU : 1000000 ≤ U) (t0 : 0 ≤ t) (θ0 : 0 < θ) (hυ : 1000 * υ ≤ θ)
    (hp : U / 8 - 1 ≤ p) (hb : 63 * θ * t ≤ b) :
    t * (6 * θ * U) + 2 * U * (3 * υ * t) ≤ p * b := by
  have h1 : (U / 8 - 1) * (63 * θ * t) ≤ p * b := by
    have : 0 ≤ 63 * θ * t := by positivity
    have : 0 ≤ U / 8 - 1 := by linarith
    exact mul_le_mul hp hb (by positivity) (by linarith)
  have h2 : 1000 * υ * (U * t) ≤ θ * (U * t) := by gcongr
  have h3 : 1000000 * (θ * t) ≤ U * (θ * t) := by gcongr
  nlinarith

theorem bv_core (C : BuCte m P M K θ ϱ ε υ γ e β lam) {Q r L : ℕ} (hr : 1 ≤ r) (hQ : 4 * r ≤ Q)
    (hγ : γ = 1 - r / Q) (hM : M = Q * L) (hL : (L : ℝ) ≤ (m : ℝ) ^ (1 / 10 : ℝ))
    {V : Type} [Fintype V] (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ)
    (Z : Fin Q → Finset V) (D : Masa H T S₁ S₂ a k m P Q r Z (β 1) (β 2) (β 3) θ ϱ) :
    ∃ (q : Fin P → Fin Q) (X Y : Fin P → List V) (C : Fin P → List (List V)),
      Hebras H T a k m P Q Z θ q X Y C := by
  obtain ⟨φ, N, hz⟩ := bu_niv C hr hQ hγ hM H T S₁ S₂ a k Z D
  obtain ⟨u1, M0, K0, m0, U0, ε1⟩ := C.u
  have T1 := bv_T C H T S₁ S₂ a k Z D
  have c4 := fun v => (bv_cl T S₁ S₂ v).1
  have c3 := fun v => (bv_cl T S₁ S₂ v).2
  obtain ⟨c, hc⟩ : ∃ c, c = buCl T S₁ S₂ := ⟨_, rfl⟩
  rw [← hc] at N c4 c3
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = m / M := ⟨_, rfl⟩
  rw [← hU] at u1 U0
  have ε0 := C.ε0
  have ϱ0 := C.ϱ0
  have θ0 := C.θ0
  have υ0 := C.υ0
  have β0 : ∀ i, 0 < β i := fun i => by have := C.εβ i; linarith
  have ϱθ : 50000 * ϱ ≤ θ := C.ϱθ.trans (mul_le_of_le_one_right θ0.le (C.β1 3))
  have εϱ := C.εϱ
  have υε := C.υε
  have εs : ε ≤ 1 / 5000000 := by have := C.θ1; linarith
  have U1 : 1000000 ≤ U := by
    by_contra h
    have : ε * U ≤ 1 / 5000000 * 1000000 := by gcongr; linarith
    linarith
  have mU : (m : ℝ) = M * U := by rw [hU]; field_simp
  have cΓ : Fintype.card (Fin Q × Fin L) = M := N.nΓ
  have uM : #(univ : Finset (Fin Q × Fin L)) = M := by rw [card_univ, cΓ]
  have hne : (univ : Finset (Fin Q × Fin L)).Nonempty :=
    card_pos.1 (by rw [uM]; have := C.M0; omega)
  obtain ⟨p, p1, -, p2⟩ := bv_reparte P (univ : Finset (Fin Q × Fin L)) hne
  rw [uM] at p2
  replace p2 := fun g => p2 g (mem_univ g)
  have PM : (P : ℝ) / M ≤ U ∧ U / 8 ≤ P / M := by
    have h1 : (P : ℝ) ≤ m := by exact_mod_cast C.Pm
    have h2 : (m : ℝ) ≤ 8 * P := by exact_mod_cast C.mP
    rw [hU]
    refine ⟨by gcongr, ?_⟩
    rw [div_div, mul_comm, ← div_div]
    gcongr; linarith
  have pU : ∀ g, U / 8 - 1 ≤ (p g : ℝ) ∧ (p g : ℝ) ≤ 2 * U := fun g => by
    have := abs_le.1 (p2 g); constructor <;> linarith [PM.1, PM.2]
  have hk : ∀ v, ∃ f : Fin Q × Fin L → ℕ, ∑ g, f g = k v ∧
      (v ∉ T → ∀ g, |(f g : ℝ) - k v / M| ≤ 1) ∧
      (v ∈ T → (∀ g, ¬ (2 ≤ φ v g ∧ φ v g + 1 ≤ K) → f g = 0) ∧
        ∀ g, 2 ≤ φ v g → φ v g + 1 ≤ K →
          |(f g : ℝ) - k v / #{g' | 2 ≤ φ v g' ∧ φ v g' + 1 ≤ K}| ≤ 1) := fun v => by
    by_cases hv : v ∈ T
    · have h1 : (univ.filter fun g => 2 ≤ φ v g ∧ φ v g + 1 ≤ K).Nonempty := by
        have h2 := (N.it v ((c4 v).2 hv)).1
        have h3 : 0 < (γ - 3 * υ) * M := by
          have := C.γ0
          have : 0 < γ - 3 * υ := by linarith
          positivity
        exact card_pos.1 (by exact_mod_cast h3.trans_le h2)
      obtain ⟨f, f1, f2, f3⟩ := bv_reparte (k v) _ h1
      exact ⟨f, f1, fun h => absurd hv h, fun _ => ⟨fun g hg => f2 g (by simpa using hg),
        fun g h2 h3 => f3 g (mem_filter.2 ⟨mem_univ g, h2, h3⟩)⟩⟩
    · obtain ⟨f, f1, -, f3⟩ := bv_reparte (k v) (univ : Finset (Fin Q × Fin L)) hne
      rw [uM] at f3
      exact ⟨f, f1, fun _ g => f3 g (mem_univ g), fun h => absurd h hv⟩
  choose kk k1 k2 k3 using hk
  have cT : univ.filter (fun v => c v = 4) = T := by ext v; simp [c4]
  have hT4 : ∀ u v, H.Adj u v → c u = 4 → c v ≠ 4 := fun u v h h1 h2 =>
    D.ind u ((c4 u).1 h1) v ((c4 v).1 h2) h
  obtain ⟨τ, t1, t2, t3⟩ := bu_tokens C H c a φ N p p1 p2 D.a3 D.suma (by rw [cT]; exact D.hT)
  have hd : ∀ v, c v ≤ 3 → H.degree v + a v + 2 * k v = 2 * P := fun v hv =>
    D.exS v ((c3 v).1 hv)
  have hb : ∀ v, c v ≤ 3 → β (c v) * m ≤ (#{u | H.Adj v u ∧ c v < c u} : ℝ) := fun v hv => by
    have hv' := (c3 v).1 hv
    by_cases h1 : v ∈ S₁
    · have h2 : c v = 1 := by rw [hc]; simp [buCl, hv', h1]
      rw [h2]
      refine (D.v1 v h1).trans ?_
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      refine ⟨hu.2.2, ?_⟩
      rw [hc]; simp only [buCl, hu.1, hu.2.1, ite_false]; split_ifs <;> norm_num
    by_cases h2 : v ∈ S₂
    · have h3 : c v = 2 := by rw [hc]; simp [buCl, hv', h1, h2]
      rw [h3]
      refine (D.v2 v h2).trans ?_
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      refine ⟨hu.2.2.2, ?_⟩
      rw [hc]; simp [buCl, hu.1, hu.2.1, hu.2.2.1]
    · have h3 : c v = 3 := by rw [hc]; simp [buCl, hv', h1, h2]
      rw [h3]
      refine (D.v3 v hv' h1 h2).trans ?_
      refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.2, by rw [(c4 u).2 hu.1]; norm_num⟩
  have k2' : ∀ v g, c v ≤ 3 → |(kk v g : ℝ) - k v / M| ≤ 1 := fun v g hv => k2 v ((c3 v).1 hv) g
  obtain ⟨G₁, I₁⟩ := bu_libres C H c a φ N hT4 τ kk p
  obtain ⟨G₂, w₂, I₂, -⟩ := bu_paso C H c a k φ N τ kk p p1 p2 D.a3 hd hb t1 t3
    (fun v _ => k1 v) k2' 1 le_rfl (by norm_num) G₁ I₁
  obtain ⟨G₃, w₃, I₃, -⟩ := bu_paso C H c a k φ N τ kk p p1 p2 D.a3 hd hb t1 t3
    (fun v _ => k1 v) k2' 2 (by norm_num) (by norm_num) G₂ I₂
  obtain ⟨G, w, I, W⟩ := bu_paso C H c a k φ N τ kk p p1 p2 D.a3 hd hb t1 t3
    (fun v _ => k1 v) k2' 3 (by norm_num) le_rfl G₃ I₃
  rw [ite_eq_left rfl] at W
  have fin := fun t (ht : t ∈ T) σ h0 => bu_final C H c a k φ N hT4 τ kk p p2 D.a3 t1
    (fun t ht => by rw [hγ]; exact D.exT1 t ((c4 t).1 ht))
    (fun t ht => by rw [hγ]; exact D.exT2 t ((c4 t).1 ht))
    (fun t g ht => (k3 t ((c4 t).1 ht)).1 g) (fun t g ht => (k3 t ((c4 t).1 ht)).2 g)
    G w I W t ((c4 t).2 ht) σ h0
  rw [← hU] at fin
  have def1 : ∀ t ∈ T, ∀ σ : (Fin Q × Fin L) × Bool, φ t σ.1 ≠ 0 →
      ((p σ.1 - (buLt H φ G t σ + τ t σ + kk t σ.1) : ℕ) : ℝ) ≤
        6 * θ * U + if buEs K (φ t σ.1) then 2 * U else 0 := fun t ht σ h0 => by
    obtain ⟨h1, h2⟩ := fin t ht σ h0
    rw [Nat.cast_sub h1]
    push_cast
    have h3 : (0 : ℝ) ≤ τ t σ := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ kk t σ.1 := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ buLt H φ G t σ := Nat.cast_nonneg _
    have h6 : 0 ≤ 6 * θ * U := by positivity
    split_ifs with h
    · linarith [(pU σ.1).2]
    · linarith [h2 h]
  obtain ⟨b, hb'⟩ : ∃ b : ℕ, b = ⌈63 * θ * (#T : ℝ)⌉₊ := ⟨_, rfl⟩
  have T0 : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  have T2 : 1000 ≤ θ * #T := by
    have h1 : θ * (β 3 * m) ≤ θ * #T := by gcongr
    have h2 : 50000 * ϱ * m ≤ θ * β 3 * m := mul_le_mul_of_nonneg_right C.ϱθ m0.le
    have h3 : 100 * ε * m ≤ ϱ * m := by gcongr
    have h4 := C.mM
    have h5 : (100 : ℝ) ≤ M := by exact_mod_cast C.M0
    linarith
  have hZ0 : ∀ v ∉ T, ∀ g, φ v g ≠ 0 := fun v hv g h => hv (D.Zs _ ((hz v g).1 h))
  have adj : ∀ u v, H.Adj u v → ∃ b, buSt b (φ u (G u v)) (φ v (G u v)) := fun u v h =>
    I.ok u v h (by
      have h1 := N.cl u; have h2 := N.cl v; have h3 := hT4 u v h; omega)
  refine bu_junta (Γ := Fin Q × Fin L) (m := m) (K := K) H T a k Q Z Prod.fst p (fun _ => b) φ G τ kk
    C.ev p1 (fun g => ?_) (fun j => ?_) I.sy adj (fun u v h h0 => ?_) hz D.Zs t1 t2 t3 k1
    (fun v g h => ?_) (fun v hv σ => ?_) (fun v hv σ h0 => (fin v hv σ h0).1) (fun g => ?_)
    (fun _ => ?_) fun t ht => ?_
  · have := (pU g).1
    have : (0 : ℝ) < p g := by linarith
    exact_mod_cast this
  · have h1 : #(univ.filter fun g : Fin Q × Fin L => g.1 = j) = L := by
      rw [show (univ.filter fun g : Fin Q × Fin L => g.1 = j) = {j} ×ˢ univ by
        ext ⟨x, y⟩; simp [eq_comm], card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
    refine (sum_le_card_nsmul _ _ ((P : ℝ) / M + 1) fun g _ => ?_).trans ?_
    · linarith [(abs_le.1 (p2 g)).2]
    · rw [h1, nsmul_eq_mul, mul_add, mul_one]
      have h2 : (0 : ℝ) < Q * L := by
        have := M0; rw [hM] at this; exact_mod_cast this
      have h3 : (0 : ℝ) < Q := by
        have : 0 < Q := by omega
        exact_mod_cast this
      have h4 : (0 : ℝ) < L := pos_of_mul_pos_right h2 h3.le
      have h5 : (L : ℝ) * (P / M) = P / Q := by rw [hM]; push_cast; field_simp
      rw [h5]; linarith
  · obtain ⟨b', h1⟩ := adj u v h
    have h2 : v ∉ T := fun h' => D.ind u (D.Zs _ ((hz _ _).1 h0)) v h' h
    have h3 := N.rg v (G u v) ((c3 v).2 h2)
    have h4 := (c3 v).2 h2
    rw [h0] at h1
    cases b' <;> simp [buSt] at h1
    omega
  · by_cases hv : v ∈ T
    · exact (k3 v hv).1 g (by omega)
    · exact absurd h (hZ0 v hv g)
  · have h1 := (c3 v).2 hv
    exact I.ex v (by omega) h1 σ
  · have h1 : (univ.filter fun t => c t = 4 ∧ buEs K (φ t g)) =
        T.filter fun t => buEs K (φ t g) := by
      ext t; simp [c4]
    have h2 := N.e2 g
    rw [h1, cT] at h2
    have h3 : ((∑ t ∈ T with φ t g ≠ 0,
        (p g - (buLt H φ G t (g, false) + τ t (g, false) + kk t g)) : ℕ) : ℝ) ≤
          #T * (6 * θ * U) + 2 * U * (3 * υ * #T) := by
      push_cast [-Nat.cast_sub]
      calc _ ≤ ∑ t ∈ T with φ t g ≠ 0, (6 * θ * U + if buEs K (φ t g) then 2 * U else 0) :=
            sum_le_sum fun t ht => def1 t (mem_filter.1 ht).1 (g, false) (mem_filter.1 ht).2
        _ ≤ ∑ t ∈ T, (6 * θ * U + if buEs K (φ t g) then 2 * U else 0) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity
        _ = #T * (6 * θ * U) + 2 * U * #(T.filter fun t => buEs K (φ t g)) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
            ring
        _ ≤ _ := by gcongr
    have h4 := h3.trans (bv_num (b := b) U1 T0 θ0 (by linarith) (pU g).1
      (by rw [hb']; exact Nat.le_ceil _))
    exact_mod_cast h4
  · have h1 : (b : ℝ) < 63 * θ * #T + 1 := by
      rw [hb']; exact Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) θ0.le) T0)
    linarith
  · have h2 := N.e1 t ((c4 t).2 ht)
    push_cast [-Nat.cast_sub]
    calc _ ≤ ∑ σ : (Fin Q × Fin L) × Bool with φ t σ.1 ≠ 0,
          (6 * θ * U + if buEs K (φ t σ.1) then 2 * U else 0) :=
          sum_le_sum fun σ hσ => def1 t ht σ (mem_filter.1 hσ).2
      _ ≤ ∑ σ : (Fin Q × Fin L) × Bool, (6 * θ * U + if buEs K (φ t σ.1) then 2 * U else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity
      _ = 2 * ∑ g : Fin Q × Fin L, (6 * θ * U + if buEs K (φ t g) then 2 * U else 0) := by
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun g _ => ?_
          rw [Fintype.sum_bool]; ring
      _ = 2 * (M * (6 * θ * U) + #{g | buEs K (φ t g)} * (2 * U)) := by
          rw [sum_add_distrib, sum_const, uM, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ 2 * (M * (6 * θ * U) + 3 * υ * M * (2 * U)) := by gcongr
      _ = 12 * θ * m + 12 * υ * m := by rw [mU]; ring
      _ ≤ 100 * θ * m := by
          have : υ * m ≤ θ * m := by gcongr; linarith
          have : 0 < θ * m := by positivity
          linarith

theorem bu_une (β₂ β₃ θ : ℝ) (h2 : 0 < β₂) (h2' : β₂ ≤ 1) (h3 : 0 < β₃) (h3' : β₃ ≤ 1)
    (ht : 0 < θ) (ht' : θ ≤ 1) (Q r : ℕ) (hr : 1 ≤ r) (hQ : 4 * r ≤ Q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ β₁ : ℝ, 0 < β₁ → β₁ ≤ 1 → ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V]
      (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ) (m P : ℕ) (Z : Fin Q → Finset V),
      m₀ ≤ m → Masa H T S₁ S₂ a k m P Q r Z β₁ β₂ β₃ θ ρ →
      ∃ (q : Fin P → Fin Q) (X Y : Fin P → List V) (C : Fin P → List (List V)),
        Hebras H T a k m P Q Z θ q X Y C := by
  obtain ⟨ϱ, r0, h⟩ := bu_ctes β₂ β₃ θ h2 h2' h3 h3' ht ht' Q r hr hQ
  refine ⟨ϱ, r0, fun β₁ b0 b1 => ?_⟩
  obtain ⟨m₀, hm⟩ := h β₁ b0 b1
  refine ⟨m₀, fun V _ H T S₁ S₂ a k m P Z h0 D => ?_⟩
  obtain ⟨L, K, ε, υ, e, lam, hL, C⟩ := hm m P h0 D.P1 D.P2
  exact bv_core C hr hQ rfl rfl hL H T S₁ S₂ a k Z (by simpa using D)

end

section

theorem bulto (β₂ β₃ θ : ℝ) (h2 : 0 < β₂) (h2' : β₂ ≤ 1) (h3 : 0 < β₃) (h3' : β₃ ≤ 1)
    (ht : 0 < θ) (ht' : θ ≤ 1) (Q r : ℕ) (hr : 1 ≤ r) (hQ : 4 * r ≤ Q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ β₁ : ℝ, 0 < β₁ → β₁ ≤ 1 → ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V]
      (H : SimpleGraph V) (T S₁ S₂ : Finset V) (a k : V → ℕ) (m P : ℕ) (Z : Fin Q → Finset V),
      m₀ ≤ m → Masa H T S₁ S₂ a k m P Q r Z β₁ β₂ β₃ θ ρ →
      ∃ (q : Fin P → Fin Q) (X Y : Fin P → List V) (C : Fin P → List (List V)),
        Hebras H T a k m P Q Z θ q X Y C :=
  bu_une β₂ β₃ θ h2 h2' h3 h3' ht ht' Q r hr hQ

end

section

theorem liga_mono {V : Type} {R : V → V → Prop} {C B B' : Finset V} {z l l' : ℝ} {h : ℕ}
    (hz : 0 ≤ z) (hB : B ⊆ B') (hl : l' ≤ l) (H : Liga R C B z l h) : Liga R C B' z l' h := by
  intro u hu
  obtain ⟨A, h1, h2, h3⟩ := H u hu
  refine ⟨A, h1, fun i hi v hv => ?_, h3⟩
  refine (mul_le_mul_of_nonneg_right hl hz).trans ((h2 i hi v hv).trans ?_)
  exact_mod_cast card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hB hx.1, hx.2⟩

def Vale {V : Type} [Fintype V] (G : SimpleGraph V) (P : ℕ) (a : V → ℕ) : Prop :=
  (∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧ G.degree v + a v ≤ 2 * P) ∧ ∑ v, a v = 2 * P

theorem sin_tres {V : Type} [Fintype V] (G : SimpleGraph V) (P : ℕ) (a : V → ℕ) (ha : Vale G P a) :
    ∃ b, Vale G P b ∧ ((∀ v, b v ≤ 2) ∨ ∀ v, 1 ≤ b v ∨ G.degree v = 2 * P) := by
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ v, a v ^ 2 := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases h1 : ∀ v, a v ≤ 2
    · exact ⟨a, ha, Or.inl h1⟩
    by_cases h2 : ∀ v, 1 ≤ a v ∨ G.degree v = 2 * P
    · exact ⟨a, ha, Or.inr h2⟩
    push Not at h1 h2
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv, hv'⟩ := h2
    have huv : u ≠ v := fun h => by subst h; omega
    have hu3 : a u = 3 := by have := (ha.1 u).1; omega
    have hv0 : a v = 0 := by omega
    let b := Function.update (Function.update a u 1) v 2
    have b1 : b u = 1 := by simp [b, huv]
    have b2 : b v = 2 := by simp [b]
    have b3 : ∀ x, x ≠ u → x ≠ v → b x = a x := fun x hx hx' => by simp [b, hx, hx']
    have hs : ∀ f : ℕ → ℕ, ∑ x, f (b x) + (f 3 + f 0) = ∑ x, f (a x) + (f 1 + f 2) := fun f => by
      have h3 : ∀ c : V → ℕ, ∑ x, f (c x) = f (c u) + f (c v) + ∑ x ∈ univ \ {u, v}, f (c x) :=
        fun c => by rw [← sum_sdiff (subset_univ {u, v}), sum_pair huv, add_comm]
      rw [h3 b, h3 a, b1, b2, hu3, hv0,
        sum_congr rfl fun x hx => by
          rw [b3 x (fun h => by simp [h] at hx) (fun h => by simp [h] at hx)]]
      ring
    refine ih (∑ x, b x ^ 2) ?_ b ⟨fun x => ?_, ?_⟩ rfl
    · have := hs (· ^ 2)
      omega
    · by_cases hx : x = u
      · subst hx; have := ha.1 x; rw [b1]; omega
      by_cases hx' : x = v
      · subst hx'; have := ha.1 x; rw [b2]; omega
      rw [b3 x hx hx']; exact ha.1 x
    · have := hs id
      have h4 := ha.2
      simp only [id] at this
      omega

theorem datos (l : ℝ) (h : ℕ) (h0 : 0 < l) :
    ∃ n₂ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P : ℕ) (a : V → ℕ),
      n₂ ≤ Fintype.card V → Fintype.card V ≤ 2 * P + 1 →
      Liga G.Adj univ univ (Fintype.card V) l h → Vale G P a →
      ∃ b, Vale G P b ∧
        Liga G.Adj univ {v | 1 ≤ b v ∨ G.degree v = 2 * P} (Fintype.card V) (l / 64) h := by
  obtain ⟨m₀, hm⟩ := liga_azar l h h0
  refine ⟨m₀, fun V _ G P a hn hP hL ha => ?_⟩
  obtain ⟨b, hb, h1 | h1⟩ := sin_tres G P a ha
  · set E : Finset V := {v | (b v = 0 ∧ G.degree v ≠ 2 * P) ∨ b v = 2} with hE
    set D : Finset V := {v | b v = 2} with hD
    have hDE : D ⊆ E := fun v hv => by
      simp only [hE, hD, mem_filter, mem_univ, true_and] at hv ⊢; exact Or.inr hv
    have h2 : #E ≤ 2 * #D + 1 := by
      have h3 : ∑ v, (b v + if v ∈ E \ D then 1 else 0) ≤
          ∑ v, (1 + if v ∈ D then 1 else 0) := sum_le_sum fun v _ => by
        have h4 := h1 v
        have h5 : v ∈ D ↔ b v = 2 := by simp [hD]
        have h6 : v ∈ E ↔ (b v = 0 ∧ G.degree v ≠ 2 * P) ∨ b v = 2 := by simp [hE]
        simp only [mem_sdiff, h5, h6]
        split_ifs <;> omega
      rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, hb.2] at h3
      simp only [sum_const, card_univ, smul_eq_mul, mul_one, filter_univ_mem] at h3
      have := card_sdiff_add_card_eq_card hDE
      omega
    obtain ⟨E', e1, e2, e3⟩ := hm V G.Adj univ univ E #D (by simpa using hn)
      (by rw [card_univ]; omega)
      (subset_univ _) (subset_univ _) (card_le_card hDE) (by omega) (by simpa using hL)
    refine ⟨fun v => if v ∈ E then if v ∈ E' then 2 else 0 else b v, ⟨fun v => ?_, ?_⟩, ?_⟩
    · have h4 := hb.1 v
      by_cases h5 : v ∈ E
      · have h6 : (b v = 0 ∧ G.degree v ≠ 2 * P) ∨ b v = 2 := by simpa [hE] using h5
        simp only [h5, ite_true]
        split_ifs <;> omega
      · simpa only [h5, ite_false] using h4
    · have h5 : ∑ v ∈ E, (if v ∈ E' then 2 else 0) = ∑ v ∈ E, b v := by
        have h6 : ∀ F ⊆ E, ∑ v ∈ E, (if v ∈ F then 2 else 0) = 2 * #F := fun F hF => by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, filter_mem_eq_inter,
            inter_eq_right.2 hF]
        rw [h6 E' e1, e2, ← h6 D hDE]
        refine sum_congr rfl fun v hv => ?_
        have h7 : (b v = 0 ∧ G.degree v ≠ 2 * P) ∨ b v = 2 := by simpa [hE] using hv
        rcases h7 with h7 | h7 <;> simp [hD, h7]
      rw [← hb.2, ← sum_sdiff (subset_univ E), ← sum_sdiff (subset_univ E) (f := b)]
      congr 1
      · exact sum_congr rfl fun v hv => by rw [ite_eq_right (mem_sdiff.1 hv).2]
      · rw [← h5]; exact sum_congr rfl fun v hv => by rw [ite_eq_left hv]
    · refine liga_mono (Nat.cast_nonneg _) (fun v hv => ?_) le_rfl (by simpa using e3)
      rw [mem_filter]
      refine ⟨mem_univ v, ?_⟩
      rcases mem_union.1 hv with h5 | h5
      · have h6 := (mem_sdiff.1 h5).2
        have h7 : ¬ ((b v = 0 ∧ G.degree v ≠ 2 * P) ∨ b v = 2) := by simpa [hE] using h6
        simp only [h6, ite_false]
        omega
      · left; simp [e1 h5, h5]
  · refine ⟨b, hb, liga_mono (Nat.cast_nonneg _) (fun v _ => ?_) (by linarith) hL⟩
    rw [mem_filter]
    exact ⟨mem_univ v, h1 v⟩

theorem techo {V : Type} [Fintype V] (G : SimpleGraph V) (P : ℕ) (hP : Fintype.card V + 1 = 2 * P) :
    ∃ a, Vale G P a := by
  have h1 : (∑ v, G.degree v % 2) % 2 = 0 := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [← sum_nat_mod, this]; omega
  have h4 : ∑ v, G.degree v % 2 ≤ Fintype.card V := by
    have : ∑ v, G.degree v % 2 ≤ ∑ _v : V, 1 := sum_le_sum fun v _ => by omega
    simpa using this
  have h3 : ∑ v : V, (2 - G.degree v % 2) + ∑ v, G.degree v % 2 = 2 * Fintype.card V := by
    rw [← sum_add_distrib,
      sum_congr rfl fun v _ => show 2 - G.degree v % 2 + G.degree v % 2 = 2 by omega]
    simp [mul_comm]
  obtain ⟨a, a1, a2⟩ := lower univ ((∑ v : V, (2 - G.degree v % 2) - 2 * P) / 2)
    (fun v => 2 - G.degree v % 2) (2 * P)
    (by rw [sum_congr rfl fun v _ => show (2 - G.degree v % 2) % 2 = G.degree v % 2 by omega]
        omega) (by omega)
  refine ⟨a, fun v => ?_, a2⟩
  have := a1 v
  have := G.degree_lt_card_verts v
  omega

theorem caminos_de_listas {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (L : Fin k → List V)
    (h1 : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length)
    (h2 : ∀ x y, ∑ i, ed s(x, y) (L i) = if G.Adj x y then 1 else 0) :
    ∃ (a b : Fin k → V) (w : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ (∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges) ∧
        ∀ i, (L i).head? = some (a i) ∧ (L i).getLast? = some (b i) := by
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
  refine ⟨a, b, w, fun i => ⟨?_, ?_⟩, fun e he => ?_, fun i => ?_⟩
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
  · rw [← h3]
    exact ⟨by rw [List.head?_eq_some_head (w i).support_ne_nil, Walk.head_support],
      by rw [List.getLast?_eq_some_getLast (w i).support_ne_nil, Walk.getLast_support]⟩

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

theorem grado [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ u, if G.Adj v u then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_filter]; congr 1; ext; simp

end Cadena

theorem cota_exp (K : ℕ) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    (m : ℝ) ^ (4 / 5 : ℝ) ≤ 2 * (2 * m) ∧
      (m : ℝ) ^ K * (2 * Real.exp (-(((m : ℝ) ^ (4 / 5 : ℝ)) ^ 2 / (4 * (2 * m))))) < 1 := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (5 * K)
  have h2 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 5 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (h3.and (h2.eventually_ge_atTop 3))
  refine ⟨max m₀ 1, le_max_right _ _, fun m hm' => ?_⟩
  obtain ⟨a1, a2⟩ := hm m ((le_max_left _ _).trans hm')
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm'
  have m0 : (0 : ℝ) ≤ m := by linarith
  simp only [Function.comp] at a1
  obtain ⟨x, hx⟩ : ∃ x, x = (m : ℝ) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  rw [← hx] at a1 a2
  have x5 : x ^ 5 = m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul m0]; norm_num
  have x4 : (m : ℝ) ^ (4 / 5 : ℝ) = x ^ 4 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul m0]; norm_num
  have x0 : 0 < x := by linarith
  rw [x4, ← x5]
  constructor
  · nlinarith [pow_pos x0 4]
  · have e1 : (x ^ 4) ^ 2 / (4 * (2 * x ^ 5)) = x ^ 3 / 8 := by field_simp; ring
    have e2 : x ≤ x ^ 3 / 8 := by nlinarith [mul_nonneg x0.le (by nlinarith : (0 : ℝ) ≤ x ^ 2 - 8)]
    have e3 : Real.exp (-(x ^ 3 / 8)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    rw [e1, ← pow_mul]
    have := mul_le_mul_of_nonneg_left e3 (pow_nonneg x0.le (5 * K))
    linarith

theorem azar (K : ℕ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ (V A J : Type) [Fintype V] [Fintype A] [Fintype J] (p : A → ℝ) (F : J → Finset V)
      (S : J → Finset A), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → Fintype.card V ≤ 2 * m →
      Fintype.card J ≤ m ^ K → ∃ w : V → A, (∀ v, 0 < p (w v)) ∧
        ∀ j, |(#{v ∈ F j | w v ∈ S j} : ℝ) - #(F j) * ∑ a ∈ S j, p a| ≤ (m : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨m₀, m1, H⟩ := cota_exp K
  refine ⟨m₀, fun m hm V A J _ _ _ p F S p0 p1 hV hJ => ?_⟩
  obtain ⟨h1, h2⟩ := H m hm
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hV' : (Fintype.card V : ℝ) ≤ 2 * m := by exact_mod_cast hV
  let X : J → V → A → ℝ := fun j v a => if v ∈ F j ∧ a ∈ S j then 1 else 0
  have s1 : ∀ j, ∑ a ∈ S j, p a ≤ 1 := fun j => by
    rw [← p1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => p0 a
  have s0 : ∀ j, 0 ≤ ∑ a ∈ S j, p a := fun j => sum_nonneg fun a _ => p0 a
  have mean : ∀ j, ∑ v, ∑ a, p a * X j v a = #(F j) * ∑ a ∈ S j, p a := fun j => by
    have : ∀ v, ∑ a, p a * X j v a = if v ∈ F j then ∑ a ∈ S j, p a else 0 := fun v => by
      by_cases h : v ∈ F j <;> simp [X, h]
    simp only [this]
    rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul]
  obtain ⟨w, w1, w2⟩ := exists_good (fun _ : V => p) (fun _ => p0) (fun _ => p1) (J := J)
    (fun j w => (m : ℝ) ^ (4 / 5 : ℝ) ≤ |∑ v, X j v (w v) - ∑ v, ∑ a, p a * X j v a|)
    (2 * Real.exp (-(((m : ℝ) ^ (4 / 5 : ℝ)) ^ 2 / (4 * (2 * m))))) (fun j =>
      chernoff (fun _ : V => p) (fun _ => p0) (fun _ => p1) (X j)
        (fun u b => by simp only [X]; split_ifs <;> simp)
        (fun u b => by simp only [X]; split_ifs <;> simp) (2 * m) _ (by positivity)
        ((mean j).trans_le (by
          have h3 : (#(F j) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
          calc _ ≤ (#(F j) : ℝ) * 1 := mul_le_mul_of_nonneg_left (s1 j) (Nat.cast_nonneg _)
            _ ≤ _ := by linarith)) (by positivity) h1)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)) h2)
  refine ⟨w, fun v => ?_, fun j => ?_⟩
  · refine (p0 _).lt_of_ne fun h => ?_
    rw [prod_eq_zero (mem_univ v) h.symm] at w1
    exact lt_irrefl _ w1
  · have h3 := (not_le.1 (w2 j)).le
    rw [mean] at h3
    have h4 : ∑ v, X j v (w v) = #{v ∈ F j | w v ∈ S j} := by
      rw [card_filter, Nat.cast_sum, ← sum_subset (subset_univ (F j))]
      · exact sum_congr rfl fun v hv => by simp [X, hv]
      · intro v _ hv; simp [X, hv]
    rwa [h4] at h3

end

section

def une {V : Type*} : List V → List (List V) → List V → (ℕ → List V) → List V
  | A, [], X, f => A ++ (f 0 ++ X)
  | A, B :: C, X, f => A ++ (f 0 ++ une B C X fun j => f (j + 1))

structure Haz {V : Type} [Fintype V] (G H : SimpleGraph V) (T : Finset V) (a : V → ℕ) {P : ℕ}
    (L : Fin P → List V) : Prop where
  no : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length
  pu : ∀ v, ∑ i, en (some v) (L i) = a v
  si : ∀ x y, H.Adj x y → ∑ i, ed s(x, y) (L i) = 1
  nq : ∀ x y, ¬ H.Adj x y → ∑ i, ed s(x, y) (L i) ≤ if G.Adj x y ∧ x ∈ T ∧ y ∈ T then 1 else 0

def resto {V : Type*} (G : SimpleGraph V) (T U : Finset V) (S : V → V → ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x ∈ T ∧ y ∈ T) ∧ ¬ (x ∈ U ∧ y ∈ T) ∧ ¬ (y ∈ U ∧ x ∈ T) ∧
    S x y = 0 ∧ S y x = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.1 h'.symm, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2,
    h.2.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

structure Marco {V : Type} [Fintype V] (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ)
    (a k : V → ℕ) (κ γ l ω : ℝ) (h n : ℕ) {Q : ℕ} (Z : Fin Q → Finset V) : Prop where
  tam : Fintype.card V ≤ 2 * #C
  p1 : #C ≤ 4 * P
  p2 : P ≤ #C
  a3 : ∀ v, a v ≤ 3
  de : ∀ v, G.degree v + a v + 2 * k v = 2 * P
  su : ∑ v, a v = 2 * P
  TC : T ⊆ C
  UD : U ⊆ D
  U2 : #U ≤ 2
  DT : ∀ v ∈ D, v ∉ T
  Tn : #T = 2 * n
  Tg : (#T : ℝ) ≤ 2 * γ * #C
  ZT : ∀ q, Z q ⊆ T
  dis : ∀ q q', q ≠ q' → Disjoint (Z q) (Z q')
  Zc : ∀ t ∈ T, ∃ q, t ∈ Z q
  a1 : ∀ t ∈ T, 1 ≤ a t
  kT : ∀ t ∈ T, κ * #C ≤ (k t : ℝ)
  UA : ∀ u ∈ U, ∀ t ∈ T, G.Adj u t
  li : ∀ q, Liga G.Adj C (Z q) #C l h
  pa : ∀ v q, |(#{t ∈ Z q | G.Adj v t} : ℝ) - 1 / Q * #{t ∈ T | G.Adj v t}| ≤
    (#C : ℝ) ^ (9 / 10 : ℝ)
  fu : ∀ v ∉ C, ω / 2 * #C ≤ (#{u ∈ C | u ∉ T ∧ G.Adj v u} : ℝ)
  Dk : ∀ v ∉ D, #T ≤ k v
  Dn : ∀ v ∈ D, (#{u | u ≠ v ∧ ¬ G.Adj v u} : ℝ) ≤ 7 * γ * #C

def Cubre {V : Type} [Fintype V] (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ) : Prop :=
  ∀ (S : V → V → ℕ) (P' : ℕ) (a k : V → ℕ), (∀ x y, S x y = S y x) → (∀ x y, S x y ≠ 0 → x ∉ T) →
    (∀ x y, S x y ≠ 0 → x ∈ C ∨ x ∈ D) → (∀ x, ∑ y, S x y ≤ 2 * #T) → P ≤ P' + #T → P' ≤ P →
    (∀ v, a v ≤ 3) → ∑ v, a v = 2 * P' →
    (∀ s ∉ T, (resto G T U S).degree s + a s + 2 * k s = 2 * P') →
    ∃ L : Fin P' → List V, Haz G (resto G T U S) T a L

structure Ejes {V : Type} [Fintype V] (G : SimpleGraph V) (C T D : Finset V) (n : ℕ)
    (e e' : Fin n → V) (w₁ w₂ : V) (A B E : Fin n → List V) : Prop where
  nd : ∀ j, (A j ++ B j).Nodup
  nE : ∀ j, (E j).Nodup
  de : ∀ j, ∀ x ∈ A j ++ B j ++ E j, x ∉ T ∧ (x ∈ C ∨ x ∈ D)
  A1 : ∀ j, (A j).head? = some (e j)
  A2 : ∀ j, (A j).getLast? = some w₁
  B1 : ∀ j, (B j).head? = some w₂
  B2 : ∀ j, (B j).getLast? = some (e' j)
  E1 : ∀ j, (E j).head? = some w₁
  E2 : ∀ j, (E j).getLast? = some w₂
  cu : ∀ j, ∀ d ∈ D, d ∈ A j ++ B j ∧ d ∈ E j
  ar : ∀ x y, ∑ j, (ed s(x, y) (A j) + ed s(x, y) (B j) + ed s(x, y) (E j)) ≤
    if G.Adj x y then 1 else 0

end

section

theorem grado_puente {V : Type} [Fintype V] {a b : V} {w : List V} (h : (a :: w ++ [b]).Nodup)
    (x : V) : ∑ y, ed s(x, y) (a :: w ++ [b]) ≤
      2 * (if x ∈ w then 1 else 0) + ((if a = x then 1 else 0) + if b = x then 1 else 0) := by
  have h1 := deg_list x h
  have h2 : en (some x) (a :: w ++ [b]) = (if a = x then 1 else 0) + if b = x then 1 else 0 := by
    rw [en, List.getLast?_concat]; simp
  have h3 : (a :: w ++ [b]).count x = (if a = x then 1 else 0) + w.count x +
      if b = x then 1 else 0 := by
    rw [List.count_append, List.count_cons, List.count_singleton]
    simp only [beq_iff_eq]; omega
  have h4 : w.count x ≤ if x ∈ w then 1 else 0 := by
    split_ifs with h5
    · have := List.nodup_iff_count_le_one.1 h x
      omega
    · rw [List.count_eq_zero.2 h5]
  omega

theorem llenos {V E : Type} (B : Finset V) (s : Finset E) (w : E → List V) (p : E → Prop)
    (h : ℕ) (hl : ∀ e ∈ s, (w e).length ≤ h) (hp : ∀ e ∈ s, ∀ x ∈ w e, x ∈ B → p e) :
    ∑ x ∈ B, #{e ∈ s | x ∈ w e} ≤ h * #{e ∈ s | p e} := by
  simp only [card_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e he => ?_
  by_cases h1 : p e
  · rw [ite_eq_left h1, mul_one, ← card_filter]
    refine le_trans (card_le_card (t := (w e).toFinset) fun x hx => ?_)
      ((List.toFinset_card_le _).trans (hl e he))
    exact List.mem_toFinset.2 (mem_filter.1 hx).2
  · rw [sum_eq_zero fun x hx => ite_eq_right fun h2 => h1 (hp e he x h2 hx)]
    exact Nat.zero_le _

theorem enlaces {V E I : Type} [Fintype V] [Fintype E] {Q : ℕ} (G : SimpleGraph V)
    (C : Finset V) (Z : Fin Q → Finset V) (l m τ b M c : ℝ) (h : ℕ)
    (hL : ∀ q, Liga G.Adj C (Z q) m l h) (dis : ∀ q q', q ≠ q' → Disjoint (Z q) (Z q'))
    (co : E → I) (q : I → Fin Q) (u v : E → V) (hu : ∀ e, u e ∈ C ∧ v e ∈ C ∧ u e ≠ v e)
    (hb : ∀ i, (#{e | co e = i} : ℝ) ≤ b) (hM : ∀ j, (#{e | q (co e) = j} : ℝ) ≤ M)
    (hc : ∀ x, ((#{e | u e = x} : ℝ) + #{e | v e = x}) ≤ c) (τ0 : 0 < τ) (n0 : 0 ≤ l * m)
    (n1 : h * M ≤ l * m / 8 * τ) (n2 : h * b ≤ l * m / 8) (n3 : 2 * τ + 2 + c ≤ l * m / 4)
    (n4 : (h + 2 : ℝ) ≤ l / 4 * m) :
    ∃ w : E → List V, (∀ e, (u e :: w e ++ [v e]).Nodup ∧ (∀ x ∈ w e, x ∈ Z (q (co e))) ∧
      ∀ e', e' ≠ e → co e' = co e → List.Disjoint (w e) (w e')) ∧
      ∀ x y, ∑ e, ed s(x, y) (u e :: w e ++ [v e]) ≤ if G.Adj x y then 1 else 0 := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have key : ∀ s : Finset E, ∃ w : E → List V,
      (∀ e ∈ s, (u e :: w e ++ [v e]).Nodup ∧ (w e).length ≤ h ∧ (∀ x ∈ w e, x ∈ Z (q (co e))) ∧
        ∀ e' ∈ s, e' ≠ e → co e' = co e → List.Disjoint (w e) (w e')) ∧
      (∀ x y, ∑ e ∈ s, ed s(x, y) (u e :: w e ++ [v e]) ≤ if G.Adj x y then 1 else 0) ∧
      ∀ x, (#{e ∈ s | x ∈ w e} : ℝ) ≤ τ + 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => [], by simp, by simp, fun x => by simp; linarith⟩
    | insert e₀ s he₀ ih =>
      obtain ⟨w, w1, w2, w3⟩ := ih
      obtain ⟨N, hN⟩ : ∃ N : V → V → ℕ, ∀ x y, N x y =
        ∑ e ∈ s, ed s(x, y) (u e :: w e ++ [v e]) := ⟨_, fun _ _ => rfl⟩
      have Ns : ∀ x y, N x y = N y x := fun x y => by simp only [hN, Sym2.eq_swap (a := x)]
      obtain ⟨R', hR'⟩ : ∃ R' : V → V → Prop, ∀ x y, R' x y ↔ G.Adj x y ∧ N x y = 0 :=
        ⟨_, fun _ _ => Iff.rfl⟩
      have r1 : ∀ x y, R' x y → R' y x := fun x y h1 =>
        (hR' y x).2 ⟨((hR' x y).1 h1).1.symm, by rw [Ns]; exact ((hR' x y).1 h1).2⟩
      obtain ⟨B, hB⟩ : ∃ B, B = Z (q (co e₀)) := ⟨_, rfl⟩
      let F1 : Finset V := {x ∈ B | τ ≤ (#{e ∈ s | x ∈ w e} : ℝ)}
      let F2 : Finset V := {x ∈ B | 1 ≤ #{e ∈ {e ∈ s | co e = co e₀} | x ∈ w e}}
      have f1 : (#F1 : ℝ) ≤ l * m / 8 := by
        have a1 := llenos B s w (fun e => q (co e) = q (co e₀)) h (fun e he => (w1 e he).2.1)
          fun e he x hx hx' => by
            by_contra h1
            rw [hB] at hx'
            exact Finset.disjoint_left.1 (dis _ _ h1) ((w1 e he).2.2.1 x hx) hx'
        have a2 : (#F1 : ℝ) * τ ≤ ∑ x ∈ B, (#{e ∈ s | x ∈ w e} : ℝ) := by
          rw [← nsmul_eq_mul]
          refine (card_nsmul_le_sum F1 _ τ fun x hx => (mem_filter.1 hx).2).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        have a3 := (Nat.cast_le (α := ℝ)).2 a1
        push_cast at a3
        have a4 : (#{e ∈ s | q (co e) = q (co e₀)} : ℝ) ≤ M := by
          refine le_trans ?_ (hM (q (co e₀)))
          exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ s))
        have a5 := mul_le_mul_of_nonneg_left a4 hh
        exact le_of_mul_le_mul_right (a2.trans (a3.trans
          (le_trans (le_of_eq (by congr)) (a5.trans n1)))) τ0
      have f2 : (#F2 : ℝ) ≤ l * m / 8 := by
        have a1 := llenos B {e ∈ s | co e = co e₀} w (fun _ => True) h
          (fun e he => (w1 e (mem_filter.1 he).1).2.1) fun _ _ _ _ _ => trivial
        rw [filter_true] at a1
        have a2 : #F2 ≤ ∑ x ∈ B, #{e ∈ {e ∈ s | co e = co e₀} | x ∈ w e} := by
          rw [← mul_one (#F2), ← smul_eq_mul]
          refine (card_nsmul_le_sum F2 _ 1 fun x hx => (mem_filter.1 hx).2).trans ?_
          exact sum_le_sum_of_subset (filter_subset _ _)
        have a3 := (Nat.cast_le (α := ℝ)).2 (a2.trans a1)
        push_cast at a3
        have a4 : (#{e ∈ s | co e = co e₀} : ℝ) ≤ b := by
          refine le_trans ?_ (hb (co e₀))
          exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ s))
        exact a3.trans ((mul_le_mul_of_nonneg_left a4 hh).trans n2)
      have loss : ∀ x, (#{y ∈ B | G.Adj x y ∧ ¬ R' x y} : ℝ) ≤ l * m / 4 := fun x => by
        have a1 : #{y ∈ B | G.Adj x y ∧ ¬ R' x y} ≤ ∑ y, N x y := by
          rw [card_filter]
          refine (sum_le_sum_of_subset (subset_univ B)).trans (sum_le_sum fun y _ => ?_)
          split_ifs with h1
          · exact Nat.one_le_iff_ne_zero.2 fun h2 => h1.2 ((hR' _ _).2 ⟨h1.1, h2⟩)
          · exact Nat.zero_le _
        have a2 : ∑ y, N x y ≤ 2 * #{e ∈ s | x ∈ w e} + (#{e | u e = x} + #{e | v e = x}) := by
          simp only [hN]
          rw [sum_comm]
          refine (sum_le_sum fun e he => grado_puente (w1 e he).1 x).trans ?_
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter,
            ← card_filter]
          exact Nat.add_le_add_left (Nat.add_le_add
            (card_le_card (filter_subset_filter _ (subset_univ s)))
            (card_le_card (filter_subset_filter _ (subset_univ s)))) _
        have a3 := (Nat.cast_le (α := ℝ)).2 (a1.trans a2)
        push_cast at a3
        linarith [w3 x, hc x]
      have hL' := liga_poda G.Adj R' C B (B \ (F1 ∪ F2)) m l h n0 (hB ▸ hL _) sdiff_subset (by
        have a1 : B \ (B \ (F1 ∪ F2)) ⊆ F1 ∪ F2 := fun x hx => by
          rw [mem_sdiff, mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1
        have a2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card a1).trans (card_union_le _ _))
        push_cast at a2
        linarith) loss
      obtain ⟨t, -, t2, t3, t4, t5⟩ := camino R' r1 C (B \ (F1 ∪ F2)) m (l / 4) h hL' ∅
        (by simpa using n4) (u e₀) (v e₀) (hu e₀).1 (hu e₀).2.1 (hu e₀).2.2
      have t6 : ∀ x ∈ t, x ∈ Z (q (co e₀)) ∧ (#{e ∈ s | x ∈ w e} : ℝ) < τ ∧
          ∀ e ∈ s, co e = co e₀ → x ∉ w e := fun x hx => by
        have a1 := (t4 x hx).1
        rw [mem_sdiff, mem_union, not_or] at a1
        refine ⟨hB ▸ a1.1, ?_, fun e he h1 h2 => a1.2.2 (mem_filter.2 ⟨a1.1, card_pos.2 ⟨e, ?_⟩⟩)⟩
        · by_contra h1
          exact a1.2.1 (mem_filter.2 ⟨a1.1, not_lt.1 h1⟩)
        · exact mem_filter.2 ⟨mem_filter.2 ⟨he, h1⟩, h2⟩
      have ne : ∀ e ∈ s, e ≠ e₀ := fun e he h1 => he₀ (h1 ▸ he)
      have up : ∀ e ∈ s, Function.update w e₀ t e = w e := fun e he =>
        Function.update_of_ne (ne e he) _ _
      refine ⟨Function.update w e₀ t, fun e he => ?_, fun x y => ?_, fun x => ?_⟩
      · rcases mem_insert.1 he with rfl | hs
        · rw [Function.update_self]
          refine ⟨t3, t2, fun x hx => (t6 x hx).1, fun e' he' h1 h2 x hx hx' => ?_⟩
          rcases mem_insert.1 he' with h3 | h3
          · exact h1 h3
          · rw [up e' h3] at hx'
            exact (t6 x hx).2.2 e' h3 h2 hx'
        · rw [up e hs]
          obtain ⟨a1, a2, a3, a4⟩ := w1 e hs
          refine ⟨a1, a2, a3, fun e' he' h1 h2 x hx hx' => ?_⟩
          rcases mem_insert.1 he' with rfl | h3
          · rw [Function.update_self] at hx'
            exact (t6 x hx').2.2 e hs h2.symm hx
          · rw [up e' h3] at hx'
            exact a4 e' h3 h1 h2 hx hx'
      · rw [sum_insert he₀, Function.update_self, sum_congr rfl fun e he => by rw [up e he], ← hN]
        have a1 := ed_le_one t3 x y
        have a2 := w2 x y
        rw [← hN] at a2
        by_cases a3 : ed s(x, y) (u e₀ :: t ++ [v e₀]) = 0
        · rw [a3, zero_add]; exact a2
        · have a4 := (hR' _ _).1 (ed_chain r1 t5 a3)
          rw [a4.2, ite_eq_left a4.1]; omega
      · have a1 : ({e ∈ insert e₀ s | x ∈ Function.update w e₀ t e} : Finset E) ⊆
            {e ∈ s | x ∈ w e} ∪ if x ∈ t then {e₀} else ∅ := fun e he => by
          rw [mem_filter, mem_insert] at he
          rw [mem_union, mem_filter]
          rcases he with ⟨rfl | h1, h2⟩
          · rw [Function.update_self] at h2
            right; simp [h2]
          · rw [up e h1] at h2
            exact .inl ⟨h1, h2⟩
        have a2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card a1).trans (card_union_le _ _))
        by_cases h1 : x ∈ t
        · rw [ite_eq_left h1, card_singleton] at a2
          push_cast at a2
          linarith [(t6 x h1).2.1]
        · rw [ite_eq_right h1, card_empty, add_zero] at a2
          exact a2.trans (w3 x)
  obtain ⟨w, w1, w2, -⟩ := key univ
  exact ⟨w, fun e => ⟨(w1 e (mem_univ e)).1, (w1 e (mem_univ e)).2.2.1,
    fun e' h1 h2 => (w1 e (mem_univ e)).2.2.2 e' (mem_univ e') h1 h2⟩, w2⟩

end

section

theorem une_count {V : Type*} (v : V) (C : List (List V)) : ∀ (A X : List V) (f : ℕ → List V),
    (une A C X f).count v = A.count v + X.count v + C.flatten.count v +
      ∑ j ∈ range (C.length + 1), (f j).count v := by
  induction C with
  | nil => intro A X f; simp [une, List.count_append]; omega
  | cons B C ih =>
    intro A X f
    rw [une, List.count_append, List.count_append, ih, List.flatten_cons, List.count_append,
      List.length_cons, sum_range_succ' _ (C.length + 1)]
    omega

theorem une_ne {V : Type*} (C : List (List V)) : ∀ (A X : List V) (f : ℕ → List V), X ≠ [] →
    une A C X f ≠ [] ∧ A.length + X.length ≤ (une A C X f).length := by
  induction C with
  | nil => intro A X f hX; exact ⟨by simp [une, hX], by simp [une]⟩
  | cons B C ih =>
    intro A X f hX
    have := ih B X (fun j => f (j + 1)) hX
    exact ⟨by simp [une, this.1], by simp only [une, List.length_append]; omega⟩

theorem une_ends {V : Type*} (C : List (List V)) : ∀ (A X : List V) (f : ℕ → List V), A ≠ [] →
    X ≠ [] → (une A C X f).head? = A.head? ∧ (une A C X f).getLast? = X.getLast? := by
  have key : ∀ (C : List (List V)) (A X : List V) (f : ℕ → List V), X ≠ [] →
      (une A C X f).getLast? = X.getLast? := fun C => by
    induction C with
    | nil =>
      intro A X f hX
      rw [une, List.getLast?_append_of_ne_nil _ (by simp [hX]), List.getLast?_append_of_ne_nil _ hX]
    | cons B C ih =>
      intro A X f hX
      have h1 := (une_ne C B X (fun j => f (j + 1)) hX).1
      rw [une, List.getLast?_append_of_ne_nil _ (by simp [h1]), List.getLast?_append_of_ne_nil _ h1,
        ih B X _ hX]
  intro A X f hA hX
  exact ⟨by cases C <;> rw [une, List.head?_append_of_ne_nil _ hA], key C A X f hX⟩

theorem ed_pega {V : Type*} {A D : List V} {x y : V} (f : List V) (hA : A.getLast? = some x)
    (hD : D.head? = some y) (e : Sym2 V) :
    ed e (A ++ (f ++ D)) = ed e A + ed e D + ed e (x :: f ++ [y]) := by
  have e0 : ∀ z : V, ed e [z] = 0 := fun z => by simp [ed, lk]
  rcases f with _ | ⟨z, f⟩
  · rw [List.nil_append, ed_join hA hD, List.cons_append, List.nil_append, ed_cons2, e0]
    omega
  · obtain ⟨t, ht⟩ : ∃ t, (z :: f).getLast? = some t :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    rw [ed_join hA (y := z) (by simp), ed_join ht hD,
      show x :: (z :: f) ++ [y] = [x] ++ ((z :: f) ++ [y]) from rfl,
      ed_join (A := [x]) (x := x) (y := z) (by simp) (by simp), ed_join ht (y := y) (by simp),
      e0, e0]
    omega

theorem une_ed {V : Type*} (e : Sym2 V) (C : List (List V)) :
    ∀ (A X : List V) (f : ℕ → List V) (u w : ℕ → V),
      (∀ j ≤ C.length, ((A :: C).getD j []).getLast? = some (u j) ∧
        ((C ++ [X]).getD j []).head? = some (w j)) →
      ed e (une A C X f) = ed e A + ed e X + (C.map (ed e)).sum +
        ∑ j ∈ range (C.length + 1), ed e (u j :: f j ++ [w j]) := by
  induction C with
  | nil =>
    intro A X f u w H
    obtain ⟨h1, h2⟩ := H 0 le_rfl
    rw [une, ed_pega (f 0) (by simpa using h1) (by simpa using h2)]
    simp
  | cons B C ih =>
    intro A X f u w H
    obtain ⟨h1, h2⟩ := H 0 (Nat.zero_le _)
    have h3 : B.head? = some (w 0) := by simpa using h2
    have h4 : B ≠ [] := fun h => by simp [h] at h3
    have h5 : (une B C X fun j => f (j + 1)).head? = some (w 0) := by
      rw [← h3]
      cases C <;> rw [une, List.head?_append_of_ne_nil _ h4]
    rw [une, ed_pega (f 0) (by simpa using h1) h5,
      ih B X (fun j => f (j + 1)) (fun j => u (j + 1)) (fun j => w (j + 1)) fun j hj => by
        have := H (j + 1) (by simpa using hj)
        simpa using this,
      List.length_cons, sum_range_succ' _ (C.length + 1), List.map_cons, List.sum_cons]
    omega

theorem getD_lt {α : Type*} (L : List α) (d : α) (j : ℕ) (h : j < L.length) :
    L.getD j d = L[j] := by
  simp [h]

theorem suma_getD {α : Type*} (g : α → ℕ) (d : α) (L : List α) :
    ∑ j ∈ range L.length, g (L.getD j d) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

theorem principales {V : Type} [Fintype V] (G H : SimpleGraph V) (C T : Finset V) (a k : V → ℕ)
    (m P Q h : ℕ) (Z : Fin Q → Finset V) (l s : ℝ) (q : Fin P → Fin Q) (X Y : Fin P → List V)
    (K : Fin P → List (List V)) (hK : Hebras H T a k m P Q Z (s ^ 2) q X Y K)
    (hHG : ∀ x y, H.Adj x y → G.Adj x y) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ H.Adj x y) (hTC : T ⊆ C)
    (hZT : ∀ q, Z q ⊆ T) (dis : ∀ q q', q ≠ q' → Disjoint (Z q) (Z q'))
    (hL : ∀ q, Liga G.Adj C (Z q) m l h) (hT : 100 * #T ≤ m) (hP : P ≤ m) (l1 : l ≤ 1)
    (s0 : 0 < s) (hs : 1000 * (h + 1) * s ≤ l) (hm : (100 * (h + 2) : ℝ) ≤ l * m) :
    ∃ L : Fin P → List V, Haz G H T a L := by
  let E := Σ i : Fin P, Fin ((K i).length + 1)
  have mY : ∀ e : E, (Y e.1 :: K e.1).getD e.2 [] ∈ Y e.1 :: K e.1 := fun e => by
    rw [getD_lt _ _ _ (by simpa using e.2.2)]; exact List.getElem_mem _
  have mX : ∀ e : E, (K e.1 ++ [X e.1]).getD e.2 [] ∈ K e.1 ++ [X e.1] := fun e => by
    rw [getD_lt _ _ _ (by simpa using e.2.2)]; exact List.getElem_mem _
  have nY : ∀ e : E, (Y e.1 :: K e.1).getD e.2 [] ≠ [] := fun e => by
    rcases List.mem_cons.1 (mY e) with h1 | h1
    · rw [h1]; exact hK.noY _
    · exact hK.noC _ _ h1
  have nX : ∀ e : E, (K e.1 ++ [X e.1]).getD e.2 [] ≠ [] := fun e => by
    rcases List.mem_append.1 (mX e) with h1 | h1
    · exact hK.noC _ _ h1
    · rw [List.mem_singleton.1 h1]; exact hK.noX _
  choose u hu using fun e : E => (⟨_, List.getLast?_eq_some_getLast (nY e)⟩ :
    ∃ x, ((Y e.1 :: K e.1).getD e.2 []).getLast? = some x)
  choose v hv using fun e : E => (⟨_, List.head?_eq_some_head (nX e)⟩ :
    ∃ x, ((K e.1 ++ [X e.1]).getD e.2 []).head? = some x)
  have uT : ∀ e, u e ∈ T := fun e => by
    have h2 := hu e
    rcases List.mem_cons.1 (mY e) with h1 | h1
    · rw [h1] at h2; exact hK.bY _ _ h2
    · exact hK.bC _ _ h1 _ (.inr h2)
  have vT : ∀ e, v e ∈ T := fun e => by
    have h2 := hv e
    rcases List.mem_append.1 (mX e) with h1 | h1
    · exact hK.bC _ _ h1 _ (.inl h2)
    · rw [List.mem_singleton.1 h1] at h2; exact hK.bX _ _ h2
  have uv : ∀ e, u e ≠ v e := fun e h1 => by
    have h2 : (Y e.1 :: (K e.1 ++ [X e.1])).flatten.Nodup := by
      refine (List.Perm.nodup_iff ?_).1 (hK.dis e.1)
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, List.flatten_cons, List.flatten_append, List.flatten_nil]
      simp; omega
    have h9 : (e.2 : ℕ) ≤ (K e.1).length := Nat.lt_succ_iff.1 e.2.2
    have h3 := (List.pairwise_iff_getElem.1 (List.nodup_flatten.1 h2).2) e.2 (e.2 + 1)
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega) (Nat.lt_succ_self _)
    have h4 := hu e
    have h5 := hv e
    rw [getD_lt _ _ _ (by simpa using e.2.2)] at h4 h5
    have h6 := List.mem_of_getLast? h4
    have h7 := List.mem_of_head? h5
    refine h3 (a := u e) ?_ ?_
    · have h8 : (Y e.1 :: (K e.1 ++ [X e.1]))[(e.2 : ℕ)]'
          (by simp only [List.length_cons, List.length_append, List.length_nil]; omega) =
          (Y e.1 :: K e.1)[(e.2 : ℕ)]'(by simp only [List.length_cons, List.length_append, List.length_nil]; omega) :=
        List.getElem_append_left (as := Y e.1 :: K e.1) (bs := [X e.1])
          (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
      rw [h8]; exact h6
    · rw [h1]; simpa using h7
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hT' : (100 : ℝ) * #T ≤ m := by exact_mod_cast hT
  have hP' : (P : ℝ) ≤ m := by exact_mod_cast hP
  have len : ∀ i, (((K i).length + 1 : ℕ) : ℝ) ≤ s ^ 2 * m := fun i => by
    have h1 := hK.num i
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hT' (sq_nonneg s)]
  have sig : ∀ (p : Fin P → Prop) [DecidablePred p], #{e : E | p e.1} = ∑ i, if p i then (K i).length + 1 else 0 :=
    fun p _ => by
      rw [card_filter, Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      by_cases h1 : p i <;> simp [h1]
  have hc : ∀ x, ((#{e | u e = x} : ℝ) + #{e | v e = x}) ≤ 100 * s ^ 2 * m := fun x => by
    by_cases hx : x ∈ T
    · refine le_trans (le_of_eq ?_) (hK.car x hx)
      rw [← Nat.cast_add, card_filter, card_filter, Fintype.sum_sigma, Fintype.sum_sigma,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have a1 : ∑ j : Fin ((K i).length + 1), (if u ⟨i, j⟩ = x then 1 else 0) =
          ((Y i :: K i).map fun l => if l.getLast? = some x then 1 else 0).sum := by
        rw [← suma_getD _ [], List.length_cons, sum_range]
        refine sum_congr rfl fun j _ => ?_
        rw [hu ⟨i, j⟩]; simp
      have a2 : ∑ j : Fin ((K i).length + 1), (if v ⟨i, j⟩ = x then 1 else 0) =
          ((K i ++ [X i]).map fun l => if l.head? = some x then 1 else 0).sum := by
        rw [← suma_getD _ [], List.length_append, List.length_singleton, sum_range]
        refine sum_congr rfl fun j _ => ?_
        rw [hv ⟨i, j⟩]; simp
      rw [a1, a2, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      have a3 : ((K i).map (en (some x))).sum =
          ((K i).map fun l => if l.head? = some x then 1 else 0).sum +
            ((K i).map fun l => if l.getLast? = some x then 1 else 0).sum := by
        rw [← List.sum_map_add]; rfl
      rw [a3]
      simp
      omega
    · have a1 : ∀ e, u e ≠ x := fun e h1 => hx (h1 ▸ uT e)
      have a2 : ∀ e, v e ≠ x := fun e h1 => hx (h1 ▸ vT e)
      simp [a1, a2]; positivity
  have hs1 : 1000 * s ≤ l := by nlinarith
  have hs2 : 8 * h * s ≤ l := by nlinarith
  have lm0 : 0 ≤ l * m := by linarith
  have l0 : 0 < l := by nlinarith
  have hs3 : s ^ 2 * m ≤ s * m := mul_le_mul_of_nonneg_right (by nlinarith) m0
  have hs4 : 1000 * s * m ≤ l * m := mul_le_mul_of_nonneg_right hs1 m0
  have hs5 : 8 * h * s * m ≤ l * m := mul_le_mul_of_nonneg_right hs2 m0
  have sm0 : 0 < s * m := by
    refine mul_pos s0 (lt_of_le_of_ne m0 fun h1 => ?_)
    rw [← h1] at hm; linarith
  obtain ⟨w, w1, w2⟩ := enlaces (E := E) G C Z l m (s * m) (s ^ 2 * m) (m * (s ^ 2 * m))
    (100 * s ^ 2 * m) h hL dis Sigma.fst q u v (fun e => ⟨hTC (uT e), hTC (vT e), uv e⟩)
    (fun i => by
      have h1 := @sig (fun i' => i' = i) fun _ => Classical.propDecidable _
      rw [h1]; simpa using len i) (fun j => by
      rw [sig fun i => q i = j, Nat.cast_sum]
      refine (sum_le_card_nsmul _ _ (s ^ 2 * m) fun i _ => ?_).trans ?_
      · split_ifs
        · exact len i
        · simp; positivity
      · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hP' (by positivity)) hc sm0 lm0
    (by
      have h1 := mul_le_mul_of_nonneg_right hs5 sm0.le
      nlinarith) (by
      have h1 : h * (s ^ 2 * m) ≤ h * (s * m) := mul_le_mul_of_nonneg_left hs3 h0
      nlinarith) (by nlinarith) (by nlinarith)
  have wT : ∀ e, ∀ x ∈ u e :: w e ++ [v e], x ∈ T := fun e x hx => by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact uT e
    · exact hZT _ ((w1 e).2.1 x hx)
    · exact vT e
  let f : Fin P → ℕ → List V := fun i j =>
    if hj : j < (K i).length + 1 then w ⟨i, ⟨j, hj⟩⟩ else []
  have cf : ∀ i x, ∑ j ∈ range ((K i).length + 1), (f i j).count x =
      ∑ j : Fin ((K i).length + 1), (w ⟨i, j⟩).count x := fun i x => by
    rw [sum_range]
    have h1 : ∀ j : Fin ((K i).length + 1), (j : ℕ) < (K i).length + 1 := fun j => j.2
    simp only [f, h1, dite_true, Fin.eta]
  have wn : ∀ e, (w e).Nodup := fun e => by
    have := (w1 e).1
    simp only [List.cons_append, List.nodup_cons, List.nodup_append] at this
    exact this.2.1
  have nd : ∀ i, (une (Y i) (K i) (X i) (f i)).Nodup := fun i => by
    rw [List.nodup_iff_count_le_one]
    intro x
    rw [une_count, cf]
    have b1 := List.nodup_iff_count_le_one.1 (hK.dis i) x
    simp only [List.count_append] at b1
    by_cases h1 : x ∈ X i ++ Y i ++ (K i).flatten
    · have h2 := hK.fue i x h1
      rw [sum_eq_zero fun j _ => List.count_eq_zero.2 fun h3 => h2 ((w1 ⟨i, j⟩).2.1 x h3)]
      omega
    · have h2 := List.count_eq_zero.2 h1
      simp only [List.count_append] at h2
      have h3 : ∑ j : Fin ((K i).length + 1), (w ⟨i, j⟩).count x ≤ 1 := by
        by_cases h4 : ∃ j, x ∈ w ⟨i, j⟩
        · obtain ⟨j, hj⟩ := h4
          rw [sum_eq_single j]
          · exact List.nodup_iff_count_le_one.1 (wn _) x
          · intro j' _ h5
            exact List.count_eq_zero.2 fun h6 => (w1 ⟨i, j⟩).2.2 ⟨i, j'⟩
              (fun h7 => h5 (eq_of_heq (Sigma.mk.inj h7).2)) rfl hj h6
          · simp
        · push Not at h4
          rw [sum_eq_zero fun j _ => List.count_eq_zero.2 (h4 j)]; omega
      omega
  have cola : ∀ x y, ∑ i, ed s(x, y) (une (Y i) (K i) (X i) (f i)) =
      (if H.Adj x y then 1 else 0) + ∑ e, ed s(x, y) (u e :: w e ++ [v e]) := fun x y => by
    rw [← hK.ari x y, Fintype.sum_sigma, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [une_ed s(x, y) (K i) (Y i) (X i) (f i)
      (fun j => if hj : j < (K i).length + 1 then u ⟨i, ⟨j, hj⟩⟩ else u ⟨i, 0⟩)
      (fun j => if hj : j < (K i).length + 1 then v ⟨i, ⟨j, hj⟩⟩ else v ⟨i, 0⟩) fun j hj => by
        have hj' : j < (K i).length + 1 := by omega
        simp only [hj', dite_true]
        exact ⟨hu ⟨i, ⟨j, hj'⟩⟩, hv ⟨i, ⟨j, hj'⟩⟩⟩, sum_range]
    have : ∀ j : Fin ((K i).length + 1), (j : ℕ) < (K i).length + 1 := fun j => j.2
    simp only [f, this, dite_true, Fin.eta]
    ring
  have fuera : ∀ x y, ∑ e, ed s(x, y) (u e :: w e ++ [v e]) ≠ 0 → x ∈ T ∧ y ∈ T :=
    fun x y h1 => by
      obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero h1
      exact ⟨wT e x (ed_ne_zero he).1, wT e y (ed_ne_zero he).2⟩
  refine ⟨fun i => une (Y i) (K i) (X i) (f i), fun i => ⟨nd i, ?_⟩, fun x => ?_,
    fun x y h1 => ?_, fun x y h1 => ?_⟩
  · have b1 := (une_ne (K i) (Y i) (X i) (f i) (hK.noX i)).2
    have b2 := List.length_pos_iff.2 (hK.noX i)
    have b3 := List.length_pos_iff.2 (hK.noY i)
    omega
  · rw [← hK.pun x]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨b1, b2⟩ := une_ends (K i) (Y i) (X i) (f i) (hK.noY i) (hK.noX i)
    rw [en, b1, b2, add_comm]
  · rw [cola, ite_eq_left h1]
    by_contra h2
    have h3 := fuera x y (by omega)
    exact ind x h3.1 y h3.2 h1
  · rw [cola, ite_eq_right h1, zero_add]
    by_cases h2 : ∑ e, ed s(x, y) (u e :: w e ++ [v e]) = 0
    · rw [h2]; exact Nat.zero_le _
    · have h3 := fuera x y h2
      simpa [h3.1, h3.2] using w2 x y

end

section

theorem masa_de {V : Type} [Fintype V] (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ)
    (a k : V → ℕ) (κ γ l ω : ℝ) (h n : ℕ) {Q : ℕ} (Z : Fin Q → Finset V)
    (hM : Marco G C T U D P a k κ γ l ω h n Z) (θ ρ : ℝ) (hQ : 4 ≤ Q) (hQ' : 8 ≤ κ * Q)
    (γ1 : 400 * γ ≤ 1) (γ2 : 8 * γ ≤ κ) (hθ : θ ≤ κ / 1000) (hω : ω ≤ 1) (ω0 : 0 < ω)
    (ρ0 : 0 < ρ) (hCc : (#Cᶜ : ℝ) ≤ ρ / 8 * ω * #C) (g1 : 16 ≤ ρ * ω * #C) (g2 : 16 ≤ ω * #C)
    (g3 : 1 ≤ θ * #C) (g4 : 100 ≤ #C) (S : V → V → ℕ) (P' : ℕ) (a' k' : V → ℕ)
    (S1 : ∀ x y, S x y = S y x) (S2 : ∀ x y, S x y ≠ 0 → x ∉ T)
    (S3 : ∀ x y, S x y ≠ 0 → x ∈ C ∨ x ∈ D) (S4 : ∀ x, ∑ y, S x y ≤ 2 * #T) (P1 : P ≤ P' + #T)
    (P2 : P' ≤ P) (ha : ∀ v, a' v ≤ 3) (hsu : ∑ v, a' v = 2 * P')
    (hex : ∀ s ∉ T, (resto G T U S).degree s + a' s + 2 * k' s = 2 * P') :
    ∃ k'' : V → ℕ, Masa (resto G T U S) T (Cᶜ ∪ U) ∅ a' k'' #C P' Q 1 Z (ω / 4) 1 l θ ρ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = #C := ⟨_, rfl⟩
  have m1 : 100 ≤ m := by rw [hm]; exact_mod_cast g4
  have Tg := hM.Tg
  rw [← hm] at hCc g1 g2 g3 Tg
  have hTm : (#T : ℝ) ≤ m / 200 := by nlinarith
  have hT : 100 * #T ≤ #C := by
    have : (100 * #T : ℝ) ≤ #C := by rw [← hm]; linarith
    exact_mod_cast this
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQκ : 1 / (Q : ℝ) ≤ κ / 8 := by rw [div_le_iff₀ hQ0]; linarith
  have hUT : ∀ u ∈ U, u ∉ T := fun u hu => hM.DT u (hM.UD hu)
  have hHT : ∀ s ∉ T, s ∉ U → ∀ t ∈ T, (resto G T U S).Adj s t ↔ G.Adj s t := fun s h1 h2 t ht => by
    have a1 : S t s = 0 := by_contra fun h3 => S2 _ _ h3 ht
    refine ⟨fun h3 => h3.1, fun h3 => ⟨h3, fun h4 => h1 h4.1, fun h4 => h2 h4.1, fun h4 => h1 h4.2,
      by rw [S1]; exact a1, a1⟩⟩
  have hXT : ∀ t ∈ T, 2 * θ * m ≤ 2 * P' * (1 - 1 / Q) - (resto G T U S).degree t := fun t ht => by
    have a1 : (resto G T U S).degree t ≤ G.degree t := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact card_le_card fun x hx => by
        rw [mem_neighborFinset] at hx ⊢; exact hx.1
    have a2 : (G.degree t : ℝ) + a t + 2 * k t = 2 * P := by exact_mod_cast hM.de t
    have a3 := hM.kT t ht
    rw [← hm] at a3
    have a4 : ((resto G T U S).degree t : ℝ) ≤ G.degree t := by exact_mod_cast a1
    have a5 : (P : ℝ) ≤ P' + #T := by exact_mod_cast P1
    have a6 : (P' : ℝ) ≤ m := by rw [hm]; exact_mod_cast P2.trans hM.p2
    have a7 : (P' : ℝ) * (1 / Q) ≤ m * (κ / 8) :=
      mul_le_mul a6 hQκ (by positivity) (by linarith)
    have a8 : γ * m ≤ κ / 8 * m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a9 : θ * m ≤ κ / 1000 * m := mul_le_mul_of_nonneg_right hθ (by linarith)
    have a10 : (0 : ℝ) ≤ a t := Nat.cast_nonneg _
    nlinarith
  refine ⟨fun v => if v ∈ T then
    ⌊(2 * P' * (1 - 1 / Q) - ((resto G T U S).degree v : ℝ) - 2 * θ * m) / 2⌋₊ else k' v, ?_⟩
  exact
    { tam := hM.tam
      hT := hT
      P1 := by have := hM.p1; omega
      P2 := P2.trans hM.p2
      d12 := disjoint_empty_right _
      d1 := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        rcases mem_union.1 hv with h1 | h1
        · exact (mem_compl.1 h1) (hM.TC hv')
        · exact hUT v h1 hv'
      d2 := disjoint_empty_left _
      ind := fun u hu v hv h1 => h1.2.1 ⟨hu, hv⟩
      Zs := hM.ZT
      Zr := fun t ht => by
        obtain ⟨q, hq⟩ := hM.Zc t ht
        refine card_eq_one.2 ⟨q, ?_⟩
        ext q'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h1 => by_contra fun h2 => ?_, fun h1 => h1 ▸ hq⟩
        exact Finset.disjoint_left.1 (hM.dis _ _ h2) h1 hq
      a3 := ha
      suma := hsu
      exS := fun s hs => by simpa only [hs, ite_false] using hex s hs
      exT1 := fun t ht => by
        have a1 := hXT t ht
        simp only [ht, ite_true, Nat.cast_one]
        have a2 := Nat.floor_le (a := (2 * P' * (1 - 1 / Q) - ((resto G T U S).degree t : ℝ) -
          2 * θ * m) / 2) (by linarith)
        rw [← hm]; linarith
      exT2 := fun t ht => by
        simp only [ht, ite_true, Nat.cast_one]
        have a2 := Nat.lt_floor_add_one ((2 * P' * (1 - 1 / Q) - ((resto G T U S).degree t : ℝ) -
          2 * θ * m) / 2)
        rw [← hm]; linarith
      par := fun s hs q => by
        by_cases h1 : s ∈ U
        · have a1 : ∀ t ∈ T, ¬ (resto G T U S).Adj s t := fun t ht h2 => h2.2.2.1 ⟨h1, ht⟩
          rw [filter_false_of_mem fun t ht => a1 t (hM.ZT q ht), filter_false_of_mem a1]
          simp; positivity
        · rw [filter_congr fun t ht => hHT s hs h1 t (hM.ZT q ht), filter_congr (hHT s hs h1),
            Nat.cast_one]
          exact hM.pa s q
      v1 := fun s hs => by
        by_cases h1 : s ∈ D
        · have a1 : C ⊆ ({u | u ∉ T ∧ u ∉ Cᶜ ∪ U ∧ (resto G T U S).Adj s u} : Finset V) ∪ (T ∪ (U ∪ ({s} ∪
              (({u | u ≠ s ∧ ¬ G.Adj s u} : Finset V) ∪ ({u | S s u ≠ 0} : Finset V))))) :=
              fun u hu => by
            simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, mem_compl]
            by_contra! h2
            obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
            refine b1 b2 ⟨hu, b3⟩ ⟨b5 b4, fun h3 => b2 h3.2, fun h3 => b2 h3.2,
              fun h3 => b3 h3.1, b6, by rw [S1]; exact b6⟩
          have a2 := (card_le_card a1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
            ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
              (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left
                (card_union_le _ _) _)) _)) _)) _))
          have a3 : #({u | S s u ≠ 0} : Finset V) ≤ 2 * #T := by
            refine le_trans ?_ (S4 s)
            rw [card_filter]
            exact sum_le_sum fun u _ => by split_ifs <;> omega
          have a4 := hM.Dn s h1
          have a5 := hM.U2
          rw [card_singleton] at a2
          have a6 := (Nat.cast_le (α := ℝ)).2 a2
          have a7 : (#({u | S s u ≠ 0} : Finset V) : ℝ) ≤ 2 * #T := by exact_mod_cast a3
          have a8 : (#U : ℝ) ≤ 2 := by exact_mod_cast a5
          push_cast at a6
          rw [← hm] at a4 a6 ⊢
          have a9 : ω * m ≤ 1 * m := mul_le_mul_of_nonneg_right hω (by linarith)
          have a10 : 400 * γ * m ≤ 1 * m := mul_le_mul_of_nonneg_right γ1 (by linarith)
          linarith
        · have h2 : s ∉ C := by
            rcases mem_union.1 hs with h2 | h2
            · exact mem_compl.1 h2
            · exact absurd (hM.UD h2) h1
          have a0 : ∀ u, S s u = 0 := fun u => by_contra fun h3 => (S3 _ _ h3).elim h2 h1
          have a1 : ({u ∈ C | u ∉ T ∧ G.Adj s u} : Finset V) ⊆
              ({u | u ∉ T ∧ u ∉ Cᶜ ∪ U ∧ (resto G T U S).Adj s u} : Finset V) ∪ U := fun u hu => by
            rw [mem_filter] at hu
            simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl]
            by_contra! h3
            exact h3.1 hu.2.1 ⟨hu.1, h3.2⟩ ⟨hu.2.2, fun h4 => hu.2.1 h4.2,
              fun h4 => hu.2.1 h4.2, fun h4 => h3.2 h4.1, a0 u, by rw [S1]; exact a0 u⟩
          have a2 := (card_le_card a1).trans (card_union_le _ _)
          have a3 := hM.fu s h2
          have a5 := hM.U2
          have a6 := (Nat.cast_le (α := ℝ)).2 a2
          have a8 : (#U : ℝ) ≤ 2 := by exact_mod_cast a5
          push_cast at a6
          rw [← hm] at a3 ⊢
          linarith
      v2 := fun s hs => absurd hs (notMem_empty s)
      v3 := fun s h1 h2 _ => by
        rw [mem_union, not_or, mem_compl, not_not] at h2
        obtain ⟨A, -, a2, a3⟩ := hM.li ⟨0, by omega⟩ s h2.1
        obtain ⟨i, i1, i2⟩ := a3 s h2.1
        refine (a2 i i1 s i2).trans ?_
        exact_mod_cast card_le_card fun t ht => by
          rw [mem_filter] at ht ⊢
          exact ⟨hM.ZT _ ht.1, (hHT s h1 h2.2 t (hM.ZT _ ht.1)).2 ht.2.2⟩
      c1 := by
        have a1 := (Nat.cast_le (α := ℝ)).2 (card_union_le Cᶜ U)
        have a8 : (#U : ℝ) ≤ 2 := by exact_mod_cast hM.U2
        push_cast at a1
        rw [← hm]; linarith
      c2 := by simp; positivity }

theorem medio (Q h : ℕ) (κ γ l : ℝ) (hQ : 4 ≤ Q) (hQ' : 8 ≤ κ * Q) (γ0 : 0 < γ)
    (γ1 : 400 * γ ≤ 1) (γ2 : 8 * γ ≤ κ) (l0 : 0 < l) (l1 : l ≤ 1) (l2 : l ≤ κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V]
      (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ) (a k : V → ℕ) (n : ℕ)
      (Z : Fin Q → Finset V), m₀ ≤ #C → (#Cᶜ : ℝ) ≤ ρ * ω * #C →
      Marco G C T U D P a k κ γ l ω h n Z → Cubre G C T U D P := by
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ 1000 * (h + 1) * s = l :=
    ⟨l / (1000 * (h + 1)), by positivity, by field_simp⟩
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hs1 : 1000 * s ≤ l := by nlinarith
  have hs2 : s ^ 2 ≤ s := by nlinarith
  obtain ⟨ρ, ρ0, HB⟩ := bulto 1 l (s ^ 2) one_pos le_rfl l0 l1 (by positivity) (by linarith) Q 1
    le_rfl (by omega)
  refine ⟨ρ / 8, by positivity, fun ω ω0 ω1 => ?_⟩
  obtain ⟨m₁, HB⟩ := HB (ω / 4) (by positivity) (by linarith)
  obtain ⟨m₂, H2⟩ := exists_nat_ge (16 / (ρ * ω))
  obtain ⟨m₃, H3⟩ := exists_nat_ge (16 / ω)
  obtain ⟨m₄, H4⟩ := exists_nat_ge (1 / s ^ 2)
  obtain ⟨m₅, H5⟩ := exists_nat_ge (100 * (h + 2) / l)
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + 100, fun V _ G C T U D P a k n Z hm hCc hM => ?_⟩
  intro S P' a' k' S1 S2 S3 S4 P1 P2 ha hsu hex
  have big : ∀ (x c : ℝ) (j : ℕ), 0 < c → x / c ≤ j → j ≤ #C → x ≤ c * #C := fun x c j hc h1 h2 => by
    have h3 : (j : ℝ) ≤ #C := by exact_mod_cast h2
    have := (div_le_iff₀ hc).1 (h1.trans h3)
    linarith
  obtain ⟨k'', hK⟩ := masa_de G C T U D P a k κ γ l ω h n Z hM (s ^ 2) ρ hQ hQ' γ1 γ2
    (by linarith) ω1 ω0 ρ0 hCc (big _ _ m₂ (by positivity) H2 (by omega))
    (big _ _ m₃ ω0 H3 (by omega)) (big _ _ m₄ (by positivity) H4 (by omega)) (by omega)
    S P' a' k' S1 S2 S3 S4 P1 P2 ha hsu hex
  obtain ⟨q, X, Y, K, hH⟩ := HB V _ T _ _ a' k'' _ P' Z (by omega) hK
  exact principales G _ C T a' k'' _ P' Q h Z l s q X Y K hH (fun x y h1 => h1.1) hK.ind hM.TC
    hM.ZT hM.dis hM.li hK.hT hK.P2 l1 s0 hs.le (big _ _ m₅ l0 H5 (by omega))

end

section

theorem arma {V ι : Type} [Fintype V] [Fintype ι] (G : SimpleGraph V) (a : V → ℕ) (P : ℕ)
    (hP : Fintype.card ι = P) (L : ι → List V) (h1 : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length)
    (h2 : ∀ v, ∑ i, en (some v) (L i) = a v)
    (h3 : ∀ u v, ∑ i, ed s(u, v) (L i) = if G.Adj u v then 1 else 0) :
    ∃ L : Fin P → List V, Trozos G a L := by
  let e : Fin P ≃ ι := Fintype.equivOfCardEq (by simp [hP])
  refine ⟨fun i => L (e i), fun i => h1 _, fun v => ?_, fun u v => ?_⟩
  · rw [e.sum_comp fun i => en (some v) (L i)]; exact h2 v
  · rw [e.sum_comp fun i => ed s(u, v) (L i)]; exact h3 u v

theorem grado_listas {V ι : Type} [Fintype V] [Fintype ι] (L : ι → List V)
    (h : ∀ i, (L i).Nodup) (v : V) :
    ∑ y, ∑ i, ed s(v, y) (L i) + ∑ i, en (some v) (L i) = 2 * ∑ i, (L i).count v := by
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => deg_list v (h i)

theorem cuantos {V : Type} [Fintype V] (G : SimpleGraph V) (a : V → ℕ) {P : ℕ}
    (L : Fin P → List V) (h : Trozos G a L) : ∑ v, a v = 2 * P := by
  have h1 : ∀ i, ∑ v, en (some v) (L i) = 2 := fun i => by
    have h2 := sum_en ∅ (L i) (by simp)
    have h3 : L i ≠ [] := fun h3 => by have := (h.1 i).2; simp [h3] at this
    rw [compl_empty] at h2
    have h4 : en none (L i) = 0 := by simp [en, h3]
    omega
  rw [← sum_congr rfl fun v _ => h.2.1 v, sum_comm, sum_congr rfl fun i _ => h1 i]
  simp [mul_comm]

theorem en_eq {V : Type} {l : List V} {x y : V} (h1 : l.head? = some x) (h2 : l.getLast? = some y)
    (v : V) : en (some v) l = (if x = v then 1 else 0) + if y = v then 1 else 0 := by
  simp [en, h1, h2]

theorem grado_resto {V : Type} [Fintype V] (G : SimpleGraph V) (T U : Finset V) (S : V → V → ℕ)
    (S1 : ∀ x y, S x y = S y x) (S2 : ∀ x y, S x y ≠ 0 → x ∉ T)
    (S5 : ∀ x y, S x y ≤ if G.Adj x y then 1 else 0) (UA : ∀ u ∈ U, ∀ t ∈ T, G.Adj u t)
    (s : V) (hs : s ∉ T) :
    (resto G T U S).degree s + (if s ∈ U then #T else 0) + ∑ y, S s y = G.degree s := by
  have h1 : (if s ∈ U then #T else 0) = ∑ y, if s ∈ U ∧ y ∈ T then 1 else 0 := by
    by_cases h : s ∈ U <;> simp [h]
  rw [grado, grado, h1, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have a1 := S5 s y
  have a2 : (resto G T U S).Adj s y ↔ G.Adj s y ∧ ¬ (s ∈ U ∧ y ∈ T) ∧ S s y = 0 := by
    refine ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩, fun h => ⟨h.1, fun h' => hs h'.1, h.2.1,
      fun h' => hs h'.2, h.2.2, by rw [S1]; exact h.2.2⟩⟩
  simp only [a2]
  by_cases b1 : s ∈ U ∧ y ∈ T
  · have b2 : S s y = 0 := by_contra fun h => S2 y s (by rw [S1]; exact h) b1.2
    simp [b1, b2, UA s b1.1 y b1.2]
  · by_cases b2 : G.Adj s y
    · rw [ite_eq_left b2] at a1
      by_cases b3 : S s y = 0
      · simp [b1, b2, b3]
      · simp only [b1, b2, b3, ite_true, ite_false, and_false]; omega
    · rw [ite_eq_right b2] at a1
      simp only [b1, b2, ite_false, false_and]; omega

theorem cierre1 {V : Type} [Fintype V] (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ)
    (a k : V → ℕ) (κ γ l ω : ℝ) (h n : ℕ) {Q : ℕ} (Z : Fin Q → Finset V)
    (hM : Marco G C T U D P a k κ γ l ω h n Z) (hC : Cubre G C T U D P) (hU : #U ≤ 1)
    (hD : D = U) : ∃ L : Fin P → List V, Trozos G a L := by
  have UT : ∀ u ∈ U, u ∉ T := fun u hu => hM.DT u (hM.UD hu)
  have hT := hM.Tn
  have t1 : ∑ v, (a v - if v ∈ T then 1 else 0) + #T = 2 * P := by
    rw [← hM.su, ← filter_univ_mem T, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : v ∈ T
    · have := hM.a1 v h1; simp [h1]; omega
    · simp [h1]
  have gr := grado_resto G T U (fun _ _ => 0) (fun _ _ => rfl) (by simp) (by simp) hM.UA
  obtain ⟨L, hL⟩ := hC (fun _ _ => 0) (P - n) (fun v => a v - if v ∈ T then 1 else 0)
    (fun v => if v ∈ U then k v else k v - n) (fun _ _ => rfl) (by simp) (by simp) (by simp)
    (by omega) (by omega) (fun v => (Nat.sub_le _ _).trans (hM.a3 v)) (by omega) fun s hs => by
      have a1 := gr s hs
      have a2 := hM.de s
      simp only [sum_const_zero, add_zero] at a1
      by_cases h1 : s ∈ U
      · simp only [h1, hs, ite_true, ite_false] at a1 ⊢
        omega
      · have a3 := hM.Dk s (by rw [hD]; exact h1)
        simp only [h1, hs, ite_false] at a1 ⊢
        omega
  obtain ⟨H, hH⟩ : ∃ H, H = resto G T U fun _ _ => 0 := ⟨_, rfl⟩
  rw [← hH] at hL
  obtain ⟨N, hN⟩ : ∃ N : V → V → ℕ, ∀ x y, N x y = ∑ i, ed s(x, y) (L i) := ⟨_, fun _ _ => rfl⟩
  have Ns : ∀ x y, N x y = N y x := fun x y => by simp only [hN, Sym2.eq_swap (a := x)]
  have N1 : ∀ x y, N x y ≤ if G.Adj x y then 1 else 0 := fun x y => by
    rw [hN]
    by_cases h1 : H.Adj x y
    · rw [hL.si x y h1, ite_eq_left (by rw [hH] at h1; exact h1.1)]
    · refine (hL.nq x y h1).trans ?_
      split_ifs <;> simp_all
  obtain ⟨R, hR⟩ : ∃ R : SimpleGraph V, ∀ x y, R.Adj x y ↔ G.Adj x y ∧ N x y = 0 :=
    ⟨{ Adj := fun x y => G.Adj x y ∧ N x y = 0
       symm := ⟨fun x y h => ⟨h.1.symm, by rw [Ns]; exact h.2⟩⟩
       loopless := ⟨fun x h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have NR : ∀ x y, N x y + (if R.Adj x y then 1 else 0) = if G.Adj x y then 1 else 0 :=
    fun x y => by
      have := N1 x y
      simp only [hR]
      by_cases h2 : G.Adj x y <;> by_cases h3 : N x y = 0 <;> simp [h2, h3] at this ⊢ <;> omega
  have RT : ∀ x ∉ T, ∀ y, R.Adj x y → x ∈ U ∧ y ∈ T := fun x hx y h1 => by
    rw [hR] at h1
    by_contra h2
    have h3 : H.Adj x y := by
      rw [hH]
      exact ⟨h1.1, fun h' => hx h'.1, h2, fun h' => hx h'.2, rfl, rfl⟩
    have := hL.si x y h3
    rw [← hN, h1.2] at this
    omega
  have dT : ∀ v ∈ T, R.degree v % 2 = 1 := fun v hv => by
    have a1 : ∑ y, N v y + R.degree v = G.degree v := by
      rw [grado, grado, ← sum_add_distrib]; exact sum_congr rfl fun y _ => NR v y
    have a2 := grado_listas L (fun i => (hL.no i).1) v
    simp only [← hN, hL.pu] at a2
    have a3 := hM.a1 v hv
    have a4 := hM.de v
    simp only [hv, ite_true] at a2
    omega
  have dN : ∀ v ∉ T, R.degree v % 2 = 0 := fun v hv => by
    by_cases h1 : v ∈ U
    · have : R.neighborFinset v = T := by
        ext y
        rw [mem_neighborFinset]
        refine ⟨fun h2 => (RT v hv y h2).2, fun h2 => (hR _ _).2 ⟨hM.UA v h1 y h2, ?_⟩⟩
        have h3 : ¬ H.Adj v y := fun h3 => by rw [hH] at h3; exact h3.2.2.1 ⟨h1, h2⟩
        have := hL.nq v y h3
        rw [ite_eq_right (by tauto), ← hN] at this
        omega
      rw [← card_neighborFinset_eq_degree, this, hT]; omega
    · have : R.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset] at hy
        exact h1 (RT v hv y hy).1
      rw [this]
  obtain ⟨K, Λ, hΛ⟩ := impar R (by
    refine (card_le_card fun v hv => ?_).trans hU
    rw [mem_filter] at hv
    by_cases h1 : v ∈ T
    · have := dT v h1; have := Nat.even_iff.1 hv.2.2; omega
    · have h2 : 0 < #(R.neighborFinset v) := by rw [card_neighborFinset_eq_degree]; exact hv.2.1
      obtain ⟨y, hy⟩ := card_pos.1 h2
      rw [mem_neighborFinset] at hy
      exact (RT v h1 y hy).1)
  have hd : ∀ v, R.degree v % 2 = if v ∈ T then 1 else 0 := fun v => by
    by_cases h1 : v ∈ T
    · rw [dT v h1]; simp [h1]
    · rw [dN v h1]; simp [h1]
  have hK := cuantos R _ Λ hΛ
  rw [sum_congr rfl fun v _ => hd v, ← card_filter, filter_univ_mem, hT] at hK
  refine arma G a P (ι := Fin (P - n) ⊕ Fin K) (by simp; omega) (Sum.elim L Λ) ?_ ?_ ?_
  · rintro (i | i)
    · exact hL.no i
    · exact hΛ.1 i
  · intro v
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hL.pu, hΛ.2.1]
    simp only [hd]
    by_cases h1 : v ∈ T
    · have := hM.a1 v h1; simp [h1]; omega
    · simp [h1]
  · intro x y
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← hN, hΛ.2.2, NR]

end

section

theorem rayos {V : Type} (T : Finset V) (n : ℕ) (Λ : Fin n → List V) (yh xl : Fin n → V)
    (h1 : ∀ j, (Λ j).head? = some (yh j)) (h2 : ∀ j, (Λ j).getLast? = some (xl j))
    (h3 : ∀ j, yh j ∈ T ∧ xl j ∈ T)
    (h4 : ∀ v, ∑ j, en (some v) (Λ j) = if v ∈ T then 1 else 0) (w : V) (hw : w ∉ T) (x y : V) :
    ∑ j, ((if s(w, yh j) = s(x, y) then 1 else 0) + if s(xl j, w) = s(x, y) then 1 else 0) =
      (if w = x ∧ y ∈ T then 1 else 0) + if w = y ∧ x ∈ T then 1 else 0 := by
  have a1 : ∀ t ∈ T, (if s(w, t) = s(x, y) then 1 else 0) =
      (if w = x then (if t = y then 1 else 0) else 0) +
        if w = y then (if t = x then 1 else 0) else 0 := fun t ht => by
    have b1 : t ≠ w := fun h => hw (h ▸ ht)
    by_cases c1 : w = x
    · subst c1
      by_cases c2 : w = y
      · subst c2; simp [b1]
      · simp [c2]
    · by_cases c2 : w = y
      · subst c2; simp [c1, Sym2.eq_swap (a := w)]
      · simp [c1, c2]
  have a2 : ∀ j, ((if s(w, yh j) = s(x, y) then 1 else 0) +
      if s(xl j, w) = s(x, y) then 1 else 0) = (if w = x then en (some y) (Λ j) else 0) +
        if w = y then en (some x) (Λ j) else 0 := fun j => by
    rw [a1 _ (h3 j).1, Sym2.eq_swap (a := xl j), a1 _ (h3 j).2, en_eq (h1 j) (h2 j),
      en_eq (h1 j) (h2 j)]
    split_ifs <;> simp
  rw [sum_congr rfl fun j _ => a2 j, sum_add_distrib]
  congr 1
  · by_cases c : w = x
    · simp only [c, ite_true, true_and]; exact h4 y
    · simp [c]
  · by_cases c : w = y
    · simp only [c, ite_true, true_and]; exact h4 x
    · simp [c]

theorem puntas {V : Type} {n : ℕ} (e e' : Fin n → V) (e1 : e.Injective) (e2 : e'.Injective)
    (e3 : ∀ i j, e i ≠ e' j) (v : V) :
    ∑ j, ((if e j = v then 1 else 0) + if e' j = v then 1 else 0) =
      if ∃ j, e j = v ∨ e' j = v then 1 else 0 := by
  rw [sum_add_distrib]
  by_cases h1 : ∃ j, e j = v
  · obtain ⟨j, rfl⟩ := h1
    rw [ite_eq_left ⟨j, .inl rfl⟩]
    simp [e1.eq_iff, fun i => (e3 j i).symm]
  · by_cases h2 : ∃ j, e' j = v
    · obtain ⟨j, rfl⟩ := h2
      rw [ite_eq_left ⟨j, .inr rfl⟩]
      simp [e2.eq_iff, fun i => e3 i j]
    · push Not at h1 h2
      rw [ite_eq_right (by push Not; exact fun j => ⟨h1 j, h2 j⟩)]
      simp [h1, h2]

theorem ejes_grado {V : Type} [Fintype V] {G : SimpleGraph V} {C T D : Finset V} {n : ℕ}
    {e e' : Fin n → V} {w₁ w₂ : V} {A B E : Fin n → List V}
    (hE : Ejes G C T D n e e' w₁ w₂ A B E) (v : V) :
    ∑ y, ∑ j, (ed s(v, y) (A j) + ed s(v, y) (B j) + ed s(v, y) (E j)) +
      ∑ j, ((if e j = v then 1 else 0) + if e' j = v then 1 else 0) +
      2 * n * ((if w₁ = v then 1 else 0) + if w₂ = v then 1 else 0) =
        2 * ∑ j, ((A j ++ B j).count v + (E j).count v) := by
  have a0 : 2 * n * ((if w₁ = v then 1 else 0) + if w₂ = v then 1 else 0) =
      ∑ _j : Fin n, 2 * ((if w₁ = v then 1 else 0) + if w₂ = v then 1 else 0) := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [a0, sum_comm, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨n1, n2, -⟩ := List.nodup_append.1 (hE.nd j)
  have a1 := deg_list v n1
  have a2 := deg_list v n2
  have a3 := deg_list v (hE.nE j)
  rw [en_eq (hE.A1 j) (hE.A2 j)] at a1
  rw [en_eq (hE.B1 j) (hE.B2 j)] at a2
  rw [en_eq (hE.E1 j) (hE.E2 j)] at a3
  rw [sum_add_distrib, sum_add_distrib, List.count_append]
  omega

theorem cubre2 {V : Type} [Fintype V] (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ)
    (a k : V → ℕ) (κ γ l ω : ℝ) (h n : ℕ) {Q : ℕ} (Z : Fin Q → Finset V)
    (hM : Marco G C T U D P a k κ γ l ω h n Z) (hC : Cubre G C T U D P) (w₁ w₂ : V)
    (hw : w₁ ≠ w₂) (hU : U = {w₁, w₂}) (e e' : Fin n → V)
    (e4 : ∀ j, 1 ≤ a (e j) ∧ 1 ≤ a (e' j)) (e5 : ∀ j, e j ∉ T ∧ e' j ∉ T)
    (hP : 2 * n ≤ P) (A B E : Fin n → List V)
    (hE : Ejes G C T D n e e' w₁ w₂ A B E) (S : V → V → ℕ) (F : V → ℕ)
    (hS : ∀ x y, S x y = ∑ j, (ed s(x, y) (A j) + ed s(x, y) (B j) + ed s(x, y) (E j)))
    (hF : ∀ v, F v = ∑ j, ((if e j = v then 1 else 0) + if e' j = v then 1 else 0))
    (hF' : ∀ v, F v = if ∃ j, e j = v ∨ e' j = v then 1 else 0)
    (S1 : ∀ x y, S x y = S y x) (S2 : ∀ x y, S x y ≠ 0 → x ∉ T ∧ (x ∈ C ∨ x ∈ D)) :
    (∀ v, (if v ∈ T then 1 else 0) + F v ≤ a v) ∧
    ∃ L : Fin (P - 2 * n) → List V, Haz G (resto G T U S) T
      (fun v => a v - ((if v ∈ T then 1 else 0) + F v)) L := by
  have hT := hM.Tn
  have F1 : ∀ v, (if v ∈ T then 1 else 0) + F v ≤ a v := fun v => by
    rw [hF']
    by_cases h1 : ∃ j, e j = v ∨ e' j = v
    · obtain ⟨j, rfl | rfl⟩ := h1
      · have := (e4 j).1
        simp only [(e5 j).1, ite_false]; split_ifs <;> omega
      · have := (e4 j).2
        simp only [(e5 j).2, ite_false]; split_ifs <;> omega
    · rw [ite_eq_right h1]
      split_ifs with h2
      · exact hM.a1 v h2
      · omega
  refine ⟨F1, ?_⟩
  have F2 : ∑ v, F v = 2 * n := by
    rw [sum_congr rfl fun v _ => hF v, sum_comm]
    simp [sum_add_distrib, mul_comm]
  have F3 : ∑ v, (if v ∈ T then 1 else 0) = 2 * n := by
    rw [← card_filter, filter_univ_mem, hT]
  have t1 : ∑ v, (a v - ((if v ∈ T then 1 else 0) + F v)) + (2 * n + 2 * n) = 2 * P := by
    rw [← hM.su]
    nth_rw 1 [← F3]
    rw [← F2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := F1 v
    omega
  obtain ⟨c, hc⟩ : ∃ c : V → ℕ, ∀ v, c v = ∑ j, ((A j ++ B j).count v + (E j).count v) :=
    ⟨_, fun _ => rfl⟩
  have c1 : ∀ v, c v ≤ 2 * n := fun v => by
    rw [hc]
    refine (sum_le_card_nsmul _ _ 2 fun j _ => ?_).trans (by simp [mul_comm])
    have := List.nodup_iff_count_le_one.1 (hE.nd j) v
    have := List.nodup_iff_count_le_one.1 (hE.nE j) v
    omega
  have c2 : ∀ v ∈ D, c v = 2 * n := fun v hv => by
    have b1 : ∀ j, (A j ++ B j).count v + (E j).count v = 2 := fun j => by
      rw [List.count_eq_one_of_mem (hE.nd j) (hE.cu j v hv).1,
        List.count_eq_one_of_mem (hE.nE j) (hE.cu j v hv).2]
    rw [hc, sum_congr rfl fun j _ => b1 j]
    simp [mul_comm]
  have hUw : ∀ v, (if v ∈ U then #T else 0) =
      2 * n * ((if w₁ = v then 1 else 0) + if w₂ = v then 1 else 0) := fun v => by
    rw [hU, hT]
    by_cases b1 : w₁ = v
    · subst b1; simp [hw.symm]
    · by_cases b2 : w₂ = v
      · subst b2; simp [hw]
      · simp [b1, b2, Ne.symm b1, Ne.symm b2]
  have dg : ∀ v, ∑ y, S v y + F v + (if v ∈ U then #T else 0) = 2 * c v := fun v => by
    rw [hUw, hF, hc, ← ejes_grado hE v]
    simp only [hS]
  have S5 : ∀ x y, S x y ≤ if G.Adj x y then 1 else 0 := fun x y => by rw [hS]; exact hE.ar x y
  have gr := grado_resto G T U S S1 (fun x y h1 => (S2 x y h1).1) S5 hM.UA
  refine hC S (P - 2 * n) _ (fun v => k v + c v - 2 * n) S1 (fun x y h1 => (S2 x y h1).1)
    (fun x y h1 => (S2 x y h1).2) (fun x => ?_) (by omega) (by omega)
    (fun v => (Nat.sub_le _ _).trans (hM.a3 v)) (by omega) fun s hs => ?_
  · have := dg x; have := c1 x; omega
  · have a1 := gr s hs
    have a2 := hM.de s
    have a3 := dg s
    have a4 := F1 s
    have a5 : 2 * n ≤ k s + c s := by
      by_cases h1 : s ∈ D
      · have := c2 s h1; omega
      · have := hM.Dk s h1; omega
    simp only [hs, ite_false] at a4 ⊢
    omega

theorem resto2 {V : Type} [Fintype V] (G H : SimpleGraph V) (T U : Finset V) (P n : ℕ)
    (a k f : V → ℕ) (hde : ∀ v, G.degree v + a v + 2 * k v = 2 * P) (hT : #T = 2 * n)
    (hU : #U = 2) (UT : ∀ u ∈ U, u ∉ T) (UA : ∀ u ∈ U, ∀ t ∈ T, G.Adj u t)
    (hH1 : ∀ x y, H.Adj x y → G.Adj x y) (hH2 : ∀ t ∈ T, ∀ y, y ∉ T → (H.Adj t y ↔ G.Adj t y ∧ y ∉ U)) {P' : ℕ} (L : Fin P' → List V) (hL : Haz G H T f L)
    (hf : ∀ t ∈ T, f t + 1 = a t) : ∃ (R : SimpleGraph V) (Λ : Fin n → List V),
      (∀ x y, R.Adj x y ↔ G.Adj x y ∧ x ∈ T ∧ y ∈ T ∧ ∑ i, ed s(x, y) (L i) = 0) ∧
        Trozos R (fun v => if v ∈ T then 1 else 0) Λ := by
  obtain ⟨N, hN⟩ : ∃ N : V → V → ℕ, ∀ x y, N x y = ∑ i, ed s(x, y) (L i) := ⟨_, fun _ _ => rfl⟩
  have Ns : ∀ x y, N x y = N y x := fun x y => by simp only [hN, Sym2.eq_swap (a := x)]
  have N1 : ∀ x y, N x y ≤ if G.Adj x y then 1 else 0 := fun x y => by
    rw [hN]
    by_cases h1 : H.Adj x y
    · rw [hL.si x y h1, ite_eq_left (hH1 _ _ h1)]
    · refine (hL.nq x y h1).trans ?_
      split_ifs <;> simp_all
  obtain ⟨R, hR⟩ : ∃ R : SimpleGraph V, ∀ x y, R.Adj x y ↔ G.Adj x y ∧ x ∈ T ∧ y ∈ T ∧ N x y = 0 :=
    ⟨{ Adj := fun x y => G.Adj x y ∧ x ∈ T ∧ y ∈ T ∧ N x y = 0
       symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Ns]; exact h.2.2.2⟩⟩
       loopless := ⟨fun x h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have dT : ∀ v ∈ T, R.degree v % 2 = 1 := fun v hv => by
    have a1 : ∑ y, N v y + R.degree v + #U = G.degree v := by
      rw [grado, grado, ← filter_univ_mem U, card_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      have b1 := N1 v y
      simp only [hR, hv, true_and]
      by_cases c1 : y ∈ T
      · have c2 : y ∉ U := fun h => UT y h c1
        by_cases c3 : G.Adj v y <;> by_cases c4 : N v y = 0 <;> simp [c1, c2, c3, c4] at b1 ⊢ <;>
          omega
      · have c2 := hH2 v hv y c1
        by_cases c3 : H.Adj v y
        · have c4 := hL.si v y c3
          rw [← hN] at c4
          have c5 := c2.1 c3
          simp [c1, c4, c5.1, c5.2]
        · have c4 := hL.nq v y c3
          rw [ite_eq_right (by tauto), ← hN] at c4
          have c5 : N v y = 0 := by omega
          by_cases c6 : y ∈ U
          · simp [c1, c5, c6, (UA y c6 v hv).symm]
          · have c7 : ¬ G.Adj v y := fun h => c3 (c2.2 ⟨h, c6⟩)
            simp [c1, c5, c6, c7]
    have a2 := grado_listas L (fun i => (hL.no i).1) v
    simp only [← hN, hL.pu] at a2
    have a3 := hf v hv
    have a4 := hde v
    omega
  have dN : ∀ v ∉ T, R.degree v = 0 := fun v hv => by
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset, hR] at hy
    exact hv hy.2.1
  have hd : ∀ v, R.degree v % 2 = if v ∈ T then 1 else 0 := fun v => by
    by_cases h1 : v ∈ T
    · rw [dT v h1]; simp [h1]
    · rw [dN v h1]; simp [h1]
  obtain ⟨K, Λ, hΛ⟩ := impar R (by
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ h1 => ?_)]
    · omega
    · by_cases h2 : v ∈ T
      · have := dT v h2; have := Nat.even_iff.1 h1.2; omega
      · have := dN v h2; omega)
  simp only [hd] at hΛ
  have hK := cuantos R _ Λ hΛ
  rw [← card_filter, filter_univ_mem, hT] at hK
  obtain rfl : n = K := by omega
  exact ⟨R, Λ, fun x y => by rw [hR, hN], hΛ⟩

theorem reparte2 {V : Type} [Fintype V] (G R : SimpleGraph V) (T U : Finset V) (w₁ w₂ : V)
    (hw : w₁ ≠ w₂) (hU : U = {w₁, w₂}) (UT : ∀ u ∈ U, u ∉ T) (UA : ∀ u ∈ U, ∀ t ∈ T, G.Adj u t)
    (S N : V → V → ℕ) (S1 : ∀ x y, S x y = S y x) (S2 : ∀ x y, S x y ≠ 0 → x ∉ T)
    (S5 : ∀ x y, S x y ≤ if G.Adj x y then 1 else 0) (Ns : ∀ x y, N x y = N y x)
    (n1 : ∀ x y, (resto G T U S).Adj x y → N x y = 1)
    (n2 : ∀ x y, ¬ (resto G T U S).Adj x y →
      N x y ≤ if G.Adj x y ∧ x ∈ T ∧ y ∈ T then 1 else 0)
    (hR : ∀ x y, R.Adj x y ↔ G.Adj x y ∧ x ∈ T ∧ y ∈ T ∧ N x y = 0) (x y : V) :
    N x y + S x y + (if R.Adj x y then 1 else 0) +
      ((if w₁ = x ∧ y ∈ T then 1 else 0) + if w₁ = y ∧ x ∈ T then 1 else 0) +
      ((if w₂ = x ∧ y ∈ T then 1 else 0) + if w₂ = y ∧ x ∈ T then 1 else 0) =
        if G.Adj x y then 1 else 0 := by
  have w1 : w₁ ∉ T := UT _ (by simp [hU])
  have w2 : w₂ ∉ T := UT _ (by simp [hU])
  have key : ∀ x y, x ∈ T → N x y + S x y + (if R.Adj x y then 1 else 0) +
      ((if w₁ = x ∧ y ∈ T then 1 else 0) + if w₁ = y ∧ x ∈ T then 1 else 0) +
      ((if w₂ = x ∧ y ∈ T then 1 else 0) + if w₂ = y ∧ x ∈ T then 1 else 0) =
        if G.Adj x y then 1 else 0 := fun x y hx => by
    have a1 : S x y = 0 := by_contra fun h => S2 x y h hx
    have a2 : w₁ ≠ x := fun h => w1 (h ▸ hx)
    have a3 : w₂ ≠ x := fun h => w2 (h ▸ hx)
    by_cases hy : y ∈ T
    · have a4 : w₁ ≠ y := fun h => w1 (h ▸ hy)
      have a5 : w₂ ≠ y := fun h => w2 (h ▸ hy)
      have a6 := n2 x y fun h => h.2.1 ⟨hx, hy⟩
      simp only [hx, hy, and_true, true_and] at a6
      simp only [hR, a1, a2, a3, a4, a5, hx, hy, false_and, ite_false, true_and, add_zero]
      by_cases c1 : G.Adj x y <;> by_cases c2 : N x y = 0 <;> simp [c1, c2] at a6 ⊢ <;> omega
    · simp only [hR, a1, a2, a3, hx, hy, false_and, and_false, ite_false, add_zero, zero_add,
        and_true]
      by_cases c1 : y ∈ U
      · have a6 := n2 x y fun h => h.2.2.2.1 ⟨c1, hx⟩
        rw [ite_eq_right (by tauto)] at a6
        have a7 : N x y = 0 := by omega
        rw [a7, ite_eq_left (UA y c1 x hx).symm]
        rw [hU, mem_insert, mem_singleton] at c1
        rcases c1 with rfl | rfl
        · simp [hw.symm]
        · simp [hw]
      · have a8 : w₁ ≠ y := fun h => c1 (by simp [hU, h])
        have a9 : w₂ ≠ y := fun h => c1 (by simp [hU, h])
        simp only [a8, a9, ite_false, add_zero]
        by_cases c2 : G.Adj x y
        · rw [n1 x y ⟨c2, fun h => hy h.2, fun h => hy h.2, fun h => c1 h.1, a1,
            by rw [S1]; exact a1⟩]
          simp [c2]
        · have a6 := n2 x y fun h => c2 h.1
          rw [ite_eq_right (by tauto)] at a6
          simp [c2]; omega
  by_cases hx : x ∈ T
  · exact key x y hx
  by_cases hy : y ∈ T
  · have a1 := key y x hy
    rw [Ns y x, S1 y x] at a1
    simp only [R.adj_comm y x, G.adj_comm y x] at a1
    omega
  · simp only [hR, hx, hy, false_and, and_false, ite_false, add_zero]
    have a1 := S5 x y
    by_cases c1 : (resto G T U S).Adj x y
    · rw [n1 x y c1, c1.2.2.2.2.1]; simp [c1.1]
    · have a2 := n2 x y c1
      rw [ite_eq_right (by tauto)] at a2
      by_cases c2 : G.Adj x y
      · have a3 : S x y ≠ 0 := fun h => c1 ⟨c2, fun h => hx h.1, fun h => hy h.2, fun h => hx h.2, h,
          by rw [S1]; exact h⟩
        simp only [c2, ite_true] at a1 ⊢; omega
      · simp only [c2, ite_false] at a1 ⊢; omega

theorem cierre2 {V : Type} [Fintype V] (G : SimpleGraph V) (C T U D : Finset V) (P : ℕ)
    (a k : V → ℕ) (κ γ l ω : ℝ) (h n : ℕ) {Q : ℕ} (Z : Fin Q → Finset V)
    (hM : Marco G C T U D P a k κ γ l ω h n Z) (hC : Cubre G C T U D P) (w₁ w₂ : V)
    (hw : w₁ ≠ w₂) (hU : U = {w₁, w₂}) (e e' : Fin n → V) (e1 : e.Injective) (e2 : e'.Injective)
    (e3 : ∀ i j, e i ≠ e' j) (e4 : ∀ j, 1 ≤ a (e j) ∧ 1 ≤ a (e' j)) (e5 : ∀ j, e j ∉ T ∧ e' j ∉ T)
    (e6 : ∀ j, e j ∉ D ∧ e' j ∉ D) (hP : 2 * n ≤ P) (A B E : Fin n → List V)
    (hE : Ejes G C T D n e e' w₁ w₂ A B E) : ∃ L : Fin P → List V, Trozos G a L := by
  obtain ⟨S, hS⟩ : ∃ S : V → V → ℕ, ∀ x y, S x y =
      ∑ j, (ed s(x, y) (A j) + ed s(x, y) (B j) + ed s(x, y) (E j)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : V → ℕ, ∀ v, F v =
      ∑ j, ((if e j = v then 1 else 0) + if e' j = v then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hF' : ∀ v, F v = if ∃ j, e j = v ∨ e' j = v then 1 else 0 := fun v => by
    rw [hF, puntas e e' e1 e2 e3]
  have S1 : ∀ x y, S x y = S y x := fun x y => by simp only [hS, Sym2.eq_swap (a := x)]
  have S2 : ∀ x y, S x y ≠ 0 → x ∉ T ∧ (x ∈ C ∨ x ∈ D) := fun x y h1 => by
    rw [hS] at h1
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h1
    refine hE.de j x ?_
    rw [List.mem_append, List.mem_append]
    by_cases c1 : ed s(x, y) (A j) = 0
    · by_cases c2 : ed s(x, y) (B j) = 0
      · exact .inr (ed_ne_zero (by omega : ed s(x, y) (E j) ≠ 0)).1
      · exact .inl (.inr (ed_ne_zero c2).1)
    · exact .inl (.inl (ed_ne_zero c1).1)
  have UT : ∀ u ∈ U, u ∉ T := fun u hu => hM.DT u (hM.UD hu)
  have w1 : w₁ ∉ T := UT _ (by simp [hU])
  have w2 : w₂ ∉ T := UT _ (by simp [hU])
  obtain ⟨F1, L, hL⟩ := cubre2 G C T U D P a k κ γ l ω h n Z hM hC w₁ w₂ hw hU e e' e4 e5 hP A B E
    hE S F hS hF hF' S1 S2
  have FT : ∀ t ∈ T, F t = 0 := fun t ht => by
    rw [hF', ite_eq_right]
    rintro ⟨j, rfl | rfl⟩
    · exact (e5 j).1 ht
    · exact (e5 j).2 ht
  obtain ⟨R, Λ, hR, hΛ⟩ := resto2 G (resto G T U S) T U P n a k _ hM.de hM.Tn
    (by rw [hU]; exact card_pair hw) UT hM.UA (fun x y h1 => h1.1) (fun t ht y hy => by
      have b1 : S t y = 0 := by_contra fun h1 => (S2 t y h1).1 ht
      exact ⟨fun h1 => ⟨h1.1, fun h2 => h1.2.2.2.1 ⟨h2, ht⟩⟩, fun h1 => ⟨h1.1, fun h2 => hy h2.2,
        fun h2 => hy h2.2, fun h2 => h1.2 h2.1, b1, by rw [S1]; exact b1⟩⟩) L hL (fun t ht => by
      have := hM.a1 t ht
      simp only [ht, ite_true, FT t ht]; omega)
  have hne : ∀ j, Λ j ≠ [] := fun j h1 => by have := (hΛ.1 j).2; simp [h1] at this
  choose yh hy using fun j => (⟨_, List.head?_eq_some_head (hne j)⟩ : ∃ x, (Λ j).head? = some x)
  choose xl hx using fun j =>
    (⟨_, List.getLast?_eq_some_getLast (hne j)⟩ : ∃ x, (Λ j).getLast? = some x)
  have ΛT : ∀ j, ∀ x ∈ Λ j, x ∈ T := fun j x h1 => by
    by_contra h2
    refine avoid x (hΛ.1 j).1 (hΛ.1 j).2 (fun y => ?_) h1
    have h3 := hΛ.2.2 x y
    rw [ite_eq_right (fun h4 => h2 ((hR x y).1 h4).2.1), sum_eq_zero_iff] at h3
    exact h3 j (mem_univ j)
  have yT : ∀ j, yh j ∈ T ∧ xl j ∈ T := fun j =>
    ⟨ΛT j _ (List.mem_of_head? (hy j)), ΛT j _ (List.mem_of_getLast? (hx j))⟩
  have ET : ∀ j, ∀ x ∈ A j ++ B j ++ E j, x ∉ T := fun j x h1 => (hE.de j x h1).1
  have xy : ∀ j, xl j ≠ yh j := fun j h1 => by
    have h2 := (hΛ.1 j).1
    have h3 := (hΛ.1 j).2
    have h4 := hy j
    have h5 := hx j
    rcases h6 : Λ j with _ | ⟨u, M⟩
    · exact hne j h6
    · rw [h6] at h2 h3 h4 h5
      rcases M.eq_nil_or_concat with rfl | ⟨M', z, rfl⟩
      · simp at h3
      · simp only [List.head?_cons, Option.some.injEq] at h4
        rw [List.concat_eq_append, ← List.cons_append, List.getLast?_append] at h5
        simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at h5
        rw [h1, ← h4] at h5
        simp [h5] at h2
  have e0 : ∀ (f : Sym2 V) (z : V), ed f [z] = 0 := fun f z => by simp [ed, lk]
  have ed1 : ∀ j f, ed f (A j ++ (Λ j ++ B j)) = ed f (A j) + ed f (B j) + ed f (Λ j) +
      (if s(w₁, yh j) = f then 1 else 0) + if s(xl j, w₂) = f then 1 else 0 := fun j f => by
    rw [ed_join (hE.A2 j) (y := yh j) (by rw [List.head?_append_of_ne_nil _ (hne j), hy j]),
      ed_join (hx j) (hE.B1 j)]
    omega
  have ed2 : ∀ j f, ed f (xl j :: (E j ++ [yh j])) = ed f (E j) +
      (if s(w₂, yh j) = f then 1 else 0) + if s(xl j, w₁) = f then 1 else 0 := fun j f => by
    have hEn : E j ≠ [] := fun h1 => by have := hE.E1 j; simp [h1] at this
    rw [← List.singleton_append, ed_join (A := [xl j]) (x := xl j) (y := w₁) (by simp)
      (by rw [List.head?_append_of_ne_nil _ hEn, hE.E1 j]), ed_join (hE.E2 j) (y := yh j) (by simp),
      e0, e0]
    omega
  refine arma G a P (ι := Fin (P - 2 * n) ⊕ (Fin n ⊕ Fin n)) (by simp; omega)
    (Sum.elim L (Sum.elim (fun j => A j ++ (Λ j ++ B j)) fun j => xl j :: (E j ++ [yh j]))) ?_ ?_ ?_
  · rintro (i | j | j)
    · exact hL.no i
    · obtain ⟨b1, b2, b3⟩ := List.nodup_append.1 (hE.nd j)
      refine ⟨?_, ?_⟩
      · simp only [Sum.elim_inr, Sum.elim_inl]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨b1, ⟨(hΛ.1 j).1, b2, fun x h1 y h2 h3 => ?_⟩, fun x h1 y h2 h3 => ?_⟩
        · subst h3
          exact ET j x (by simp [h2]) (ΛT j x h1)
        · subst h3
          rcases List.mem_append.1 h2 with h4 | h4
          · exact ET j x (by simp [h1]) (ΛT j x h4)
          · exact b3 x h1 x h4 rfl
      · have := (hΛ.1 j).2
        simp only [Sum.elim_inr, Sum.elim_inl, List.length_append]; omega
    · refine ⟨?_, by simp⟩
      simp only [Sum.elim_inr]
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h1 => ?_, hE.nE j, by simp, fun x h1 y h2 h3 => ?_⟩
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact ET j _ (by simp [h2]) (yT j).2
        · exact xy j (List.mem_singleton.1 h2)
      · subst h3
        rw [List.mem_singleton.1 h2] at h1
        exact ET j _ (by simp [h1]) (yT j).1
  · intro v
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have b1 : ∀ j, en (some v) (A j ++ (Λ j ++ B j)) =
        (if e j = v then 1 else 0) + if e' j = v then 1 else 0 := fun j => by
      have hAn : A j ≠ [] := fun h1 => by have := hE.A1 j; simp [h1] at this
      have hBn : B j ≠ [] := fun h1 => by have := hE.B1 j; simp [h1] at this
      exact en_eq (by rw [List.head?_append_of_ne_nil _ hAn, hE.A1 j])
        (by rw [List.getLast?_append_of_ne_nil _ (by simp [hBn]),
          List.getLast?_append_of_ne_nil _ hBn, hE.B2 j]) v
    have b2 : ∀ j, en (some v) (xl j :: (E j ++ [yh j])) = en (some v) (Λ j) := fun j => by
      rw [en_eq (hy j) (hx j), en_eq (x := xl j) (y := yh j) (by simp) (by
        rw [← List.cons_append, List.getLast?_append]; simp), add_comm]
    rw [sum_congr rfl fun j _ => b1 j, sum_congr rfl fun j _ => b2 j, ← hF, hL.pu, hΛ.2.1]
    have := F1 v
    dsimp only
    omega
  · intro x y
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ed1, ed2]
    have r1 := rayos T n Λ yh xl hy hx yT hΛ.2.1 w₁ w1 x y
    have r2 := rayos T n Λ yh xl hy hx yT hΛ.2.1 w₂ w2 x y
    have r3 := reparte2 G R T U w₁ w₂ hw hU UT hM.UA S (fun x y => ∑ i, ed s(x, y) (L i)) S1
      (fun x y h1 => (S2 x y h1).1) (fun x y => by rw [hS]; exact hE.ar x y)
      (fun x y => by simp only [Sym2.eq_swap (a := x)]) hL.si hL.nq hR x y
    rw [← hΛ.2.2 x y, ← r1, ← r2, hS] at r3
    simp only [sum_add_distrib] at r3 ⊢
    refine Eq.trans ?_ r3
    ring

end

section

theorem chico (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    (m : ℝ) ^ (9 / 10 : ℝ) ≤ c * m := by
  have h2 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (h2.eventually_ge_atTop (1 / c))
  refine ⟨max m₀ 1, fun m hm' => ?_⟩
  have m1 : (0 : ℝ) < m := by exact_mod_cast (le_max_right m₀ 1).trans hm'
  have h3 := (div_le_iff₀ hc).1 (hm m ((le_max_left _ _).trans hm'))
  have h4 : (m : ℝ) = (m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add m1]; norm_num
  have h5 : 0 ≤ (m : ℝ) ^ (9 / 10 : ℝ) := by positivity
  calc (m : ℝ) ^ (9 / 10 : ℝ) = (m : ℝ) ^ (9 / 10 : ℝ) * 1 := (mul_one _).symm
    _ ≤ (m : ℝ) ^ (9 / 10 : ℝ) * ((m : ℝ) ^ (1 / 10 : ℝ) * c) := mul_le_mul_of_nonneg_left h3 h5
    _ = c * ((m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ)) := by ring
    _ = c * m := by rw [← h4]

theorem chico2 (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    c * ((m : ℝ) ^ (4 / 5 : ℝ) + 1) ≤ (m : ℝ) ^ (9 / 10 : ℝ) := by
  have h2 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (h2.eventually_ge_atTop (2 * c))
  refine ⟨max m₀ 1, fun m hm' => ?_⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right m₀ 1).trans hm'
  have h3 := hm m ((le_max_left _ _).trans hm')
  have h4 : (m : ℝ) ^ (9 / 10 : ℝ) = (m : ℝ) ^ (4 / 5 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h5 : 1 ≤ (m : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow m1 (by norm_num)
  rw [h4]
  calc c * ((m : ℝ) ^ (4 / 5 : ℝ) + 1) ≤ c * (2 * (m : ℝ) ^ (4 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = (m : ℝ) ^ (4 / 5 : ℝ) * (2 * c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)

theorem tinta {V J : Type} (Q : ℕ) (T₀ : Finset V) (F : J → Finset V)
    (hF : ∀ j, F j ⊆ T₀) (w : V → Option (Fin Q)) (p δ : ℝ)
    (H : ∀ j q, |(#{v ∈ F j | w v = some q} : ℝ) - #(F j) * p| ≤ δ) :
    ∃ (Z : Fin Q → Finset V) (T : Finset V) (n : ℕ), T ⊆ T₀ ∧ #T = 2 * n ∧ (∀ q, Z q ⊆ T) ∧
      (∀ q q', q ≠ q' → Disjoint (Z q) (Z q')) ∧ (∀ t ∈ T, ∃ q, t ∈ Z q) ∧
      (∀ j q, |(#{v ∈ F j | v ∈ Z q} : ℝ) - #(F j) * p| ≤ δ + 1) ∧
      ∀ j, |(#{v ∈ F j | v ∈ T} : ℝ) - #(F j) * (Q * p)| ≤ Q * (δ + 1) := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Finset V, T₁ = {v ∈ T₀ | w v ≠ none} := ⟨_, rfl⟩
  obtain ⟨X, x1, n, hn⟩ : ∃ X : Finset V, #X ≤ 1 ∧ ∃ n, #(T₁ \ X) = 2 * n := by
    rcases Nat.even_or_odd #T₁ with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨∅, by simp, r, by rw [sdiff_empty]; omega⟩
    · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #T₁)
      refine ⟨{x}, by simp, r, ?_⟩
      rw [card_sdiff_of_subset (singleton_subset_iff.2 hx), card_singleton]; omega
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin Q → Finset V, ∀ q v, v ∈ Z q ↔ v ∈ T₀ ∧ w v = some q ∧ v ∉ X :=
    ⟨fun q => {v ∈ T₀ | w v = some q ∧ v ∉ X}, fun q v => mem_filter⟩
  have hT : ∀ v, v ∈ T₁ \ X ↔ ∃ q, v ∈ Z q := fun v => by
    rw [mem_sdiff, hT₁, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h2
      exact ⟨q, (hZ q v).2 ⟨h1, hq, h3⟩⟩
    · rintro ⟨q, hq⟩
      obtain ⟨h1, h2, h3⟩ := (hZ q v).1 hq
      exact ⟨⟨h1, by simp [h2]⟩, h3⟩
  have dis : ∀ q q', q ≠ q' → Disjoint (Z q) (Z q') := fun q q' h1 => by
    rw [Finset.disjoint_left]
    intro v h2 h3
    have h4 := ((hZ _ _).1 h2).2.1
    rw [((hZ _ _).1 h3).2.1] at h4
    exact h1 (Option.some.inj h4).symm
  have key : ∀ j q, |(#{v ∈ F j | v ∈ Z q} : ℝ) - #(F j) * p| ≤ δ + 1 := fun j q => by
    have a1 : #{v ∈ F j | v ∈ Z q} ≤ #{v ∈ F j | w v = some q} := card_le_card fun v hv => by
      rw [mem_filter] at hv ⊢; exact ⟨hv.1, ((hZ _ _).1 hv.2).2.1⟩
    have a2 : #{v ∈ F j | w v = some q} ≤ #{v ∈ F j | v ∈ Z q} + 1 := by
      refine le_trans (card_le_card (t := {v ∈ F j | v ∈ Z q} ∪ X) fun v hv => ?_)
        ((card_union_le _ _).trans (by omega))
      rw [mem_filter] at hv
      rw [mem_union, mem_filter]
      by_cases h1 : v ∈ X
      · exact .inr h1
      · exact .inl ⟨hv.1, (hZ _ _).2 ⟨hF j hv.1, hv.2, h1⟩⟩
    have a3 := abs_le.1 (H j q)
    have a4 : (#{v ∈ F j | v ∈ Z q} : ℝ) ≤ #{v ∈ F j | w v = some q} := by exact_mod_cast a1
    have a5 : (#{v ∈ F j | w v = some q} : ℝ) ≤ #{v ∈ F j | v ∈ Z q} + 1 := by exact_mod_cast a2
    rw [abs_le]
    constructor <;> linarith [a3.1, a3.2]
  refine ⟨Z, T₁ \ X, n, fun v hv => ?_, hn, fun q v hv => (hT v).2 ⟨q, hv⟩, dis,
    fun t ht => (hT t).1 ht, key, fun j => ?_⟩
  · obtain ⟨q, hq⟩ := (hT v).1 hv
    exact ((hZ _ _).1 hq).1
  · have a1 : #{v ∈ F j | v ∈ T₁ \ X} = ∑ q, #{v ∈ F j | v ∈ Z q} := by
      rw [← card_biUnion]
      · congr 1; ext v
        simp only [mem_filter, mem_biUnion, mem_univ, true_and, hT]
        exact ⟨fun h => h.2.imp fun q hq => ⟨h.1, hq⟩, fun ⟨q, h⟩ => ⟨h.1, q, h.2⟩⟩
      · intro q _ q' _ h1
        rw [Function.onFun, Finset.disjoint_left]
        intro v h2 h3
        exact Finset.disjoint_left.1 (dis q q' h1) (mem_filter.1 h2).2 (mem_filter.1 h3).2
    have a2 : ((#{v ∈ F j | v ∈ T₁ \ X} : ℕ) : ℝ) - #(F j) * (Q * p) =
        ∑ q : Fin Q, ((#{v ∈ F j | v ∈ Z q} : ℝ) - #(F j) * p) := by
      rw [a1, sum_sub_distrib, Nat.cast_sum]; simp; ring
    rw [a2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun q _ => key j q).trans ?_)
    simp [mul_add]

theorem elige (Q h : ℕ) (hQ : 1 ≤ Q) (γ l : ℝ) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (l0 : 0 < l) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C T₀ : Finset V), m₀ ≤ #C →
      Fintype.card V ≤ 2 * #C → T₀ ⊆ C → Liga G.Adj C T₀ #C l h →
      ∃ (Z : Fin Q → Finset V) (T : Finset V) (n : ℕ), T ⊆ T₀ ∧ #T = 2 * n ∧
        (#T : ℝ) ≤ γ * #C ∧ (∀ q, Z q ⊆ T) ∧ (∀ q q', q ≠ q' → Disjoint (Z q) (Z q')) ∧
        (∀ t ∈ T, ∃ q, t ∈ Z q) ∧ (∀ q, Liga G.Adj C (Z q) #C (γ * l / (4 * Q)) h) ∧
        (∀ v q, |(#{t ∈ Z q | G.Adj v t} : ℝ) - 1 / Q * #{t ∈ T | G.Adj v t}| ≤
          (#C : ℝ) ^ (9 / 10 : ℝ)) ∧
        ∀ v, (#{t ∈ T | G.Adj v t} : ℝ) ≤
          γ * #{t ∈ T₀ | G.Adj v t} + (#C : ℝ) ^ (9 / 10 : ℝ) := by
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have Q1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨m₁, H1⟩ := azar 3
  obtain ⟨m₂, H2⟩ := chico2 (Q + 2) (by positivity)
  obtain ⟨m₃, H3⟩ := chico (γ / 2) (by positivity)
  obtain ⟨m₄, H4⟩ := chico (γ * l / (4 * Q)) (by positivity)
  refine ⟨m₁ + m₂ + m₃ + m₄ + 7 * (h + 1) * Q + 1, fun V _ G C T₀ hm hV hT₀ hL => ?_⟩
  obtain ⟨m, hm'⟩ : ∃ m, m = #C := ⟨_, rfl⟩
  rw [← hm'] at hm hV hL ⊢
  have H2 := H2 m (by omega)
  have H3 := H3 m (by omega)
  have H4 := H4 m (by omega)
  have δ0 : 0 ≤ (m : ℝ) ^ (4 / 5 : ℝ) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (m : ℝ) ^ (4 / 5 : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (m : ℝ) ^ (9 / 10 : ℝ) := ⟨_, rfl⟩
  rw [← hδ, ← hε] at H2
  rw [← hε] at H3 H4 ⊢
  rw [← hδ] at δ0
  choose! A a1 a2 a3 using hL
  let F : (V × Fin h × V) ⊕ Option V → Finset V := fun j =>
    j.elim (fun x => {y ∈ T₀ | y ∈ A x.1 x.2.1 ∧ G.Adj x.2.2 y})
      fun x => x.elim T₀ fun v => {y ∈ T₀ | G.Adj v y}
  let p : Option (Fin Q) → ℝ := fun a => a.elim (1 - γ / 2) fun _ => γ / (2 * Q)
  obtain ⟨w, -, hw⟩ := H1 m (by omega) V (Option (Fin Q))
    (((V × Fin h × V) ⊕ Option V) × Fin Q) p (fun j => F j.1) (fun j => {some j.2})
    (fun a => by
      rcases a with _ | a
      · simp only [p, Option.elim_none]; linarith
      · simp only [p, Option.elim_some]; positivity) (by
      rw [Fintype.sum_option]
      simp only [p, Option.elim_none, Option.elim_some, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp; ring) hV (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
      rw [← hN] at hV ⊢
      have b1 : N * (h * N) ≤ 4 * h * (m * m) := by
        calc N * (h * N) = h * (N * N) := by ring
          _ ≤ h * ((2 * m) * (2 * m)) := by gcongr
          _ = _ := by ring
      have m1 : 1 ≤ m := by omega
      have b2 : N + 1 ≤ 3 * (m * m) := by nlinarith
      calc (N * (h * N) + (N + 1)) * Q ≤ (4 * h * (m * m) + 3 * (m * m)) * Q := by gcongr
        _ ≤ (7 * (h + 1) * Q) * (m * m) := by
          have b3 := Nat.zero_le (h * (m * m) * Q)
          have b4 := Nat.zero_le ((m * m) * Q)
          nlinarith
        _ ≤ m * (m * m) := by gcongr; omega
        _ = m ^ 3 := by ring)
  have hw' : ∀ j q, |(#{v ∈ F j | w v = some q} : ℝ) - #(F j) * (γ / (2 * Q))| ≤ δ := fun j q => by
    have := hw (j, q)
    simp only [mem_singleton, sum_singleton, p, Option.elim_some] at this
    rw [hδ]; exact this
  obtain ⟨Z, T, n, t1, t2, t3, t4, t5, t6, t7⟩ := tinta Q T₀ F (fun j => by
    rcases j with x | _ | v
    · exact filter_subset _ _
    · exact subset_rfl
    · exact filter_subset _ _) w (γ / (2 * Q)) δ hw'
  have Qγ : (Q : ℝ) * (γ / (2 * Q)) = γ / 2 := by field_simp
  rw [Qγ] at t7
  have ZT0 : ∀ q, Z q ⊆ T₀ := fun q => (t3 q).trans t1
  have tT : ∀ v, #{t ∈ T | G.Adj v t} = #{y ∈ F (.inr (some v)) | y ∈ T} := fun v => by
    congr 1; ext y
    simp only [F, Sum.elim_inr, Option.elim_some, mem_filter]
    exact ⟨fun h1 => ⟨⟨t1 h1.1, h1.2⟩, h1.1⟩, fun h1 => ⟨h1.2, h1.1.2⟩⟩
  have tZ : ∀ v q, #{t ∈ Z q | G.Adj v t} = #{y ∈ F (.inr (some v)) | y ∈ Z q} := fun v q => by
    congr 1; ext y
    simp only [F, Sum.elim_inr, Option.elim_some, mem_filter]
    exact ⟨fun h1 => ⟨⟨ZT0 q h1.1, h1.2⟩, h1.1⟩, fun h1 => ⟨h1.2, h1.1.2⟩⟩
  have Hδ : Q * (δ + 1) ≤ ε := by nlinarith
  have Hδ1 : 2 * (δ + 1) ≤ ε := by nlinarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨Z, T, n, t1, t2, ?_, t3, t4, t5, fun q u hu => ?_, fun v q => ?_, fun v => ?_⟩
  · have b1 := abs_le.1 (t7 (.inr none))
    have b2 : ({v ∈ F (.inr none) | v ∈ T} : Finset V) = T := by
      ext y
      simp only [F, Sum.elim_inr, Option.elim_none, mem_filter]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨t1 h1, h1⟩⟩
    have b3 : F (.inr none) = T₀ := rfl
    rw [b2, b3] at b1
    have b4 : (#T₀ : ℝ) ≤ m := by rw [hm']; exact_mod_cast card_le_card hT₀
    nlinarith [b1.2]
  · refine ⟨A u, a1 u hu, fun i hi v hv => ?_, a3 u hu⟩
    have b1 := a2 u hu i hi v hv
    have b2 := abs_le.1 (t6 (.inl (u, ⟨i, hi⟩, v)) q)
    have b3 : #{y ∈ F (.inl (u, ⟨i, hi⟩, v)) | y ∈ Z q} = #{x ∈ Z q | x ∈ A u i ∧ G.Adj v x} := by
      congr 1; ext y
      simp only [F, Sum.elim_inl, mem_filter]
      exact ⟨fun h1 => ⟨h1.2, h1.1.2⟩, fun h1 => ⟨⟨ZT0 q h1.1, h1.2⟩, h1.1⟩⟩
    rw [b3] at b2
    have b4 : l * m ≤ #(F (.inl (u, ⟨i, hi⟩, v))) := b1
    have b5 := mul_le_mul_of_nonneg_right b4 (by positivity : 0 ≤ γ / (2 * Q))
    have b6 : l * m * (γ / (2 * Q)) = 2 * (γ * l / (4 * Q) * m) := by field_simp; ring
    linarith [b2.1]
  · rw [tT, tZ]
    have b1 := abs_le.1 (t6 (.inr (some v)) q)
    have b2 := abs_le.1 (t7 (.inr (some v)))
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = #{y ∈ F (.inr (some v)) | y ∈ T} := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = #{y ∈ F (.inr (some v)) | y ∈ Z q} := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : ℝ, f = #(F (.inr (some v))) := ⟨_, rfl⟩
    rw [← hx, ← hf] at b2
    rw [← hz, ← hf] at b1
    rw [← hx, ← hz]
    have b3 : 1 / (Q : ℝ) * (x - f * (γ / 2)) = 1 / Q * x - f * (γ / (2 * Q)) := by
      field_simp
    have b4 : 1 / (Q : ℝ) * (Q * (δ + 1)) = δ + 1 := by field_simp
    have b5 : |1 / (Q : ℝ) * (x - f * (γ / 2))| ≤ δ + 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Q), ← b4]
      exact mul_le_mul_of_nonneg_left (abs_le.2 b2) (by positivity)
    rw [b3] at b5
    have b6 := abs_le.1 b5
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b6.1, b6.2]
  · rw [tT]
    have b2 := abs_le.1 (t7 (.inr (some v)))
    have b3 : F (.inr (some v)) = {t ∈ T₀ | G.Adj v t} := rfl
    rw [b3] at b2 ⊢
    have b4 : (0 : ℝ) ≤ #{t ∈ T₀ | G.Adj v t} := Nat.cast_nonneg _
    nlinarith [b2.2]

end

section

theorem fin_lista {V : Type} (u v : V) (x : List V) : (u :: x ++ [v]).getLast? = some v :=
  List.getLast?_concat

theorem par_listas {V : Type} [Fintype V] {R : V → V → Prop} (hR : ∀ u v, R u v → R v u)
    {A B : List V} (h : (A ++ B).Nodup) (hA : A.IsChain R) (hB : B.IsChain R) :
    (∀ v, ∑ u, (ed s(v, u) A + ed s(v, u) B) ≤ 2) ∧
      ∀ u v, ed s(u, v) A + ed s(u, v) B ≤ if R u v then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
  refine ⟨fun v => ?_, fun u v => ?_⟩
  · have a1 := deg_list v h1
    have a2 := deg_list v h2
    have a3 := List.nodup_iff_count_le_one.1 h v
    rw [List.count_append] at a3
    rw [sum_add_distrib]; omega
  · have a1 := ed_le_one h1 u v
    have a2 := ed_le_one h2 u v
    by_cases c1 : ed s(u, v) A = 0
    · by_cases c2 : ed s(u, v) B = 0
      · rw [c1, c2]; exact Nat.zero_le _
      · rw [ite_eq_left (ed_chain hR hB c2)]; omega
    · have c2 : ed s(u, v) B = 0 := by
        by_contra c2
        exact h3 u (ed_ne_zero c1).1 u (ed_ne_zero c2).1 rfl
      rw [ite_eq_left (ed_chain hR hA c1)]; omega

theorem ejes (l : ℝ) (h : ℕ) (h0 : 0 < l) (h1 : l ≤ 1) : ∃ (γ₀ : ℝ) (m₀ : ℕ), 0 < γ₀ ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C D T : Finset V) (n : ℕ) (e e' : Fin n → V)
      (w₁ w₂ : V), m₀ ≤ #C → Liga G.Adj C C #C l h → #T = 2 * n → (#T : ℝ) ≤ 2 * γ₀ * #C →
      (∀ d ∈ D, (#{u | u ≠ d ∧ ¬ G.Adj d u} : ℝ) ≤ 7 * γ₀ * #C) → (∀ v ∈ D, v ∉ T) →
      w₁ ∈ D → w₂ ∈ D → w₁ ≠ w₂ → (∀ j, e j ∈ C ∧ e j ∉ T ∧ e j ∉ D) →
      (∀ j, e' j ∈ C ∧ e' j ∉ T ∧ e' j ∉ D) → (∀ j, e j ≠ e' j) →
      ∃ A B E : Fin n → List V, Ejes G C T D n e e' w₁ w₂ A B E := by
  obtain ⟨l₁, m₁, l10, l11, HS⟩ := liga_suma l (1 / 2) h h0 (by norm_num)
  obtain ⟨ζ, z₀, ζ0, HT⟩ := tramo (l₁ / 4) (h + 2) (by positivity) (by linarith)
  obtain ⟨γ, γ0, γ1, γ2⟩ : ∃ γ : ℝ, 0 < γ ∧ 400 * γ ≤ l₁ ∧ 40 * γ ≤ ζ :=
    ⟨min (l₁ / 400) (ζ / 40), lt_min (by positivity) (by positivity),
      by linarith [min_le_left (l₁ / 400) (ζ / 40)], by linarith [min_le_right (l₁ / 400) (ζ / 40)]⟩
  obtain ⟨m₂, H2⟩ := exists_nat_ge ((h + 10) / γ)
  refine ⟨γ, m₁ + z₀ + m₂, γ0, fun V _ G C D T n e e' w₁ w₂ hm hL hT hTγ hD hDT w1 w2 hw he he'
    hee => ?_⟩
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = #C := ⟨_, rfl⟩
  have hγm : h + 10 ≤ γ * m := by
    have a1 : (m₂ : ℝ) ≤ m := by rw [hm']; exact_mod_cast (by omega : m₂ ≤ #C)
    have a2 := (div_le_iff₀ γ0).1 (H2.trans a1)
    linarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have m0 : 0 ≤ m := by rw [hm']; exact Nat.cast_nonneg _
  have lm : 400 * (γ * m) ≤ l₁ * m := by nlinarith
  have ζm : 40 * (γ * m) ≤ ζ * m := by nlinarith
  have γm : 400 * (γ * m) ≤ m := by nlinarith
  have hTn : (#T : ℝ) = 2 * n := by exact_mod_cast hT
  rw [← hm'] at hTγ
  have hD' : ∀ d ∈ D, (#{u | u ≠ d ∧ ¬ G.Adj d u} : ℝ) ≤ 7 * (γ * m) := fun d hd => by
    have := hD d hd; rw [← hm'] at this; linarith
  have hS := HS V G C C D (by omega) subset_rfl hL fun v hv => by
    have a1 : C ⊆ {u ∈ C | G.Adj v u} ∪ ({v} ∪ ({u | u ≠ v ∧ ¬ G.Adj v u} : Finset V)) :=
      fun u hu => by
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]; tauto
    have a2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card a1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))
    push_cast [card_singleton] at a2
    have a3 := hD' v hv
    rw [← hm'] at a2 ⊢
    linarith
  rw [← hm'] at hS
  have CC : C ⊆ C ∪ D := subset_union_left
  have DC : D ⊆ C ∪ D := subset_union_right
  have wT : ∀ v ∈ D, v ∉ T := hDT
  have ew : ∀ j, e j ≠ w₁ ∧ e j ≠ w₂ ∧ e' j ≠ w₁ ∧ e' j ≠ w₂ := fun j =>
    ⟨fun h => (he j).2.2 (h ▸ w1), fun h => (he j).2.2 (h ▸ w2), fun h => (he' j).2.2 (h ▸ w1),
      fun h => (he' j).2.2 (h ▸ w2)⟩
  let P1 : Fin n → List V × List V → Prop := fun j o => (o.1 ++ o.2).Nodup ∧
    (∀ x ∈ o.1 ++ o.2, x ∉ T ∧ (x ∈ C ∨ x ∈ D)) ∧ o.1.head? = some (e j) ∧
      o.1.getLast? = some w₁ ∧ o.2.head? = some w₂ ∧ o.2.getLast? = some (e' j) ∧
        ∀ d ∈ D, d ∈ o.1 ++ o.2
  let P2 : List V × List V → Prop := fun o => o.2 = [] ∧ o.1.Nodup ∧
    (∀ x ∈ o.1, x ∉ T ∧ (x ∈ C ∨ x ∈ D)) ∧ o.1.head? = some w₁ ∧ o.1.getLast? = some w₂ ∧
      ∀ d ∈ D, d ∈ o.1
  obtain ⟨L, L1, -, L3⟩ := turnos (O := List V × List V)
    (fun o u v => ed s(u, v) o.1 + ed s(u, v) o.2)
    (fun o u v => by simp only [Sym2.eq_swap (a := u)]) G.Adj (fun u v h => h.symm) (n + n) (n + n)
    le_rfl (fun c => Fin.addCases P1 (fun _ => P2) c) fun c R' r1 r2 r3 => by
      have r4 : ∀ v, (#{u | G.Adj v u ∧ ¬ R' v u} : ℝ) ≤ 4 * (γ * m) := fun v => by
        have a1 := (Nat.cast_le (α := ℝ)).2 (r3 v)
        push_cast at a1
        linarith
      have hL' : Liga R' (C ∪ D) C m (l₁ / 4) (h + 2) := by
        refine liga_poda G.Adj R' (C ∪ D) C C m l₁ (h + 2) (by positivity) hS subset_rfl
          (by simp; positivity) fun v => ?_
        refine le_trans ?_ ((r4 v).trans (by linarith))
        exact_mod_cast card_le_card fun u hu => by
          rw [mem_filter] at hu ⊢; exact ⟨mem_univ _, hu.2⟩
      have dD : ∀ d ∈ D, (#{u ∈ C ∪ D | u ≠ d ∧ ¬ R' d u} : ℝ) ≤ ζ * #C := fun d hd => by
        have a1 : ({u ∈ C ∪ D | u ≠ d ∧ ¬ R' d u} : Finset V) ⊆
            ({u | u ≠ d ∧ ¬ G.Adj d u} : Finset V) ∪ ({u | G.Adj d u ∧ ¬ R' d u} : Finset V) :=
          fun u hu => by
            simp only [mem_union, mem_filter, mem_univ, true_and] at hu ⊢; tauto
        have a2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card a1).trans (card_union_le _ _))
        push_cast at a2
        have a3 := hD' d hd
        have a4 := r4 d
        rw [← hm']; linarith
      have hL'' := hL'
      rw [hm'] at hL''
      have largo := fun Φ => HT V R' (C ∪ D) C D Φ #C (by omega) r1 CC DC hL'' dD
      refine Fin.addCases (fun j => ?_) (fun j => ?_) c
      · obtain ⟨x, x1, x2, x3, x4, x5⟩ := camino R' r1 (C ∪ D) C m (l₁ / 4) (h + 2) hL'
          (insert (e j) (insert w₁ T)) (by
            have a1 := (Nat.cast_le (α := ℝ)).2 ((card_insert_le (e j) (insert w₁ T)).trans
              (Nat.add_le_add_right (card_insert_le w₁ T) 1))
            push_cast at a1 ⊢
            linarith) w₂ (e' j) (DC w2) (CC (he' j).1) (ew j).2.2.2.symm
        have B1 : ∀ y ∈ w₂ :: x ++ [e' j], y ≠ e j ∧ y ≠ w₁ ∧ y ∉ T ∧ (y ∈ C ∨ y ∈ D) :=
          fun y hy => by
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
              or_false] at hy
            rcases hy with rfl | hy | rfl
            · exact ⟨(ew j).2.1.symm, hw.symm, hDT _ w2, .inr w2⟩
            · have := x4 y hy
              simp only [mem_insert, not_or] at this
              exact ⟨this.2.1, this.2.2.1, this.2.2.2, .inl this.1⟩
            · exact ⟨(hee j).symm, (ew j).2.2.1, (he' j).2.1, .inl (he' j).1⟩
        obtain ⟨x', y1, y2, y3, y4⟩ := largo (T ∪ (w₂ :: x ++ [e' j]).toFinset) (by
            have a1 := (Nat.cast_le (α := ℝ)).2 ((card_union_le T (w₂ :: x ++ [e' j]).toFinset).trans
              (Nat.add_le_add_left (List.toFinset_card_le _) _))
            have a2 : (x.length : ℝ) ≤ h + 2 := by exact_mod_cast x2
            simp only [List.length_append, List.length_cons, List.length_nil] at a1
            push_cast at a1
            rw [← hm']; linarith) (e j) (CC (he j).1) w₁ (DC w1) (ew j).1
          (by
            rw [mem_union, List.mem_toFinset, not_or]
            exact ⟨(he j).2.1, fun h => (B1 _ h).1 rfl⟩)
          (by
            rw [mem_union, List.mem_toFinset, not_or]
            exact ⟨hDT _ w1, fun h => (B1 _ h).2.1 rfl⟩)
        have A1 : ∀ y ∈ e j :: x' ++ [w₁], y ∉ w₂ :: x ++ [e' j] ∧ y ∉ T ∧ (y ∈ C ∨ y ∈ D) :=
          fun y hy => by
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
              or_false] at hy
            rcases hy with rfl | hy | rfl
            · exact ⟨fun h => (B1 _ h).1 rfl, (he j).2.1, .inl (he j).1⟩
            · have := y3 y hy
              rw [mem_union, List.mem_toFinset, not_or] at this
              exact ⟨this.1.2, this.1.1, this.2⟩
            · exact ⟨fun h => (B1 _ h).2.1 rfl, hDT _ w1, .inr w1⟩
        have nd : ((e j :: x' ++ [w₁]) ++ (w₂ :: x ++ [e' j])).Nodup :=
          List.nodup_append.2 ⟨y1, x3, fun y h2 z h3 h4 => (A1 y h2).1 (h4 ▸ h3)⟩
        refine ⟨(e j :: x' ++ [w₁], w₂ :: x ++ [e' j]), ?_, par_listas r1 nd y2 x5⟩
        rw [Fin.addCases_left]
        refine ⟨nd, fun y hy => ?_, by simp, fin_lista _ _ _, by simp, fin_lista _ _ _, fun d hd => ?_⟩
        · rcases List.mem_append.1 hy with h2 | h2
          · exact (A1 y h2).2
          · exact (B1 y h2).2.2
        · by_cases h2 : d ∈ w₂ :: x ++ [e' j]
          · exact List.mem_append.2 (.inr h2)
          · refine List.mem_append.2 (.inl (y4 d hd ?_))
            rw [mem_union, List.mem_toFinset, not_or]
            exact ⟨hDT d hd, h2⟩
      · obtain ⟨x', y1, y2, y3, y4⟩ := largo T (by rw [← hm']; linarith) w₁ (DC w1) w₂ (DC w2) hw
          (hDT _ w1) (hDT _ w2)
        refine ⟨(w₁ :: x' ++ [w₂], []), ?_, par_listas r1 (by simpa using y1) y2 List.isChain_nil⟩
        rw [Fin.addCases_right]
        refine ⟨rfl, y1, fun y hy => ?_, by simp, fin_lista _ _ _, fun d hd => y4 d hd (hDT d hd)⟩
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hy
        rcases hy with rfl | hy | rfl
        · exact ⟨hDT _ w1, .inr w1⟩
        · exact y3 y hy
        · exact ⟨hDT _ w2, .inr w2⟩
  have q1 : ∀ j, P1 j (L (Fin.castAdd n j)) := fun j => by
    have := L1 (Fin.castAdd n j); rwa [Fin.addCases_left] at this
  have q2 : ∀ j, P2 (L (Fin.natAdd n j)) := fun j => by
    have := L1 (Fin.natAdd n j); rwa [Fin.addCases_right] at this
  exact ⟨fun j => (L (Fin.castAdd n j)).1, fun j => (L (Fin.castAdd n j)).2,
    fun j => (L (Fin.natAdd n j)).1,
    { nd := fun j => (q1 j).1
      nE := fun j => (q2 j).2.1
      de := fun j x hx => by
        rcases List.mem_append.1 hx with h2 | h2
        · exact (q1 j).2.1 x h2
        · exact (q2 j).2.2.1 x h2
      A1 := fun j => (q1 j).2.2.1
      A2 := fun j => (q1 j).2.2.2.1
      B1 := fun j => (q1 j).2.2.2.2.1
      B2 := fun j => (q1 j).2.2.2.2.2.1
      E1 := fun j => (q2 j).2.2.2.1
      E2 := fun j => (q2 j).2.2.2.2.1
      cu := fun j d hd => ⟨(q1 j).2.2.2.2.2.2 d hd, (q2 j).2.2.2.2.2 d hd⟩
      ar := fun x y => by
        have a1 := L3 x y
        rw [Fin.sum_univ_add] at a1
        rw [sum_add_distrib]
        refine le_trans (Nat.add_le_add_left (sum_le_sum fun j _ => Nat.le_add_right _ _) _) a1 }⟩

end

section

theorem no_vecinos {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    #{u | u ≠ v ∧ ¬ G.Adj v u} + G.degree v + 1 = Fintype.card V := by
  have h1 : ({u | u ≠ v ∧ ¬ G.Adj v u} : Finset V) = (insert v (G.neighborFinset v))ᶜ := by
    ext u; simp
  rw [h1, add_assoc, ← card_neighborFinset_eq_degree,
    ← card_insert_of_notMem (show v ∉ G.neighborFinset v by simp), add_comm, card_add_card_compl]

theorem marco_de {V : Type} [Fintype V] (G : SimpleGraph V) (C D : Finset V) (P : ℕ)
    (a k : V → ℕ) (l κ κ' γ ω ω' ε ϑ m l₃ : ℝ) (h Q m₀ m₂ : ℕ) (hD : Dato G C P a k l h ε ω' ϑ m₀)
    (hm' : m = #C) (m0 : 0 < m) (hC0 : 0 < #C) (hV1 : (Fintype.card V : ℝ) ≤ m + γ * m)
    (hC2 : Fintype.card V ≤ 2 * #C) (h0 : 0 < l) (h1 : l ≤ 1) (κ0 : 0 < κ) (κ2 : κ ≤ κ')
    (γ0 : 0 < γ) (γ3 : 400 * γ ≤ l) (ω0 : 0 < ω) (ω2 : ω ≤ ω') (m4 : 100 ≤ γ * m)
    (lm : 400 * (γ * m) ≤ l * m) (γm : γ * m ≤ m / 400) (κm : γ * m ≤ κ * m)
    (hP : m / 2 - γ * m / 2 ≤ P) (hμ : (#{v ∈ C | (k v : ℝ) < κ' * m} : ℝ) ≤ l / 16 * m)
    (hl₃ : l₃ = γ * (l / 4) / (4 * Q)) (H3 : (#C : ℝ) ^ (9 / 10 : ℝ) ≤ ω / 4 * #C)
    (Dm : ∀ v, v ∈ D ↔ (k v : ℝ) < γ * m)
    (Dn : ∀ v ∈ D, (#{u | u ≠ v ∧ ¬ G.Adj v u} : ℝ) ≤ 7 * γ * m) (h2C : m₂ ≤ #C)
    (HT : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C T₀ : Finset V), m₂ ≤ #C →
      Fintype.card V ≤ 2 * #C → T₀ ⊆ C → Liga G.Adj C T₀ #C (l / 4) h →
      ∃ (Z : Fin Q → Finset V) (T : Finset V) (n : ℕ), T ⊆ T₀ ∧ #T = 2 * n ∧
        (#T : ℝ) ≤ γ * #C ∧ (∀ q, Z q ⊆ T) ∧ (∀ q q', q ≠ q' → Disjoint (Z q) (Z q')) ∧
        (∀ t ∈ T, ∃ q, t ∈ Z q) ∧ (∀ q, Liga G.Adj C (Z q) #C (γ * (l / 4) / (4 * Q)) h) ∧
        (∀ v q, |(#{t ∈ Z q | G.Adj v t} : ℝ) - 1 / Q * #{t ∈ T | G.Adj v t}| ≤
          (#C : ℝ) ^ (9 / 10 : ℝ)) ∧
        ∀ v, (#{t ∈ T | G.Adj v t} : ℝ) ≤
          γ * #{t ∈ T₀ | G.Adj v t} + (#C : ℝ) ^ (9 / 10 : ℝ))
    (U : Finset V) (hUD : U ⊆ D) (hU2 : #U ≤ 2) :
    ∃ (T₀ T : Finset V) (n : ℕ) (Z : Fin Q → Finset V),
      T ⊆ T₀ ∧ T₀ ⊆ C ∧ (∀ v ∈ T₀, 1 ≤ a v ∧ v ∉ D) ∧ l / 4 * m ≤ #T₀ ∧ (#T : ℝ) ≤ γ * m ∧
        Marco G C T U D P a k κ γ l₃ ω h n Z := by
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset V,
    T₀ = {v ∈ C | 1 ≤ a v ∧ κ * m ≤ k v ∧ ∀ u ∈ U, G.Adj u v} := ⟨_, rfl⟩
  have T0m : ∀ v, v ∈ T₀ ↔ v ∈ C ∧ 1 ≤ a v ∧ κ * m ≤ k v ∧ ∀ u ∈ U, G.Adj u v :=
    fun v => by rw [hT₀, mem_filter]
  have T0C : T₀ ⊆ C := fun v hv => ((T0m v).1 hv).1
  have hL : Liga G.Adj C T₀ m (l / 4) h := by
    have hli := hD.li
    rw [← hm'] at hli
    refine liga_poda G.Adj G.Adj C _ T₀ m l h (by positivity) hli (fun v hv => ?_) ?_ fun v => ?_
    · have := (T0m v).1 hv
      exact mem_filter.2 ⟨this.1, .inl this.2.1⟩
    · have h2 : ({v ∈ C | 1 ≤ a v ∨ k v = 0} : Finset V) \ T₀ ⊆ {v ∈ C | (k v : ℝ) < κ' * m} ∪
          U.biUnion fun u => insert u ({v | v ≠ u ∧ ¬ G.Adj u v} : Finset V) := fun v hv => by
        rw [mem_sdiff, mem_filter, T0m] at hv
        rw [mem_union, mem_filter, mem_biUnion]
        by_contra! h3
        obtain ⟨⟨a1, a2⟩, a3⟩ := hv
        have a4 := h3.1 a1
        have a5 : κ * m ≤ k v := (mul_le_mul_of_nonneg_right κ2 m0.le).trans a4
        refine a3 ⟨a1, a2.resolve_right fun h4 => ?_, a5, fun u hu => ?_⟩
        · rw [h4] at a5
          have : 0 < κ * m := by positivity
          simp at a5; linarith
        · have := h3.2 u hu
          simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at this
          exact this.2 this.1
      have h3 : (#(U.biUnion fun u => insert u ({v | v ≠ u ∧ ¬ G.Adj u v} : Finset V)) : ℝ) ≤
          #U * (7 * γ * m + 1) := by
        refine le_trans ((Nat.cast_le (α := ℝ)).2 card_biUnion_le) ?_
        rw [Nat.cast_sum, ← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun u hu => ?_
        refine le_trans ((Nat.cast_le (α := ℝ)).2 (card_insert_le _ _)) ?_
        push_cast
        linarith [Dn u (hUD hu)]
      have h4 : (#U : ℝ) ≤ 2 := by exact_mod_cast hU2
      have h5 : (#U : ℝ) * (7 * γ * m + 1) ≤ 2 * (7 * γ * m + 1) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have h6 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h2).trans (card_union_le _ _))
      push_cast at h6
      linarith
    · simp; positivity
  have hC1 : ∃ u, u ∈ C := card_pos.1 hC0
  have T0c : l / 4 * m ≤ #T₀ := by
    obtain ⟨u, hu⟩ := hC1
    obtain ⟨A, -, a2, a3⟩ := hL u hu
    obtain ⟨i, i1, i2⟩ := a3 u hu
    exact (a2 i i1 u i2).trans (by exact_mod_cast card_le_card (filter_subset _ _))
  obtain ⟨Z, T, n, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := HT V G C T₀ h2C hC2 T0C (by rw [← hm']; exact hL)
  rw [← hm'] at z3
  refine ⟨T₀, T, n, Z, z1, T0C, fun v hv => ⟨((T0m v).1 hv).2.1, fun h2 => ?_⟩, T0c, z3, ?_⟩
  · have := ((T0m v).1 hv).2.2.1; have := (Dm v).1 h2; linarith
  exact
    { tam := by
        have : (Fintype.card V : ℝ) ≤ 2 * #C := by rw [← hm']; linarith
        exact_mod_cast this
      p1 := by
        have : (#C : ℝ) ≤ 4 * P := by rw [← hm']; linarith
        exact_mod_cast this
      p2 := hD.p2
      a3 := hD.a3
      de := hD.de
      su := hD.su
      TC := z1.trans T0C
      UD := hUD
      U2 := hU2
      DT := fun v hv hv' => by
        have := ((T0m v).1 (z1 hv')).2.2.1; have := (Dm v).1 hv; linarith
      Tn := z2
      Tg := by rw [← hm']; linarith
      ZT := z4
      dis := z5
      Zc := z6
      a1 := fun t ht => ((T0m t).1 (z1 ht)).2.1
      kT := fun t ht => by rw [← hm']; exact ((T0m t).1 (z1 ht)).2.2.1
      UA := fun u hu t ht => ((T0m t).1 (z1 ht)).2.2.2 u hu
      li := fun q => by rw [hl₃]; exact z7 q
      pa := z8
      fu := fun v hv => by
        have a1 := hD.fu v hv
        have a2 := z9 v
        have a3 := H3
        have a4 : (#{t ∈ T₀ | G.Adj v t} : ℝ) ≤ #{u ∈ C | G.Adj v u} := by
          exact_mod_cast card_le_card (filter_subset_filter _ T0C)
        have a5 : (#{u ∈ C | u ∉ T ∧ G.Adj v u} : ℝ) + #{t ∈ T | G.Adj v t} =
            #{u ∈ C | G.Adj v u} := by
          rw [← Nat.cast_add, ← card_union_of_disjoint]
          · congr 2; ext u
            simp only [mem_union, mem_filter]
            constructor
            · rintro (⟨b1, b2, b3⟩ | ⟨b1, b2⟩)
              · exact ⟨b1, b3⟩
              · exact ⟨T0C (z1 b1), b2⟩
            · rintro ⟨b1, b2⟩
              by_cases b3 : u ∈ T
              · exact .inr ⟨b3, b2⟩
              · exact .inl ⟨b1, b3, b2⟩
          · rw [Finset.disjoint_left]
            intro u b1 b2
            exact (mem_filter.1 b1).2.1 (mem_filter.1 b2).1
        rw [← hm'] at a1 a2 a3 ⊢
        have a6 := mul_le_mul_of_nonneg_right ω2 m0.le
        have a7 := mul_le_mul_of_nonneg_left a4 γ0.le
        have a8 : 0 ≤ ω * m := by positivity
        have a9 : γ * (#{u ∈ C | G.Adj v u} : ℝ) ≤ 1 / 400 * #{u ∈ C | G.Adj v u} :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
      Dk := fun v hv => by
        rw [Dm, not_lt] at hv
        exact_mod_cast z3.trans hv
      Dn := fun v hv => by rw [← hm']; exact Dn v hv }

theorem parejas {V : Type} (S : Finset V) (n : ℕ) (hS : n + n ≤ #S) :
    ∃ e e' : Fin n → V, e.Injective ∧ e'.Injective ∧ (∀ i j, e i ≠ e' j) ∧
      ∀ j, e j ∈ S ∧ e' j ∈ S := by
  obtain ⟨R, s1, s2⟩ := exists_subset_card_eq hS
  obtain ⟨f, f1, f2⟩ : ∃ f : Fin (n + n) → V, f.Injective ∧ ∀ i, f i ∈ R :=
    ⟨fun i => (R.equivFinOfCardEq s2).symm i, fun i j hij => by simpa using hij, fun i => by simp⟩
  refine ⟨fun j => f (Fin.castAdd n j), fun j => f (Fin.natAdd n j), fun i j hij => ?_,
    fun i j hij => ?_, fun i j hij => ?_, fun j => ⟨s1 (f2 _), s1 (f2 _)⟩⟩
  · have := congrArg Fin.val (f1 hij); simp at this; exact Fin.ext this
  · have := congrArg Fin.val (f1 hij); simp at this; exact Fin.ext this
  · have := congrArg Fin.val (f1 hij); simp at this; omega

theorem caso1 (l : ℝ) (h : ℕ) (h0 : 0 < l) (h1 : l ≤ 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ∀ ω : ℝ, 0 < ω → ∃ ϑ : ℝ, 0 < ϑ ∧
      ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : Finset V) (P : ℕ) (a k : V → ℕ),
        Dato G C P a k l h ε ω ϑ m₀ → (#{v ∈ C | (k v : ℝ) < κ * #C} : ℝ) ≤ μ * #C →
        ∃ L : Fin P → List V, Trozos G a L := by
  obtain ⟨γ₀, mE, g0, HE⟩ := ejes l h h0 h1
  refine ⟨l / 16, by positivity, fun κ' κ0' => ?_⟩
  obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ κ' :=
    ⟨min κ' 1, lt_min κ0' one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨Q, hQ⟩ := exists_nat_ge (8 / κ + 4)
  have hQ1 : 0 < 8 / κ := by positivity
  have hQ4 : 4 ≤ Q := by
    have : (4 : ℝ) ≤ Q := by linarith
    exact_mod_cast this
  have hQκ : 8 ≤ κ * Q := by
    have h2 := mul_le_mul_of_nonneg_left hQ κ0.le
    have h3 : κ * (8 / κ + 4) = 8 + 4 * κ := by field_simp
    linarith
  obtain ⟨γ, γ0, γ1, γ2, γ3⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ₀ ∧ 8 * γ ≤ κ ∧ 400 * γ ≤ l :=
    ⟨min γ₀ (min (κ / 8) (l / 400)), lt_min g0 (lt_min (by positivity) (by positivity)),
      min_le_left _ _, by linarith [(min_le_right γ₀ _).trans (min_le_left (κ / 8) (l / 400))],
      by linarith [(min_le_right γ₀ _).trans (min_le_right (κ / 8) (l / 400))]⟩
  have hQ0 : (4 : ℝ) ≤ Q := by exact_mod_cast hQ4
  obtain ⟨l₃, hl₃⟩ : ∃ l₃, l₃ = γ * (l / 4) / (4 * Q) := ⟨_, rfl⟩
  have l30 : 0 < l₃ := by rw [hl₃]; positivity
  have l31 : l₃ ≤ γ := by
    rw [hl₃, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨ρ, ρ0, HM⟩ := medio Q h κ γ l₃ hQ4 hQκ γ0 (by linarith) γ2 l30 (by linarith) (by linarith)
  refine ⟨γ / 2, by positivity, fun ω' ω0' => ?_⟩
  obtain ⟨ω, ω0, ω1, ω2⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ ω ≤ ω' :=
    ⟨min ω' 1, lt_min ω0' one_pos, min_le_right _ _, min_le_left _ _⟩
  refine ⟨min γ (ρ * ω), lt_min γ0 (by positivity), ?_⟩
  obtain ⟨m₁, HM⟩ := HM ω ω0 ω1
  obtain ⟨m₂, HT⟩ := elige Q h (by omega) γ (l / 4) γ0 (by linarith) (by positivity)
  obtain ⟨m₃, H3⟩ := chico (ω / 4) (by positivity)
  obtain ⟨m₄, H4⟩ := exists_nat_ge (100 / γ)
  refine ⟨mE + m₁ + m₂ + m₃ + m₄ + 1, fun V _ G C P a k hD hμ => ?_⟩
  have hm := hD.gr
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = #C := ⟨_, rfl⟩
  have m4 : 100 ≤ γ * m := by
    have h2 : (m₄ : ℝ) ≤ m := by rw [hm']; exact_mod_cast (by omega : m₄ ≤ #C)
    have h3 := (div_le_iff₀ γ0).1 (H4.trans h2)
    linarith
  have m0 : 0 < m := by by_contra h2; nlinarith
  have hre := hD.re
  have hp1 := hD.p1
  rw [← hm'] at hre hp1 hμ
  have hV1 : (Fintype.card V : ℝ) ≤ m + γ * m := by
    have := mul_le_mul_of_nonneg_right (min_le_left γ (ρ * ω)) m0.le
    linarith
  have hV2 : (Fintype.card V : ℝ) ≤ m + ρ * ω * m := by
    have := mul_le_mul_of_nonneg_right (min_le_right γ (ρ * ω)) m0.le
    linarith
  have lm : 400 * (γ * m) ≤ l * m := by nlinarith
  have γm : γ * m ≤ m / 400 := by nlinarith
  have hP : m / 2 - γ * m / 2 ≤ P := by linarith
  have non : ∀ v, (#{u | u ≠ v ∧ ¬ G.Adj v u} : ℝ) ≤ 2 * k v + 3 * (γ * m) := fun v => by
    have a1 : (#{u | u ≠ v ∧ ¬ G.Adj v u} : ℝ) + G.degree v + 1 = Fintype.card V := by
      exact_mod_cast no_vecinos G v
    have a2 : (G.degree v : ℝ) + a v + 2 * k v = 2 * P := by exact_mod_cast hD.de v
    have a3 : (a v : ℝ) ≤ 3 := by exact_mod_cast hD.a3 v
    linarith
  obtain ⟨D, hDd⟩ : ∃ D : Finset V, D = ({v | (k v : ℝ) < γ * m} : Finset V) := ⟨_, rfl⟩
  have Dm : ∀ v, v ∈ D ↔ (k v : ℝ) < γ * m := fun v => by simp [hDd]
  have Dn : ∀ v ∈ D, (#{u | u ≠ v ∧ ¬ G.Adj v u} : ℝ) ≤ 7 * γ * m := fun v hv => by
    have := non v; have := (Dm v).1 hv; linarith
  have κm : γ * m ≤ κ * m := by nlinarith
  have key := fun U => marco_de G C D P a k l κ κ' γ ω ω' _ _ m l₃ h Q _ m₂ hD hm' m0 (by omega)
    hV1 (by
      have : (Fintype.card V : ℝ) ≤ 2 * #C := by rw [← hm']; linarith
      exact_mod_cast this) h0 h1 κ0 κ2 γ0 γ3 ω0 ω2 m4 lm γm κm hP hμ hl₃ (H3 #C (by omega)) Dm Dn
    (by omega) HT U
  have hCc : (#Cᶜ : ℝ) ≤ ρ * ω * #C := by
    have : (#C : ℝ) + #Cᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl C
    rw [← hm'] at this ⊢; linarith
  by_cases hD1 : #D ≤ 1
  · obtain ⟨T₀, T, n, Z, -, -, -, -, -, hM⟩ := key D subset_rfl (by omega)
    exact cierre1 G C T D D P a k κ γ l₃ ω h n Z hM
      (HM V G C T D D P a k n Z (by omega) hCc hM) hD1 rfl
  · obtain ⟨w₁, w1, w₂, w2, hw⟩ := one_lt_card.1 (not_le.1 hD1)
    obtain ⟨T₀, T, n, Z, t1, t2, t3, t4, t5, hM⟩ := key {w₁, w₂} (by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) card_le_two
    have hS : n + n ≤ #(T₀ \ T) := by
      have a1 := card_sdiff_add_card_eq_card t1
      have a2 := hM.Tn
      have a3 : (2 * #T : ℝ) ≤ #T₀ := by linarith
      have a4 : 2 * #T ≤ #T₀ := by exact_mod_cast a3
      omega
    obtain ⟨e, e', e1, e2, e3, e4⟩ := parejas (T₀ \ T) n hS
    have e5 : ∀ v ∈ T₀ \ T, v ∈ C ∧ v ∉ T ∧ v ∉ D := fun v hv =>
      ⟨t2 (mem_sdiff.1 hv).1, (mem_sdiff.1 hv).2, (t3 v (mem_sdiff.1 hv).1).2⟩
    have e6 : ∀ v ∈ T₀ \ T, 1 ≤ a v := fun v hv => (t3 v (mem_sdiff.1 hv).1).1
    have g1 : γ * m ≤ γ₀ * m := mul_le_mul_of_nonneg_right γ1 m0.le
    have g2 : (#T : ℝ) ≤ 2 * γ₀ * #C := by rw [← hm']; linarith
    have g3 : ∀ d ∈ D, (#{u | u ≠ d ∧ ¬ G.Adj d u} : ℝ) ≤ 7 * γ₀ * #C := fun d hd => by
      rw [← hm']; linarith [Dn d hd]
    have g4 : 2 * n ≤ P := by
      have : (#T : ℝ) ≤ P := by linarith
      rw [← hM.Tn]; exact_mod_cast this
    obtain ⟨A, B, E, hE⟩ := HE V G C D T n e e' w₁ w₂ (by omega)
      (liga_mono (Nat.cast_nonneg _) (filter_subset _ _) le_rfl hD.li) hM.Tn g2 g3 hM.DT w1 w2 hw
      (fun j => e5 _ (e4 j).1) (fun j => e5 _ (e4 j).2) fun j => e3 j j
    exact cierre2 G C T {w₁, w₂} D P a k κ γ l₃ ω h n Z hM
      (HM V G C T {w₁, w₂} D P a k n Z (by omega) hCc hM) w₁ w₂ hw rfl e e' e1 e2 e3
      (fun j => ⟨e6 _ (e4 j).1, e6 _ (e4 j).2⟩) (fun j => ⟨(e5 _ (e4 j).1).2.1, (e5 _ (e4 j).2).2.1⟩)
      (fun j => ⟨(e5 _ (e4 j).1).2.2, (e5 _ (e4 j).2).2.2⟩) g4 A B E hE

end

section

namespace Dos

section Union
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

end Union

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

theorem senda [Fintype S] (σ : Equiv.Perm (Option S)) (h : σ.IsCycle) (h' : σ.support = univ) :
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
  choose W w1 w2 w3 w4 w5 using fun i => senda (σ i) (h3 i).1 (h3 i).2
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

end Dos

end

section

namespace Dos

def lib {V : Type} (G : SimpleGraph V) {Q : ℕ} (Z : Fin Q → Finset V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ q, ¬ (u ∈ Z q ∧ v ∈ Z q)

def res {V : Type} (G : SimpleGraph V) {Q : ℕ} (Z : Fin Q → Finset V) (q : Fin Q) (u v : V) :
    Prop := G.Adj u v ∧ u ∈ Z q ∧ v ∈ Z q ∧ ∀ q', q' ≠ q → ¬ (u ∈ Z q' ∧ v ∈ Z q')

structure Guias {V : Type} [Fintype V] (G : SimpleGraph V) (C T : Finset V) (a k : V → ℕ) (p : ℕ)
    (y y' : V) (A B : Fin p → List V) : Prop where
  bien : ∀ i, (A i ++ B i).Nodup ∧ (∀ v ∈ A i ++ B i, v ∉ T ∧ (v ∈ C ∨ k v < p)) ∧
    2 ≤ (A i).length ∧ 2 ≤ (B i).length ∧ (A i).getLast? = some y ∧ (B i).getLast? = some y'
  pun : ∀ v, ∑ i, ((if (A i).head? = some v then 1 else 0) +
    if (B i).head? = some v then 1 else 0) ≤ a v
  ari : ∀ u v, ∑ i, (ed s(u, v) (A i) + ed s(u, v) (B i)) ≤ if G.Adj u v then 1 else 0
  cub : ∀ v ∉ T, k v < p → ∀ i, v ∈ A i ++ B i

structure Resto {V : Type} [Fintype V] (G H : SimpleGraph V) (C T : Finset V) (a k a' k' : V → ℕ)
    (P p : ℕ) (y y' : V) (U U' : Finset V) (A B : Fin p → List V) : Prop where
  le : H ≤ G
  ind : ∀ u ∈ T, ∀ v ∈ T, ¬ H.Adj u v
  parte : ∀ u v, ∑ i, (ed s(u, v) (A i) + ed s(u, v) (B i)) +
    ((if u = y ∧ v ∈ U then 1 else 0) + (if v = y ∧ u ∈ U then 1 else 0) +
      (if u = y' ∧ v ∈ U' then 1 else 0) + if v = y' ∧ u ∈ U' then 1 else 0) +
    (if H.Adj u v then 1 else 0) + (if G.Adj u v ∧ u ∈ T ∧ v ∈ T then 1 else 0) =
      if G.Adj u v then 1 else 0
  pun : ∀ v, ∑ i, ((if (A i).head? = some v then 1 else 0) +
    if (B i).head? = some v then 1 else 0) + a' v = a v
  suma : ∑ v, a' v = 2 * (P - p)
  exS : ∀ s ∉ T, H.degree s + a' s + 2 * k' s = 2 * (P - p)
  exT : ∀ t ∈ T, k' t = k t ∧ a' t = a t ∧ H.degree t + #{u ∈ T | G.Adj t u} +
    (if t ∈ U ∨ t ∈ U' then 1 else 0) = G.degree t
  pierde : ∀ s ∉ T, #{t ∈ T | G.Adj s t ∧ ¬ H.Adj s t} ≤ if s = y ∨ s = y' then p else 0
  pierde' : ∀ s ∉ T, #{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} ≤ if s ∈ C ∨ k s < p then 2 * p else 0

structure Medida (γ κ θ ρ ω β₂ β₃ : ℝ) (r c : ℕ) (m n N p P : ℕ) : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1 / 1000
  κ0 : 0 < κ
  κθ : 12 * κ ≤ θ
  θ0 : 0 < θ
  θγ : 10 ^ 8 * θ * c ^ 2 ≤ γ
  r0 : 1 ≤ r
  rγ : 500 ≤ γ * r
  cr : c = 100 * r
  ω0 : 0 < ω
  ω1 : ω ≤ 1
  ρ0 : 0 < ρ
  b2 : 5 * γ + 8 * κ ≤ β₂
  κρ : 8 * κ ≤ ρ * β₂
  b3 : 8 * β₃ = γ
  m1 : 1000 ≤ κ * m
  m2 : 10 * (m : ℝ) ^ (1 / 10 : ℝ) * (r * c : ℕ) ≤ m
  nm : (n : ℝ) ≤ (1 + κ / 8) * m
  nρ : (n : ℝ) ≤ (1 + ρ * (ω / 4)) * m
  P1 : (1 / 2 - κ / 8) * m ≤ (P : ℝ)
  P2 : P ≤ m
  N1 : γ / 2 * m ≤ (N : ℝ)
  N2 : (N : ℝ) ≤ 2 * γ * m
  p1 : (N : ℝ) - 5 * θ * m - 2 ≤ 2 * p + 2 * ((P : ℝ) - p) / c
  p2 : 2 * p + 2 * ((P : ℝ) - p) / c ≤ (N : ℝ) - 5 * θ * m
  pP : p ≤ P

end Dos

end

section

namespace Dos

theorem halla {V : Type} (Z X : Finset V) (B1 B2 : V → Prop) (c n : ℕ)
    (h1 : #{w ∈ Z | ¬ B1 w} ≤ c) (h2 : #{w ∈ Z | ¬ B2 w} ≤ c) (hX : #X ≤ n)
    (h : 2 * c + n < #Z) : ∃ w ∈ Z, w ∉ X ∧ B1 w ∧ B2 w := by
  by_contra! h3
  have h4 : Z ⊆ X ∪ ({w ∈ Z | ¬ B1 w} ∪ {w ∈ Z | ¬ B2 w}) := fun w hw => by
    simp only [mem_union, mem_filter]
    by_cases a : w ∈ X
    · exact .inl a
    by_cases b : B1 w
    · exact .inr (.inr ⟨hw, h3 w hw a b⟩)
    · exact .inr (.inl ⟨hw, b⟩)
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  omega

theorem crece {V : Type} [Fintype V] (Z F : Finset V) (B : V → V → Prop)
    (hB : ∀ u v, B u v → B v u) (c : ℕ) (hc : ∀ z ∈ Z, #{w ∈ Z | ¬ B z w} ≤ c)
    (hF : #F + 4 * c + 8 ≤ #Z) (e y : V) (he : e ∈ Z) (hy : y ∈ Z) (he' : e ∉ F) (hy' : y ∉ F)
    (hey : e ≠ y) :
    ∃ A : List V, A.Nodup ∧ A.IsChain B ∧ A.head? = some e ∧ A.getLast? = some y ∧
      ∀ v, v ∈ A ↔ v ∈ Z ∧ v ∉ F := by
  have grow : ∀ n (A : List V), A.Nodup → A.IsChain B → 2 ≤ A.length → A.head? = some e →
      A.getLast? = some y → (∀ v ∈ A, v ∈ Z ∧ v ∉ F) → #{v ∈ Z | v ∉ A ∧ v ∉ F} ≤ n →
      ∃ A : List V, A.Nodup ∧ A.IsChain B ∧ A.head? = some e ∧
        A.getLast? = some y ∧ (∀ v ∈ A, v ∈ Z ∧ v ∉ F) ∧ ∀ v ∈ Z, v ∉ F → v ∈ A := by
    intro n
    induction n with
    | zero =>
      intro A a1 a2 a3 a4 a5 a6 a7
      refine ⟨A, a1, a2, a4, a5, a6, fun v hv hv' => ?_⟩
      by_contra h
      have h' : v ∈ ({v ∈ Z | v ∉ A ∧ v ∉ F} : Finset V) := mem_filter.2 ⟨hv, h, hv'⟩
      have := card_pos.2 ⟨v, h'⟩
      omega
    | succ n ih =>
      intro A a1 a2 a3 a4 a5 a6 a7
      by_cases hall : ∀ v ∈ Z, v ∉ F → v ∈ A
      · exact ⟨A, a1, a2, a4, a5, a6, hall⟩
      push Not at hall
      obtain ⟨v, v1, v3, v2⟩ := hall
      suffices h : ∃ A' : List V, A'.Nodup ∧ A'.IsChain B ∧ 2 ≤ A'.length ∧ A'.head? = some e ∧
          A'.getLast? = some y ∧ (∀ v ∈ A', v ∈ Z ∧ v ∉ F) ∧ v ∈ A' ∧ ∀ u ∈ A, u ∈ A' by
        obtain ⟨A', b1, b2, b3, b4, b5, b6, b7, b8⟩ := h
        refine ih A' b1 b2 b3 b4 b5 b6 (Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card ?_) a7))
        rw [ssubset_iff_of_subset]
        · exact ⟨v, mem_filter.2 ⟨v1, v2, v3⟩, fun h => (mem_filter.1 h).2.1 b7⟩
        · intro u hu
          rw [mem_filter] at hu ⊢
          exact ⟨hu.1, fun h => hu.2.1 (b8 u h), hu.2.2⟩
      rcases hueco (B v) A with ⟨A1, a, b, B1, rfl, h1, h2⟩ | h
      · refine ⟨A1 ++ a :: v :: b :: B1, ?_, ?_, by simp; omega, ?_, ?_, fun u hu => ?_, by simp,
          fun u hu => ?_⟩
        · have : A1 ++ a :: v :: b :: B1 = (A1 ++ [a]) ++ v :: (b :: B1) := by simp
          rw [this, List.nodup_middle, List.nodup_cons]
          exact ⟨by simpa using v2, by simpa using a1⟩
        · rw [List.isChain_append_cons_cons] at a2 ⊢
          exact ⟨a2.1, hB _ _ h1, List.isChain_cons_cons.2 ⟨h2, a2.2.2⟩⟩
        · rcases A1 with _ | ⟨a', A1⟩ <;> simpa using a4
        · simpa [List.getLast?_append, List.getLast?_cons_cons] using a5
        · by_cases huv : u = v
          · exact huv ▸ ⟨v1, v3⟩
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
          have h1 := hc v v1
          have h2 : ((e :: b :: r).filter fun u => ¬ B v u).length ≤ c := by
            rw [← List.toFinset_card_of_nodup (a1.filter _)]
            refine (card_le_card fun u hu => ?_).trans h1
            rw [List.mem_toFinset, List.mem_filter] at hu
            exact mem_filter.2 ⟨(a6 u hu.1).1, by simpa using hu.2⟩
          omega
        have hX := List.toFinset_card_le (e :: b :: r)
        have e2 := a6 e (by simp)
        have b2 := a6 b (by simp)
        obtain ⟨w, w0, w1, w3, w4⟩ := halla Z (insert v ((e :: b :: r).toFinset ∪ F)) (B e) (B v)
          c (2 * c + 2 + #F) (hc e e2.1) (hc v v1) ((card_insert_le _ _).trans (by
            have := card_union_le (e :: b :: r).toFinset F; omega)) (by omega)
        obtain ⟨w', w0', w1', w3', w4'⟩ := halla Z (insert w (insert v ((e :: b :: r).toFinset ∪ F)))
          (B v) (B b) c (2 * c + 3 + #F) (hc v v1) (hc b b2.1) ((card_insert_le _ _).trans (by
            have := card_insert_le v ((e :: b :: r).toFinset ∪ F)
            have := card_union_le (e :: b :: r).toFinset F; omega)) (by omega)
        rw [mem_insert, not_or] at w1'
        obtain ⟨w5', w1'⟩ := w1'
        rw [mem_insert, not_or, mem_union, not_or, List.mem_toFinset] at w1 w1'
        rw [List.isChain_cons_cons] at a2
        refine ⟨e :: w :: v :: w' :: b :: r, ?_, ?_, by simp, by simp, ?_, fun u hu => ?_, by simp,
          fun u hu => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, not_or] at a1 w1 w1' v2 ⊢
          refine ⟨⟨Ne.symm w1.2.1.1, Ne.symm v2.1, Ne.symm w1'.2.1.1, a1.1⟩,
            ⟨w1.1, Ne.symm w5', w1.2.1.2⟩, ⟨Ne.symm w1'.1, v2.2⟩, w1'.2.1.2, a1.2⟩
        · simp only [List.isChain_cons_cons]
          exact ⟨w3, hB _ _ w4, w3', hB _ _ w4', a2.2⟩
        · simpa [List.getLast?_cons_cons] using a5
        · simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | rfl | rfl | hu
          · exact a6 _ (by simp)
          · exact ⟨w0, w1.2.2⟩
          · exact ⟨v1, v3⟩
          · exact ⟨w0', w1'.2.2⟩
          · exact a6 u (by simp [hu])
        · simp at hu ⊢; tauto
  obtain ⟨x, x0, x1, x2, x3⟩ := halla Z (insert e (insert y F)) (B e) (B y) c (#F + 2) (hc e he)
    (hc y hy) ((card_insert_le _ _).trans (by have := card_insert_le y F; omega)) (by omega)
  simp only [mem_insert, not_or] at x1
  obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := grow _ [e, x, y]
    (by simp [Ne.symm x1.1, x1.2.1, hey]) (by simp [x2, hB _ _ x3]) (by simp) (by simp) (by simp)
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨he, he'⟩
      · exact ⟨x0, x1.2.2⟩
      · exact ⟨hy, hy'⟩) le_rfl
  exact ⟨A, a1, a2, a3, a4, fun v => ⟨a5 v, fun h => a6 v h.1 h.2⟩⟩

theorem logica {x y f s z : Prop} (h : s → z) :
    (y ∨ (z ∧ ¬ s) ∨ (x ∨ f ∨ s)) ↔ ((x ∨ y) ∨ f) ∨ z := by tauto

theorem logica' {p e x f s : Prop} :
    (p ∨ e ∨ (x ∨ f ∨ s)) ↔ (x ∨ (p ∨ f) ∨ (e ∨ s)) := by tauto

theorem lk_dos {V : Type} {z p u v : V} (h : lk z s(u, v) (some p) ≠ 0) :
    (u = z ∧ v = p) ∨ (u = p ∧ v = z) := by
  simp only [lk, Option.map_some, Option.some.injEq, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, not_not, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1.symm, h2.symm⟩
  · exact .inr ⟨h2.symm, h1.symm⟩

theorem enlaza {V : Type} (Z : Finset V) (X : List V) (hX : X ≠ []) (A : V → V → Prop) (c : ℕ)
    (Φ : Finset V) : ∀ C : List (List V), (∀ l ∈ C, l ≠ []) → (C.flatten ++ X).Nodup →
    (∀ v ∈ C.flatten ++ X, v ∉ Z) → (∀ t, X.head? = some t ∨
      (∃ l ∈ C, l.head? = some t ∨ l.getLast? = some t) → #{z ∈ Z | ¬ A t z} ≤ c) →
    #Φ + 2 * c + C.length < #Z →
    ∃ (W : List V) (S : Finset V) (t : V), W.Nodup ∧ S ⊆ Z ∧ Disjoint S Φ ∧ #S ≤ C.length ∧
      (∀ v, v ∈ W ↔ v ∈ X ∨ v ∈ C.flatten ∨ v ∈ S) ∧ W.getLast? = X.getLast? ∧
      W.head? = some t ∧ (X.head? = some t ∨ ∃ l ∈ C, l.head? = some t ∨ l.getLast? = some t) ∧
      ∀ u v, ed s(u, v) X + (C.map (ed s(u, v))).sum ≤ ed s(u, v) W ∧
        (ed s(u, v) W ≠ ed s(u, v) X + (C.map (ed s(u, v))).sum →
          (u ∉ Z ∧ v ∈ Z ∧ A u v) ∨ (v ∉ Z ∧ u ∈ Z ∧ A v u))
  | [], _, h2, _, _, _ => by
    refine ⟨X, ∅, X.head hX, by simpa using h2, by simp, by simp, by simp, by simp, rfl,
      List.head?_eq_some_head _, .inl (List.head?_eq_some_head _), by simp⟩
  | π :: C, h1, h2, h3, h4, h5 => by
    simp only [List.flatten_cons, List.append_assoc] at h2 h3
    rw [List.nodup_append] at h2
    obtain ⟨n1, n2, n3⟩ := h2
    obtain ⟨W, S, t, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := enlaza Z X hX A c Φ C
      (fun l hl => h1 l (List.mem_cons_of_mem _ hl)) n2
      (fun v hv => h3 v (List.mem_append.2 (.inr hv)))
      (fun t ht => h4 t (ht.imp_right fun ⟨l, hl, h⟩ => ⟨l, List.mem_cons_of_mem _ hl, h⟩))
      (by simp only [List.length_cons] at h5; omega)
    have hπ := h1 π List.mem_cons_self
    obtain ⟨p, hp⟩ : ∃ p, π.getLast? = some p := ⟨_, List.getLast?_eq_some_getLast hπ⟩
    have pZ : p ∉ Z := h3 p (List.mem_append.2 (.inl (List.mem_of_getLast? hp)))
    have WZ : ∀ v ∈ W, v ∈ Z → v ∈ S := fun v hv hz => by
      rcases (w5 v).1 hv with h | h | h
      · exact absurd hz (h3 v (by simp [h]))
      · exact absurd hz (h3 v (List.mem_append.2 (.inr (List.mem_append.2 (.inl h)))))
      · exact h
    have tZ : t ∉ Z := by
      rcases w8 with h | ⟨l, hl, h⟩
      · exact h3 t (by simp [List.mem_of_head? h])
      · refine h3 t (List.mem_append.2 (.inr (List.mem_append.2 (.inl ?_))))
        exact List.mem_flatten.2 ⟨l, hl, h.elim List.mem_of_head? List.mem_of_getLast?⟩
    obtain ⟨z, z1, z2, z3, z4⟩ := halla Z (Φ ∪ S) (A p) (A t) c (#Φ + C.length)
      (h4 p (.inr ⟨π, List.mem_cons_self, .inr hp⟩))
      (h4 t (w8.imp_right fun ⟨l, hl, h⟩ => ⟨l, List.mem_cons_of_mem _ hl, h⟩))
      ((card_union_le _ _).trans (by omega)) (by simp only [List.length_cons] at h5; omega)
    rw [mem_union, not_or] at z2
    have zW : z ∉ W := fun h => z2.2 (WZ z h z1)
    refine ⟨π ++ z :: W, insert z S, π.head hπ, ?_, insert_subset z1 w2, ?_,
      (card_insert_le _ _).trans (by simp only [List.length_cons]; omega), fun v => ?_, ?_, ?_,
      .inr ⟨π, List.mem_cons_self, .inl (List.head?_eq_some_head _)⟩, fun u v => ?_⟩
    · rw [List.nodup_append]
      refine ⟨n1, List.nodup_cons.2 ⟨zW, w1⟩, fun a ha b hb hab => ?_⟩
      subst hab
      have aZ := h3 a (List.mem_append.2 (.inl ha))
      rcases List.mem_cons.1 hb with rfl | hb
      · exact aZ z1
      · rcases (w5 a).1 hb with h | h | h
        · exact n3 a ha a (by simp [h]) rfl
        · exact n3 a ha a (List.mem_append.2 (.inl h)) rfl
        · exact aZ (w2 h)
    · rw [disjoint_insert_left]; exact ⟨z2.1, w3⟩
    · simp only [List.mem_append, List.mem_cons, w5, List.flatten_cons, mem_insert]
      exact logica'
    · rw [List.getLast?_append, List.getLast?_cons, w6]
      rw [List.getLast?_eq_some_getLast hX]; simp
    · rw [List.head?_append, List.head?_eq_some_head hπ]; rfl
    · rw [ed_append, hp, w7, List.map_cons, List.sum_cons]
      obtain ⟨a1, a2⟩ := w9 u v
      refine ⟨by omega, fun h => ?_⟩
      by_cases b1 : lk z s(u, v) (some p) = 0
      · by_cases b2 : lk z s(u, v) (some t) = 0
        · exact a2 (by omega)
        · rcases lk_dos b2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inr ⟨tZ, z1, z4⟩
          · exact .inl ⟨tZ, z1, z4⟩
      · rcases lk_dos b1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨pZ, z1, z3⟩
        · exact .inl ⟨pZ, z1, z3⟩

theorem cerrar {V : Type} [Fintype V] (Z : Finset V) (X Y : List V) (C : List (List V))
    (A B : V → V → Prop) (hB : ∀ u v, B u v → B v u) (hX : X ≠ []) (hY : Y ≠ [])
    (hC : ∀ l ∈ C, l ≠ []) (hn : (X ++ Y ++ C.flatten).Nodup)
    (hZ : ∀ v ∈ X ++ Y ++ C.flatten, v ∉ Z) (c : ℕ)
    (h1 : ∀ t, X.head? = some t ∨ Y.getLast? = some t ∨
      (∃ l ∈ C, l.head? = some t ∨ l.getLast? = some t) → #{z ∈ Z | ¬ A t z} ≤ c)
    (h2 : ∀ z ∈ Z, #{w ∈ Z | ¬ B z w} ≤ c) (hc : 5 * c + C.length + 10 ≤ #Z) :
    ∃ M : List V, M.Nodup ∧ (∀ v, v ∈ M ↔ v ∈ X ++ Y ++ C.flatten ∨ v ∈ Z) ∧
      M.head? = Y.head? ∧ M.getLast? = X.getLast? ∧
      ∀ u v, ed s(u, v) X + ed s(u, v) Y + (C.map (ed s(u, v))).sum ≤ ed s(u, v) M ∧
        (ed s(u, v) M ≠ ed s(u, v) X + ed s(u, v) Y + (C.map (ed s(u, v))).sum →
          (u ∈ Z ∧ v ∈ Z ∧ B u v) ∨ (u ∉ Z ∧ v ∈ Z ∧ A u v) ∨ (v ∉ Z ∧ u ∈ Z ∧ A v u)) := by
  simp only [List.mem_append] at hZ
  rw [List.nodup_append, List.nodup_append] at hn
  obtain ⟨⟨n1, n2, n3⟩, n4, n5⟩ := hn
  simp only [List.mem_append] at n5
  obtain ⟨W, S, t, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := enlaza Z X hX A c ∅ C hC
    (List.nodup_append.2 ⟨n4, n1, fun a ha b hb h => n5 b (.inl hb) a ha h.symm⟩)
    (fun v hv => hZ v (by rw [List.mem_append] at hv; tauto))
    (fun t ht => h1 t (ht.imp_right .inr)) (by rw [card_empty]; omega)
  obtain ⟨p, hp⟩ : ∃ p, Y.getLast? = some p := ⟨_, List.getLast?_eq_some_getLast hY⟩
  have pZ : p ∉ Z := hZ p (.inl (.inr (List.mem_of_getLast? hp)))
  have tZ : t ∉ Z := by
    rcases w8 with h | ⟨l, hl, h⟩
    · exact hZ t (.inl (.inl (List.mem_of_head? h)))
    · exact hZ t (.inr (List.mem_flatten.2
        ⟨l, hl, h.elim List.mem_of_head? List.mem_of_getLast?⟩))
  have cp := h1 p (.inr (.inl hp))
  have ct := h1 t (w8.imp_right .inr)
  obtain ⟨e, e1, e2, e3, -⟩ := halla Z S (A p) (A p) c C.length cp cp w4 (by omega)
  obtain ⟨y, y1, y2, y3, -⟩ := halla Z (insert e S) (A t) (A t) c (C.length + 1) ct ct
    ((card_insert_le _ _).trans (by omega)) (by omega)
  rw [mem_insert, not_or] at y2
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := crece Z S B hB c h2 (by omega) e y e1 y1 e2 y2.2
    (Ne.symm y2.1)
  have hXl := List.getLast?_eq_some_getLast hX
  refine ⟨Y ++ (K ++ W), ?_, fun v => ?_, ?_, ?_, fun u v => ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨n2, ⟨k1, w1, fun a ha b hb h => ?_⟩, fun a ha b hb h => ?_⟩
    · subst h
      have a1 := (k5 a).1 ha
      rcases (w5 a).1 hb with h | h | h
      · exact hZ a (.inl (.inl h)) a1.1
      · exact hZ a (.inr h) a1.1
      · exact a1.2 h
    · subst h
      have a1 := hZ a (.inl (.inr ha))
      rcases List.mem_append.1 hb with h | h
      · exact a1 ((k5 a).1 h).1
      · rcases (w5 a).1 h with h | h | h
        · exact n3 a h a ha rfl
        · exact n5 a (.inr ha) a h rfl
        · exact a1 (w2 h)
  · simp only [List.mem_append, k5, w5]
    exact logica (@w2 v)
  · rw [List.head?_append, List.head?_eq_some_head hY]; rfl
  · rw [List.getLast?_append, List.getLast?_append, w6, hXl]; rfl
  · rw [ed_join hp (y := e) (by rw [List.head?_append, k3]; rfl), ed_join k4 w7]
    obtain ⟨a1, a2⟩ := w9 u v
    refine ⟨by omega, fun h => ?_⟩
    by_cases b1 : s(p, e) = s(u, v)
    · rcases Sym2.eq_iff.1 b1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨pZ, e1, e3⟩)
      · exact .inr (.inr ⟨pZ, e1, e3⟩)
    by_cases b2 : s(y, t) = s(u, v)
    · rcases Sym2.eq_iff.1 b2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨tZ, y1, y3⟩)
      · exact .inr (.inl ⟨tZ, y1, y3⟩)
    by_cases b3 : ed s(u, v) K = 0
    · rw [ite_eq_right b1, ite_eq_right b2] at h
      exact .inr (a2 (by omega))
    · have b4 := ed_ne_zero b3
      exact .inl ⟨((k5 u).1 b4.1).1, ((k5 v).1 b4.2).1, ed_chain hB k2 b3⟩

end Dos

end

section

namespace Dos

noncomputable def bas {V : Type} (X Y : List V) (C : List (List V)) (u v : V) : ℕ :=
  ed s(u, v) X + ed s(u, v) Y + (C.map (ed s(u, v))).sum

noncomputable def pte {V : Type} (X Y : List V) (C : List (List V)) (t : V) : ℕ :=
  (if X.head? = some t then 1 else 0) + (if Y.getLast? = some t then 1 else 0) +
    (C.map (en (some t))).sum

noncomputable def ext {V : Type} (X Y : List V) (C : List (List V)) (N : List V) (u v : V) : ℕ :=
  ed s(u, v) N - bas X Y C u v

structure Sano {V : Type} (G : SimpleGraph V) (T : Finset V) {Q : ℕ} (Z : Fin Q → Finset V)
    (q : Fin Q) (X Y : List V) (C : List (List V)) (N : List V) : Prop where
  nd : N.Nodup
  me : ∀ v, v ∈ N ↔ v ∈ X ++ Y ++ C.flatten ∨ v ∈ Z q
  he : N.head? = Y.head?
  la : N.getLast? = X.getLast?
  ba : ∀ u v, bas X Y C u v ≤ ed s(u, v) N
  ex : ∀ u v, ext X Y C N u v ≠ 0 → (u ∈ Z q ∧ v ∈ Z q ∧ res G Z q u v) ∨
    (u ∈ T ∧ u ∉ Z q ∧ v ∈ Z q ∧ lib G Z u v) ∨ (v ∈ T ∧ v ∉ Z q ∧ u ∈ Z q ∧ lib G Z v u)

theorem deg_listas {V : Type} [Fintype V] (v : V) : ∀ C : List (List V), C.flatten.Nodup →
    ∑ u, (C.map (ed s(v, u))).sum + (C.map (en (some v))).sum = 2 * C.flatten.count v
  | [], _ => by simp
  | π :: C, h => by
    rw [List.flatten_cons, List.nodup_append] at h
    have h1 := deg_listas v C h.2.1
    have h2 := deg_list v h.1
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.count_append,
      sum_add_distrib]
    omega

theorem en_suma {V : Type} [Fintype V] {l : List V} (h : l ≠ []) : ∑ v, en (some v) l = 2 := by
  simp only [en, sum_add_distrib, List.head?_eq_some_head h, List.getLast?_eq_some_getLast h,
    Option.some.injEq]
  simp

theorem pte_suma {V : Type} [Fintype V] {X Y : List V} (hX : X ≠ []) (hY : Y ≠ [])
    (C : List (List V)) (hC : ∀ l ∈ C, l ≠ []) : ∑ t, pte X Y C t = 2 * (C.length + 1) := by
  have h1 : ∀ C : List (List V), (∀ l ∈ C, l ≠ []) →
      ∑ t, (C.map (en (some t))).sum = 2 * C.length := by
    intro C
    induction C with
    | nil => simp
    | cons π C ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, List.length_cons]
      rw [ih fun l hl => h l (List.mem_cons_of_mem _ hl), en_suma (h π List.mem_cons_self)]
      ring
  simp only [pte, sum_add_distrib, h1 C hC, List.head?_eq_some_head hX,
    List.getLast?_eq_some_getLast hY, Option.some.injEq]
  simp
  ring

theorem ext_deg {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset V} {Q : ℕ}
    {Z : Fin Q → Finset V} {q : Fin Q} {X Y : List V} {C : List (List V)} {N : List V}
    (h : Sano G T Z q X Y C N) (hn : (X ++ Y ++ C.flatten).Nodup) (v : V) :
    ∑ u, ext X Y C N v u ≤ 2 ∧ (v ∉ Z q → ∑ u, ext X Y C N v u ≤ pte X Y C v) := by
  have h1 := deg_list v h.nd
  have h2 := List.nodup_iff_count_le_one.1 h.nd v
  constructor
  · refine (sum_le_sum fun u _ => (Nat.sub_le _ _ : ext X Y C N v u ≤ ed s(v, u) N)).trans ?_
    omega
  · intro hv
    have h3 : ∑ u, ext X Y C N v u + ∑ u, bas X Y C v u = ∑ u, ed s(v, u) N := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => Nat.sub_add_cancel (h.ba v u)
    have h4 : N.count v = (X ++ Y ++ C.flatten).count v := by
      by_cases h5 : v ∈ N
      · rw [List.count_eq_one_of_mem h.nd h5, List.count_eq_one_of_mem hn
          (((h.me v).1 h5).resolve_right hv)]
      · rw [List.count_eq_zero_of_not_mem h5, List.count_eq_zero_of_not_mem
          fun h6 => h5 ((h.me v).2 (.inl h6))]
    rw [List.nodup_append, List.nodup_append] at hn
    obtain ⟨⟨n1, n2, -⟩, n4, -⟩ := hn
    have h5 := deg_list v n1
    have h6 := deg_list v n2
    have h7 := deg_listas v C n4
    rw [List.count_append, List.count_append] at h4
    simp only [bas, sum_add_distrib] at h3
    simp only [en, h.he, h.la] at h1 h5 h6
    simp only [pte]
    omega

theorem ext_sym {V : Type} (X Y : List V) (C : List (List V)) (N : List V) (u v : V) :
    ext X Y C N u v = ext X Y C N v u := by
  simp only [ext, bas, Sym2.eq_swap (a := u)]

theorem cuentaS {V : Type} (S : Finset V) (p : V → Prop) (f : V → ℕ) :
    #{z ∈ S | p z ∧ f z ≠ 0} ≤ ∑ z ∈ S with p z, f z := by
  rw [← filter_filter, card_filter]
  refine sum_le_sum fun z _ => ?_
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.2 h
  · exact Nat.zero_le _

theorem uno {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) {P Q : ℕ}
    (Z : Fin Q → Finset V) (q : Fin P → Fin Q) (X Y : Fin P → List V)
    (C : Fin P → List (List V)) (noX : ∀ i, X i ≠ []) (noY : ∀ i, Y i ≠ [])
    (noC : ∀ i, ∀ l ∈ C i, l ≠ []) (dis : ∀ i, (X i ++ Y i ++ (C i).flatten).Nodup)
    (b E R L F g : ℕ) (n1 : ∀ q, ∀ t ∈ T, t ∉ Z q → #{z ∈ Z q | ¬ lib G Z t z} ≤ b)
    (n2 : ∀ q, ∀ z ∈ Z q, #{w ∈ Z q | ¬ res G Z q z w} ≤ b)
    (hE : ∀ t ∈ T, ∑ i, pte (X i) (Y i) (C i) t ≤ E) (hR : ∀ j, #{i | q i = j} ≤ R)
    (hL : ∀ i, (C i).length + 1 ≤ L) (hF : P * (2 * L) < F * (g + 1)) (J : Finset (Fin P))
    (M : Fin P → List V) (hM : ∀ i ∈ J, Sano G T Z (q i) (X i) (Y i) (C i) (M i))
    (x : Fin P → V → V → ℕ) (hx : ∀ i u v, x i u v = ext (X i) (Y i) (C i) (M i) u v)
    (r : Fin P → V → ℕ)
    (hr : ∀ i z, r i z = if z ∈ Z (q i) then ∑ u with u ∉ Z (q i), x i z u else 0)
    (hJ : ∀ z, ∑ i ∈ J, r i z ≤ F + 1) (j : Fin Q) :
    (∀ t ∈ T, t ∉ Z j → #{z ∈ Z j | ¬ (t ∈ T ∧ lib G Z t z ∧ ∑ i ∈ J, x i t z = 0 ∧
      ¬ F ≤ ∑ i ∈ J, r i z)} ≤ b + E + F + 1 + g) ∧
    ∀ z ∈ Z j, #{w ∈ Z j | ¬ (res G Z j z w ∧ ∑ i ∈ J, x i z w = 0)} ≤ b + 2 * R := by
  have dg : ∀ i ∈ J, ∀ v, ∑ u, x i v u ≤ 2 ∧ (v ∉ Z (q i) → ∑ u, x i v u ≤ pte (X i) (Y i) (C i) v) :=
    fun i hi v => by simp only [hx]; exact ext_deg (hM i hi) (dis i) v
  constructor
  · intro t ht htj
    have c1 : #{z ∈ Z j | lib G Z t z ∧ ∑ i ∈ J, x i t z ≠ 0} ≤ E + (F + 1) := by
      refine (cuentaS _ _ _).trans ?_
      rw [sum_comm]
      calc ∑ i ∈ J, ∑ z ∈ Z j with lib G Z t z, x i t z
          ≤ ∑ i ∈ J, (pte (X i) (Y i) (C i) t + r i t) := sum_le_sum fun i hi => by
            by_cases h1 : t ∈ Z (q i)
            · refine le_trans ?_ (Nat.le_add_left _ _)
              rw [hr, ite_eq_left h1]
              refine sum_le_sum_of_subset fun z hz => ?_
              rw [mem_filter] at hz ⊢
              exact ⟨mem_univ _, fun h2 => hz.2.2 (q i) ⟨h1, h2⟩⟩
            · refine le_trans ?_ (Nat.le_add_right _ _)
              exact (sum_le_sum_of_subset (subset_univ _)).trans ((dg i hi t).2 h1)
        _ ≤ E + (F + 1) := by
            rw [sum_add_distrib]
            exact Nat.add_le_add ((sum_le_sum_of_subset (subset_univ J)).trans (hE t ht)) (hJ t)
    have c2 : #{z ∈ Z j | F ≤ ∑ i ∈ J, r i z} ≤ g := by
      have d1 : ∀ i ∈ J, ∑ z, r i z ≤ 2 * L := fun i hi => by
        calc ∑ z, r i z = ∑ z with z ∈ Z (q i), ∑ u with u ∉ Z (q i), x i z u := by
              rw [sum_filter]; exact sum_congr rfl fun z _ => hr i z
          _ = ∑ u with u ∉ Z (q i), ∑ z with z ∈ Z (q i), x i u z := by
              rw [sum_comm]
              exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by
                rw [hx, hx, ext_sym]
          _ ≤ ∑ u with u ∉ Z (q i), pte (X i) (Y i) (C i) u := sum_le_sum fun u hu =>
              (sum_le_sum_of_subset (subset_univ _)).trans ((dg i hi u).2 (mem_filter.1 hu).2)
          _ ≤ ∑ u, pte (X i) (Y i) (C i) u := sum_le_sum_of_subset (subset_univ _)
          _ ≤ 2 * L := by
              rw [pte_suma (noX i) (noY i) (C i) (noC i)]
              exact Nat.mul_le_mul_left _ (hL i)
      have d2 : #{z ∈ Z j | F ≤ ∑ i ∈ J, r i z} * F ≤ P * (2 * L) := by
        calc #{z ∈ Z j | F ≤ ∑ i ∈ J, r i z} * F
            = ∑ z ∈ Z j with F ≤ ∑ i ∈ J, r i z, F := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ Z j with F ≤ ∑ i ∈ J, r i z, ∑ i ∈ J, r i z :=
              sum_le_sum fun z hz => (mem_filter.1 hz).2
          _ ≤ ∑ z, ∑ i ∈ J, r i z := sum_le_sum_of_subset (subset_univ _)
          _ = ∑ i ∈ J, ∑ z, r i z := sum_comm
          _ ≤ ∑ i ∈ J, 2 * L := sum_le_sum d1
          _ ≤ P * (2 * L) := by
              rw [sum_const, smul_eq_mul]
              refine Nat.mul_le_mul_right _ ((card_le_univ J).trans_eq (Fintype.card_fin P))
      by_contra! h
      have := Nat.mul_le_mul_right F (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, Nat.mul_comm (g + 1)] at this
      omega
    have c3 : ({z ∈ Z j | ¬ (t ∈ T ∧ lib G Z t z ∧ ∑ i ∈ J, x i t z = 0 ∧
        ¬ F ≤ ∑ i ∈ J, r i z)} : Finset V) ⊆ {z ∈ Z j | ¬ lib G Z t z} ∪
          ({z ∈ Z j | lib G Z t z ∧ ∑ i ∈ J, x i t z ≠ 0} ∪ {z ∈ Z j | F ≤ ∑ i ∈ J, r i z}) :=
      fun z hz => by
        simp only [mem_union, mem_filter] at hz ⊢
        obtain ⟨h1, h2⟩ := hz
        by_cases h3 : lib G Z t z
        · by_cases h4 : ∑ i ∈ J, x i t z = 0
          · by_cases h5 : F ≤ ∑ i ∈ J, r i z
            · exact .inr (.inr ⟨h1, h5⟩)
            · exact absurd ⟨ht, h3, h4, h5⟩ h2
          · exact .inr (.inl ⟨h1, h3, h4⟩)
        · exact .inl ⟨h1, h3⟩
    have c4 := (card_le_card c3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have c5 := n1 j t ht htj
    omega
  · intro z hz
    have c1 : #{w ∈ Z j | res G Z j z w ∧ ∑ i ∈ J, x i z w ≠ 0} ≤ 2 * R := by
      refine (cuentaS _ _ _).trans ?_
      rw [sum_comm]
      calc ∑ i ∈ J, ∑ w ∈ Z j with res G Z j z w, x i z w
          ≤ ∑ i ∈ J, 2 * (if q i = j then 1 else 0) := sum_le_sum fun i hi => by
            by_cases h1 : q i = j
            · rw [ite_eq_left h1]
              exact (sum_le_sum_of_subset (subset_univ _)).trans (dg i hi z).1
            · rw [ite_eq_right h1]
              refine (sum_eq_zero fun w hw => ?_).le
              obtain ⟨h2, h3⟩ := mem_filter.1 hw
              by_contra h4
              rw [hx] at h4
              rcases (hM i hi).ex z w h4 with ⟨h5, h6, -⟩ | ⟨-, -, -, h5⟩ | ⟨-, -, -, h5⟩
              · exact h3.2.2.2 (q i) h1 ⟨h5, h6⟩
              · exact h5.2 j ⟨hz, h2⟩
              · exact h5.2 j ⟨h2, hz⟩
        _ = 2 * #{i ∈ J | q i = j} := by rw [← mul_sum, card_filter]
        _ ≤ 2 * R := Nat.mul_le_mul_left _
            ((card_le_card (filter_subset_filter _ (subset_univ J))).trans (hR j))
    have c3 : ({w ∈ Z j | ¬ (res G Z j z w ∧ ∑ i ∈ J, x i z w = 0)} : Finset V) ⊆
        {w ∈ Z j | ¬ res G Z j z w} ∪ {w ∈ Z j | res G Z j z w ∧ ∑ i ∈ J, x i z w ≠ 0} :=
      fun w hw => by
        simp only [mem_union, mem_filter] at hw ⊢
        obtain ⟨h1, h2⟩ := hw
        by_cases h3 : res G Z j z w
        · exact .inr ⟨h1, h3, fun h4 => h2 ⟨h3, h4⟩⟩
        · exact .inl ⟨h1, h3⟩
    have c4 := (card_le_card c3).trans (card_union_le _ _)
    have c5 := n2 j z hz
    omega

theorem todos {V : Type} [Fintype V] (G H : SimpleGraph V) (T : Finset V) (a k : V → ℕ)
    (m P Q : ℕ) (Z : Fin Q → Finset V) (θ : ℝ) (q : Fin P → Fin Q) (X Y : Fin P → List V)
    (C : Fin P → List (List V)) (hH : Hebras H T a k m P Q Z θ q X Y C) (hZT : ∀ q, Z q ⊆ T)
    (hT : ∀ u ∈ T, ∀ v ∈ T, ¬ H.Adj u v) (b E R L F g : ℕ)
    (n1 : ∀ q, ∀ t ∈ T, t ∉ Z q → #{z ∈ Z q | ¬ lib G Z t z} ≤ b)
    (n2 : ∀ q, ∀ z ∈ Z q, #{w ∈ Z q | ¬ res G Z q z w} ≤ b)
    (hE : ∀ t ∈ T, ∑ i, ((if (X i).head? = some t then 1 else 0) +
      (if (Y i).getLast? = some t then 1 else 0) + ((C i).map (en (some t))).sum) ≤ E)
    (hR : ∀ j, #{i | q i = j} ≤ R) (hL : ∀ i, (C i).length + 1 ≤ L)
    (hF : P * (2 * L) < F * (g + 1))
    (hs : ∀ q, 5 * (b + E + F + 2 * R + g + 2) + L + 10 ≤ #(Z q)) :
    ∃ M : Fin P → List V, (∀ i, (M i).Nodup ∧ 2 ≤ (M i).length) ∧
      (∀ v, ∑ i, (M i).count v + k v = P) ∧ (∀ v, ∑ i, en (some v) (M i) = a v) ∧
      ∀ u v, (if H.Adj u v then 1 else 0) ≤ ∑ i, ed s(u, v) (M i) ∧
        ∑ i, ed s(u, v) (M i) ≤ (if H.Adj u v then 1 else 0) +
          if G.Adj u v ∧ u ∈ T ∧ v ∈ T then 1 else 0 := by
  obtain ⟨x, hx⟩ : ∃ x : (Fin P → List V) → Fin P → V → V → ℕ, ∀ M i u v,
      x M i u v = ext (X i) (Y i) (C i) (M i) u v := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Fin P → List V) → Fin P → V → ℕ, ∀ M i z,
      r M i z = if z ∈ Z (q i) then ∑ u with u ∉ Z (q i), x M i z u else 0 := ⟨_, fun _ _ _ => rfl⟩
  have key : ∀ n, n ≤ P → ∃ M : Fin P → List V,
      (∀ i : Fin P, i.1 < n → Sano G T Z (q i) (X i) (Y i) (C i) (M i)) ∧
      (∀ u v, ∑ i : Fin P with i.1 < n, x M i u v ≤ 1) ∧
      ∀ z, ∑ i : Fin P with i.1 < n, r M i z ≤ F + 1 := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ => [], by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨M, a1, a2, a3⟩ := ih (by omega)
      obtain ⟨c, hc⟩ : ∃ c : Fin P, c.1 = n := ⟨⟨n, by omega⟩, rfl⟩
      obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin P), J = ({i : Fin P | i.1 < n} : Finset (Fin P)) :=
        ⟨_, rfl⟩
      have J0 : ∀ i, i ∈ J ↔ i.1 < n := fun i => by simp [hJ]
      have cJ : c ∉ J := by rw [J0]; omega
      have J2 : ({i : Fin P | i.1 < n + 1} : Finset (Fin P)) = insert c J := by
        ext i
        simp only [J0, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, hc]; omega
      simp only [← hJ] at a2 a3
      have hM : ∀ i ∈ J, Sano G T Z (q i) (X i) (Y i) (C i) (M i) := fun i hi =>
        a1 i ((J0 i).1 hi)
      obtain ⟨e1, e2⟩ := uno G T Z q X Y C hH.noX hH.noY hH.noC hH.dis b E R L F g n1 n2 hE hR hL
        hF J M hM (x M) (hx M) (r M) (hr M) a3 (q c)
      have us : ∀ u v, ∑ i ∈ J, x M i u v = ∑ i ∈ J, x M i v u := fun u v =>
        sum_congr rfl fun i _ => by rw [hx, hx, ext_sym]
      have hsc := hs (q c)
      have hLc := hL c
      obtain ⟨N, k1, k2, k3, k4, k5⟩ := cerrar (Z (q c)) (X c) (Y c) (C c)
        (fun t z => t ∈ T ∧ lib G Z t z ∧ ∑ i ∈ J, x M i t z = 0 ∧ ¬ F ≤ ∑ i ∈ J, r M i z)
        (fun z w => res G Z (q c) z w ∧ ∑ i ∈ J, x M i z w = 0)
        (fun u v h => ⟨⟨h.1.1.symm, h.1.2.2.1, h.1.2.1, fun q' h1 h2 => h.1.2.2.2 q' h1 h2.symm⟩,
          us u v ▸ h.2⟩) (hH.noX c) (hH.noY c) (hH.noC c) (hH.dis c) (hH.fue c)
        (b + E + F + 2 * R + g + 2) (fun t ht => by
          have h1 : t ∈ T ∧ t ∈ X c ++ Y c ++ (C c).flatten := by
            rcases ht with h | h | ⟨l, hl, h⟩
            · exact ⟨hH.bX c t h, by simp [List.mem_of_head? h]⟩
            · exact ⟨hH.bY c t h, by simp [List.mem_of_getLast? h]⟩
            · refine ⟨hH.bC c l hl t h, List.mem_append.2 (.inr (List.mem_flatten.2
                ⟨l, hl, h.elim List.mem_of_head? List.mem_of_getLast?⟩))⟩
          have h2 := e1 t h1.1 (hH.fue c t h1.2)
          have h3 : b + E + F + 1 + g ≤ b + E + F + 2 * R + g + 2 := by omega
          convert h2.trans h3)
        (fun z hz => by
          have h2 := e2 z hz
          have h3 : b + 2 * R ≤ b + E + F + 2 * R + g + 2 := by omega
          convert h2.trans h3) (by omega)
      have k6 : ∀ u v, ext (X c) (Y c) (C c) N u v ≠ 0 → ed s(u, v) N ≠
          ed s(u, v) (X c) + ed s(u, v) (Y c) + ((C c).map (ed s(u, v))).sum := fun u v h h1 => by
        rw [ext, bas, h1] at h; omega
      have hN : Sano G T Z (q c) (X c) (Y c) (C c) N := ⟨k1, k2, k3, k4, fun u v => (k5 u v).1,
        fun u v h => by
          rcases (k5 u v).2 (k6 u v h) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact .inl ⟨h1, h2, h3.1⟩
          · exact .inr (.inl ⟨h3.1, h1, h2, h3.2.1⟩)
          · exact .inr (.inr ⟨h3.1, h1, h2, h3.2.1⟩)⟩
      have M1 : ∀ i ∈ J, Function.update M c N i = M i := fun i hi =>
        Function.update_of_ne (fun h => cJ (by rw [← h]; exact hi)) _ _
      have M2 : Function.update M c N c = N := Function.update_self _ _ _
      have x1 : ∀ i ∈ J, ∀ u v, x (Function.update M c N) i u v = x M i u v := fun i hi u v => by
        rw [hx, hx, M1 i hi]
      have x2 : ∀ u v, x (Function.update M c N) c u v = ext (X c) (Y c) (C c) N u v :=
        fun u v => by rw [hx, M2]
      have r1 : ∀ i ∈ J, ∀ z, r (Function.update M c N) i z = r M i z := fun i hi z => by
        rw [hr, hr]; simp only [x1 i hi]
      refine ⟨Function.update M c N, fun i hi => ?_, fun u v => ?_, fun z => ?_⟩
      · by_cases h1 : i = c
        · subst h1; rw [M2]; exact hN
        · have h2 : i ∈ J := (J0 i).2 (by
            have : i.1 ≠ c.1 := fun h => h1 (Fin.ext h)
            omega)
          rw [M1 i h2]; exact hM i h2
      · rw [J2, sum_insert cJ, sum_congr rfl fun i hi => x1 i hi u v, x2]
        have h0 := a2 u v
        by_cases h1 : ext (X c) (Y c) (C c) N u v = 0
        · omega
        · have h2 : ext (X c) (Y c) (C c) N u v ≤ 1 := (Nat.sub_le _ _).trans (ed_le_one k1 u v)
          have h3 : ∑ i ∈ J, x M i u v = 0 := by
            rcases (k5 u v).2 (k6 u v h1) with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
            · exact h3.2
            · exact h3.2.2.1
            · rw [us]; exact h3.2.2.1
          omega
      · rw [J2, sum_insert cJ, sum_congr rfl fun i hi => r1 i hi z]
        have h0 := a3 z
        by_cases h1 : r (Function.update M c N) c z = 0
        · omega
        · have h2 : r (Function.update M c N) c z ≤ 2 := by
            rw [hr]
            split_ifs
            · refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
              simp only [x2]
              exact (ext_deg hN (hH.dis c) z).1
            · exact Nat.zero_le _
          have h3 : ¬ F ≤ ∑ i ∈ J, r M i z := by
            rw [hr] at h1
            split_ifs at h1 with h4
            · obtain ⟨u, hu, h5⟩ := exists_ne_zero_of_sum_ne_zero h1
              rw [x2] at h5
              have hu := (mem_filter.1 hu).2
              rcases (k5 z u).2 (k6 z u h5) with ⟨-, h6, -⟩ | ⟨h6, -, -⟩ | ⟨-, -, h6⟩
              · exact absurd h6 hu
              · exact absurd h4 h6
              · exact h6.2.2.2
            · exact absurd rfl h1
          omega
  obtain ⟨M, a1, a2, -⟩ := key P le_rfl
  have a1 : ∀ i, Sano G T Z (q i) (X i) (Y i) (C i) (M i) := fun i => a1 i i.2
  have a2 : ∀ u v, ∑ i, x M i u v ≤ 1 := fun u v => by
    have := a2 u v
    rwa [filter_true_of_mem fun i _ => i.2] at this
  refine ⟨M, fun i => ⟨(a1 i).nd, ?_⟩, fun v => ?_, fun v => ?_, fun u v => ?_⟩
  · have h1 := hH.dis i
    rw [List.nodup_append, List.nodup_append] at h1
    have h2 := (a1 i).me ((X i).head (hH.noX i))
    have h3 := (a1 i).me ((Y i).head (hH.noY i))
    have h4 := h1.1.2.2 _ (List.head_mem (hH.noX i)) _ (List.head_mem (hH.noY i))
    have h5 := h2.2 (.inl (by simp [List.head_mem]))
    have h6 := h3.2 (.inl (by simp [List.head_mem]))
    rcases hM : M i with _ | ⟨c, _ | ⟨d, l⟩⟩
    · rw [hM] at h5; simp at h5
    · rw [hM, List.mem_singleton] at h5 h6
      exact absurd (h5.trans h6.symm) h4
    · simp
  · have h1 : ∀ i, (M i).count v = (if v ∈ X i ++ Y i ++ (C i).flatten then 1 else 0) +
        if v ∈ Z (q i) then 1 else 0 := fun i => by
      have h2 := (a1 i).me v
      by_cases h3 : v ∈ X i ++ Y i ++ (C i).flatten
      · have h4 := hH.fue i v h3
        rw [List.count_eq_one_of_mem (a1 i).nd (h2.2 (.inl h3)), ite_eq_left h3, ite_eq_right h4]
      · by_cases h4 : v ∈ Z (q i)
        · rw [List.count_eq_one_of_mem (a1 i).nd (h2.2 (.inr h4)), ite_eq_right h3, ite_eq_left h4]
        · rw [List.count_eq_zero_of_not_mem fun h => (h2.1 h).elim h3 h4, ite_eq_right h3,
            ite_eq_right h4]
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← card_filter, ← card_filter]
    exact hH.cub v
  · rw [← hH.pun v]
    exact sum_congr rfl fun i _ => by rw [en, (a1 i).he, (a1 i).la, add_comm]
  · have h1 : ∑ i, ed s(u, v) (M i) = (if H.Adj u v then 1 else 0) + ∑ i, x M i u v := by
      rw [← hH.ari u v, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := (a1 i).ba u v
      rw [hx, ext, bas] at *
      omega
    rw [h1]
    refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
    by_cases h2 : ∑ i, x M i u v = 0
    · rw [h2]; exact Nat.zero_le _
    · obtain ⟨i, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
      rw [hx] at h3
      rw [ite_eq_left]
      · exact a2 u v
      · rcases (a1 i).ex u v h3 with ⟨h4, h5, h6⟩ | ⟨h4, -, h5, h6⟩ | ⟨h4, -, h5, h6⟩
        · exact ⟨h6.1, hZT _ h4, hZT _ h5⟩
        · exact ⟨h6.1, h4, hZT _ h5⟩
        · exact ⟨h6.1.symm, hZT _ h5, h4⟩

end Dos

end

section

namespace Dos

theorem falta {V : Type} [Fintype V] (G : SimpleGraph V) (P n : ℕ) (a k : V → ℕ) (κ : ℝ)
    (hn : (Fintype.card V : ℝ) ≤ (1 + κ / 8) * n) (hP : (1 / 2 - κ / 8) * n ≤ (P : ℝ))
    (ha : ∀ v, a v ≤ 3) (hd : ∀ v, G.degree v + a v + 2 * k v = 2 * P) (v : V) :
    (#{u | ¬ G.Adj v u} : ℝ) ≤ 2 * k v + 3 * κ / 8 * n + 3 := by
  have h3 : #{u | G.Adj v u} + #{u | ¬ G.Adj v u} = Fintype.card V := by
    rw [card_filter_add_card_filter_not, card_univ]
  have h4 : #{u | G.Adj v u} = G.degree v := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext; simp
  rw [h4] at h3
  have h5 : (G.degree v : ℝ) + #{u | ¬ G.Adj v u} = Fintype.card V := by exact_mod_cast h3
  have h6 : (G.degree v : ℝ) + a v + 2 * k v = 2 * P := by exact_mod_cast hd v
  have h7 : (a v : ℝ) ≤ 3 := by exact_mod_cast ha v
  linarith

theorem liga_grado {V : Type} {R : V → V → Prop} {C B : Finset V} {z l : ℝ} {h : ℕ}
    (hL : Liga R C B z l h) (hC : C.Nonempty) (h0 : 0 < l * z) (u : V) (hu : u ∈ C) :
    l * z ≤ (#{x ∈ B | R u x} : ℝ) := by
  obtain ⟨A, a1, a2, a3⟩ := hL u hu
  have key : ∀ i < h, ∀ v ∈ A (i + 1), l * z ≤ (#{x ∈ B | R u x} : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro hi v hv
      refine (a2 0 hi v hv).trans ?_
      exact_mod_cast card_le_card fun x hx => by
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, a1 x hx.2.1⟩
    | succ i ih =>
      intro hi v hv
      have h1 := h0.trans_le (a2 (i + 1) hi v hv)
      have h2 : 0 < #{x ∈ B | x ∈ A (i + 1) ∧ R v x} := by exact_mod_cast h1
      obtain ⟨x, hx⟩ := card_pos.1 h2
      exact ih (by omega) x (mem_filter.1 hx).2.1
  obtain ⟨v, hv⟩ := hC
  obtain ⟨i, hi, h1⟩ := a3 v hv
  exact key i hi v h1

theorem une_dos {V : Type} {X A B : Finset V} (h : X ⊆ A ∪ B) : (#X : ℝ) ≤ #A + #B := by
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem Medida.basta {γ κ θ ρ ω β₂ β₃ : ℝ} {r c m n N p P : ℕ}
    (hm : Medida γ κ θ ρ ω β₂ β₃ r c m n N p P) : (0 : ℝ) < m ∧ (100 : ℝ) ≤ c ∧
      10 ^ 8 * θ * c ≤ γ ∧ 10 ^ 8 * θ * m ≤ γ * m ∧ 12 * κ * m ≤ θ * m ∧ γ * m ≤ 1 / 1000 * m ∧
      0 ≤ 2 * ((P : ℝ) - p) / c ∧ 2 * (p : ℝ) ≤ N := by
  have c1 : (100 : ℝ) ≤ c := by
    have := hm.r0
    have h := hm.cr
    exact_mod_cast (by omega : 100 ≤ c)
  have m0 : (0 : ℝ) < m := by
    by_contra h
    have h1 : (m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    have := hm.m1
    rw [h1] at this; norm_num at this
  have h1 : 10 ^ 8 * θ * c ≤ γ := le_trans (by
    have := hm.θ0
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith) hm.θγ
  have h2 : 10 ^ 8 * θ ≤ γ := le_trans (le_mul_of_one_le_right (by have := hm.θ0; positivity)
    (by linarith)) h1
  have h3 : 0 ≤ 2 * ((P : ℝ) - p) / c := by
    have : (p : ℝ) ≤ P := by exact_mod_cast hm.pP
    have : 0 ≤ (P : ℝ) - p := by linarith
    positivity
  have h4 : 0 < θ * m := mul_pos hm.θ0 m0
  refine ⟨m0, c1, h1, mul_le_mul_of_nonneg_right h2 m0.le,
    mul_le_mul_of_nonneg_right hm.κθ m0.le, mul_le_mul_of_nonneg_right hm.γ1 m0.le, h3, ?_⟩
  have := hm.p2
  linarith

set_option maxHeartbeats 1000000 in
theorem masa_vale {V : Type} [Fintype V] (G H : SimpleGraph V) (C T : Finset V)
    (a k a' k' : V → ℕ) (P p r c : ℕ) (y y' : V) (U U' : Finset V) (A B : Fin p → List V)
    (γ κ θ ρ ω l : ℝ) (h : ℕ)
    (hm : Medida γ κ θ ρ ω (l / 2) (γ / 8) r c #C (Fintype.card V) #T p P)
    (hr : Resto G H C T a k a' k' P p y y' U U' A B) (hTC : T ⊆ C)
    (hL : Liga G.Adj C C #C l h) (hC : C.Nonempty) (ha : ∀ v, a v ≤ 3)
    (hd : ∀ v, G.degree v + a v + 2 * k v = 2 * P)
    (hk : ∀ t ∈ T, (k t : ℝ) < κ * #C) (ky : (k y : ℝ) < κ * #C) (ky' : (k y' : ℝ) < κ * #C)
    (hw : ∀ v ∉ C, ω * #C ≤ (#{u ∈ C | G.Adj v u} : ℝ)) (E : Finset V) (hEC : E ⊆ C)
    (hET : Disjoint E T) (hE : (#E : ℝ) ≤ 7 * κ * #C)
    (hS : ∀ s ∈ C, s ∉ T → s ∉ E → γ / 4 * #C ≤ (#{t ∈ T | G.Adj s t} : ℝ))
    (hS' : ∀ v, (#{t ∈ T | G.Adj v t} : ℝ) ≤ 1 / 4 * #{u ∈ C | G.Adj v u} + ω / 4 * #C)
    (Z : Fin (r * c) → Finset V) (z1 : ∀ q, Z q ⊆ T) (z2 : ∀ t ∈ T, #{q | t ∈ Z q} = r)
    (z4 : ∀ v q, |(#{t ∈ Z q | H.Adj v t} : ℝ) - r / (r * c : ℕ) * #{t ∈ T | H.Adj v t}| ≤
      ((#C : ℕ) : ℝ) ^ (9 / 10 : ℝ)) :
    Masa H T Cᶜ E a' k' #C (P - p) (r * c) r Z (ω / 4) (l / 2) (γ / 8) θ ρ := by
  have hf := falta G P #C a k κ hm.nm hm.P1 ha hd
  obtain ⟨m0, c1, b1, b2, b3, b4, b5, b6⟩ := hm.basta
  have e1 := hm.m1
  have e2 := hm.N1
  have e3 := hm.N2
  have e4 := hm.P1
  have e5 := hm.p1
  have e6 := hm.p2
  have e7 := hm.nm
  have cP : ((P - p : ℕ) : ℝ) = P - p := Nat.cast_sub hm.pP
  have r0 : (0 : ℝ) < r := by exact_mod_cast hm.r0
  have rQ : (r : ℝ) / (r * c : ℕ) = 1 / c := by
    have : (c : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have κ8 : κ / 8 * #C ≤ 1 / 1000 * #C := by linarith
  have ωm : ω * #C ≤ #C := by
    have := mul_le_mul_of_nonneg_right hm.ω1 m0.le
    linarith
  have ex : ∀ t ∈ T, 2 * ((P - p : ℕ) : ℝ) * (1 - r / (r * c : ℕ)) - H.degree t - 2 * k' t =
      #{u ∈ T | G.Adj t u} + (if t ∈ U ∨ t ∈ U' then 1 else 0) + a t -
        (2 * p + 2 * ((P : ℝ) - p) / c) := fun t ht => by
    obtain ⟨h1, -, h3⟩ := hr.exT t ht
    have h4 : (H.degree t : ℝ) + #{u ∈ T | G.Adj t u} + (if t ∈ U ∨ t ∈ U' then 1 else 0) =
      G.degree t := by exact_mod_cast h3
    have h5 : (G.degree t : ℝ) + a t + 2 * k t = 2 * P := by exact_mod_cast hd t
    rw [cP, rQ, h1]
    have h6 : 2 * ((P : ℝ) - p) * (1 - 1 / c) = 2 * P - 2 * p - 2 * ((P : ℝ) - p) / c := by ring
    rw [h6]; linarith
  have dT : ∀ v, (k v : ℝ) < κ * #C → (#T : ℝ) - 3 * κ * #C ≤ #{u ∈ T | G.Adj v u} := fun v hv => by
    have h1 := hf v
    have h2 : (#T : ℝ) ≤ #{u ∈ T | G.Adj v u} + #{u | ¬ G.Adj v u} := une_dos fun u hu => by
      simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    linarith
  have dT' : ∀ v, (#{u ∈ T | G.Adj v u} : ℝ) ≤ #T := fun v => by
    exact_mod_cast card_le_card (filter_subset _ _)
  have u01 : ∀ t, (0 : ℝ) ≤ (if t ∈ U ∨ t ∈ U' then 1 else 0) ∧
      (if t ∈ U ∨ t ∈ U' then (1 : ℝ) else 0) ≤ 1 := fun t => by split_ifs <;> simp
  have a3 : ∀ t, (0 : ℝ) ≤ a t ∧ (a t : ℝ) ≤ 3 := fun t =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast ha t⟩
  refine ⟨?_, ?_, ?_, (Nat.sub_le _ _).trans hm.P2, ?_, ?_, hET, hr.ind, z1, z2, fun v => ?_,
    hr.suma, hr.exS, fun t ht => ?_, fun t ht => ?_, fun s _ q => z4 s q, fun s hs => ?_,
    fun s hs => ?_, fun s hs1 hs2 hs3 => ?_, ?_, ?_⟩
  · have : (Fintype.card V : ℝ) ≤ 2 * #C := by linarith
    exact_mod_cast this
  · have : (100 * #T : ℝ) ≤ #C := by linarith
    exact_mod_cast this
  · have : (#C : ℝ) ≤ 8 * ((P - p : ℕ) : ℝ) := by rw [cP]; linarith
    exact_mod_cast this
  · exact Finset.disjoint_left.2 fun v hv hv' => mem_compl.1 hv (hEC hv')
  · exact Finset.disjoint_left.2 fun v hv hv' => mem_compl.1 hv (hTC hv')
  · have := hr.pun v; have := ha v; omega
  · rw [ex t ht]
    have := dT t (hk t ht)
    have := u01 t
    have := a3 t
    linarith [this.1, (u01 t).1]
  · rw [ex t ht]
    have := dT' t
    linarith [(u01 t).2, (a3 t).2]
  · have sC : s ∉ C := mem_compl.1 hs
    have sT : s ∉ T := fun h => sC (hTC h)
    have h1 : (#{u ∈ C | G.Adj s u} : ℝ) ≤ #{u | u ∉ T ∧ u ∉ Cᶜ ∧ H.Adj s u} +
        #({t ∈ T | G.Adj s t} ∪ ({u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : Finset V)) := une_dos fun u hu => by
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl, not_not] at hu ⊢
      obtain ⟨h1, h2⟩ := hu
      by_cases h3 : u ∈ T
      · exact .inr (.inl ⟨h3, h2⟩)
      · by_cases h4 : H.Adj s u
        · exact .inl ⟨h3, h1, h4⟩
        · exact .inr (.inr ⟨h3, h2, h4⟩)
    have h2 : (#({t ∈ T | G.Adj s t} ∪ ({u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : Finset V)) : ℝ) ≤
        #{t ∈ T | G.Adj s t} + #{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} := une_dos subset_rfl
    have h3 := hS' s
    have h4 := hr.pierde' s sT
    by_cases h5 : k s < p
    · rw [ite_eq_left (.inr h5)] at h4
      have h6 : (#{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : ℝ) ≤ 2 * p := by exact_mod_cast h4
      have h7 := hf s
      have h8 : (k s : ℝ) ≤ p := by exact_mod_cast h5.le
      have h9 : (#C : ℝ) ≤ #{u ∈ C | G.Adj s u} + #{u | ¬ G.Adj s u} := une_dos fun u hu => by
        simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      linarith
    · rw [ite_eq_right fun h => h.elim sC h5] at h4
      have h6 : (#{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : ℝ) ≤ 0 := by exact_mod_cast h4
      have h7 := hw s sC
      linarith
  · have sC := hEC hs
    have sT : s ∉ T := Finset.disjoint_left.1 hET hs
    have h1 : (#{u ∈ C | G.Adj s u} : ℝ) ≤ #{u | u ∉ T ∧ u ∉ Cᶜ ∧ u ∉ E ∧ H.Adj s u} +
        #((T ∪ E) ∪ ({u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : Finset V)) := une_dos fun u hu => by
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl, not_not] at hu ⊢
      obtain ⟨h1, h2⟩ := hu
      by_cases h3 : u ∈ T
      · exact .inr (.inl (.inl h3))
      by_cases h5 : u ∈ E
      · exact .inr (.inl (.inr h5))
      · by_cases h4 : H.Adj s u
        · exact .inl ⟨h3, h1, h5, h4⟩
        · exact .inr (.inr ⟨h3, h2, h4⟩)
    have h2 : (#((T ∪ E) ∪ ({u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : Finset V)) : ℝ) ≤
        #(T ∪ E) + #{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} := une_dos subset_rfl
    have h3 : (#(T ∪ E) : ℝ) ≤ #T + #E := une_dos subset_rfl
    have h4 := hr.pierde' s sT
    rw [ite_eq_left (.inl sC)] at h4
    have h6 : (#{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} : ℝ) ≤ 2 * p := by exact_mod_cast h4
    have l0 : 0 < l := by have := hm.b2; have := hm.γ0; have := hm.κ0; linarith
    have h7 := liga_grado hL hC (mul_pos l0 m0) s sC
    have h8 := mul_le_mul_of_nonneg_right hm.b2 m0.le
    linarith
  · have sC : s ∈ C := by simpa using hs2
    have h1 : (#{t ∈ T | G.Adj s t} : ℝ) ≤ #{t ∈ T | H.Adj s t} +
        #{t ∈ T | G.Adj s t ∧ ¬ H.Adj s t} := une_dos fun u hu => by
      simp only [mem_union, mem_filter] at hu ⊢; tauto
    have h2 := hr.pierde s hs1
    have h3 := hS s sC hs1 hs3
    by_cases h4 : s = y ∨ s = y'
    · rw [ite_eq_left h4] at h2
      have h5 : (#{t ∈ T | G.Adj s t ∧ ¬ H.Adj s t} : ℝ) ≤ p := by exact_mod_cast h2
      have h6 := dT s (h4.elim (fun h => h ▸ ky) fun h => h ▸ ky')
      linarith
    · rw [ite_eq_right h4] at h2
      have h5 : (#{t ∈ T | G.Adj s t ∧ ¬ H.Adj s t} : ℝ) ≤ 0 := by exact_mod_cast h2
      have : 0 < γ * #C := mul_pos hm.γ0 m0
      linarith
  · have h1 : (#C : ℝ) + #Cᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl C
    have := hm.nρ
    linarith
  · have := mul_le_mul_of_nonneg_right hm.κρ m0.le
    have := mul_pos hm.κ0 m0
    linarith

set_option maxHeartbeats 1000000 in
theorem centrales {V : Type} [Fintype V] (G H : SimpleGraph V) (C T : Finset V)
    (a k a' k' : V → ℕ) (P p r c : ℕ) (y y' : V) (U U' : Finset V) (A B : Fin p → List V)
    (γ κ θ ρ ω β₂ β₃ : ℝ)
    (hm : Medida γ κ θ ρ ω β₂ β₃ r c #C (Fintype.card V) #T p P)
    (hr : Resto G H C T a k a' k' P p y y' U U' A B) (ha : ∀ v, a v ≤ 3)
    (hd : ∀ v, G.degree v + a v + 2 * k v = 2 * P)
    (hk : ∀ t ∈ T, (k t : ℝ) < κ * #C)
    (Z : Fin (r * c) → Finset V) (z1 : ∀ q, Z q ⊆ T)
    (z3 : ∀ q, 9 / 10 * (#T / c : ℝ) ≤ (#(Z q) : ℝ) ∧ (#(Z q) : ℝ) ≤ 11 / 10 * (#T / c : ℝ))
    (z5 : ∀ t ∈ T, ∀ q, (#{z ∈ Z q | ∃ q', q' ≠ q ∧ t ∈ Z q' ∧ z ∈ Z q'} : ℝ) ≤
      1 / 50 * (#T / c : ℝ)) (q : Fin (P - p) → Fin (r * c)) (X Y : Fin (P - p) → List V)
    (D : Fin (P - p) → List (List V))
    (hH : Hebras H T a' k' #C (P - p) (r * c) Z θ q X Y D) :
    ∃ M : Fin (P - p) → List V, (∀ i, (M i).Nodup ∧ 2 ≤ (M i).length) ∧
      (∀ v, ∑ i, (M i).count v + k' v = P - p) ∧ (∀ v, ∑ i, en (some v) (M i) = a' v) ∧
      ∀ u v, (if H.Adj u v then 1 else 0) ≤ ∑ i, ed s(u, v) (M i) ∧
        ∑ i, ed s(u, v) (M i) ≤ (if H.Adj u v then 1 else 0) +
          if G.Adj u v ∧ u ∈ T ∧ v ∈ T then 1 else 0 := by
  have hf := falta G P #C a k κ hm.nm hm.P1 ha hd
  obtain ⟨m0, c1, b1, b2, b3, b4, b5, b6⟩ := hm.basta
  have e1 := hm.m1
  have e2 := hm.N1
  have θ0 := hm.θ0
  have γ0 := hm.γ0
  have c0 : (0 : ℝ) < c := by linarith
  have r0 : (0 : ℝ) < r := by exact_mod_cast hm.r0
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = #T / c := ⟨_, rfl⟩
  rw [← hx] at z3 z5
  have xc : x * c = #T := by rw [hx]; field_simp
  have T0 : (0 : ℝ) < #T := lt_of_lt_of_le (by positivity) e2
  have x0 : 0 < x := by rw [hx]; positivity
  have θx : 10 ^ 7 * (θ * #C) ≤ x := by
    have h1 : 10 ^ 8 * θ * c * #C ≤ γ * #C := mul_le_mul_of_nonneg_right b1 m0.le
    refine le_of_mul_le_mul_right ?_ c0
    rw [xc]
    have h2 : 0 < θ * #C * c := by positivity
    linarith
  have x1 : 10 ^ 6 ≤ x := by linarith
  have θc : θ * c ≤ 1 / 10 ^ 11 := by have := hm.γ1; linarith
  have θN : θ * #T ≤ 1 / 10 ^ 11 * x := by
    rw [← xc]
    calc θ * (x * c) = θ * c * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right θc x0.le
  have mx : (#C : ℝ) / (r * c : ℕ) ≤ 1 / 250 * x := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hm.rγ m0.le
    have h2 := mul_le_mul_of_nonneg_right e2 r0.le
    calc (#C : ℝ) ≤ 1 / 250 * (#T * r) := by linarith
      _ = _ := by rw [← xc]; ring
  have mn : θ * #C * #T ≤ 2 / 10 ^ 8 * x ^ 2 := by
    refine le_of_mul_le_mul_left ?_ γ0
    have h1 := mul_le_mul_of_nonneg_right hm.θγ (sq_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * θ * #T)
    calc γ * (θ * #C * #T) = 2 * θ * #T * (γ / 2 * #C) := by ring
      _ ≤ 2 * θ * #T * #T := h2
      _ = 2 / 10 ^ 8 * (10 ^ 8 * θ * c ^ 2 * x ^ 2) := by rw [← xc]; ring
      _ ≤ 2 / 10 ^ 8 * (γ * x ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = γ * (2 / 10 ^ 8 * x ^ 2) := by ring
  have na : ∀ t ∈ T, (#{u | ¬ G.Adj t u} : ℝ) ≤ 1 / 1000 * x := fun t ht => by
    have := hf t
    have := hk t ht
    linarith
  have cP : ((P - p : ℕ) : ℝ) ≤ #C := by exact_mod_cast (Nat.sub_le _ _).trans hm.P2
  refine todos G H T a' k' #C (P - p) (r * c) Z θ q X Y D hH z1 hr.ind ⌊1 / 40 * x⌋₊
    ⌊100 * θ * #C⌋₊ ⌊1 / 200 * x⌋₊ ⌊100 * θ * #T⌋₊ ⌈1 / 250 * x⌉₊ ⌊1 / 250 * x⌋₊
    (fun j t ht htj => Nat.le_floor ?_) (fun j z hz => Nat.le_floor ?_)
    (fun t ht => Nat.le_floor (hH.car t ht)) (fun j => Nat.le_floor ?_)
    (fun i => Nat.le_floor ?_) ?_ fun j => ?_
  · have h1 : (#{z ∈ Z j | ¬ lib G Z t z} : ℝ) ≤ #{u | ¬ G.Adj t u} +
        #{z ∈ Z j | ∃ q', q' ≠ j ∧ t ∈ Z q' ∧ z ∈ Z q'} := une_dos fun z hz => by
      simp only [mem_union, mem_filter, mem_univ, true_and, lib, not_and, not_forall, not_not]
        at hz ⊢
      by_cases h : G.Adj t z
      · obtain ⟨q', h1, h2⟩ := hz.2 h
        exact .inr ⟨hz.1, q', fun h3 => htj (h3 ▸ h1), h1, h2⟩
      · exact .inl h
    have := na t ht
    have := z5 t ht j
    linarith
  · have h1 : (#{w ∈ Z j | ¬ res G Z j z w} : ℝ) ≤ #{u | ¬ G.Adj z u} +
        #{w ∈ Z j | ∃ q', q' ≠ j ∧ z ∈ Z q' ∧ w ∈ Z q'} := une_dos fun w hw => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
      by_cases h : G.Adj z w
      · refine .inr ⟨hw.1, ?_⟩
        by_contra! h2
        exact hw.2 ⟨h, hz, hw.1, fun q' h3 h4 => h2 q' h3 h4.1 h4.2⟩
      · exact .inl h
    have := na z (z1 j hz)
    have := z5 z (z1 j hz) j
    linarith
  · refine (hH.rep j).trans ?_
    have h1 := hm.m2
    have h2 : (0 : ℝ) < (r * c : ℕ) := by push_cast; positivity
    have h3 : ((#C : ℕ) : ℝ) ^ (1 / 10 : ℝ) ≤ 1 / 10 * (#C / (r * c : ℕ)) := by
      have : 1 / 10 * ((#C : ℝ) / (r * c : ℕ)) = #C / (10 * (r * c : ℕ)) := by field_simp
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    have h4 : ((P - p : ℕ) : ℝ) / (r * c : ℕ) ≤ #C / (r * c : ℕ) :=
      div_le_div_of_nonneg_right cP h2.le
    linarith
  · have := hH.num i
    push_cast
    exact this
  · have h1 : ((P - p : ℕ) : ℝ) * (2 * ⌊100 * θ * #T⌋₊) ≤ #C * (2 * (100 * θ * #T)) :=
      mul_le_mul cP (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
        (by positivity) m0.le
    have h2 : 1 / 250 * x * (1 / 250 * x) < ⌈1 / 250 * x⌉₊ * (⌊1 / 250 * x⌋₊ + 1) :=
      mul_lt_mul' (Nat.le_ceil _) (Nat.lt_floor_add_one _) (by positivity)
        (lt_of_lt_of_le (by positivity) (Nat.le_ceil _))
    have h3 : 0 < x ^ 2 := by positivity
    have h4 : ((P - p : ℕ) : ℝ) * (2 * ⌊100 * θ * #T⌋₊) <
        ⌈1 / 250 * x⌉₊ * (⌊1 / 250 * x⌋₊ + 1) := by
      calc _ ≤ (#C : ℝ) * (2 * (100 * θ * #T)) := h1
        _ = 200 * (θ * #C * #T) := by ring
        _ ≤ 200 * (2 / 10 ^ 8 * x ^ 2) := mul_le_mul_of_nonneg_left mn (by norm_num)
        _ < 1 / 250 * x * (1 / 250 * x) := by linarith
        _ < _ := h2
    exact_mod_cast h4
  · have h1 := (z3 j).1
    have f1 := Nat.floor_le (by positivity : 0 ≤ 1 / 40 * x)
    have f2 := Nat.floor_le (by positivity : 0 ≤ 100 * θ * (#C : ℝ))
    have f3 := Nat.floor_le (by positivity : 0 ≤ 1 / 200 * x)
    have f4 := Nat.floor_le (by positivity : 0 ≤ 100 * θ * (#T : ℝ))
    have f5 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / 250 * x)).le
    have f6 := Nat.floor_le (by positivity : 0 ≤ 1 / 250 * x)
    have h2 : (5 * (⌊1 / 40 * x⌋₊ + ⌊100 * θ * #C⌋₊ + ⌈1 / 250 * x⌉₊ + 2 * ⌊1 / 200 * x⌋₊ +
        ⌊1 / 250 * x⌋₊ + 2) + ⌊100 * θ * #T⌋₊ + 10 : ℝ) ≤ #(Z j) := by linarith
    exact_mod_cast h2

end Dos

end

section

namespace Dos

theorem dos_listas {V : Type} [Fintype V] (R : V → V → Prop) (hR : ∀ u v, R u v → R v u)
    {A B : List V} (h : (A ++ B).Nodup) (hA : A.IsChain R) (hB : B.IsChain R) :
    (∀ v, ∑ u, (ed s(v, u) A + ed s(v, u) B) ≤ 2) ∧
      ∀ u v, ed s(u, v) A + ed s(u, v) B ≤ if R u v then 1 else 0 := by
  obtain ⟨nA, nB, nAB⟩ := List.nodup_append.1 h
  constructor
  · intro v
    have h1 := deg_list v nA
    have h2 := deg_list v nB
    have h3 := List.nodup_iff_count_le_one.1 h v
    rw [List.count_append] at h3
    rw [sum_add_distrib]
    omega
  · intro u v
    have h1 := ed_le_one nA u v
    have h2 := ed_le_one nB u v
    by_cases h3 : ed s(u, v) A = 0
    · by_cases h4 : ed s(u, v) B = 0
      · rw [h3, h4]; exact Nat.zero_le _
      · rw [ite_eq_left (ed_chain hR hB h4)]; omega
    · by_cases h4 : ed s(u, v) B = 0
      · rw [ite_eq_left (ed_chain hR hA h3)]; omega
      · exact absurd rfl (nAB u (ed_ne_zero h3).1 u (ed_ne_zero h4).1)

theorem extremos {V : Type} [Fintype V] (C T : Finset V) (a : V → ℕ) (p : ℕ) (y y' : V) (γ : ℝ)
    (γ1 : γ ≤ 1 / 100) (hm : (300 : ℝ) ≤ #C) (hn : (Fintype.card V : ℝ) ≤ (1 + γ) * #C)
    (hT : (#T : ℝ) ≤ γ * #C) (hp : 2 * p ≤ #T) (ha : ∀ v, a v ≤ 3)
    (hs : (1 - γ) * #C ≤ ((∑ v, a v : ℕ) : ℝ)) :
    ∃ f : Fin p ⊕ Fin p → V, f.Injective ∧
      ∀ j, f j ∈ C ∧ f j ∉ T ∧ f j ≠ y ∧ f j ≠ y' ∧ 1 ≤ a (f j) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ∈ C ∧ v ∉ T ∧ v ≠ y ∧ v ≠ y' ∧ 1 ≤ a v :=
    ⟨({v | v ∈ C ∧ v ∉ T ∧ v ≠ y ∧ v ≠ y' ∧ 1 ≤ a v} : Finset V), by simp⟩
  have h1 : ∑ v, a v ≤ 3 * #{v | 1 ≤ a v} := by
    rw [card_filter, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have := ha v
    split_ifs <;> omega
  have h2 : #{v | 1 ≤ a v} ≤ #S + (#Cᶜ + (#T + 2)) := by
    have h3 : ({v | 1 ≤ a v} : Finset V) ⊆ S ∪ (Cᶜ ∪ (T ∪ {y, y'})) := fun v hv => by
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl, hS, mem_insert,
        mem_singleton] at hv ⊢
      tauto
    refine (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left card_le_two _)) _)) _))
  have h3 : (#C : ℝ) + #Cᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl C
  have h4 : ((∑ v, a v : ℕ) : ℝ) ≤ 3 * (#S + (#Cᶜ + (#T + 2))) := by
    exact_mod_cast h1.trans (Nat.mul_le_mul_left 3 h2)
  have h5 : γ * #C ≤ 1 / 100 * #C := mul_le_mul_of_nonneg_right γ1 (by linarith)
  have h6 : (2 * p : ℝ) ≤ #T := by exact_mod_cast hp
  have h7 : 2 * p ≤ #S := by
    have : (2 * p : ℝ) ≤ #S := by linarith
    exact_mod_cast this
  obtain ⟨f⟩ : Nonempty (Fin p ⊕ Fin p ↪ S) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]; omega)
  exact ⟨fun j => f j, fun i j h => f.injective (Subtype.ext h), fun j => (hS _).1 (f j).2⟩

theorem guias (l : ℝ) (h : ℕ) (h0 : 0 < l) (h1 : l ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 100 ∧ ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (C T : Finset V) (a k : V → ℕ) (p : ℕ) (y y' : V), m₀ ≤ #C →
      (Fintype.card V : ℝ) ≤ (1 + γ) * #C → (#T : ℝ) ≤ γ * #C → 2 * p ≤ #T →
      Liga G.Adj C C #C l h →
      (∀ v, (#{u | ¬ G.Adj v u} : ℝ) ≤ 2 * k v + γ * #C) → (∀ v, a v ≤ 3) →
      (1 - γ) * #C ≤ ((∑ v, a v : ℕ) : ℝ) → y ∈ C → y' ∈ C → y ∉ T → y' ∉ T → y ≠ y' →
      ∃ A B : Fin p → List V, Guias G C T a k p y y' A B := by
  obtain ⟨l₁, m₁, l0, l1, hsum⟩ := liga_suma l (1 / 3) h h0 (by norm_num)
  obtain ⟨ζ, z₀, ζ0, htr⟩ := tramo (l₁ / 4) (h + 2) (by positivity) (by linarith)
  obtain ⟨γ, γ0, γa, γb, γc⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 100 ∧ γ ≤ l₁ / 40 ∧ γ ≤ ζ / 40 :=
    ⟨min (1 / 100) (min (l₁ / 40) (ζ / 40)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (4 * (h + 6) / l₁)
  obtain ⟨m₃, hm₃⟩ := exists_nat_ge ((h + 4) / ζ)
  refine ⟨γ, γ0, γa, max (max m₁ z₀) (max (max m₂ m₃) 300),
    fun V _ G C T a k p y y' hm hn hT hp hL hf ha hs hy hy' yT yT' hyy => ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ := hm
  have M0 : (300 : ℝ) ≤ #C := by exact_mod_cast g5
  have C0 : (0 : ℝ) ≤ #C := by linarith
  have M1 : (h + 6 : ℝ) ≤ l₁ / 4 * #C := by
    have := hm₂.trans (Nat.cast_le (α := ℝ).2 g3)
    rw [div_le_iff₀ l0] at this; linarith
  have M2 : (h + 4 : ℝ) ≤ ζ * #C := by
    have := hm₃.trans (Nat.cast_le (α := ℝ).2 g4)
    rw [div_le_iff₀ ζ0] at this; linarith
  have p2 : (2 * p : ℝ) ≤ γ * #C := le_trans (by exact_mod_cast hp) hT
  have γ1 : γ * #C ≤ 1 / 100 * #C := mul_le_mul_of_nonneg_right γa C0
  have γ2 : γ * #C ≤ l₁ / 40 * #C := mul_le_mul_of_nonneg_right γb C0
  have γ3 : γ * #C ≤ ζ / 40 * #C := mul_le_mul_of_nonneg_right γc C0
  have γ4 : 0 ≤ γ * #C := by positivity
  obtain ⟨D, hD⟩ : ∃ D : Finset V, ∀ v, v ∈ D ↔ v ∉ T ∧ k v < p :=
    ⟨({v | v ∉ T ∧ k v < p} : Finset V), by simp⟩
  have fD : ∀ v ∈ D, (#{u | ¬ G.Adj v u} : ℝ) ≤ 2 * γ * #C := fun v hv => by
    have h3 : (k v : ℝ) ≤ p := by exact_mod_cast ((hD v).1 hv).2.le
    have := hf v
    linarith
  have lig : Liga G.Adj (C ∪ D) C #C l₁ (h + 2) := hsum V G C C D g1 subset_rfl hL fun v hv => by
    have h3 := fD v hv
    have h4 : (#C : ℝ) ≤ #{u ∈ C | G.Adj v u} + #{u | ¬ G.Adj v u} := une_dos fun u hu => by
      simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    linarith
  obtain ⟨f, f1, f2⟩ := extremos C T a p y y' γ γa M0 hn hT hp ha hs
  obtain ⟨L, L1, -, L3⟩ := turnos (O := List V × List V)
    (fun o u v => ed s(u, v) o.1 + ed s(u, v) o.2)
    (fun o u v => by rw [Sym2.eq_swap (a := u) (b := v)]) G.Adj (fun u v h => h.symm) p p le_rfl
    (fun i o => (o.1 ++ o.2).Nodup ∧ (∀ v ∈ o.1 ++ o.2, v ∉ T ∧ (v ∈ C ∨ k v < p)) ∧
      2 ≤ o.1.length ∧ 2 ≤ o.2.length ∧ o.1.head? = some (f (.inl i)) ∧
      o.2.head? = some (f (.inr i)) ∧ o.1.getLast? = some y ∧ o.2.getLast? = some y' ∧
      ∀ v ∈ D, v ∈ o.1 ++ o.2) fun i R' r1 r2 r3 => by
    have r4 : ∀ v, (#{u | G.Adj v u ∧ ¬ R' v u} : ℝ) ≤ γ * #C := fun v =>
      le_trans (by exact_mod_cast r3 v) p2
    have lig' : Liga R' (C ∪ D) (C \ T) #C (l₁ / 4) (h + 2) :=
      liga_poda G.Adj R' (C ∪ D) C (C \ T) #C l₁ (h + 2) (by positivity) lig sdiff_subset (by
        have h3 : (#(C \ (C \ T)) : ℝ) ≤ #T := by
          exact_mod_cast card_le_card fun x hx => by
            simp only [mem_sdiff, not_and, not_not] at hx
            exact hx.2 hx.1
        linarith) fun v => by
        have h3 : (#{x ∈ C | G.Adj v x ∧ ¬ R' v x} : ℝ) ≤ #{u | G.Adj v u ∧ ¬ R' v u} := by
          exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
        have := r4 v
        linarith
    obtain ⟨u1, u2, u3, u4, -⟩ := f2 (.inl i)
    obtain ⟨v1, v2, v3, v4, -⟩ := f2 (.inr i)
    have uv : f (.inl i) ≠ f (.inr i) := fun h3 => by cases f1 h3
    obtain ⟨wB, -, b2, b3, b4, b5⟩ := camino R' r1 (C ∪ D) (C \ T) #C (l₁ / 4) (h + 2) lig'
      {f (.inl i), y} (by
        have h3 : (#({f (.inl i), y} : Finset V) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
        push_cast
        linarith) (f (.inr i)) y' (mem_union_left _ v1) (mem_union_left _ hy') v4
    have mB : ∀ x, x ∈ f (.inr i) :: wB ++ [y'] ↔ x = f (.inr i) ∨ x ∈ wB ∨ x = y' := by simp
    have bT : ∀ x ∈ wB, x ∈ C ∧ x ∉ T ∧ x ≠ f (.inl i) ∧ x ≠ y := fun x hx => by
      have h3 := b4 x hx
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at h3
      tauto
    obtain ⟨wA, a1, a2, a3, a4⟩ := htr V R' (C ∪ D) (C \ T) D (f (.inr i) :: wB ++ [y']).toFinset
      #C g2 r1 (sdiff_subset.trans subset_union_left) subset_union_right lig' (fun d hd => by
        have h3 : (#{u ∈ C ∪ D | u ≠ d ∧ ¬ R' d u} : ℝ) ≤ #{u | ¬ G.Adj d u} +
            #{u | G.Adj d u ∧ ¬ R' d u} := une_dos fun u hu => by
          simp only [mem_union, mem_filter, mem_univ, true_and] at hu ⊢; tauto
        have := fD d hd
        have := r4 d
        linarith) (by
        have h3 : #(f (.inr i) :: wB ++ [y']).toFinset ≤ h + 4 := by
          refine (List.toFinset_card_le _).trans ?_
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have h4 : (#(f (.inr i) :: wB ++ [y']).toFinset : ℝ) ≤ h + 4 := by exact_mod_cast h3
        linarith) (f (.inl i)) (mem_union_left _ u1) y (mem_union_left _ hy) u3
      (by
        rw [List.mem_toFinset, mB]
        rintro (h3 | h3 | h3)
        · exact uv h3
        · exact (bT _ h3).2.2.1 rfl
        · exact u4 h3)
      (by
        rw [List.mem_toFinset, mB]
        rintro (h3 | h3 | h3)
        · exact v3 h3.symm
        · exact (bT _ h3).2.2.2 rfl
        · exact hyy h3)
    have mA : ∀ x, x ∈ f (.inl i) :: wA ++ [y] ↔ x = f (.inl i) ∨ x ∈ wA ∨ x = y := by simp
    have nd : ((f (.inl i) :: wA ++ [y]) ++ (f (.inr i) :: wB ++ [y'])).Nodup := by
      refine List.nodup_append.2 ⟨a1, b3, fun x hx z hz hxz => ?_⟩
      subst hxz
      rcases (mA x).1 hx with h3 | h3 | h3
      · rcases (mB x).1 hz with h4 | h4 | h4
        · exact uv (h3.symm.trans h4)
        · exact (bT x h4).2.2.1 h3
        · exact u4 (h3.symm.trans h4)
      · exact (a3 x h3).1 (List.mem_toFinset.2 hz)
      · rcases (mB x).1 hz with h4 | h4 | h4
        · exact v3 (h4.symm.trans h3)
        · exact (bT x h4).2.2.2 h3
        · exact hyy (h3.symm.trans h4)
    obtain ⟨k1, k2⟩ := dos_listas R' r1 nd a2 b5
    refine ⟨(f (.inl i) :: wA ++ [y], f (.inr i) :: wB ++ [y']), ⟨nd, fun x hx => ?_, ?_, ?_, rfl,
      rfl, by rw [List.getLast?_append]; rfl, by rw [List.getLast?_append]; rfl, fun x hx => ?_⟩,
      k1, k2⟩
    · rcases List.mem_append.1 hx with h3 | h3
      · rcases (mA x).1 h3 with h4 | h4 | h4
        · exact h4 ▸ ⟨u2, .inl u1⟩
        · rcases (a3 x h4).2 with h5 | h5
          · exact ⟨(mem_sdiff.1 h5).2, .inl (mem_sdiff.1 h5).1⟩
          · exact ⟨((hD x).1 h5).1, .inr ((hD x).1 h5).2⟩
        · exact h4 ▸ ⟨yT, .inl hy⟩
      · rcases (mB x).1 h3 with h4 | h4 | h4
        · exact h4 ▸ ⟨v2, .inl v1⟩
        · exact ⟨(bT x h4).2.1, .inl (bT x h4).1⟩
        · exact h4 ▸ ⟨yT', .inl hy'⟩
    · simp
    · simp
    · by_cases h3 : x ∈ (f (.inr i) :: wB ++ [y']).toFinset
      · exact List.mem_append.2 (.inr (List.mem_toFinset.1 h3))
      · exact List.mem_append.2 (.inl (a4 x hx h3))
  refine ⟨fun i => (L i).1, fun i => (L i).2, fun i => ?_, fun v => ?_, L3, fun v v1 v2 i => ?_⟩
  · obtain ⟨c1, c2, c3, c4, -, -, c5, c6, -⟩ := L1 i
    exact ⟨c1, c2, c3, c4, c5, c6⟩
  · have h3 : ∑ i, ((if (L i).1.head? = some v then 1 else 0) +
        if (L i).2.head? = some v then 1 else 0) = ∑ j, if f j = v then 1 else 0 := by
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨-, -, -, -, c3, c4, -, -, -⟩ := L1 i
      rw [c3, c4]
      simp only [Option.some.injEq]
    rw [h3]
    by_cases h4 : ∃ j, f j = v
    · obtain ⟨j, rfl⟩ := h4
      refine le_trans (le_of_eq ?_) (f2 j).2.2.2.2
      simp only [f1.eq_iff, sum_ite_eq', mem_univ, ite_true]
    · push Not at h4
      rw [sum_eq_zero fun j _ => ite_eq_right (h4 j)]
      exact Nat.zero_le _
  · exact (L1 i).2.2.2.2.2.2.2.2 v ((hD v).2 ⟨v1, v2⟩)

end Dos

end

section

namespace Dos

theorem potencia (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    (m : ℝ) ^ (4 / 5 : ℝ) ≤ c * m := by
  obtain ⟨m₀, hm⟩ := exists_nat_ge ((1 / c) ^ 5)
  refine ⟨max m₀ 1, le_max_right _ _, fun m h => ?_⟩
  have h1 : (m₀ : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans h
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans h
  have m0 : (0 : ℝ) ≤ m := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (m : ℝ) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have x5 : x ^ 5 = m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul m0]; norm_num
  have x4 : (m : ℝ) ^ (4 / 5 : ℝ) = x ^ 4 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul m0]; norm_num
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have h3 : 1 / c ≤ x := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) x0 ?_
    rw [x5]; linarith
  have h4 : 1 ≤ c * x := by
    rw [div_le_iff₀ hc] at h3; linarith
  rw [x4, ← x5]
  calc x ^ 4 = 1 * x ^ 4 := (one_mul _).symm
    _ ≤ c * x * x ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = c * x ^ 5 := by ring

theorem fija (r c : ℕ) (s : Finset (Fin r)) (b : Fin r → Fin c) :
    #{a : Fin r → Fin c | ∀ k ∈ s, a k = b k} * c ^ #s = c ^ r := by
  have h1 : ({a : Fin r → Fin c | ∀ k ∈ s, a k = b k} : Finset (Fin r → Fin c)) =
      Fintype.piFinset fun k => if k ∈ s then {b k} else univ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    by_cases h : k ∈ s <;> simp [h]
  have h2 : ∏ k, #(if k ∈ s then ({b k} : Finset (Fin c)) else univ) = c ^ #sᶜ := by
    rw [← prod_mul_prod_compl s]
    have h3 : ∏ k ∈ s, #(if k ∈ s then ({b k} : Finset (Fin c)) else univ) = 1 :=
      prod_eq_one fun k hk => by rw [ite_eq_left hk, card_singleton]
    have h4 : ∏ k ∈ sᶜ, #(if k ∈ s then ({b k} : Finset (Fin c)) else univ) = ∏ _k ∈ sᶜ, c :=
      prod_congr rfl fun k hk => by
        rw [ite_eq_right (mem_compl.1 hk), card_univ, Fintype.card_fin]
    rw [h3, h4, prod_const, one_mul]
  rw [h1, Fintype.card_piFinset, h2, ← pow_add, add_comm, card_add_card_compl, Fintype.card_fin]

theorem toma (μ γ ω : ℝ) (h0 : 0 < μ) (h1 : 0 < γ) (h2 : 0 < ω) (h3 : 40 * γ ≤ μ) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C D : Finset V),
      m₀ ≤ #C → Fintype.card V ≤ 2 * #C → D ⊆ C → μ * #C ≤ (#D : ℝ) →
      ∃ T ⊆ D, γ / 2 * #C ≤ (#T : ℝ) ∧ (#T : ℝ) ≤ 2 * γ * #C ∧
        (∀ v, #D ≤ 2 * #{d ∈ D | G.Adj v d} → γ / 4 * #C ≤ (#{t ∈ T | G.Adj v t} : ℝ)) ∧
        ∀ v, (#{t ∈ T | G.Adj v t} : ℝ) ≤ 1 / 4 * #{u ∈ C | G.Adj v u} + ω / 4 * #C := by
  obtain ⟨m₁, ha⟩ := azar 2
  obtain ⟨m₂, m1, hc⟩ := potencia (min (γ / 4) (ω / 4)) (by positivity)
  refine ⟨max m₁ (max m₂ 3), fun V _ G C D hm hV hDC hD => ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨g1, g2, g3⟩ := hm
  obtain ⟨m, hm⟩ : ∃ m, m = #C := ⟨_, rfl⟩
  rw [← hm] at g1 g2 g3 hV hD ⊢
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have D0 : (0 : ℝ) < #D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨q, hq⟩ : ∃ q, q = γ * m / #D := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qD : q * #D = γ * m := by rw [hq]; field_simp
  have q1 : q ≤ 1 / 40 := by
    rw [hq, div_le_iff₀ D0]
    have := mul_le_mul_of_nonneg_right h3 m0.le
    linarith
  obtain ⟨w, -, hw⟩ := ha m g1 V Bool (Option V) (fun b => if b then q else 1 - q)
    (fun j => {d ∈ D | ∀ v, j = some v → G.Adj v d}) (fun _ => {true})
    (fun b => by cases b <;> simp <;> linarith) (by simp) hV
    (by rw [Fintype.card_option]; nlinarith)
  simp only [mem_singleton, sum_singleton, ite_true] at hw
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = ({d ∈ D | w d = true} : Finset V) := ⟨_, rfl⟩
  have e0 : #{v ∈ ({d ∈ D | ∀ v, (none : Option V) = some v → G.Adj v d} : Finset V) | w v = true} =
      #T ∧ #({d ∈ D | ∀ v, (none : Option V) = some v → G.Adj v d} : Finset V) = #D := by
    simp [hT]
  have e1 : ∀ v, #{u ∈ ({d ∈ D | ∀ v', some v = some v' → G.Adj v' d} : Finset V) | w u = true} =
      #{t ∈ T | G.Adj v t} ∧
      #({d ∈ D | ∀ v', some v = some v' → G.Adj v' d} : Finset V) = #{d ∈ D | G.Adj v d} :=
    fun v => by
      constructor
      · congr 1; ext u
        simp only [hT, mem_filter, Option.some.injEq, forall_eq']
        tauto
      · simp
  have hcm := hc m g2
  have c1 : (m : ℝ) ^ (4 / 5 : ℝ) ≤ γ / 4 * m :=
    hcm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m0.le)
  have c2 : (m : ℝ) ^ (4 / 5 : ℝ) ≤ ω / 4 * m :=
    hcm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m0.le)
  have k0 := hw none
  rw [e0.1, e0.2, mul_comm (#D : ℝ), qD, abs_le] at k0
  have γm : 0 < γ * m := by positivity
  refine ⟨T, hT ▸ filter_subset _ _, by linarith, by linarith, fun v hv => ?_, fun v => ?_⟩
  · have k1 := hw (some v)
    rw [(e1 v).1, (e1 v).2, abs_le] at k1
    have k2 : (#D : ℝ) ≤ 2 * #{d ∈ D | G.Adj v d} := by exact_mod_cast hv
    have k3 := mul_le_mul_of_nonneg_left k2 q0.le
    rw [qD] at k3
    linarith [k1.1]
  · have k1 := hw (some v)
    rw [(e1 v).1, (e1 v).2, abs_le] at k1
    have k2 : (#{d ∈ D | G.Adj v d} : ℝ) ≤ #{u ∈ C | G.Adj v u} := by
      exact_mod_cast card_le_card (filter_subset_filter _ hDC)
    have k3 : (#{d ∈ D | G.Adj v d} : ℝ) * q ≤ #{u ∈ C | G.Adj v u} * (1 / 40) :=
      mul_le_mul k2 q1 q0.le (Nat.cast_nonneg _)
    have k4 : (0 : ℝ) ≤ #{u ∈ C | G.Adj v u} := Nat.cast_nonneg _
    linarith [k1.2]

theorem reparto (r c : ℕ) (γ : ℝ) (h0 : 1 ≤ r) (h1 : 100 * r ≤ c) (h2 : 0 < γ) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (K : SimpleGraph V) (T : Finset V) (m : ℕ), m₀ ≤ m →
      Fintype.card V ≤ 2 * m → γ * m ≤ (#T : ℝ) → #T ≤ m →
      ∃ Z : Fin (r * c) → Finset V, (∀ q, Z q ⊆ T) ∧ (∀ t ∈ T, #{q | t ∈ Z q} = r) ∧
        (∀ q, 9 / 10 * (#T / c : ℝ) ≤ (#(Z q) : ℝ) ∧ (#(Z q) : ℝ) ≤ 11 / 10 * (#T / c : ℝ)) ∧
        (∀ v q, |(#{t ∈ Z q | K.Adj v t} : ℝ) - r / (r * c : ℕ) * #{t ∈ T | K.Adj v t}| ≤
          (m : ℝ) ^ (9 / 10 : ℝ)) ∧
        ∀ t ∈ T, ∀ q, (#{z ∈ Z q | ∃ q', q' ≠ q ∧ t ∈ Z q' ∧ z ∈ Z q'} : ℝ) ≤
          1 / 50 * (#T / c : ℝ) := by
  have c0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hcr : (100 * r : ℝ) ≤ c := by exact_mod_cast h1
  obtain ⟨m₁, ha⟩ := azar 2
  obtain ⟨m₂, m1, hc⟩ := potencia (γ / (100 * c)) (by positivity)
  refine ⟨max m₁ (max m₂ ((3 + c ^ r) * (r * c))), fun V _ K T m hm hV hT1 hT2 => ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨g1, g2, g3⟩ := hm
  have mm : (1 : ℝ) ≤ m := by exact_mod_cast m1.trans g2
  have hcm := hc m g2
  have hx : (m : ℝ) ^ (4 / 5 : ℝ) ≤ 1 / 100 * (#T / c : ℝ) := by
    refine hcm.trans ?_
    have : γ / (100 * c) * m = 1 / 100 * (γ * m / c) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT1 c0.le) (by norm_num)
  have hx' : (m : ℝ) ^ (4 / 5 : ℝ) ≤ (m : ℝ) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le mm (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → Fin c) → Fin r × Fin c → (Fin r → Fin c) → Prop,
      ∀ b x a, B b x a ↔ a x.1 = x.2 ∧ ∃ j, j ≠ x.1 ∧ a j = b j := ⟨_, fun _ _ _ => Iff.rfl⟩
  have cr0 : (0 : ℝ) < (c : ℝ) ^ r := by positivity
  have s1 : ∀ x : Fin r × Fin c, ∑ a : Fin r → Fin c with a x.1 = x.2, (1 / (c : ℝ) ^ r) = 1 / c :=
    fun x => by
      have := fija r c {x.1} (fun _ => x.2)
      simp only [mem_singleton, forall_eq, card_singleton, pow_one] at this
      have h3 : (#{a : Fin r → Fin c | a x.1 = x.2} : ℝ) * c = c ^ r := by exact_mod_cast this
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_eq_div_iff cr0.ne' c0.ne', one_mul]
      exact h3
  have s2 : ∀ b x, ∑ a : Fin r → Fin c with B b x a, (1 / (c : ℝ) ^ r) ≤ 1 / 100 * (1 / c) :=
    fun b x => by
      have d1 : ({a : Fin r → Fin c | B b x a} : Finset (Fin r → Fin c)) ⊆
          (univ.erase x.1).biUnion fun j => {a : Fin r → Fin c | a x.1 = x.2 ∧ a j = b j} :=
        fun a ha => by
          simp only [mem_filter, mem_univ, true_and, hB, mem_biUnion, mem_erase] at ha ⊢
          obtain ⟨h3, j, h4, h5⟩ := ha
          exact ⟨j, ⟨h4, trivial⟩, h3, h5⟩
      have d2 : ∀ j ∈ univ.erase x.1,
          #{a : Fin r → Fin c | a x.1 = x.2 ∧ a j = b j} * c ^ 2 = c ^ r := fun j hj => by
        have h3 := (mem_erase.1 hj).1
        have := fija r c {x.1, j} (fun k => if k = x.1 then x.2 else b k)
        rw [card_pair (Ne.symm h3)] at this
        simpa [h3] using this
      have d3 : #{a : Fin r → Fin c | B b x a} * c ^ 2 ≤ r * c ^ r := by
        calc _ ≤ (∑ j ∈ univ.erase x.1, #{a : Fin r → Fin c | a x.1 = x.2 ∧ a j = b j}) * c ^ 2 :=
              Nat.mul_le_mul_right _ ((card_le_card d1).trans card_biUnion_le)
          _ = ∑ j ∈ univ.erase x.1, c ^ r := by rw [sum_mul]; exact sum_congr rfl d2
          _ ≤ r * c ^ r := by
              rw [sum_const, smul_eq_mul]
              refine Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin r))
      have d4 : (#{a : Fin r → Fin c | B b x a} : ℝ) * c ^ 2 ≤ r * c ^ r := by exact_mod_cast d3
      rw [sum_const, nsmul_eq_mul, mul_one_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ cr0 c0]
      have d5 : (#{a : Fin r → Fin c | B b x a} : ℝ) * c * c ≤ 1 / 100 * (c : ℝ) ^ r * c := by
        have := mul_le_mul_of_nonneg_right hcr cr0.le
        calc _ = (#{a : Fin r → Fin c | B b x a} : ℝ) * c ^ 2 := by ring
          _ ≤ r * c ^ r := d4
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right d5 c0
  obtain ⟨w, -, hw⟩ := ha m g1 V (Fin r → Fin c)
    ((Option V ⊕ (Fin r → Fin c)) × (Fin r × Fin c)) (fun _ => 1 / (c : ℝ) ^ r)
    (fun j => Sum.elim (fun o => {t ∈ T | ∀ v, o = some v → K.Adj v t}) (fun _ => T) j.1)
    (fun j => Sum.elim (fun _ => ({a | a j.2.1 = j.2.2} : Finset (Fin r → Fin c)))
      (fun b => ({a | B b j.2 a} : Finset (Fin r → Fin c))) j.1)
    (fun _ => by positivity) (by simp [cr0.ne']) hV (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
        Fintype.card_fun]
      have h3 : Fintype.card V + 1 + c ^ r ≤ (3 + c ^ r) * m := by
        have : 1 ≤ m := m1.trans g2
        nlinarith [Nat.zero_le (c ^ r)]
      calc _ ≤ (3 + c ^ r) * m * (r * c) := Nat.mul_le_mul_right _ h3
        _ = (3 + c ^ r) * (r * c) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right _ g3
        _ = m ^ 2 := by ring)
  let e : Fin r × Fin c ≃ Fin (r * c) := finProdFinEquiv
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin (r * c) → Finset V, ∀ q t, t ∈ Z q ↔
      t ∈ T ∧ w t (e.symm q).1 = (e.symm q).2 :=
    ⟨fun q => {t ∈ T | w t (e.symm q).1 = (e.symm q).2}, fun q t => by rw [mem_filter]⟩
  have k1 : ∀ q, |(#(Z q) : ℝ) - #T * (1 / c)| ≤ (m : ℝ) ^ (4 / 5 : ℝ) := fun q => by
    have h3 := hw (.inl none, e.symm q)
    simp only [Sum.elim_inl, s1] at h3
    have h4 : ({t ∈ ({t ∈ T | ∀ v, (none : Option V) = some v → K.Adj v t} : Finset V) |
        w t ∈ ({a | a (e.symm q).1 = (e.symm q).2} : Finset (Fin r → Fin c))} : Finset V) = Z q := by
      ext t; simp [hZ]
    have h5 : ({t ∈ T | ∀ v, (none : Option V) = some v → K.Adj v t} : Finset V) = T := by simp
    rw [h4, h5] at h3
    exact h3
  have k2 : ∀ v q, |(#{t ∈ Z q | K.Adj v t} : ℝ) - #{t ∈ T | K.Adj v t} * (1 / c)| ≤
      (m : ℝ) ^ (4 / 5 : ℝ) := fun v q => by
    have h3 := hw (.inl (some v), e.symm q)
    simp only [Sum.elim_inl, s1] at h3
    have h4 : ({t ∈ ({t ∈ T | ∀ v', some v = some v' → K.Adj v' t} : Finset V) |
        w t ∈ ({a | a (e.symm q).1 = (e.symm q).2} : Finset (Fin r → Fin c))} : Finset V) =
          {t ∈ Z q | K.Adj v t} := by
      ext t
      simp only [mem_filter, hZ, Option.some.injEq, forall_eq', mem_univ, true_and]
      tauto
    have h5 : ({t ∈ T | ∀ v', some v = some v' → K.Adj v' t} : Finset V) = {t ∈ T | K.Adj v t} := by
      simp
    rw [h4, h5] at h3
    exact h3
  have T0 : (0 : ℝ) ≤ #T / c := by positivity
  refine ⟨Z, fun q t ht => ((hZ q t).1 ht).1, fun t ht => ?_, fun q => ?_, fun v q => ?_,
    fun t ht q => ?_⟩
  · have h3 : ({q | t ∈ Z q} : Finset (Fin (r * c))) =
        (univ : Finset (Fin r)).image fun i => e (i, w t i) := by
      ext q
      simp only [mem_filter, mem_univ, true_and, hZ, ht, mem_image]
      constructor
      · intro h
        exact ⟨(e.symm q).1, by rw [h]; exact e.apply_symm_apply q⟩
      · rintro ⟨i, rfl⟩
        rw [e.symm_apply_apply]
    rw [h3, card_image_of_injective _ fun i j h => (Prod.ext_iff.1 (e.injective h)).1, card_univ,
      Fintype.card_fin]
  · have := abs_le.1 (k1 q)
    have h4 : (#T : ℝ) * (1 / c) = #T / c := by ring
    rw [h4] at this
    constructor <;> linarith [this.1, this.2]
  · have h3 : (r : ℝ) / (r * c : ℕ) * #{t ∈ T | K.Adj v t} = #{t ∈ T | K.Adj v t} * (1 / c) := by
      push_cast; field_simp
    rw [h3]
    exact (k2 v q).trans hx'
  · have h3 := hw (.inr (w t), e.symm q)
    simp only [Sum.elim_inr] at h3
    have h4 : #{z ∈ Z q | ∃ q', q' ≠ q ∧ t ∈ Z q' ∧ z ∈ Z q'} ≤ #{z ∈ T |
        w z ∈ ({a | B (w t) (e.symm q) a} : Finset (Fin r → Fin c))} := by
      refine card_le_card fun z hz => ?_
      rw [mem_filter, hZ] at hz
      obtain ⟨⟨z1, z2⟩, q', z3, z4, z5⟩ := hz
      rw [hZ] at z4 z5
      simp only [mem_filter, mem_univ, true_and, hB]
      refine ⟨z1, z2, (e.symm q').1, fun h => z3 ?_, z5.2.trans z4.2.symm⟩
      have h5 : e.symm q' = e.symm q := Prod.ext h (by
        rw [← z5.2, h]; exact z2)
      exact e.symm.injective h5
    have h5 : (#{z ∈ Z q | ∃ q', q' ≠ q ∧ t ∈ Z q' ∧ z ∈ Z q'} : ℝ) ≤ #{z ∈ T |
        w z ∈ ({a | B (w t) (e.symm q) a} : Finset (Fin r → Fin c))} := by exact_mod_cast h4
    have h6 := mul_le_mul_of_nonneg_left (s2 (w t) (e.symm q)) (Nat.cast_nonneg (α := ℝ) #T)
    have h7 : (#T : ℝ) * (1 / 100 * (1 / c)) = 1 / 100 * (#T / c) := by ring
    have h8 := (abs_le.1 h3).2
    linarith

theorem medida (γ κ θ ρ ω β₂ β₃ : ℝ) (r c : ℕ) (h0 : 0 < γ) (h1 : γ ≤ 1 / 1000) (h2 : 0 < κ)
    (h3 : 12 * κ ≤ θ) (h4 : 10 ^ 8 * θ * c ^ 2 ≤ γ) (h5 : 1 ≤ r) (h6 : 500 ≤ γ * r)
    (h7 : c = 100 * r) (h8 : 0 < ω) (h9 : ω ≤ 1) (h10 : 0 < ρ) (h11 : 5 * γ + 8 * κ ≤ β₂)
    (h12 : 8 * κ ≤ ρ * β₂) (h13 : 8 * β₃ = γ) :
    ∃ m₀ : ℕ, ∀ m n N P : ℕ, m₀ ≤ m → (n : ℝ) ≤ (1 + κ / 8) * m →
      (n : ℝ) ≤ (1 + ρ * (ω / 4)) * m → (1 / 2 - κ / 8) * m ≤ (P : ℝ) → P ≤ m →
      γ / 2 * m ≤ (N : ℝ) → (N : ℝ) ≤ 2 * γ * m → ∃ p, Medida γ κ θ ρ ω β₂ β₃ r c m n N p P := by
  have c1 : (100 : ℝ) ≤ c := by exact_mod_cast (by omega : 100 ≤ c)
  have c0 : (0 : ℝ) < c := by linarith
  have rc : (0 : ℝ) < (r * c : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hθ : 0 < θ := by linarith
  have θγ : 10 ^ 8 * θ ≤ γ := le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by linarith))) h4
  have cγ : 50000 ≤ γ * c := by rw [h7]; push_cast; linarith
  obtain ⟨m₁, m1, hm₁⟩ := potencia (1 / (10 * (r * c : ℕ))) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (1000 / κ)
  refine ⟨max m₁ m₂, fun m n N P hm a1 a2 a3 a4 a5 a6 => ?_⟩
  obtain ⟨g1, g2⟩ := max_le_iff.1 hm
  have mm : (1 : ℝ) ≤ m := by exact_mod_cast m1.trans g1
  have m0 : (0 : ℝ) < m := by linarith
  have b1 : 1000 ≤ κ * m := by
    have : (m₂ : ℝ) ≤ m := by exact_mod_cast g2
    have := hm₂.trans this
    rw [div_le_iff₀ h2] at this
    linarith
  have b2 : 10 * (m : ℝ) ^ (1 / 10 : ℝ) * (r * c : ℕ) ≤ m := by
    have d1 : (m : ℝ) ^ (1 / 10 : ℝ) ≤ (m : ℝ) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le mm (by norm_num)
    have d2 := d1.trans (hm₁ m g1)
    have d3 : 1 / (10 * ((r * c : ℕ) : ℝ)) * m = m / (10 * (r * c : ℕ)) := by ring
    rw [d3, le_div_iff₀ (by positivity)] at d2
    linarith
  have PP : (P : ℝ) ≤ m := by exact_mod_cast a4
  have P0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have θm : θ * m ≤ γ / 10 ^ 8 * m := mul_le_mul_of_nonneg_right (by linarith) m0.le
  have κm : κ * m ≤ θ / 12 * m := mul_le_mul_of_nonneg_right (by linarith) m0.le
  have γm : γ * m ≤ 1 / 1000 * m := mul_le_mul_of_nonneg_right h1 m0.le
  have γm0 : 0 < γ * m := by positivity
  have Pc : 2 * (P : ℝ) / c ≤ γ / 25000 * m := by
    rw [div_le_iff₀ c0]
    have := mul_le_mul_of_nonneg_right cγ m0.le
    calc 2 * (P : ℝ) ≤ 2 * m := by linarith
      _ ≤ γ / 25000 * m * c := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * (1 - 1 / c) := ⟨_, rfl⟩
  have ic : 1 / (c : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) c1
  have ic0 : 0 < 1 / (c : ℝ) := by positivity
  have s0 : 0 < s := by rw [hs]; linarith
  have s2 : s ≤ 2 := by rw [hs]; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = ⌊((N : ℝ) - 5 * θ * m - 2 * P / c) / s⌋₊ := ⟨_, rfl⟩
  have e1 : (p : ℝ) * s ≤ (N : ℝ) - 5 * θ * m - 2 * P / c := by
    rw [hp, ← le_div_iff₀ s0]
    refine Nat.floor_le (div_nonneg ?_ s0.le)
    linarith
  have e2 : (N : ℝ) - 5 * θ * m - 2 * P / c < (p + 1) * s := by
    rw [hp, ← div_lt_iff₀ s0]
    exact Nat.lt_floor_add_one _
  have e3 : 2 * (p : ℝ) + 2 * ((P : ℝ) - p) / c = p * s + 2 * P / c := by rw [hs]; ring
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  refine ⟨p, h0, h1, h2, h3, hθ, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, b1, b2, a1, a2, a3,
    a4, a5, a6, by rw [e3]; linarith, by rw [e3]; linarith, ?_⟩
  have e4 : (p : ℝ) ≤ P := by
    have : (p : ℝ) * 1 ≤ p * s := mul_le_mul_of_nonneg_left (by rw [hs]; linarith) p0
    have : 0 ≤ 2 * (P : ℝ) / c := by positivity
    have : 0 < θ * m := by positivity
    linarith
  exact_mod_cast e4

end Dos

end

section

namespace Dos

section Orden
variable {S : Type*} [Fintype S]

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

end Orden

section Junta
variable {V : Type} [Fintype V]

theorem junta (a : V → ℕ) (G : SimpleGraph V) (T : Finset V) (Q m : ℕ) (y y' : V) (hy : y ∉ T)
    (hy' : y' ∉ T) (A B W : Fin Q → List V)
    (hAB : ∀ i, (A i ++ B i).Nodup ∧ (∀ v ∈ A i ++ B i, v ∉ T) ∧ 2 ≤ (A i).length ∧
      2 ≤ (B i).length ∧ (A i).getLast? = some y ∧ (B i).getLast? = some y') (U U' : Finset V)
    (hT : T.Nonempty) (hW : ∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i ↔ v ∈ T)
    (hW1 : ∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0)
    (hW2 : ∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0)
    {ι : Type} [Fintype ι] (L : ι → List V) (hL : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length)
    (hm : Q + Fintype.card ι = m)
    (hpun : ∀ v, ∑ i, ((if (A i).head? = some v then 1 else 0) +
      if (B i).head? = some v then 1 else 0) + ∑ i, en (some v) (L i) = a v)
    (hsum : ∀ u v, ∑ i, (ed s(u, v) (A i) + ed s(u, v) (B i)) +
      ((if u = y ∧ v ∈ U then 1 else 0) + (if v = y ∧ u ∈ U then 1 else 0) +
        (if u = y' ∧ v ∈ U' then 1 else 0) + if v = y' ∧ u ∈ U' then 1 else 0) +
      (∑ i, ed s(u, v) (W i) + ∑ i, ed s(u, v) (L i)) = if G.Adj u v then 1 else 0) :
    ∃ L' : Fin m → List V, Trozos G a L' := by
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
  refine ⟨fun i => Sum.elim (fun i => A i ++ (W i ++ (B i).reverse)) L (e i),
    fun i => ?_, fun v => ?_, fun u v => ?_⟩
  · dsimp only
    rcases e i with i | i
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
  · rw [e.sum_comp fun j => en (some v) (Sum.elim (fun i => A i ++ (W i ++ (B i).reverse)) L j),
      Fintype.sum_sum_type, ← hpun v]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨-, -, b3, b4, -, -⟩ := hAB i
    have hA : A i ≠ [] := fun h => by simp [h] at b3
    have hB : B i ≠ [] := fun h => by simp [h] at b4
    have h1 : (A i ++ (W i ++ (B i).reverse)).head? = (A i).head? := by
      rw [List.head?_append, List.head?_eq_some_head hA]; rfl
    have h2 : (A i ++ (W i ++ (B i).reverse)).getLast? = (B i).head? := by
      rw [List.getLast?_append, List.getLast?_append, List.getLast?_reverse,
        List.head?_eq_some_head hB]; rfl
    rw [en, h1, h2]
  · rw [e.sum_comp fun j => ed s(u, v) (Sum.elim (fun i => A i ++ (W i ++ (B i).reverse)) L j),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hed]
    rw [← hsum u v]
    simp only [sum_add_distrib]
    rw [hs v (u = y) _ U (hW1 v), hs u (v = y) _ U (hW1 u), hs v (u = y') _ U' (hW2 v),
      hs u (v = y') _ U' (hW2 u)]
    ring

end Junta

theorem vueltas (hKO : KuhnOsthusOriented) : ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V]
    (T U U' : Finset V) (R : SimpleGraph V) (p : ℕ), N₀ ≤ #T → 9 * #T ≤ 20 * p →
    (∀ u v, R.Adj u v → u ∈ T ∧ v ∈ T) → U ⊆ T → U' ⊆ T → Disjoint U U' → #U = p → #U' = p →
    (∀ t ∈ T, R.degree t + (if t ∈ U ∨ t ∈ U' then 1 else 0) = 2 * p) →
    ∃ W : Fin p → List V, (∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i ↔ v ∈ T) ∧
      (∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0) ∧
      (∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0) ∧
      ∀ u v, ∑ i, ed s(u, v) (W i) = if R.Adj u v then 1 else 0 := by
  obtain ⟨n₀, hn⟩ := hKO (1 / 20) (by norm_num)
  refine ⟨max n₀ 100, fun V _ T U U' R p hT hp hR hU hU' hUU cU cU' hd => ?_⟩
  obtain ⟨t1, t2⟩ := max_le_iff.1 hT
  have hv : Function.Injective (Subtype.val : T → V) := Subtype.val_injective
  have sub : ∀ X ⊆ T, #({t | t.1 ∈ X} : Finset T) = #X := fun X hX => by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext u
    simpa using fun h => hX h
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph T, R.comap Subtype.val = K := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset T, X = ({t | t.1 ∈ U} : Finset T) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X' : Finset T, X' = ({t | t.1 ∈ U'} : Finset T) := ⟨_, rfl⟩
  have mX : ∀ t : T, t ∈ X ↔ t.1 ∈ U := fun t => by simp [hX]
  have mX' : ∀ t : T, t ∈ X' ↔ t.1 ∈ U' := fun t => by simp [hX']
  have cX : #X = p := by rw [hX, sub U hU, cU]
  have cX' : #X' = p := by rw [hX', sub U' hU', cU']
  have dX : Disjoint X X' := by
    rw [Finset.disjoint_left]; intro t
    rw [mX, mX']; exact fun h => Finset.disjoint_left.1 hUU h
  have dK : ∀ t : T, K.degree t + (if t ∈ X ∨ t ∈ X' then 1 else 0) = 2 * p := fun t => by
    rw [sub_deg T R K hK, deg_in T R hR, ← hd t t.2]
    simp only [mX, mX']
  have nT : Fintype.card T = #T := Fintype.card_coe T
  obtain ⟨O, -, o2, o3, o4⟩ := orden K (fun _ _ => False) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) p X X' (cX.trans cX'.symm) dX (fun t => by convert dK t) 1 (fun t => by simp; omega)
    (fun t => by simp) (fun Y hY => by
      rw [one_mul, ← nsmul_one, ← sum_const]
      refine sum_le_sum fun t ht => ?_
      have h1 : K.degree t ≤ #{u ∈ Yᶜ | K.Adj t u} + #Y := by
        rw [← card_neighborFinset_eq_degree]
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        rw [mem_neighborFinset] at hu
        rw [mem_union, mem_filter, mem_compl]
        by_cases h : u ∈ Y
        · exact .inr h
        · exact .inl ⟨h, hu⟩
      have h2 := dK t
      have h3 : 1 ≤ #{u ∈ Yᶜ | K.Adj t u} := by
        rw [nT] at hY
        split_ifs at h2 <;> omega
      refine (Nat.one_le_cast.2 h3).trans (Nat.cast_le.2 (card_le_card fun u hu => ?_))
      simp only [mem_filter, mem_compl, not_false_eq_true, and_true] at hu ⊢
      exact hu)
  obtain ⟨σ, s1, s2, s3⟩ := hn (Option T) (mas O X X') p
    (by rw [Fintype.card_option, nT]; omega) (fun u v h1 h2 => by
      rcases u with _ | u <;> rcases v with _ | v
      · exact h1
      · exact Finset.disjoint_left.1 dX h1 h2
      · exact Finset.disjoint_left.1 dX h2 h1
      · exact (o3 u v (o2 u v h1)).1 h1 h2) (fun v => by
        obtain ⟨h1, h2⟩ := mas_reg O X X' p cX cX' o4 v
        exact ⟨by convert h1, by convert h2⟩) (by
      rw [Fintype.card_option, nT]
      have h1 : (9 * #T : ℝ) ≤ 20 * p := by exact_mod_cast hp
      have h2 : (100 : ℝ) ≤ #T := by exact_mod_cast t2
      push_cast
      linarith)
  obtain ⟨W, w1, w2, w3, w4⟩ := cicla K O X X' p o2 o3 σ
    (fun i => ⟨(s1 i).1, by convert (s1 i).2⟩) s2 s3
  have ends : ∀ (f : Fin p → Option T) (A : Finset V) (A' : Finset T), A ⊆ T →
      (∀ t : T, t ∈ A' ↔ t.1 ∈ A) →
      (∀ v, ∑ i, (if f i = some v then 1 else 0) = if v ∈ A' then 1 else 0) →
      ∀ v, ∑ i, (if (f i).map Subtype.val = some v then 1 else 0) = if v ∈ A then 1 else 0 := by
    intro f A A' hA mA h v
    by_cases hv' : v ∈ T
    · have h3 := h ⟨v, hv'⟩
      simp only [mA] at h3
      rw [← h3]
      refine sum_congr rfl fun i _ => ?_
      have : (f i).map Subtype.val = some v ↔ f i = some ⟨v, hv'⟩ := by
        rw [← (Option.map_injective hv).eq_iff]; rfl
      simp only [this]
    · rw [ite_eq_right fun h' => hv' (hA h')]
      refine sum_eq_zero fun i _ => ite_eq_right fun h' => ?_
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact hv' x.2
  have wT : ∀ i v, v ∈ (W i).map Subtype.val ↔ v ∈ T := fun i v => by
    rw [List.mem_map]
    exact ⟨fun ⟨x, _, h⟩ => h ▸ x.2, fun h => ⟨⟨v, h⟩, (w1 i).2 _, rfl⟩⟩
  refine ⟨fun i => (W i).map Subtype.val, fun i => ⟨(w1 i).1.map hv, wT i⟩, ?_, ?_, ?_⟩
  · simp only [List.head?_map]
    exact fun v => by convert ends _ U X hU mX (fun v => by convert w2 v) v
  · simp only [List.getLast?_map]
    exact fun v => by convert ends _ U' X' hU' mX' (fun v => by convert w3 v) v
  · intro u v
    by_cases huv : u ∈ T ∧ v ∈ T
    · have h3 := w4 ⟨u, huv.1⟩ ⟨v, huv.2⟩
      simp only [← hK, comap_adj] at h3
      rw [← h3]
      exact sum_congr rfl fun i _ => ed_map Subtype.val hv s(⟨u, huv.1⟩, ⟨v, huv.2⟩) (W i)
    · rw [ite_eq_right fun h' => huv (hR u v h')]
      refine sum_eq_zero fun i _ => ?_
      by_contra h'
      have := ed_ne_zero h'
      exact huv ⟨(wT i u).1 this.1, (wT i v).1 this.2⟩

theorem quita {V : Type} [Fintype V] (G : SimpleGraph V) (C T : Finset V) (a k : V → ℕ) (P p : ℕ)
    (y y' : V) (A B : Fin p → List V) (hg : Guias G C T a k p y y' A B)
    (hd : ∀ v, G.degree v + a v + 2 * k v = 2 * P) (hs : ∑ v, a v = 2 * P) (hyy : y ≠ y')
    (hy : y ∉ T) (hy' : y' ∉ T) (U U' : Finset V) (hUT : U ⊆ T) (hUT' : U' ⊆ T)
    (hUU : Disjoint U U') (cU : #U = p) (cU' : #U' = p) (hUG : ∀ t ∈ U, G.Adj y t)
    (hUG' : ∀ t ∈ U', G.Adj y' t) :
    ∃ (H : SimpleGraph V) (a' k' : V → ℕ), Resto G H C T a k a' k' P p y y' U U' A B := by
  obtain ⟨hAB, hhead, hedge, hcov⟩ := hg
  obtain ⟨S, hS⟩ : ∃ S : V → V → ℕ, ∀ u v, S u v =
      ∑ i, (ed s(u, v) (A i) + ed s(u, v) (B i)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd'⟩ : ∃ d : V → V → ℕ, ∀ u v, d u v = (if u = y ∧ v ∈ U then 1 else 0) +
      (if v = y ∧ u ∈ U then 1 else 0) + (if u = y' ∧ v ∈ U' then 1 else 0) +
      if v = y' ∧ u ∈ U' then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have Ssymm : ∀ u v, S u v = S v u := fun u v => by simp only [hS, Sym2.eq_swap (a := u)]
  have dsymm : ∀ u v, d u v = d v u := fun u v => by simp only [hd']; ring
  have ST : ∀ u v, S u v ≠ 0 → u ∉ T ∧ (u ∈ C ∨ k u < p) := fun u v h => by
    rw [hS] at h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    refine (hAB i).2.1 u (List.mem_append.2 ?_)
    by_cases h2 : ed s(u, v) (A i) = 0
    · exact .inr (ed_ne_zero (by omega : ed s(u, v) (B i) ≠ 0)).1
    · exact .inl (ed_ne_zero h2).1
  have dT : ∀ u v, d u v ≠ 0 → (u ∈ T ∧ (v = y ∨ v = y')) ∨ (v ∈ T ∧ (u = y ∨ u = y')) :=
    fun u v h => by
      by_contra! h2
      have a1 : ¬ (u = y ∧ v ∈ U) := fun h => (h2.2 (hUT h.2)).1 h.1
      have a2 : ¬ (v = y ∧ u ∈ U) := fun h => (h2.1 (hUT h.2)).1 h.1
      have a3 : ¬ (u = y' ∧ v ∈ U') := fun h => (h2.2 (hUT' h.2)).2 h.1
      have a4 : ¬ (v = y' ∧ u ∈ U') := fun h => (h2.1 (hUT' h.2)).2 h.1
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
    · exact (ST u v h).1 h3.1
    · exact (ST v u (Ssymm u v ▸ h)).1 h3.1
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, ∀ u v, H.Adj u v ↔
      G.Adj u v ∧ S u v + d u v = 0 ∧ ¬ (u ∈ T ∧ v ∈ T) :=
    ⟨⟨fun u v => G.Adj u v ∧ S u v + d u v = 0 ∧ ¬ (u ∈ T ∧ v ∈ T),
      ⟨fun u v h => ⟨h.1.symm, by rw [Ssymm, dsymm]; exact h.2.1, fun h' => h.2.2 h'.symm⟩⟩,
      ⟨fun v h => G.irrefl h.1⟩⟩, fun _ _ => Iff.rfl⟩
  have TT : ∀ u v, u ∈ T → v ∈ T → S u v = 0 ∧ d u v = 0 := fun u v hu hv => by
    constructor
    · by_contra h; exact (ST u v h).1 hu
    · by_contra h
      rcases dT u v h with ⟨-, h | h⟩ | ⟨-, h | h⟩
      · exact hy (h ▸ hv)
      · exact hy' (h ▸ hv)
      · exact hy (h ▸ hu)
      · exact hy' (h ▸ hu)
  have tres : ∀ u v, S u v + d u v + (if H.Adj u v then 1 else 0) +
      (if G.Adj u v ∧ u ∈ T ∧ v ∈ T then 1 else 0) = if G.Adj u v then 1 else 0 :=
    fun u v => by
      have e1 := Sle u v
      have e2 := dle u v
      have e3 := Sd u v
      by_cases h2 : G.Adj u v
      · rw [ite_eq_left h2] at e1 e2 ⊢
        by_cases h5 : u ∈ T ∧ v ∈ T
        · obtain ⟨h6, h7⟩ := TT u v h5.1 h5.2
          rw [ite_eq_right fun h => ((hH u v).1 h).2.2 h5, ite_eq_left (show G.Adj u v ∧ u ∈ T ∧ v ∈ T from ⟨h2, h5⟩), h6, h7]
        rw [ite_eq_right (fun h : G.Adj u v ∧ u ∈ T ∧ v ∈ T => h5 h.2)]
        by_cases h3 : S u v + d u v = 0
        · rw [ite_eq_left ((hH u v).2 ⟨h2, h3, h5⟩), h3]
        · rw [ite_eq_right fun h => h3 ((hH u v).1 h).2.1]
          by_cases h4 : S u v = 0
          · omega
          · have := e3 h4; omega
      · rw [ite_eq_right h2] at e1 e2 ⊢
        rw [ite_eq_right fun h => h2 ((hH u v).1 h).1, ite_eq_right (fun h : G.Adj u v ∧ u ∈ T ∧ v ∈ T => h2 h.1)]; omega
  obtain ⟨c, hc⟩ : ∃ c : V → ℕ, ∀ v, c v = ∑ i, (A i ++ B i).count v := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : V → ℕ, ∀ v, e v = ∑ i, ((if (A i).head? = some v then 1 else 0) +
      if (B i).head? = some v then 1 else 0) := ⟨_, fun _ => rfl⟩
  have ele : ∀ v, e v ≤ a v := fun v => by rw [he]; exact hhead v
  have cQ : ∀ v, c v ≤ p := fun v => by
    rw [hc]
    refine (sum_le_sum fun i _ => List.nodup_iff_count_le_one.1 (hAB i).1 v).trans ?_
    simp
  have c0 : ∀ v, ¬ (v ∉ T ∧ (v ∈ C ∨ k v < p)) → c v = 0 := fun v hv => by
    rw [hc]
    exact sum_eq_zero fun i _ => List.count_eq_zero.2 fun h => hv ((hAB i).2.1 v h)
  have cT : ∀ v ∈ T, c v = 0 := fun v hv => c0 v fun h => h.1 hv
  have cc : ∀ v ∉ T, k v < p → c v = p := fun v hv hk => by
    rw [hc, sum_congr rfl fun i _ => List.count_eq_one_of_mem (hAB i).1 (hcov v hv hk i)]
    simp
  have eT : ∀ v ∈ T, e v = 0 := fun v hv => by
    rw [he]
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right fun h => ((hAB i).2.1 v (List.mem_append.2 (.inl (List.mem_of_head? h)))).1 hv,
      ite_eq_right fun h => ((hAB i).2.1 v (List.mem_append.2 (.inr (List.mem_of_head? h)))).1 hv,
      add_zero]
  have esum : ∑ v, e v = 2 * p := by
    simp only [he]
    rw [sum_comm, sum_congr rfl fun i _ => (?_ : _ = 2)]
    · simp [mul_comm]
    · obtain ⟨-, -, b3, b4, -, -⟩ := hAB i
      rw [sum_add_distrib]
      rcases hAi : A i with _ | ⟨x, l⟩
      · simp [hAi] at b3
      rcases hBi : B i with _ | ⟨x', l'⟩
      · simp [hBi] at b4
      simp
  have Ssum : ∀ v, ∑ u, S v u + e v + (if v = y then p else 0) + (if v = y' then p else 0) =
      2 * c v := fun v => by
    simp only [hS, he, hc]
    rw [sum_comm, mul_sum]
    have h2 : ∀ (w : V), (if v = w then p else 0) = ∑ _i : Fin p, if v = w then 1 else 0 :=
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
  have dsum : ∀ v, ∑ u, d v u = (if v = y then p else 0) + (if v ∈ U then 1 else 0) +
      (if v = y' then p else 0) + if v ∈ U' then 1 else 0 := fun v => by
    simp only [hd', sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        · by_cases h : v = y <;> simp [h, cU]
        · by_cases h : v ∈ U <;> simp [h]
      · by_cases h : v = y' <;> simp [h, cU']
    · by_cases h : v ∈ U' <;> simp [h]
  have degG : ∀ v, H.degree v + 2 * c v + (if v ∈ U then 1 else 0) + (if v ∈ U' then 1 else 0) +
      (if v ∈ T then #{u ∈ T | G.Adj v u} else 0) = G.degree v + e v := fun v => by
    have h2 := sum_congr (rfl : (univ : Finset V) = univ) fun u _ => tres v u
    have h4 : ∑ u, (if G.Adj v u ∧ v ∈ T ∧ u ∈ T then 1 else 0) =
        if v ∈ T then #{u ∈ T | G.Adj v u} else 0 := by
      split_ifs with h
      · rw [← card_filter]; congr 1; ext u
        simp only [mem_filter, mem_univ, true_and, h]
        tauto
      · exact sum_eq_zero fun u _ => ite_eq_right fun h' => h h'.2.1
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← grado, ← grado, dsum, h4] at h2
    have h3 := Ssum v
    omega
  have UUle : ∀ v, (if v ∈ U then 1 else 0) + (if v ∈ U' then 1 else 0) =
      if v ∈ U ∨ v ∈ U' then 1 else 0 := fun v => by
    by_cases h2 : v ∈ U
    · have h3 := Finset.disjoint_left.1 hUU h2; simp [h2, h3]
    · simp [h2]
  have asum : ∑ v, (a v - e v) + ∑ v, e v = ∑ v, a v := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => Nat.sub_add_cancel (ele v)
  have lost : ∀ s u, G.Adj s u → ¬ H.Adj s u → ¬ (s ∈ T ∧ u ∈ T) → S s u + d s u ≠ 0 :=
    fun s u h1 h2 h3 h4 => h2 ((hH s u).2 ⟨h1, h4, h3⟩)
  refine ⟨H, fun v => a v - e v, fun v => if v ∈ T then k v else k v - (p - c v), fun u v h =>
    ((hH u v).1 h).1, fun u hu v hv h => ((hH u v).1 h).2.2 ⟨hu, hv⟩, fun u v => ?_, fun v => ?_,
    ?_, fun s hsT => ?_, fun t ht => ⟨?_, ?_, ?_⟩, fun s hsT => ?_, fun s hsT => ?_⟩
  · rw [← hS, ← hd']; exact tres u v
  · rw [← he]; have := ele v; omega
  · rw [esum, hs] at asum; omega
  · have h2 := degG s
    have h3 := cQ s
    have h4 := cc s hsT
    have h5 := ele s
    have h6 := hd s
    rw [ite_eq_right fun h => hsT (hUT h), ite_eq_right fun h => hsT (hUT' h),
      ite_eq_right hsT] at h2
    rw [ite_eq_right hsT]
    by_cases h7 : k s < p
    · have := h4 h7; omega
    · omega
  · rw [ite_eq_left ht]
  · rw [eT t ht]; rfl
  · have h2 := degG t
    rw [cT t ht, eT t ht, ite_eq_left ht] at h2
    have := UUle t
    omega
  · have h2 : #{t ∈ T | G.Adj s t ∧ ¬ H.Adj s t} ≤ ∑ t ∈ T, d s t := by
      rw [card_filter]
      refine sum_le_sum fun t ht => ?_
      split_ifs with h
      · have h3 := lost s t h.1 h.2 fun h' => hsT h'.1
        have h4 : S s t = 0 := by
          by_contra h4; exact (ST t s (Ssymm s t ▸ h4)).1 ht
        omega
      · exact Nat.zero_le _
    have h3 := (h2.trans (sum_le_sum_of_subset (subset_univ T))).trans_eq (dsum s)
    rw [ite_eq_right fun h => hsT (hUT h), ite_eq_right fun h => hsT (hUT' h)] at h3
    by_cases h4 : s = y
    · have : s ≠ y' := fun h => hyy (h4.symm.trans h)
      simp only [h4, true_or, ite_true] at h3 ⊢
      rw [ite_eq_right hyy] at h3
      omega
    · by_cases h5 : s = y'
      · simp only [h5, or_true, ite_true] at h3 ⊢
        rw [ite_eq_right (Ne.symm hyy)] at h3
        omega
      · simpa [h4, h5] using h3
  · have h2 : #{u | u ∉ T ∧ G.Adj s u ∧ ¬ H.Adj s u} ≤ ∑ u, S s u := by
      rw [card_filter]
      refine sum_le_sum fun u _ => ?_
      split_ifs with h
      · have h3 := lost s u h.2.1 h.2.2 fun h' => hsT h'.1
        have h4 : d s u = 0 := by
          by_contra h4
          rcases dT s u h4 with h5 | h5
          · exact hsT h5.1
          · exact h.1 h5.1
        omega
      · exact Nat.zero_le _
    have h3 := Ssum s
    have h4 := cQ s
    split_ifs with h5
    · omega
    · have := c0 s fun h => h5 h.2
      omega

theorem remate {V : Type} [Fintype V] (G H : SimpleGraph V) (C T : Finset V) (a k a' k' : V → ℕ)
    (P p : ℕ) (y y' : V) (U U' : Finset V) (A B : Fin p → List V) (hp : p ≤ P) (hy : y ∉ T)
    (hy' : y' ∉ T) (hT : T.Nonempty) (hg : Guias G C T a k p y y' A B)
    (hr : Resto G H C T a k a' k' P p y y' U U' A B)
    (hd : ∀ v, G.degree v + a v + 2 * k v = 2 * P) (M : Fin (P - p) → List V)
    (m1 : ∀ i, (M i).Nodup ∧ 2 ≤ (M i).length) (m2 : ∀ v, ∑ i, (M i).count v + k' v = P - p)
    (m3 : ∀ v, ∑ i, en (some v) (M i) = a' v)
    (m4 : ∀ u v, (if H.Adj u v then 1 else 0) ≤ ∑ i, ed s(u, v) (M i) ∧
        ∑ i, ed s(u, v) (M i) ≤ (if H.Adj u v then 1 else 0) +
          if G.Adj u v ∧ u ∈ T ∧ v ∈ T then 1 else 0)
    (hW : ∀ R : SimpleGraph V, (∀ u v, R.Adj u v → u ∈ T ∧ v ∈ T) →
      (∀ t ∈ T, R.degree t + (if t ∈ U ∨ t ∈ U' then 1 else 0) = 2 * p) →
      ∃ W : Fin p → List V, (∀ i, (W i).Nodup ∧ ∀ v, v ∈ W i ↔ v ∈ T) ∧
      (∀ v, ∑ i, (if (W i).head? = some v then 1 else 0) = if v ∈ U then 1 else 0) ∧
      (∀ v, ∑ i, (if (W i).getLast? = some v then 1 else 0) = if v ∈ U' then 1 else 0) ∧
      ∀ u v, ∑ i, ed s(u, v) (W i) = if R.Adj u v then 1 else 0) :
    ∃ L : Fin P → List V, Trozos G a L := by
  obtain ⟨R, hR⟩ : ∃ R : SimpleGraph V, ∀ u v, R.Adj u v ↔
      (u ∈ T ∧ v ∈ T) ∧ G.Adj u v ∧ ∑ i, ed s(u, v) (M i) = 0 :=
    ⟨⟨fun u v => (u ∈ T ∧ v ∈ T) ∧ G.Adj u v ∧ ∑ i, ed s(u, v) (M i) = 0,
      ⟨fun u v h => ⟨h.1.symm, h.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2⟩⟩,
      ⟨fun v h => G.irrefl h.2.1⟩⟩, fun _ _ => Iff.rfl⟩
  have dos : ∀ u v, (if R.Adj u v then 1 else 0) + ∑ i, ed s(u, v) (M i) =
      (if H.Adj u v then 1 else 0) + if G.Adj u v ∧ u ∈ T ∧ v ∈ T then 1 else 0 := fun u v => by
    obtain ⟨h1, h2⟩ := m4 u v
    by_cases h3 : u ∈ T ∧ v ∈ T
    · have h4 := hr.ind u h3.1 v h3.2
      rw [ite_eq_right h4] at h1 h2 ⊢
      by_cases h5 : G.Adj u v
      · rw [ite_eq_left (show G.Adj u v ∧ u ∈ T ∧ v ∈ T from ⟨h5, h3⟩)] at h2 ⊢
        by_cases h6 : ∑ i, ed s(u, v) (M i) = 0
        · rw [ite_eq_left ((hR u v).2 ⟨h3, h5, h6⟩), h6]
        · rw [ite_eq_right fun h => h6 ((hR u v).1 h).2.2]; omega
      · rw [ite_eq_right (fun h : G.Adj u v ∧ u ∈ T ∧ v ∈ T => h5 h.1)] at h2 ⊢
        rw [ite_eq_right fun h => h5 ((hR u v).1 h).2.1]; omega
    · rw [ite_eq_right (fun h : G.Adj u v ∧ u ∈ T ∧ v ∈ T => h3 h.2)] at h2 ⊢
      rw [ite_eq_right fun h => h3 ((hR u v).1 h).1]; omega
  obtain ⟨W, W1, W2, W3, W4⟩ := hW R (fun u v h => ((hR u v).1 h).1) fun t ht => by
    have h2 := sum_congr (rfl : (univ : Finset V) = univ) fun u _ => dos t u
    have h9 : ∑ u, (if G.Adj t u ∧ t ∈ T ∧ u ∈ T then 1 else 0) = #{u ∈ T | G.Adj t u} := by
      rw [← card_filter]; congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, ht]
      tauto
    rw [sum_add_distrib, sum_add_distrib, ← grado, ← grado, sum_comm, h9] at h2
    have h3 := sum_congr (rfl : (univ : Finset (Fin (P - p))) = univ) fun i _ =>
      deg_list t (m1 i).1
    rw [sum_add_distrib, m3, ← mul_sum] at h3
    have h4 := m2 t
    obtain ⟨h5, h6, h7⟩ := hr.exT t ht
    have h8 := hd t
    omega
  refine junta a G T p _ y y' hy hy' A B W (fun i => ?_) U U' hT W1 W2 W3 M m1 (by simp; omega)
    (fun v => ?_) fun u v => ?_
  · obtain ⟨b1, b2, b3⟩ := hg.bien i
    exact ⟨b1, fun v hv => (b2 v hv).1, b3⟩
  · rw [m3]; exact hr.pun v
  · rw [W4, dos, ← hr.parte u v]; ring

end Dos

end

section

namespace Dos

theorem pocos {V : Type} [Fintype V] (G : SimpleGraph V) (C D : Finset V) (x : ℝ) (x0 : 0 ≤ x)
    (hx : ∀ d ∈ D, (#{u | ¬ G.Adj d u} : ℝ) ≤ x) (hD : 2 * x < #D) :
    (#{v ∈ C | ¬ #D ≤ 2 * #{d ∈ D | G.Adj v d}} : ℝ) ≤ 2 * x ∧
      ∀ d ∈ D, #D ≤ 2 * #{e ∈ D | G.Adj d e} := by
  have cut : ∀ v, #{d ∈ D | G.Adj v d} + #{d ∈ D | ¬ G.Adj v d} = #D := fun v => by
    rw [card_filter_add_card_filter_not]
  constructor
  · obtain ⟨E, hE⟩ : ∃ E, E = {v ∈ C | ¬ #D ≤ 2 * #{d ∈ D | G.Adj v d}} := ⟨_, rfl⟩
    rw [← hE]
    have h1 : (#E * #D : ℕ) ≤ 2 * ∑ d ∈ D, #{u | ¬ G.Adj d u} := by
      calc #E * #D = ∑ v ∈ E, #D := by simp
        _ ≤ ∑ v ∈ E, 2 * #{d ∈ D | ¬ G.Adj v d} := sum_le_sum fun v hv => by
          rw [hE, mem_filter] at hv
          have := cut v
          omega
        _ = 2 * ∑ d ∈ D, #{v ∈ E | ¬ G.Adj v d} := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          exact sum_comm
        _ ≤ _ := by
          refine Nat.mul_le_mul_left _ (sum_le_sum fun d _ => card_le_card fun u hu => ?_)
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact fun h => hu.2 h.symm
    have h2 : (∑ d ∈ D, (#{u | ¬ G.Adj d u} : ℝ)) ≤ #D * x := by
      refine (sum_le_sum hx).trans_eq ?_
      simp
    have h3 : (#E * #D : ℝ) ≤ 2 * ∑ d ∈ D, (#{u | ¬ G.Adj d u} : ℝ) := by exact_mod_cast h1
    rcases (Nat.cast_nonneg (α := ℝ) #D).eq_or_lt with h4 | h4
    · have h5 : #D = 0 := by exact_mod_cast h4.symm
      have h6 : E = ∅ := by rw [hE, h5]; simp
      rw [h6]; simpa using x0
    · refine le_of_mul_le_mul_right ?_ h4
      linarith
  · intro d hd
    have h1 : (#{e ∈ D | ¬ G.Adj d e} : ℝ) ≤ x := by
      refine le_trans ?_ (hx d hd)
      exact_mod_cast card_le_card fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact hu.2
    have h2 : 2 * #{e ∈ D | ¬ G.Adj d e} < #D := by
      have : (2 * #{e ∈ D | ¬ G.Adj d e} : ℝ) < #D := by linarith
      exact_mod_cast this
    have := cut d
    omega

end Dos

set_option maxHeartbeats 1000000 in
open Dos in
theorem caso2 (hKO : KuhnOsthusOriented) (l : ℝ) (h : ℕ) (μ : ℝ) (h0 : 0 < l) (h1 : l ≤ 1)
    (h2 : 0 < μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ ω : ℝ, 0 < ω → ∃ ϑ : ℝ, 0 < ϑ ∧
      ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : Finset V) (P : ℕ) (a k : V → ℕ),
        Dato G C P a k l h ε ω ϑ m₀ → μ * #C < (#{v ∈ C | (k v : ℝ) < κ * #C} : ℝ) →
        ∃ L : Fin P → List V, Trozos G a L := by
  obtain ⟨g₁, g0, g1, m₁, hguias⟩ := guias l h h0 h1
  obtain ⟨γ, γ0, γa, γb, γc, γd⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 1000 ∧ γ ≤ μ / 40 ∧ γ ≤ l / 40 ∧
      γ ≤ g₁ / 4 :=
    ⟨min (min (1 / 1000) (μ / 40)) (min (l / 40) (g₁ / 4)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨r, hr⟩ := exists_nat_ge (500 / γ)
  have r1 : 500 ≤ γ * r := by rw [div_le_iff₀ γ0] at hr; linarith
  have r0 : 1 ≤ r := by
    by_contra h3
    have h4 : r = 0 := by omega
    rw [h4] at r1; norm_num at r1
  obtain ⟨c, hc⟩ : ∃ c, c = 100 * r := ⟨_, rfl⟩
  have c0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = γ / (10 ^ 8 * c ^ 2) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : 10 ^ 8 * θ * c ^ 2 = γ := by rw [hθ]; field_simp
  have θ2 : 10 ^ 8 * θ ≤ γ := by
    rw [← θ1]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ c1)
  obtain ⟨ρ, ρ0, hbulto⟩ := bulto (l / 2) (γ / 8) θ (by positivity) (by linarith) (by positivity)
    (by linarith) θ0 (by linarith) (r * c) r r0 (by nlinarith)
  obtain ⟨κ, κ0, κa, κb⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ θ / 12 ∧ κ ≤ ρ * (l / 2) / 8 :=
    ⟨min (θ / 12) (ρ * (l / 2) / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨κ, κ0, κ / 8, by positivity, fun ω₀ ω00 => ?_⟩
  obtain ⟨ω, ω0, ωa, ωb⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ ω ≤ ω₀ :=
    ⟨min 1 ω₀, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m₂, hb⟩ := hbulto (ω / 4) (by positivity) (by linarith)
  obtain ⟨m₃, ht⟩ := toma μ γ ω h2 γ0 ω0 (by linarith)
  obtain ⟨m₄, hz⟩ := reparto r c (γ / 2) r0 hc.ge (by positivity)
  obtain ⟨N₀, hv⟩ := vueltas hKO
  obtain ⟨m₅, hmed⟩ := medida γ κ θ ρ ω (l / 2) (γ / 8) r c γ0 γa κ0 (by linarith) θ1.le r0 r1 hc
    ω0 ωa ρ0 (by linarith) (by linarith) (by ring)
  obtain ⟨m₆, h6⟩ := exists_nat_ge (N₀ / (γ / 2))
  refine ⟨min (κ / 8) (ρ * (ω / 4)), by positivity, max (max (max m₁ m₂) (max m₃ m₄)) (max m₅ m₆),
    fun V _ G C P a k H hDμ => ?_⟩
  have gr := H.gr
  simp only [max_le_iff] at gr
  obtain ⟨⟨⟨g1', g2⟩, g3, g4⟩, g5, g6⟩ := gr
  have m0 : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have nm : (Fintype.card V : ℝ) ≤ (1 + κ / 8) * #C :=
    H.re.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left (κ / 8) (ρ * (ω / 4))]) m0)
  have nρ : (Fintype.card V : ℝ) ≤ (1 + ρ * (ω / 4)) * #C :=
    H.re.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right (κ / 8) (ρ * (ω / 4))]) m0)
  have n2 : Fintype.card V ≤ 2 * #C := by
    have : (Fintype.card V : ℝ) ≤ 2 * #C := nm.trans (mul_le_mul_of_nonneg_right (by linarith) m0)
    exact_mod_cast this
  obtain ⟨D, hD⟩ : ∃ D, D = {v ∈ C | (k v : ℝ) < κ * #C} := ⟨_, rfl⟩
  rw [← hD] at hDμ
  have hDC : D ⊆ C := hD ▸ filter_subset _ _
  have Dk : ∀ v ∈ D, (k v : ℝ) < κ * #C := fun v hv => by
    rw [hD, mem_filter] at hv; exact hv.2
  obtain ⟨T, hTD, t1, t2, t3, t4⟩ := ht V G C D g3 n2 hDC hDμ.le
  obtain ⟨p, hm⟩ := hmed #C (Fintype.card V) #T P g5 nm nρ H.p1 H.p2 t1 t2
  have M1 := hm.m1
  have M0 : (0 : ℝ) < #C := by
    by_contra h3
    have : (#C : ℝ) = 0 := le_antisymm (not_lt.1 h3) m0
    rw [this] at M1; norm_num at M1
  have hf := falta G P #C a k κ nm H.p1 H.a3 H.de
  have hfD : ∀ d ∈ D, (#{u | ¬ G.Adj d u} : ℝ) ≤ 3 * κ * #C := fun d hd => by
    have h3 := hf d
    have h4 := Dk d hd
    linarith
  have κγ : 1000 * κ ≤ γ := by linarith
  have κμ : κ * #C ≤ μ / 1000 * #C := mul_le_mul_of_nonneg_right (by linarith) m0
  have γμ : γ * #C ≤ μ / 40 * #C := mul_le_mul_of_nonneg_right (by linarith) m0
  have κθ : κ * #C ≤ θ / 12 * #C := mul_le_mul_of_nonneg_right κa m0
  have κγ' : κ * #C ≤ γ / 1000 * #C := mul_le_mul_of_nonneg_right (by linarith) m0
  obtain ⟨e1, e2⟩ := pocos G C D _ (by positivity) hfD (by linarith)
  obtain ⟨E, hE⟩ : ∃ E, E = {v ∈ C | ¬ #D ≤ 2 * #{d ∈ D | G.Adj v d}} := ⟨_, rfl⟩
  rw [← hE] at e1
  have hTC := hTD.trans hDC
  obtain ⟨y, hy, y', hy', hyy⟩ : ∃ y ∈ D \ T, ∃ y' ∈ D \ T, y ≠ y' := by
    refine one_lt_card.1 ?_
    have h3 := le_card_sdiff T D
    have h4 : (#T + 2 : ℝ) ≤ #D := by linarith
    have h5 : #T + 2 ≤ #D := by exact_mod_cast h4
    omega
  rw [mem_sdiff] at hy hy'
  have hp := hm.p2
  have hpP : (p : ℝ) ≤ P := by exact_mod_cast hm.pP
  have hpc : 0 ≤ 2 * ((P : ℝ) - p) / c := by
    have : 0 ≤ (P : ℝ) - p := by linarith
    positivity
  have θm : 0 < θ * #C := by positivity
  have p2 : 2 * p ≤ #T := by
    have : (2 * p : ℝ) ≤ #T := by linarith
    exact_mod_cast this
  have vec : ∀ z ∈ D, 2 * p ≤ #{t ∈ T | G.Adj z t} := fun z hz => by
    have h3 : #{t ∈ T | G.Adj z t} + #{t ∈ T | ¬ G.Adj z t} = #T := by
      rw [card_filter_add_card_filter_not]
    have h4 : (#{t ∈ T | ¬ G.Adj z t} : ℝ) ≤ 3 * κ * #C := by
      refine le_trans ?_ (hfD z hz)
      exact_mod_cast card_le_card fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact hu.2
    have h5 : (#{t ∈ T | G.Adj z t} : ℝ) + #{t ∈ T | ¬ G.Adj z t} = #T := by exact_mod_cast h3
    have : (2 * p : ℝ) ≤ #{t ∈ T | G.Adj z t} := by linarith
    exact_mod_cast this
  obtain ⟨U, u1, u2⟩ := exists_subset_card_eq (s := {t ∈ T | G.Adj y t}) (n := p)
    (by have := vec y hy.1; omega)
  obtain ⟨U', u1', u2'⟩ := exists_subset_card_eq (s := {t ∈ T | G.Adj y' t} \ U) (n := p) (by
    have := vec y' hy'.1
    have := le_card_sdiff U {t ∈ T | G.Adj y' t}
    omega)
  have hUT : U ⊆ T := u1.trans (filter_subset _ _)
  have hUT' : U' ⊆ T := (u1'.trans sdiff_subset).trans (filter_subset _ _)
  have hUU : Disjoint U U' := by
    rw [Finset.disjoint_left]; exact fun t h2 h3 => (mem_sdiff.1 (u1' h3)).2 h2
  have hLC : Liga G.Adj C C #C l h := by
    intro u hu
    obtain ⟨A, a1, a2, a3⟩ := H.li u hu
    refine ⟨A, a1, fun i hi v hv => (a2 i hi v hv).trans ?_, a3⟩
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have γg : γ * #C ≤ g₁ / 4 * #C := mul_le_mul_of_nonneg_right γd m0
  obtain ⟨A, B, hAB⟩ := hguias V G C T a k p y y' g1' (nm.trans (by linarith)) (by linarith)
    p2 hLC (fun v => (hf v).trans (by linarith)) H.a3
    (by rw [H.su]; push_cast; have := H.p1; linarith)
    (hDC hy.1) (hDC hy'.1) hy.2 hy'.2 hyy
  obtain ⟨K, a', k', hK⟩ := quita G C T a k P p y y' A B hAB H.de H.su hyy hy.2 hy'.2 U U' hUT hUT'
    hUU u2 u2' (fun t ht => (mem_filter.1 (u1 ht)).2)
    (fun t ht => (mem_filter.1 (mem_sdiff.1 (u1' ht)).1).2)
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := hz V K T #C g4 n2 t1 (card_le_card hTC)
  have hET : Disjoint E T := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [hE, mem_filter] at hv
    exact hv.2 (e2 v (hTD hv'))
  have hMasa := masa_vale G K C T a k a' k' P p r c y y' U U' A B γ κ θ ρ ω l h hm hK hTC hLC
    (card_pos.1 (by exact_mod_cast M0)) H.a3 H.de (fun t ht => Dk t (hTD ht)) (Dk y hy.1)
    (Dk y' hy'.1) (fun v hv => (mul_le_mul_of_nonneg_right ωb m0).trans (H.fu v hv)) E
    (hE ▸ filter_subset _ _) hET (by linarith)
    (fun s hs _ hsE => t3 s (by
      by_contra h3
      exact hsE (by rw [hE, mem_filter]; exact ⟨hs, h3⟩))) t4 Z z1 z2 z4
  obtain ⟨q, X, Y, Q, hH⟩ := hb V K T Cᶜ E a' k' #C (P - p) Z g2 hMasa
  obtain ⟨M, w1, w2, w3, w4⟩ := centrales G K C T a k a' k' P p r c y y' U U' A B γ κ θ ρ ω _ _ hm
    hK H.a3 H.de (fun t ht => Dk t (hTD ht)) Z z1 z3 z5 q X Y Q hH
  have T0 : 0 < (#T : ℝ) := lt_of_lt_of_le (by positivity) t1
  refine remate G K C T a k a' k' P p y y' U U' A B hm.pP hy.2 hy'.2
    (card_pos.1 (by exact_mod_cast T0)) hAB hK H.de M w1 w2 w3 w4 fun R r2 r3 =>
      hv V T U U' R p ?_ ?_ r2 hUT hUT' hUU u2 u2' r3
  · have h3 : (m₆ : ℝ) ≤ #C := by exact_mod_cast g6
    have h4 := h6.trans h3
    rw [div_le_iff₀ (by positivity)] at h4
    have : (N₀ : ℝ) ≤ #T := by linarith
    exact_mod_cast this
  · have h3 := hm.p1
    have h4 : 2 * ((P : ℝ) - p) / c ≤ γ / 100 * #C := by
      rw [div_le_iff₀ c0]
      have h5 : (c : ℝ) = 100 * r := by rw [hc]; push_cast; ring
      have h6 : (P : ℝ) ≤ #C := by exact_mod_cast H.p2
      rw [h5]
      have h7 := mul_le_mul_of_nonneg_right r1 m0
      have h8 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have h9 : γ / 100 * #C * (100 * r) = γ * r * #C := by ring
      rw [h9]
      linarith
    have θγ : θ * #C ≤ γ / 1000 * #C := mul_le_mul_of_nonneg_right (by linarith) m0
    have : (9 * #T : ℝ) ≤ 20 * p := by linarith
    exact_mod_cast this

end

section

def Parte : Prop :=
  ∀ (l : ℝ) (h : ℕ), 0 < l → l ≤ 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ ω : ℝ, 0 < ω → ∃ ϑ : ℝ, 0 < ϑ ∧
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : Finset V) (P : ℕ) (a k : V → ℕ),
      Dato G C P a k l h ε ω ϑ m₀ → ∃ L : Fin P → List V, Trozos G a L

theorem dato_baja {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset V} {P : ℕ} {a k : V → ℕ}
    {l ε ε' ω ϑ ϑ' : ℝ} {h m₀ m₁ : ℕ} (h1 : ε ≤ ε') (h2 : ϑ ≤ ϑ') (h3 : m₁ ≤ m₀)
    (H : Dato G C P a k l h ε ω ϑ m₀) : Dato G C P a k l h ε' ω ϑ' m₁ where
  gr := h3.trans H.gr
  re := H.re.trans (by have : (0 : ℝ) ≤ #C := Nat.cast_nonneg _; nlinarith)
  p1 := le_trans (by have : (0 : ℝ) ≤ #C := Nat.cast_nonneg _; nlinarith) H.p1
  p2 := H.p2
  a3 := H.a3
  de := H.de
  su := H.su
  li := H.li
  fu := H.fu

theorem parte (hKO : KuhnOsthusOriented) : Parte := by
  intro l h l0 l1
  obtain ⟨μ, μ0, h1⟩ := caso1 l h l0 l1
  obtain ⟨κ, κ0, ε₂, e2, h2⟩ := caso2 hKO l h μ l0 l1 μ0
  obtain ⟨ε₁, e1, h1⟩ := h1 κ κ0
  refine ⟨min ε₁ ε₂, lt_min e1 e2, fun ω ω0 => ?_⟩
  obtain ⟨ϑ₁, t1, m₁, h1⟩ := h1 ω ω0
  obtain ⟨ϑ₂, t2, m₂, h2⟩ := h2 ω ω0
  refine ⟨min ϑ₁ ϑ₂, lt_min t1 t2, max m₁ m₂, fun V _ G C P a k H => ?_⟩
  by_cases h3 : (#{v ∈ C | (k v : ℝ) < κ * #C} : ℝ) ≤ μ * #C
  · exact h1 V G C P a k
      (dato_baja (min_le_left _ _) (min_le_left _ _) (le_max_left _ _) H) h3
  · exact h2 V G C P a k
      (dato_baja (min_le_right _ _) (min_le_right _ _) (le_max_right _ _) H) (not_le.1 h3)

theorem dato_de {V : Type} [Fintype V] {G : SimpleGraph V} {P : ℕ} {a : V → ℕ} {l ε ω ϑ : ℝ}
    {h m₀ : ℕ} (hn : m₀ ≤ Fintype.card V) (ht : 0 < ϑ)
    (h1 : (1 / 2 - ε) * Fintype.card V ≤ (P : ℝ)) (h2 : P ≤ Fintype.card V) (ha : Vale G P a)
    (hL : Liga G.Adj univ {v | 1 ≤ a v ∨ G.degree v = 2 * P} (Fintype.card V) l h) :
    Dato G univ P a (fun v => (2 * P - G.degree v - a v) / 2) l h ε ω ϑ m₀ where
  gr := by simpa using hn
  re := by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    rw [card_univ]; nlinarith
  p1 := by simpa using h1
  p2 := by simpa using h2
  a3 := fun v => (ha.1 v).1
  de := fun v => by have := ha.1 v; omega
  su := ha.2
  li := by
    rw [card_univ]
    refine liga_mono (Nat.cast_nonneg _) (fun v hv => ?_) le_rfl hL
    rw [mem_filter] at hv ⊢
    refine ⟨mem_univ v, hv.2.imp_right fun h => ?_⟩
    omega
  fu := fun v hv => absurd (mem_univ v) hv

theorem reparte (hKO : KuhnOsthusOriented) (l : ℝ) (h : ℕ) (h0 : 0 < l) (h1 : l ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P : ℕ) (a : V → ℕ),
      n₀ ≤ Fintype.card V → (1 / 2 - ε) * Fintype.card V ≤ (P : ℝ) → P ≤ Fintype.card V →
      Vale G P a → Liga G.Adj univ {v | 1 ≤ a v ∨ G.degree v = 2 * P} (Fintype.card V) l h →
      ∃ L : Fin P → List V, Trozos G a L := by
  obtain ⟨ε, e0, H⟩ := parte hKO l h h0 h1
  obtain ⟨ϑ, t0, m₀, H⟩ := H 1 one_pos
  exact ⟨ε, e0, m₀, fun V _ G P a hn h2 h3 ha hL => H V G univ P a _ (dato_de hn t0 h2 h3 ha hL)⟩

theorem mitad {ε : ℝ} (e0 : 0 < ε) : ∃ n₀ : ℕ, ∀ n P : ℕ, n₀ ≤ n → n ≤ 2 * P + 1 →
    (1 / 2 - ε) * n ≤ (P : ℝ) := by
  obtain ⟨n₀, hn⟩ := exists_nat_ge (1 / (2 * ε))
  refine ⟨n₀, fun n P h1 h2 => ?_⟩
  have h3 : (n : ℝ) ≤ 2 * P + 1 := by exact_mod_cast h2
  have h4 : (n₀ : ℝ) ≤ n := by exact_mod_cast h1
  have h5 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 (hn.trans h4)
  linarith

theorem liga_de {q : ℝ} (hq : 0 < q) : ∃ (l : ℝ) (h m₀ : ℕ), 0 < l ∧ l ≤ 1 ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), m₀ ≤ Fintype.card V →
      (∀ Z : Finset V, q * #Z * #Zᶜ ≤ (#{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2} : ℝ)) →
      Liga G.Adj univ univ (Fintype.card V) l h := by
  obtain ⟨l, h, m₀, l0, l1, H⟩ := liga_corte (min q 1) (lt_min hq one_pos) (min_le_right _ _)
  refine ⟨l, h, m₀, l0, l1, fun V _ G hn hG => ?_⟩
  have := H V G univ (by simpa using hn) fun Z _ => by
    rw [← compl_eq_univ_sdiff]
    refine le_trans ?_ (hG Z)
    gcongr
    exact min_le_left _ _
  simpa using this

theorem gallai_of_cut_dense (hKO : KuhnOsthusOriented) (q : ℝ) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      (∀ Z : Finset V, q * #Z * #Zᶜ ≤ (#{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2} : ℝ)) →
        (p G ≤ Fintype.card V / 2 ↔
          #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1)) ∧
        p G ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨l, h, m₀, l0, l1, H⟩ := liga_de hq
  obtain ⟨n₂, D⟩ := datos l h l0
  obtain ⟨ε, e0, n₃, R⟩ := reparte hKO (l / 64) h (by positivity) (by linarith)
  obtain ⟨n₄, M⟩ := mitad e0
  refine ⟨max (max m₀ n₂) (max (max n₃ n₄) 1), fun V _ G hn hG => ?_⟩
  simp only [max_le_iff] at hn
  have hL := H V G hn.1.1 hG
  have key : ∀ P a, Fintype.card V ≤ 2 * P + 1 → P ≤ Fintype.card V → Vale G P a → p G ≤ P :=
    fun P a h1 h2 ha => by
      obtain ⟨b, hb, hB⟩ := D V G P a hn.1.2 h1 hL ha
      obtain ⟨L, hX⟩ := R V G P b hn.2.1.1 (M _ _ hn.2.1.2 h1) h2 hb hB
      exact (p_le G P).2 ⟨P, le_rfl, splits_of_lists G L hX.1 hX.2.2⟩
  have h1 : #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1) →
      p G ≤ Fintype.card V / 2 := fun h => by
    rcases ends G h with h2 | ⟨a, a1, a2⟩
    · exact h2
    · exact key _ a (by omega) (by omega) ⟨a1, a2⟩
  refine ⟨⟨fun h => ?_, h1⟩, ?_⟩
  · obtain ⟨j, j1, j2⟩ := (p_le G _).1 h
    exact (splits_card G j2).trans (Nat.mul_le_mul_right _ j1)
  · rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2 := h1 (by
        have h3 := G.card_edgeFinset_le_card_choose_two
        rw [Nat.choose_two_right, hm, show m + m = 2 * m by ring, mul_assoc,
          Nat.mul_div_cancel_left _ two_pos] at h3
        rw [hm, show (m + m) / 2 = m by omega, show m + m = 2 * m by ring]
        exact h3)
      omega
    · obtain ⟨a, ha⟩ := techo G (m + 1) (by omega)
      have := key (m + 1) a (by omega) (by omega) ha
      omega

theorem ends_of_cut_dense (hKO : KuhnOsthusOriented) (q : ℝ) (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P : ℕ) (a : V → ℕ),
      n₀ ≤ Fintype.card V →
      (∀ Z : Finset V, q * #Z * #Zᶜ ≤ (#{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2} : ℝ)) →
      (1 / 2 - ε) * Fintype.card V ≤ (P : ℝ) → P ≤ Fintype.card V →
      (∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧ G.degree v + a v ≤ 2 * P) →
      ∑ v, a v = 2 * P → (#{v | a v = 0 ∧ G.degree v < 2 * P} : ℝ) ≤ ε * Fintype.card V →
        ∃ (x y : Fin P → V) (w : ∀ i, G.Walk (x i) (y i)),
          (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ (∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges) ∧
            ∀ v, #{i | x i = v} + #{i | y i = v} = a v := by
  obtain ⟨l, h, m₀, l0, l1, H⟩ := liga_de hq
  obtain ⟨ε, e0, n₃, R⟩ := reparte hKO (l / 4) h (by positivity) (by linarith)
  refine ⟨min ε (l / 4), lt_min e0 (by positivity), max m₀ n₃,
    fun V _ G P a hn hG h1 h2 h3 h4 h5 => ?_⟩
  simp only [max_le_iff] at hn
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hL' := liga_poda G.Adj G.Adj univ univ {v | 1 ≤ a v ∨ G.degree v = 2 * P}
    (Fintype.card V) l h (by positivity) (H V G hn.1 hG) (subset_univ _) (by
      refine le_trans ?_ (h5.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) n0).trans
        (le_of_eq (by ring))))
      exact_mod_cast card_le_card fun v hv => by
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hv ⊢
        have := h3 v
        omega) (fun v => by simp; positivity)
  obtain ⟨L, L1, L2, L3⟩ := R V G P a hn.2 (le_trans (by
    have := min_le_left ε (l / 4); nlinarith) h1) h2 ⟨h3, h4⟩ hL'
  obtain ⟨x, y, w, w1, w2, w3⟩ := caminos_de_listas G L L1 L3
  refine ⟨x, y, w, w1, w2, fun v => ?_⟩
  rw [← L2 v, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [en, (w3 i).1, (w3 i).2]

theorem pocas {V : Type} [Fintype V] (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V)
    (h : (#{v | Fintype.card V ≤ G.degree v + 2} : ℝ) ≤ 1 / 4 * Fintype.card V) :
    #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1) := by
  have h1 : 4 * #{v | Fintype.card V ≤ G.degree v + 2} ≤ Fintype.card V := by
    have : (4 * #{v | Fintype.card V ≤ G.degree v + 2} : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast this
  have h2 : ∑ v : V, (G.degree v + 2) ≤
      ∑ v : V, (Fintype.card V - 1 + if Fintype.card V ≤ G.degree v + 2 then 2 else 0) :=
    sum_le_sum fun v _ => by have := G.degree_lt_card_verts v; split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, G.sum_degrees_eq_twice_card_edges, ← sum_filter] at h2
  simp only [sum_const, card_univ, smul_eq_mul] at h2
  generalize #{v | Fintype.card V ≤ G.degree v + 2} = K at h1 h2
  generalize #G.edgeFinset = E at h2 ⊢
  generalize Fintype.card V = m at hn h1 h2 ⊢
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel] at *
  have h3 : n ≤ 2 * ((n + 1) / 2) := by omega
  have h4 : 2 * E ≤ n * n := by nlinarith
  nlinarith [Nat.mul_le_mul_right n h3]

theorem grado_paseo {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) {a b : V}
    (w : G.Walk a b) : w.edges.countP (v ∈ ·) + (if a = v then 1 else 0) +
      (if b = v then 1 else 0) = 2 * w.support.count v := by
  induction w with
  | nil => simp [List.count_singleton]; split_ifs <;> rfl
  | @cons a c b h w ih =>
    have hac := h.ne
    rw [Walk.edges_cons, Walk.support_cons, List.countP_cons, List.count_cons]
    have h1 : (if decide (v ∈ s(a, c)) = true then 1 else 0) =
        (if a = v then 1 else 0) + if c = v then 1 else 0 := by
      by_cases h2 : a = v
      · subst h2; simp [hac.symm]
      · by_cases h3 : c = v
        · subst h3; simp [h2]
        · simp [h2, h3, Ne.symm h2, Ne.symm h3]
    rw [h1]
    simp only [beq_iff_eq]
    omega

theorem cuenta {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} {x y : Fin k → V}
    (w : ∀ i, G.Walk (x i) (y i)) (h1 : ∀ i, (w i).IsPath ∧ 0 < (w i).length)
    (h2 : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges) (v : V) :
    ∃ b, b ≤ k ∧ G.degree v + #{i | x i = v} + #{i | y i = v} = 2 * b := by
  refine ⟨∑ i, (w i).support.count v, ?_, ?_⟩
  · calc ∑ i, (w i).support.count v ≤ ∑ _i : Fin k, 1 := sum_le_sum fun i _ =>
          List.nodup_iff_count_le_one.1 (h1 i).1.support_nodup v
      _ = k := by simp
  · rw [mul_sum, ← sum_congr rfl fun i _ => grado_paseo G v (w i), sum_add_distrib,
      sum_add_distrib, ← card_filter, ← card_filter]
    congr 2
    rw [← card_incidenceFinset_eq_degree]
    have h3 : G.incidenceFinset v = univ.biUnion fun i => {e ∈ (w i).edges.toFinset | v ∈ e} := by
      ext e
      simp only [mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq, mem_biUnion, mem_univ,
        true_and, mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨i, hi, -⟩ := h2 e h3
        exact ⟨i, hi, h4⟩
      · rintro ⟨i, hi, h4⟩
        exact ⟨(w i).edges_subset_edgeSet hi, h4⟩
    rw [h3, card_biUnion fun i _ j _ hij => disjoint_left.2 fun e he he' => hij ?_]
    · refine sum_congr rfl fun i _ => ?_
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (((h1 i).1.isTrail.edges_nodup).filter _)]
      congr 1
      ext e
      simp
    · simp only [mem_filter, List.mem_toFinset] at he he'
      obtain ⟨m, -, hm⟩ := h2 e ((w i).edges_subset_edgeSet he.1)
      rw [hm i he.1, hm j he'.1]

theorem half_odd_of_cut_dense (hKO : KuhnOsthusOriented) (q : ℝ) (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      (∀ Z : Finset V, q * #Z * #Zᶜ ≤ (#{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2} : ℝ)) →
      (1 - ε) * Fintype.card V ≤ (#{v | Odd (G.degree v)} : ℝ) →
        (2 * p G = #{v | Odd (G.degree v)} ↔ ∀ v, G.degree v ≤ #{v | Odd (G.degree v)}) := by
  obtain ⟨ε, e0, n₀, H⟩ := ends_of_cut_dense hKO q hq
  refine ⟨ε, e0, n₀, fun V _ G hn hG ho => ?_⟩
  have h0 : #{v | Odd (G.degree v)} = ∑ v, G.degree v % 2 := by
    rw [card_filter]
    exact sum_congr rfl fun v _ => by
      rcases Nat.even_or_odd (G.degree v) with h | h
      · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), Nat.even_iff.1 h]
      · rw [ite_eq_left h, Nat.odd_iff.1 h]
  have h1 : (∑ v, G.degree v % 2) % 2 = 0 := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [← sum_nat_mod, this]; omega
  obtain ⟨P, hP⟩ : ∃ P, ∑ v, G.degree v % 2 = 2 * P :=
    ⟨(∑ v, G.degree v % 2) / 2, by omega⟩
  have hc : #{v | Odd (G.degree v)} ≤ Fintype.card V := card_le_univ _
  rw [h0, hP] at hc ho ⊢
  obtain ⟨j, hj, x, y, w, w1, w2⟩ := (p_le G (p G)).1 le_rfl
  have key := fun v => cuenta G w w1 w2 v
  choose b b1 b2 using key
  have h3 : 2 * P ≤ 2 * j := by
    rw [← hP]
    calc ∑ v, G.degree v % 2 ≤ ∑ v, (#{i | x i = v} + #{i | y i = v}) :=
          sum_le_sum fun v _ => by have := b2 v; omega
      _ = 2 * j := by
        have hf : ∀ f : Fin j → V, ∑ v, #{i | f i = v} = j := fun f => by
          simpa using (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
            (fun _ _ => by simp)).symm
        rw [sum_add_distrib, hf, hf]; ring
  constructor
  · intro h v
    have := b1 v
    have := b2 v
    omega
  · intro h
    have h5 : #{v | G.degree v % 2 = 0 ∧ G.degree v < 2 * P} + 2 * P ≤ Fintype.card V := by
      rw [← hP, ← h0, ← card_union_of_disjoint]
      · exact card_le_univ _
      · refine disjoint_left.2 fun v hv hv' => ?_
        simp only [mem_filter, mem_univ, true_and, Nat.odd_iff] at hv hv'
        omega
    have h4 : (#{v | G.degree v % 2 = 0 ∧ G.degree v < 2 * P} : ℝ) + 2 * P ≤
        Fintype.card V := by exact_mod_cast h5
    have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    push_cast at ho
    obtain ⟨x, y, w, w1, w2, -⟩ := H V G P (fun v => G.degree v % 2) hn hG
      (by nlinarith) (by omega) (fun v => by have := h v; omega) hP (by linarith)
    have h2 : p G ≤ P := (p_le G P).2 ⟨P, le_rfl, x, y, w, w1, w2⟩
    omega

theorem half_of_few_nearly_full (q : ℝ) (hq : 0 < q) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ κ : ℝ, 0 < κ → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V →
      (∀ Z : Finset V, q * #Z * #Zᶜ ≤ (#{e ∈ Z ×ˢ Zᶜ | G.Adj e.1 e.2} : ℝ)) →
      (#{v | (1 - κ) * Fintype.card V < (G.degree v : ℝ)} : ℝ) ≤ μ * Fintype.card V →
        p G ≤ Fintype.card V / 2 := by
  obtain ⟨l, h, m₀, l0, l1, H⟩ := liga_de hq
  obtain ⟨n₂, D⟩ := datos l h l0
  obtain ⟨μ, μ0, R⟩ := caso1 (l / 64) h (by positivity) (by linarith)
  refine ⟨min μ (1 / 4), lt_min μ0 (by norm_num), fun κ κ0 => ?_⟩
  obtain ⟨ε, e0, R⟩ := R (κ / 4) (by positivity)
  obtain ⟨ϑ, t0, n₃, R⟩ := R 1 one_pos
  obtain ⟨n₄, M⟩ := mitad e0
  obtain ⟨n₅, h5⟩ := exists_nat_ge (8 / κ)
  refine ⟨max (max m₀ n₂) (max (max n₃ n₄) (max n₅ 1)), fun V _ G hn hG hF => ?_⟩
  simp only [max_le_iff] at hn
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h10 : 8 ≤ κ * Fintype.card V := by
    have : (n₅ : ℝ) ≤ Fintype.card V := by exact_mod_cast hn.2.2.1
    have := (div_le_iff₀ κ0).1 (h5.trans this)
    linarith
  have he := pocas G hn.2.2.2 (by
    refine le_trans ?_ (hF.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) n0))
    exact_mod_cast card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      have : (Fintype.card V : ℝ) ≤ G.degree v + 2 := by exact_mod_cast hv
      linarith)
  rcases ends G he with h2 | ⟨a, a1, a2⟩
  · exact h2
  obtain ⟨b, hb, hB⟩ := D V G _ a hn.1.2 (by omega) (H V G hn.1.1 hG) ⟨a1, a2⟩
  obtain ⟨L, hX⟩ := R V G univ _ b _
    (dato_de hn.2.1.1 t0 (M _ _ hn.2.1.2 (by omega)) (by omega) hb hB) (by
      rw [card_univ]
      refine le_trans ?_ (hF.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0))
      exact_mod_cast card_le_card fun v hv => by
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        have h6 := hb.1 v
        have h7 : Fintype.card V ≤ G.degree v + b v +
            2 * ((2 * (Fintype.card V / 2) - G.degree v - b v) / 2) + 1 := by omega
        have h8 : (Fintype.card V : ℝ) ≤ G.degree v + b v +
            2 * ((2 * (Fintype.card V / 2) - G.degree v - b v) / 2 : ℕ) + 1 := by exact_mod_cast h7
        have h9 : (b v : ℝ) ≤ 3 := by exact_mod_cast h6.1
        nlinarith)
  exact (p_le G _).2 ⟨_, le_rfl, splits_of_lists G L hX.1 hX.2.2⟩

end

end Erdos583.CutDense
